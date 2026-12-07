import CVLab.PeriodicGapLaneProof
import CVLab.PeriodicLayerCone
import CVLab.PeriodicFifthSeam

namespace CVLab.PeriodicColumns

/-- A slab groups multiple bit tests into one shrinking cone. -/
structure GapLayerSlab where
  time : Nat
  left : Nat
  right : Nat
  width : Nat
  depth : Nat
  shape : left+3+right = width+2*time

private def leftCoordinate (q : GapLayerSlab) (mirrored : Bool) (i : Nat) : Nat :=
  if mirrored then q.left-1-i else i

private def gapSlabInput (q : GapLayerSlab) (mirrored : Bool) (leftBits rightBits leftBlock rightBlock : Nat) :
    Vector (Vector (BitVec (2^rightBits * 2^leftBits)) (q.depth+1)) (q.width+2*q.time) :=
  (Vector.ofFn fun p : Fin (q.left+3+q.right) =>
    let word := if p.val < q.left then
        gapInputBlock q.left (leftCoordinate q mirrored p.val) leftBits rightBits (2^leftBits*leftBlock) true
      else if q.left+3 ≤ p.val then gapInputBlock q.right (p.val-(q.left+3))
        leftBits rightBits (2^rightBits*rightBlock) false
      else 0
    erodedLayers (q.depth+1) 0 word).cast q.shape

/-- Each lane is a pair of legal words. A large candidate space can be
checked with independent rank rectangles of bounded memory. With `mirrored`,
the left word is read outwards from the hole, just like the right word. -/
def gapSlabOrientedBlock (high : Bool) (q : GapLayerSlab) (mirrored : Bool)
    (leftBits rightBits leftBlock rightBlock : Nat) :
    BitVec (2^rightBits * 2^leftBits) :=
  let out := runColumnWindow (packedLayerStep high) q.width q.time
    (gapSlabInput q mirrored leftBits rightBits leftBlock rightBlock)
  (List.finRange q.width).foldl (fun all i => all ||| (out[i.val])[q.depth]) 0

def gapSlabBlock (high : Bool) (q : GapLayerSlab) (leftBits rightBits leftBlock rightBlock : Nat) :
    BitVec (2^rightBits * 2^leftBits) :=
  gapSlabOrientedBlock high q false leftBits rightBits leftBlock rightBlock

private theorem gapSlabInput_read (q : GapLayerSlab) (mirrored : Bool)
    (leftBits rightBits leftBlock rightBlock : Nat)
    (lane : Nat) (fits : lane < 2^rightBits * 2^leftBits) (row : Int → Bool) (z x : Int)
    (hole : row z = false) (position : z-(q.left : Int)-1 = x-q.time)
    (left : ∀ i < q.left,
      (gapLaneWord q.left (2^leftBits*leftBlock+lane%2^leftBits)).getD (leftCoordinate q mirrored i) false =
        rowErode row (z-q.left-1+i))
    (right : ∀ i < q.right,
      (gapLaneWord q.right (2^rightBits*rightBlock+lane/2^leftBits)).getD i false =
        rowErode row (z+2+i)) :
    (gapSlabInput q mirrored leftBits rightBits leftBlock rightBlock).map (fun c => c.map (·.getLsbD lane)) =
      Vector.ofFn (fun i => erodedLayers (q.depth+1) false (rowErode row (x-q.time+i.val))) := by
  have shape := q.shape
  apply Vector.ext
  intro i fit
  have value :
      ((if i < q.left then
          gapInputBlock q.left (leftCoordinate q mirrored i) leftBits rightBits (2^leftBits*leftBlock) true
        else if q.left+3 ≤ i then gapInputBlock q.right (i-(q.left+3))
          leftBits rightBits (2^rightBits*rightBlock) false
        else 0)).getLsbD lane = rowErode row (x-q.time+i) := by
    split
    · next h =>
      rw [gapInputBlock_read _ _ _ _ _ true lane fits]
      exact (left i h).trans (congrArg (rowErode row) (by omega))
    · next notLeft =>
      split
      · next rightward =>
        rw [gapInputBlock_read _ _ _ _ _ false lane fits]
        exact (right (i-(q.left+3)) (by omega)).trans (congrArg (rowErode row) (by omega))
      · next notRight =>
        have blank : (0 : BitVec (2^rightBits * 2^leftBits)).getLsbD lane = false := BitVec.getLsbD_zero
        rw [blank]
        obtain ⟨a,b,c⟩ := eroded_ring row z hole
        rcases (show x-(q.time : Int)+i = z-1 ∨ x-(q.time : Int)+i = z ∨ x-(q.time : Int)+i = z+1 by
          omega) with eq | eq | eq <;> simp only [eq,a,b,c]
  have blank : (0 : BitVec (2^rightBits * 2^leftBits)).getLsbD lane = false := BitVec.getLsbD_zero
  simp only [gapSlabInput,Vector.getElem_map,Vector.getElem_cast,Vector.getElem_ofFn]
  apply Vector.ext
  intro j within
  simp only [erodedLayers,Vector.getElem_map,Vector.getElem_ofFn,Fin.val_mk]
  split
  · exact value
  · exact blank

private theorem gapSlabSamples_sound (high : Bool) (q : GapLayerSlab) (mirrored : Bool)
    (leftBits rightBits a b : Nat)
    (certificate : gapSlabOrientedBlock high q mirrored leftBits rightBits
      (a/2^leftBits) (b/2^rightBits) = 0)
    (row : Int → Bool) (origin z x : Int) (hole : row z = false)
    (position : z-(q.left : Int)-1 = x-q.time) (j : Fin q.width)
    (left : ∀ i < q.left,
      (gapLaneWord q.left a).getD (leftCoordinate q mirrored i) false =
        rowErode row (z-q.left-1+i))
    (right : ∀ i < q.right,
      (gapLaneWord q.right b).getD i false = rowErode row (z+2+i)) :
    evolve (planarRule high) (q.time+1) (rowSeed origin row) (x+j.val,origin-((q.time+1 : Nat) : Int)+q.depth) =
      false := by
  let L := 2^leftBits
  let R := 2^rightBits
  have positive : 0 < L := Nat.two_pow_pos _
  have rpos : 0 < R := Nat.two_pow_pos _
  let lane := a%L + L*(b%R)
  have aLocal := Nat.mod_lt a positive
  have bLocal := Nat.mod_lt b rpos
  have fits : lane < R*L := by
    have bound := Nat.mul_le_mul_right L (Nat.succ_le_of_lt bLocal)
    rw [Nat.succ_mul] at bound
    have swapped : L*(b%R) = (b%R)*L := Nat.mul_comm ..
    dsimp only [lane]
    omega
  have indexA : L*(a/L)+lane%L = a := by
    dsimp only [lane]
    rw [Nat.mul_comm L (b%R),Nat.add_mul_mod_self_right,Nat.mod_mod,Nat.add_comm]
    exact Nat.mod_add_div a L
  have indexB : R*(b/R)+lane/L = b := by
    dsimp only [lane]
    rw [Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt aLocal,Nat.zero_add,Nat.add_comm]
    exact Nat.mod_add_div b R
  have input := gapSlabInput_read q mirrored leftBits rightBits (a/L) (b/R) lane fits row z x hole position
    (by simpa only [show 2^leftBits = L from rfl,indexA] using left)
    (by simpa only [show 2^leftBits = L from rfl,show 2^rightBits = R from rfl,indexB] using right)
  let packed := runColumnWindow (packedLayerStep high) q.width q.time
    (gapSlabInput q mirrored leftBits rightBits (a/L) (b/R))
  have cone := runColumnWindow_map (packedLayerStep high) (layerColumnStep high)
    (fun v => v.map (·.getLsbD lane)) (packedLayerStep_read high lane fits) q.width q.time
    (gapSlabInput q mirrored leftBits rightBits (a/L) (b/R))
  rw [input] at cone
  have read := congrArg (fun v : Vector (Vector Bool (q.depth+1)) q.width => (v[j.val])[q.depth]) cone
  simp only [Vector.getElem_map] at read
  change ((packed[j.val])[q.depth]).getLsbD lane = _ at read
  have combine {xs : List (Fin q.width)} (initial : BitVec (R*L)) (mem : j ∈ xs) :
      ((xs.foldl (fun all i => all ||| (packed[i.val])[q.depth]) initial).getLsbD lane) =
        false → ((packed[j.val])[q.depth]).getLsbD lane = false := by
    induction xs generalizing initial with
    | nil => simp at mem
    | cons i xs ih =>
      intro flat
      rcases List.mem_cons.mp mem with eq | inTail
      · subst i
        have lower {ys : List (Fin q.width)} (start : BitVec (R*L)) :
            ((ys.foldl (fun all i => all ||| (packed[i.val])[q.depth]) start).getLsbD lane) =
              false → start.getLsbD lane = false := by
          induction ys generalizing start with
          | nil => exact id
          | cons k ys ih =>
            intro collapsed
            have step := ih _ collapsed
            rw [BitVec.getLsbD_or,Bool.or_eq_false_iff] at step
            exact step.1
        have tail : (xs.foldl (fun all i => all ||| (packed[i.val])[q.depth])
            (initial ||| (packed[j.val])[q.depth])).getLsbD lane = false := flat
        have step := lower (ys := xs) _ tail
        rw [BitVec.getLsbD_or,Bool.or_eq_false_iff] at step
        exact step.2
      · exact ih _ inTail flat
  have zero : (0 : BitVec (R*L)).getLsbD lane = false := BitVec.getLsbD_zero
  have result := (congrArg (fun word : BitVec (R*L) => word.getLsbD lane)
    certificate).trans zero
  have member : j ∈ List.finRange q.width := by
    apply List.mem_iff_getElem.mpr
    exact ⟨j.val,by simpa only [List.finRange,List.length_ofFn] using j.isLt,
      by simp only [List.finRange,List.getElem_ofFn]⟩
  have blank := combine 0 member result
  rw [blank] at read
  exact (erodedLayerWindow_read high row origin (q.depth+1) q.time q.width x j
    ⟨q.depth,by omega⟩).symm.trans read.symm

theorem gapSlabBlock_sound (high : Bool) (q : GapLayerSlab) (leftBits rightBits leftBlocks rightBlocks : Nat)
    (leftRoom : gapCount .clear q.left ≤ leftBlocks*2^leftBits)
    (rightRoom : gapCount .clear q.right ≤ rightBlocks*2^rightBits)
    (certificate : ∀ a < leftBlocks, ∀ b < rightBlocks, gapSlabBlock high q leftBits rightBits a b = 0)
    (row : Int → Bool) (origin z x : Int) (hole : row z = false)
    (position : z-(q.left : Int)-1 = x-q.time) (j : Fin q.width) :
    evolve (planarRule high) (q.time+1) (rowSeed origin row) (x+j.val,origin-((q.time+1 : Nat) : Int)+q.depth) =
      false := by
  obtain ⟨a,aRoom,left⟩ := gapLane_sample row (z-q.left-1) q.left
  obtain ⟨b,bRoom,right⟩ := gapLane_sample row (z+2) q.right
  have leftFit : a/2^leftBits < leftBlocks := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    (Nat.lt_of_lt_of_le aRoom leftRoom)
  have rightFit : b/2^rightBits < rightBlocks := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    (Nat.lt_of_lt_of_le bRoom rightRoom)
  exact gapSlabSamples_sound high q false leftBits rightBits a b (certificate _ leftFit _ rightFit)
    row origin z x hole position j left right

/-- For a centered query, both words can be ranked starting next to the
hole. Reflecting the row swaps their ranks and leaves the query fixed. -/
theorem gapSlabOriented_center_sound (high : Bool) (q : GapLayerSlab)
    (centered : q.left = q.right) (single : q.width = 1)
    (bits blocks : Nat) (room : gapCount .clear q.left ≤ blocks*2^bits)
    (certificate : ∀ a < blocks, ∀ b < blocks, a ≤ b → gapSlabOrientedBlock high q true bits bits a b = 0)
    (row : Int → Bool) (origin z : Int) (hole : row z = false) :
    evolve (planarRule high) (q.time+1) (rowSeed origin row)
      (z,origin-((q.time+1 : Nat) : Int)+q.depth) = false := by
  let reflect := fun x => row (-x)
  have erodeReflect (x : Int) : rowErode reflect x = rowErode row (-x) := by
    simp only [rowErode,reflect,show -(x-1) = -x+1 by omega,show -(x+1) = -x-1 by omega]
    cases row (-x-1) <;> cases row (-x) <;> cases row (-x+1) <;> decide
  obtain ⟨a,aRoom,left⟩ := gapLane_sample reflect (-z+2) q.left
  obtain ⟨b,bRoom,right⟩ := gapLane_sample row (z+2) q.right
  have aFit : a/2^bits < blocks := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    (Nat.lt_of_lt_of_le aRoom room)
  have bFit : b/2^bits < blocks := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    (Nat.lt_of_lt_of_le bRoom (by simpa only [centered] using room))
  let j : Fin q.width := ⟨0,by omega⟩
  have position (x : Int) : x-(q.left : Int)-1 = x-q.time := by have := q.shape; omega
  have direct : ∀ i < q.left,
      (gapLaneWord q.left a).getD (leftCoordinate q true i) false =
        rowErode row (z-q.left-1+i) := by
    intro i fit
    change (gapLaneWord q.left a).getD (q.left-1-i) false = _
    rw [left _ (by omega),erodeReflect]
    congr 1
    omega
  by_cases ordered : a/2^bits ≤ b/2^bits
  · have dark := gapSlabSamples_sound high q true bits bits a b
      (certificate _ aFit _ bFit ordered) row origin z z hole (position z) j direct right
    simpa only [j,Int.ofNat_zero,Int.add_zero] using dark
  · rw [row_flip]
    change evolve (planarRule high) (q.time+1) (rowSeed origin reflect)
      (-z,origin-((q.time+1 : Nat) : Int)+q.depth) = false
    have swappedLeft : ∀ i < q.left,
        (gapLaneWord q.left b).getD (leftCoordinate q true i) false =
          rowErode reflect (-z-q.left-1+i) := by
      intro i fit
      change (gapLaneWord q.left b).getD (q.left-1-i) false = _
      rw [erodeReflect]
      have value := right (q.left-1-i) (by omega)
      rw [← centered] at value
      exact value.trans (congrArg (rowErode row) (by omega))
    have swappedRight : ∀ i < q.right,
        (gapLaneWord q.right a).getD i false = rowErode reflect (-z+2+i) := by
      rw [← centered]
      exact left
    have dark := gapSlabSamples_sound high q true bits bits b a
      (certificate _ bFit _ aFit (by omega)) reflect origin (-z) (-z)
      (by simpa only [reflect,Int.neg_neg] using hole) (position (-z)) j swappedLeft swappedRight
    simpa only [j,Int.ofNat_zero,Int.add_zero] using dark

end CVLab.PeriodicColumns

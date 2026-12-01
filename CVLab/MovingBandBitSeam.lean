import CVLab.MovingBandCompactSeam
import CVLab.FiniteBoard

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand

/-- Parallel bit planes for the two bits of each neighbor count. -/
structure PackedCounts (n : Nat) where
  low : Fin (2^n)
  high : Fin (2^n)

def PackedCounts.pack (read : Fin n → Fin 4) : PackedCounts n :=
  let bit (j i : Nat) := if h : i < n then (read ⟨i,h⟩).val.testBit j else false
  ⟨⟨packBits (bit 0) 0 n,packBits_bound _ _⟩,⟨packBits (bit 1) 0 n,packBits_bound _ _⟩⟩

def PackedCounts.conflicts (highLife : Bool) (a b : PackedCounts n) : Nat :=
  let three := (a.low.val ^^^ b.low.val) &&& (a.high.val ^^^ b.high.val)
  if highLife then three ||| ((a.low.val &&& b.low.val) &&& (a.high.val &&& b.high.val))
  else three

private theorem birth_bits (high : Bool) (a b : Fin 4) :
    let small := (a.val.testBit 0 ^^ b.val.testBit 0) && (a.val.testBit 1 ^^ b.val.testBit 1)
    (if high then small || ((a.val.testBit 0 && b.val.testBit 0) && (a.val.testBit 1 && b.val.testBit 1))
      else small) = (if high then highLife else life) false (a.val+b.val) := by
  revert high a b
  decide +kernel

theorem PackedCounts.conflicts_read (high : Bool) (a b : Fin n → Fin 4) (i : Fin n) :
    ((pack a).conflicts high (pack b)).testBit i.val =
      (if high then highLife else life) false ((a i).val+(b i).val) := by
  have read (f : Fin n → Fin 4) :
      (pack f).low.val.testBit i.val = (f i).val.testBit 0 ∧
        (pack f).high.val.testBit i.val = (f i).val.testBit 1 := by
    simp [pack,testBit_packBits,i.isLt]
  cases high with
  | false =>
    simpa only [conflicts, Bool.false_eq_true, if_false, Nat.testBit_and,Nat.testBit_xor,
      (read a).1,(read a).2,(read b).1,(read b).2] using birth_bits false (a i) (b i)
  | true =>
    simpa only [conflicts, if_true, Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,
      (read a).1,(read a).2,(read b).1,(read b).2] using birth_bits true (a i) (b i)

theorem PackedCounts.conflicts_zero (high : Bool) (a b : Fin n → Fin 4) :
    (pack a).conflicts high (pack b) = 0 ↔
      ∀ i, (if high then highLife else life) false ((a i).val+(b i).val) = false := by
  constructor
  · intro no i
    rw [← conflicts_read high a b i,no,Nat.zero_testBit]
  · intro none
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases inside : i < n
    · rw [← show (⟨i,inside⟩ : Fin n).val = i from rfl,conflicts_read]
      exact none _
    · have outside (f : Fin n → Fin 4) :
          (pack f).low.val.testBit i = false ∧ (pack f).high.val.testBit i = false := by
        simp [pack,testBit_packBits,inside]
      cases high <;> simp [conflicts,(outside a).1,(outside a).2,(outside b).1,(outside b).2]

private def alignedCounts (read : Fin n → Fin 4) (chunk : Nat) (bitIndex : Fin 64) : Fin 4 :=
  let addr := 64*chunk+bitIndex.val
  if h : addr < n then read ⟨addr,h⟩ else 0

def birthBlockCount (n : Nat) := (n+63)/64

def PackedCounts.blocks (read : Fin n → Fin 4) : Vector (PackedCounts 64) (birthBlockCount n) :=
  .ofFn fun chunk => pack (alignedCounts read chunk.val)

def PackedCounts.acceptBlocks (high : Bool) (a b : Vector (PackedCounts 64) (birthBlockCount n)) : Bool :=
  (List.finRange (birthBlockCount n)).all fun j => a[j.val].conflicts high b[j.val] == 0

theorem PackedCounts.acceptBlocks_exact (high : Bool) (a b : Fin n → Fin 4) :
    acceptBlocks (n := n) high (blocks a) (blocks b) = true ↔
      ∀ i, (if high then highLife else life) false ((a i).val+(b i).val) = false := by
  simp only [acceptBlocks,List.all_eq_true,mem_finRange,true_implies,beq_iff_eq,
    blocks,Vector.getElem_ofFn,conflicts_zero]
  constructor
  · intro all i
    let block : Fin (birthBlockCount n) := ⟨i.val/64,by unfold birthBlockCount; have := i.isLt; omega⟩
    let lane : Fin 64 := ⟨i.val%64,by omega⟩
    have addr : 64*block.val+lane.val = i.val := by dsimp [block,lane]; omega
    have observed := all block lane
    simp only [alignedCounts,addr,i.isLt,dif_pos] at observed
    exact observed
  · intro each chunk lane
    by_cases fits : 64*chunk.val+lane.val < n
    · simp only [alignedCounts,fits,dif_pos]
      exact each ⟨_,fits⟩
    · cases high <;> simp only [alignedCounts,fits,dif_neg] <;> rfl

private def slots (w : Nat) : Array (Fin (w+1) × Nat) :=
  ((List.finRange (w+1)).flatMap fun d =>
    (List.range (birthTestLength d.val)).map fun t => (d,t)).toArray

private theorem mem_slots (d : Fin (w+1)) (t : Nat) :
    (d,t) ∈ slots w ↔ t < birthTestLength d.val := by
  simp [slots,List.mem_flatMap,mem_finRange]

private theorem slot_size (w : Nat) : (slots w).size = w*w := by
  have values : (List.finRange (w+1)).map Fin.val = List.range (w+1) := by
    apply List.ext_getElem
    · simp
    · intro i a b
      simp only [List.getElem_map,List.getElem_finRange,List.getElem_range,Fin.coe_cast,Fin.val_mk]
  rw [← birthTestEntries_exact,birthTestEntries,← values,List.map_map]
  simp only [slots,List.size_toArray,List.length_flatMap,List.length_map,List.length_range,Function.comp_def]

private def sampleCount (p : CompactSeamProfile w) (above : Bool)
    (table : Array (Fin (w+1) × Nat)) (i : Fin table.size) : Fin 4 :=
  let (d,t) := table[i.val]
  let pair := p.counts t d
  ⟨(if above then pair.2 else pair.1)%4, by omega⟩

/-- One precomputed direction, suitable for repeated pairing. The last block
    pads unused lanes with zero. Rule and cut agreement are checked by the
    certified wrapper. -/
structure BirthSideCode (width : Nat) where
  quiet : Bool
  blocks : Vector (PackedCounts 64) (birthBlockCount (width*width))

def CompactSeamProfile.packBirthSide (p : CompactSeamProfile w) (above : Bool) : BirthSideCode w :=
  let table := slots w
  ⟨p.quiet,slot_size w ▸ PackedCounts.blocks (sampleCount p above table)⟩

def BirthSideCode.accept (high : Bool) (a b : BirthSideCode w) : Bool :=
  a.quiet && b.quiet && PackedCounts.acceptBlocks (n := w*w) high a.blocks b.blocks

private theorem acceptBlocks_cast (high : Bool) (size : n = m) (a b : Fin n → Fin 4) :
    PackedCounts.acceptBlocks (n := m) high (size ▸ PackedCounts.blocks a) (size ▸ PackedCounts.blocks b) =
    PackedCounts.acceptBlocks (n := n) high (PackedCounts.blocks a) (PackedCounts.blocks b) := by
  cases size
  rfl

theorem compact_packBirthSide_exact (high : Bool) (a b : MovingBand w) (cut : Int) :
    let rule := if high then highLife else life
    ((makeCompactSeamProfile rule a cut).packBirthSide false).accept high
      ((makeCompactSeamProfile rule b cut).packBirthSide true) = checkPair rule cut a b := by
  let rule := if high then highLife else life
  have supported : rule = life ∨ rule = highLife := by cases high <;> simp [rule]
  have earlier (d : Fin (w+1)) (t : Nat) (valid : t < birthTestLength d.val) :
      t < separatorHorizon w := by
    unfold birthTestLength at valid
    unfold separatorHorizon
    have := d.isLt
    omega
  dsimp only
  change ((makeCompactSeamProfile rule a cut).packBirthSide false).accept high
    ((makeCompactSeamProfile rule b cut).packBirthSide true) = checkPair rule cut a b
  apply Bool.eq_iff_iff.mpr
  rw [checkPair_iff_shorter rule supported]
  simp only [BirthSideCode.accept,CompactSeamProfile.packBirthSide,Bool.and_eq_true,
    acceptBlocks_cast,compact_quiet,profile_quiet rule supported,PackedCounts.acceptBlocks_exact]
  have exactCount (band : MovingBand w) (quiet : band.checkSeparator rule cut = true) (above : Bool)
      (i : Fin (slots w).size) (d : Fin (w+1)) (t : Nat) (entry : (slots w)[i.val] = (d,t))
      (valid : t < birthTestLength d.val) :
      (sampleCount (makeCompactSeamProfile rule band cut) above (slots w) i).val =
        (band.run rule t).contribution (if above then cut+1 else cut-1) (w-d.val) := by
    change (let j := (slots w)[i.val]
            let pair := (makeCompactSeamProfile rule band cut).counts j.2 j.1
            (if above then pair.2 else pair.1)%4) = _
    rw [entry]
    dsimp only
    rw [compact_counts_exact rule supported band cut quiet t (earlier d t valid)]
    cases above <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
      exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (contribution_le ..))
  constructor
  · rintro ⟨⟨qa,qb⟩,safe⟩
    refine ⟨qa,qb,fun x t valid => ?_⟩
    let d : Fin (w+1) := ⟨w-x.val,by omega⟩
    have address : w-d.val = x.val := by dsimp [d]; have := x.isLt; omega
    have member := (mem_slots d t).mpr valid
    obtain ⟨i,inside,entry⟩ := Array.mem_iff_getElem.mp member
    let i' : Fin (slots w).size := ⟨i,inside⟩
    have checked := safe i'
    change rule false
      ((sampleCount (makeCompactSeamProfile rule a cut) false (slots w) i').val +
       (sampleCount (makeCompactSeamProfile rule b cut) true (slots w) i').val) = false at checked
    simpa only [exactCount a qa false i' d t entry valid,exactCount b qb true i' d t entry valid,
      address,Bool.false_eq_true,if_false,if_true] using checked
  · rintro ⟨qa,qb,safe⟩
    refine ⟨⟨qa,qb⟩,fun i => ?_⟩
    cases entry : (slots w)[i.val] with
    | mk d t =>
      have member : (d,t) ∈ slots w := by
        rw [← entry]
        exact Array.getElem_mem _
      have valid := (mem_slots d t).mp member
      let x : Fin (w+1) := ⟨w-d.val,by omega⟩
      have address : w-x.val = d.val := by dsimp [x]; have := d.isLt; omega
      change rule false
        ((sampleCount (makeCompactSeamProfile rule a cut) false (slots w) i).val +
         (sampleCount (makeCompactSeamProfile rule b cut) true (slots w) i).val) = false
      simpa only [exactCount a qa false i d t entry valid,exactCount b qb true i d t entry valid,
        Bool.false_eq_true,if_false,if_true] using safe x t (by rwa [address])

/-- A cached direction tied to the exact donor, rule, cut and orientation. -/
structure PreparedBirthSide (high : Bool) (band : MovingBand w) (cut : Int) (above : Bool) where
  data : BirthSideCode w
  exactData : data = (makeCompactSeamProfile (if high then highLife else life) band cut).packBirthSide above

def prepareBirthSide (high : Bool) (band : MovingBand w) (cut : Int) (above : Bool) :
    PreparedBirthSide high band cut above :=
  ⟨(makeCompactSeamProfile (if high then highLife else life) band cut).packBirthSide above,rfl⟩

theorem PreparedBirthSide.accept_exact (high : Bool) (a b : MovingBand w) (cut : Int)
    (lower : PreparedBirthSide high a cut false) (upper : PreparedBirthSide high b cut true) :
    lower.data.accept high upper.data = checkPair (if high then highLife else life) cut a b := by
  rw [lower.exactData,upper.exactData]
  exact compact_packBirthSide_exact high a b cut

namespace SeamChain

def Checked.joinBirth? (high : Bool) (left : Checked (if high then highLife else life) w)
    (cut : Int) (right : Checked (if high then highLife else life) w)
    (lower : PreparedBirthSide high left.val.lastDonor cut false)
    (upper : PreparedBirthSide high right.val.first cut true) :
    Option (Checked (if high then highLife else life) w) :=
  if passed : joinOrder left.val cut right.val && lower.data.accept high upper.data then
    some (left.joinWith (if high then highLife else life) cut right (by
      rw [verifyJoin,← PreparedBirthSide.accept_exact high _ _ cut lower upper]
      exact passed))
  else none

theorem Checked.joinBirth_exact (high : Bool) (left : Checked (if high then highLife else life) w)
    (cut : Int) (right : Checked (if high then highLife else life) w)
    (lower : PreparedBirthSide high left.val.lastDonor cut false)
    (upper : PreparedBirthSide high right.val.first cut true) :
    left.joinBirth? high cut right lower upper = left.join? (if high then highLife else life) cut right := by
  have same : (joinOrder left.val cut right.val && lower.data.accept high upper.data) =
      verifyJoin (if high then highLife else life) left.val cut right.val := by
    rw [verifyJoin,PreparedBirthSide.accept_exact high _ _ cut lower upper]
  by_cases passed : (joinOrder left.val cut right.val && lower.data.accept high upper.data) = true
  · have direct := same.symm.trans passed
    simp only [Checked.joinBirth?,Checked.join?,dif_pos passed,dif_pos direct]
  · have direct : verifyJoin (if high then highLife else life) left.val cut right.val ≠ true := by
      rwa [← same]
    simp only [Checked.joinBirth?,Checked.join?,dif_neg passed,dif_neg direct]

end SeamChain

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand

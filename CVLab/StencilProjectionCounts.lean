import CVLab.StencilReachability
import CVLab.StencilVerticalPeriods
import CVLab.XorSliceCounts

namespace CVLab.StencilCompletion

open OddSupport (readBits)

set_option maxRecDepth 16000 in
private def byteTable : Vector Nat 256 :=
  #v[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,
     1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,
     1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,
     2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,
     1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,
     2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,
     2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,
     3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8]

private def bytePop (x : BitVec 8) : Nat := byteTable.get x.toFin

set_option maxRecDepth 16000 in
private theorem bytePop_fin : ∀ i : Fin 256, bytePop (BitVec.ofFin i) =
    (List.range 8).countP (BitVec.ofFin (w := 8) i).getLsbD := by decide +kernel

private theorem bytePop_exact (bits : BitVec 8) :
    bytePop bits = (List.range 8).countP bits.getLsbD :=
  BitVec.ofFin_toFin bits ▸ bytePop_fin bits.toFin

/-- Exact population count by four byte table lookups. -/
def popRowMask (bits : BitVec 32) : Nat :=
  if bits == 0 then 0 else
    bytePop (bits.extractLsb' 0 8) + bytePop (bits.extractLsb' 8 8) +
      bytePop (bits.extractLsb' 16 8) + bytePop (bits.extractLsb' 24 8)

private theorem popRowMask_range (bits : BitVec 32) :
    popRowMask bits = (List.range 32).countP bits.getLsbD := by
  unfold popRowMask
  split
  · rename_i blank
    rw [show bits = 0 from beq_iff_eq.mp blank]
    apply (List.countP_eq_zero.mpr (fun i _ => ?_)).symm
    change ¬(0#32).getLsbD i = true
    simp only [BitVec.getLsbD_zero,Bool.false_eq_true,not_false_eq_true]
  · have pieces : List.range 32 = List.range' 0 8 ++ List.range' 8 8 ++
        List.range' 16 8 ++ List.range' 24 8 := by decide +kernel
    have one (base : Nat) : bytePop (bits.extractLsb' base 8) =
        (List.range' base 8).countP bits.getLsbD := by
      rw [bytePop_exact,List.range'_eq_map_range,List.countP_map]
      apply List.countP_congr
      intro i inside
      have fit := List.mem_range.mp inside
      simp only [BitVec.getLsbD_extractLsb',fit,decide_true,Bool.true_and,Function.comp_def]
    rw [pieces,List.countP_append,List.countP_append,List.countP_append,one,one,one,one]

private theorem range32_map : (List.finRange 32).map Fin.val = List.range 32 := by decide +kernel

theorem popRowMask_exact (bits : BitVec 32) :
    popRowMask bits = (List.finRange 32).countP (readBits bits) := by
  rw [popRowMask_range,← range32_map,List.countP_map]
  rfl

def profileMask (edges : EdgeTable) (left right : SeamSet) (a b : Row5) : BitVec 32 :=
  if seamHas left (a,b) then (edges.get a).get b &&& right.get b else 0

def allowedProjection (edges : EdgeTable) (left right : SeamSet) (triple : BitVec 15) : Bool :=
  match unpackRows 3 triple with
  | [a,b,c] => readBits (profileMask edges left right a b) c
  | _ => false

theorem allowedProjection_pack (edges : EdgeTable) (left right : SeamSet) (a b c : Row5) :
    allowedProjection edges left right (packTriple a b c) =
      (seamHas left (a,b) && edgeHas edges a b c && seamHas right (b,c)) := by
  rw [allowedProjection,unpackRows_triple]
  unfold profileMask edgeHas seamHas
  by_cases active : readBits (left.get a) b = true
  · simp only [active,if_true,Bool.true_and]
    exact BitVec.getLsbD_and
  · have absent := Bool.eq_false_iff.mpr active
    simp only [absent,Bool.false_eq_true,if_false,Bool.false_and]
    change (0#32).getLsbD c.val = false
    exact BitVec.getLsbD_zero

private def pixelMask (i : Fin 5) : BitVec 32 :=
  (#v[2863311530,3435973836,4042322160,4278255360,4294901760] : Vector (BitVec 32) 5).get i

private theorem pixelMask_exact : ∀ (i : Fin 5) (c : Row5),
    readBits (pixelMask i) c = c.val.testBit i.val := by decide +kernel

private def rowPixel (i : Fin 5) (value : Bool) : BitVec 32 :=
  if value then pixelMask i else ~~~pixelMask i

private theorem rowPixel_exact (i : Fin 5) (value : Bool) (c : Row5) :
    readBits (rowPixel i value) c = (c.val.testBit i.val == value) := by
  cases value with
  | false => simp [rowPixel,readBits,BitVec.getLsbD_not,c.isLt,← pixelMask_exact i c]
  | true => simp [rowPixel,pixelMask_exact]

private def sliceMask (mask : BitVec 32) (a b : Row5) (j : Fin 15) (value : Bool) : BitVec 32 :=
  if j.val < 5 then
    if a.val.testBit j.val == value then mask else 0
  else if j.val < 10 then
    if b.val.testBit (j.val-5) == value then mask else 0
  else
    mask &&& rowPixel ⟨j.val-10,by have := j.isLt; omega⟩ value

def projectionSliceSize (edges : EdgeTable) (left right : SeamSet) (j : Fin 15) (value : Bool) : Nat :=
  sumRows fun a => sumRows fun b => popRowMask (sliceMask (profileMask edges left right a b) a b j value)

def unequalProjection (edges : EdgeTable) (left right : SeamSet) (j : Fin 15) : Bool :=
  projectionSliceSize edges left right j false != projectionSliceSize edges left right j true

private theorem packTriple_bit (a b c : Row5) (j : Fin 15) :
    (packTriple a b c).getLsbD j.val =
      if j.val < 5 then a.val.testBit j.val
      else if j.val < 10 then b.val.testBit (j.val-5) else c.val.testBit (j.val-10) := by
  unfold packTriple
  rw [BitVec.getLsbD_append]
  by_cases left : j.val < 5
  · simp only [left,if_true]
    rfl
  · rw [if_neg left,if_neg left,BitVec.getLsbD_append]
    by_cases mid : j.val < 10
    · have low : j.val-5 < 5 := by omega
      rw [if_pos low,if_pos mid]
      rfl
    · have top : ¬j.val-5 < 5 := by omega
      rw [if_neg top,if_neg mid,show j.val-5-5 = j.val-10 by omega]
      rfl

private theorem sliceMask_bit (mask : BitVec 32) (a b c : Row5) (j : Fin 15) (value : Bool) :
    readBits (sliceMask mask a b j value) c =
      (readBits mask c && ((packTriple a b c).getLsbD j.val == value)) := by
  rw [packTriple_bit]
  unfold sliceMask
  by_cases first : j.val < 5
  · rw [if_pos first,if_pos first]
    cases select : a.val.testBit j.val == value
    · simp only [select,Bool.false_eq_true,if_false,Bool.and_false]
      exact BitVec.getLsbD_zero
    · simp only [select,if_true,Bool.and_true]
  · rw [if_neg first,if_neg first]
    by_cases mid : j.val < 10
    · rw [if_pos mid,if_pos mid]
      cases select : b.val.testBit (j.val-5) == value
      · simp only [select,Bool.false_eq_true,if_false,Bool.and_false]
        exact BitVec.getLsbD_zero
      · simp only [select,if_true,Bool.and_true]
    · simp only [mid,if_false]
      rw [show readBits (mask &&& rowPixel ⟨j.val-10,by have := j.isLt; omega⟩ value) c =
        (readBits mask c && readBits (rowPixel ⟨j.val-10,by have := j.isLt; omega⟩ value) c)
        from BitVec.getLsbD_and,rowPixel_exact]

private def localWords : List (BitVec 5) := (List.finRange 32).map rowWord

private theorem localWords_distinct : localWords.Nodup :=
  List.pairwise_map.mpr ((finRange_distinct 32).imp
    (fun different same => different (congrArg BitVec.toFin same)))

private theorem localWords_full (x : BitVec 5) : x ∈ localWords :=
  List.mem_map.mpr ⟨x.toFin,mem_finRange _,BitVec.ofFin_toFin x⟩

private def localTriples : List (BitVec 15) := withLowRow (withLowRow localWords)

/-- The counts computed from row masks are the actual bit-slice sizes. -/
theorem projectionSlice_exact (edges : EdgeTable) (left right : SeamSet) (j : Fin 15) (value : Bool) :
    (readoutSlice (allowedProjection edges left right) j.val value).length =
      projectionSliceSize edges left right j value := by
  rw [readoutSlice,count_complete _ localTriples
    (withLowRow_nodup (withLowRow_nodup localWords_distinct)) (withLowRow_full (withLowRow_full localWords_full))]
  unfold localTriples projectionSliceSize
  simp only [count_table_view,localWords,List.countP_map,Function.comp_def]
  apply congrArg sumRows
  funext a
  apply congrArg sumRows
  funext b
  rw [popRowMask_exact]
  apply List.countP_congr
  intro c _
  rw [sliceMask_bit]
  have eq : allowedProjection edges left right (packTriple a b c) =
      readBits (profileMask edges left right a b) c := by
    rw [allowedProjection,unpackRows_triple]
  change (allowedProjection edges left right (packTriple a b c) &&
    ((packTriple a b c).getLsbD j.val == value)) = true ↔ _
  rw [eq]

def projectionSize (edges : EdgeTable) (left right : SeamSet) : Nat :=
  sumRows fun a => sumRows fun b => popRowMask (profileMask edges left right a b)

private theorem projectionSize_exact (edges : EdgeTable) (left right : SeamSet) :
    (acceptingInputs (allowedProjection edges left right)).length = projectionSize edges left right := by
  rw [count_complete _ localTriples
    (withLowRow_nodup (withLowRow_nodup localWords_distinct)) (withLowRow_full (withLowRow_full localWords_full))]
  unfold localTriples projectionSize
  simp only [count_table_view,localWords,List.countP_map,Function.comp_def]
  apply congrArg sumRows
  funext a
  apply congrArg sumRows
  funext b
  rw [popRowMask_exact]
  apply List.countP_congr
  intro c _
  change allowedProjection edges left right (packTriple a b c) = true ↔ _
  rw [allowedProjection,unpackRows_triple]

private theorem splitByBit (p : BitVec 15 → Bool) (j : Nat) :
    (acceptingInputs p).length = (readoutSlice p j false).length + (readoutSlice p j true).length := by
  have split {α : Type} (items : List α) (a b : α → Bool) :
      (items.filter a).length =
        (items.filter (fun x => a x && (b x == false))).length +
          (items.filter (fun x => a x && (b x == true))).length := by
    induction items with
    | nil => rfl
    | cons head tail ih =>
      cases hh : a head <;> cases bb : b head <;>
        simp [List.filter_cons,hh,bb] at ih ⊢ <;> omega
  unfold readoutSlice acceptingInputs
  exact split (List.finRange (2^15)) (p ∘ BitVec.ofFin)
    (fun i => (BitVec.ofFin (w := 15) i).getLsbD j)

theorem projectionSize_split (edges : EdgeTable) (left right : SeamSet) (j : Fin 15) :
    projectionSize edges left right =
      projectionSliceSize edges left right j false + projectionSliceSize edges left right j true := by
  rw [← projectionSize_exact,← projectionSlice_exact,← projectionSlice_exact]
  exact splitByBit _ j.val

theorem unequalProjection_of_size (edges : EdgeTable) (left right : SeamSet) (size : Nat)
    (exactSize : projectionSize edges left right = size)
    (evidence : size%2 = 1 ∨ ∀ j, (size != 2*projectionSliceSize edges left right j true) = true) :
    ∀ j, unequalProjection edges left right j = true := by
  intro j
  have add := projectionSize_split edges left right j
  rw [exactSize] at add
  apply bne_iff_ne.mpr
  intro eq
  rcases evidence with odd | checked
  · omega
  · exact bne_iff_ne.mp (checked j) (by omega)

theorem projection_period_zero (edges : EdgeTable) (left right : SeamSet) (delta : BitVec 15)
    (counts : ∀ j, unequalProjection edges left right j = true)
    (closed : ∀ triple, allowedProjection edges left right triple = true →
      allowedProjection edges left right (triple ^^^ delta) = true) :
    delta = 0 := by
  apply no_xor_of_unequal_slices (allowedProjection edges left right) delta _ closed
  intro j
  rw [projectionSlice_exact,projectionSlice_exact]
  exact bne_iff_ne.mp (counts j)

def checkProjectionBits (edges : EdgeTable) (left right : SeamSet) (size start count : Nat) : Bool :=
  (List.range' start count).all fun index =>
    if bound : index < 15 then size != 2*projectionSliceSize edges left right ⟨index,bound⟩ true else false

theorem checkProjectionBits_sound {edges : EdgeTable} {left right : SeamSet} {size start count : Nat}
    (pass : checkProjectionBits edges left right size start count = true)
    (index : Fin 15) (lo : start ≤ index.val) (hi : index.val < start+count) :
    (size != 2*projectionSliceSize edges left right index true) = true := by
  have result := List.all_eq_true.mp pass index.val (List.mem_range'_1.mpr ⟨lo,hi⟩)
  simpa only [dif_pos index.isLt] using result

end CVLab.StencilCompletion

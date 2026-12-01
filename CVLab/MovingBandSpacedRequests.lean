import CVLab.MovingBandSpacedCapacity
import CVLab.SeamCountWitness
import CVLab.MovingBandCompactSeam

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand.SpacedSeam

open CVLab (seedOptions)
open CVLab.ContiguousSeam.CountTransfer

/-- Window requirements share the same two-bit row boundary. -/
abbrev Requests := Nat → CountSpec

def requestSpecs (request : Requests) (n : Nat) : List CountSpec :=
  (List.range n).map fun x cnt => decide (cnt ≤ 1) && request x cnt

def solveRequests (request : Requests) (n : Nat) : Option (List Bool) := do
  let specs := requestSpecs request n
  let graph := scan specs
  let start ← seedOptions.find? fun start => CVLab.ContiguousSeam.CountTransfer.read graph start (false,false)
  let rest ← restore specs start (false,false)
  return start.1 :: start.2 :: rest

private theorem specs_length (request : Requests) (n : Nat) :
    (requestSpecs request n).length = n := by simp [requestSpecs]

private theorem fits_requests (request : Requests) (n : Nat) (row : Nat → Bool) :
    fits (requestSpecs request n) row ↔
      ∀ x, x < n → (decide (tripleReading row x ≤ 1) && request x (tripleReading row x)) = true := by
  have indexed (x : Fin (requestSpecs request n).length) :
      (requestSpecs request n)[x] = (fun cnt => decide (cnt ≤ 1) && request x.val cnt) := by
    change (requestSpecs request n)[x.val]'x.isLt = _
    simp only [requestSpecs,List.getElem_map,List.getElem_range]
  rw [fits_iff_rows]
  simp only [indexed,tripleReading]
  constructor
  · intro all x fit
    exact all ⟨x,by simpa only [specs_length] using fit⟩
  · intro all x
    apply all
    simpa only [specs_length] using x.isLt

private theorem pair_listed (p : Pair) : p ∈ seedOptions := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem solveRequests_complete (request : Requests) (n : Nat) (row : Nat → Bool)
    (valid : Valid n row) (allowed : ∀ x, x < n → (decide (tripleReading row x ≤ 1) && request x (tripleReading row x)) = true) :
    (solveRequests request n).isSome = true := by
  unfold solveRequests
  dsimp only
  let specs := requestSpecs request n
  have endBits : edgeBits row specs.length = (false,false) := by
    apply Prod.ext <;> simp [edgeBits,specs,specs_length,valid.1]
  have witness : CVLab.ContiguousSeam.CountTransfer.read (scan specs) (edgeBits row 0) (false,false) = true :=
    (scan_reads ..).mpr ⟨row,rfl,endBits,(fits_requests request n row).mpr allowed⟩
  cases picked : seedOptions.find? (fun start => CVLab.ContiguousSeam.CountTransfer.read (scan specs) start (false,false)) with
  | none => exact False.elim (List.find?_eq_none.mp picked _ (pair_listed _) witness)
  | some start =>
    have safe := List.find?_some picked
    obtain ⟨bits,there⟩ := restore_complete specs start (false,false) safe
    change ((some start).bind fun start => (restore specs start (false,false)).bind _).isSome = true
    simp [there]

theorem solveRequests_sound (request : Requests) (n : Nat) (bits : List Bool)
    (solved : solveRequests request n = some bits) :
    let row := fun i => bits[i]?.getD false
    Valid n row ∧ ∀ x, x < n → (decide (tripleReading row x ≤ 1) && request x (tripleReading row x)) = true := by
  unfold solveRequests at solved
  dsimp only at solved
  let specs := requestSpecs request n
  change (seedOptions.find? _).bind (fun start => (restore specs start (false,false)).bind _) = some bits at solved
  obtain ⟨start,_,found⟩ := Option.bind_eq_some.mp solved
  obtain ⟨tail,restoreResult,returned⟩ := Option.bind_eq_some.mp found
  change some (start.1 :: start.2 :: tail) = some bits at returned
  have returned := Option.some.inj returned
  subst bits
  obtain ⟨length,_,finish,fitsAll⟩ :=
    valid_suffix_reads specs start (false,false) tail (restore_sound specs start (false,false) tail restoreResult)
  have lengthN : tail.length = n := length.trans (specs_length request n)
  let row := asColumn start tail
  have finishN : edgeBits row n = (false,false) := by simpa only [specs,specs_length,row] using finish
  have fitsAll := (fits_requests request n row).mp fitsAll
  have endDark (x : Nat) (endAt : n ≤ x) : row x = false := by
    by_cases first : x = n
    · rw [first]
      exact congrArg Prod.fst finishN
    · by_cases second : x = n+1
      · rw [second]
        exact congrArg Prod.snd finishN
      · have beyond : (start.1::start.2::tail).length ≤ x := by simp only [List.length_cons,lengthN]; omega
        unfold row asColumn
        simp [List.getElem?_eq_none beyond,List.getD]
  refine ⟨⟨endDark,fun x => ?_⟩,fitsAll⟩
  by_cases inside : x < n
  · exact of_decide_eq_true (Bool.and_eq_true_iff.mp (fitsAll x inside)).1
  · change tripleReading row x ≤ 1
    simp [tripleReading,tripleCount,bit,endDark x (by omega),endDark (x+1) (by omega),endDark (x+2) (by omega)]


private def distance (x : Fin (n+2)) : Fin (n+2) := ⟨n+1-x.val,by omega⟩

private def upperCount (p : CompactSeamProfile (n+1)) (t : Nat) (x : Fin (n+2)) : Nat :=
  (p.counts t (distance x)).2

private theorem upperCount_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand (n+1)) (quiet : band.checkSeparator rule 0 = true)
    (t : Nat) (within : t < separatorHorizon (n+1)) (x : Fin (n+2)) :
    upperCount (makeCompactSeamProfile rule band 0) t x = (band.run rule t).contribution 1 x.val := by
  unfold upperCount
  rw [compact_counts_exact rule supported band 0 quiet t within]
  have inside := x.isLt
  have : n+1-(distance x).val = x.val := by simp only [distance,Fin.val_mk]; omega
  rw [this]
  rfl

private def ready (rule : Rule) (p : CompactSeamProfile (n+1)) : Bool :=
  p.quiet &&
    (List.range (separatorHorizon (n+1))).all (fun t =>
      t == 0 || (List.finRange (n+2)).all (fun x => !rule false (upperCount p t x))) &&
    allowedOccupancy (upperCount p 0 ⟨n,by omega⟩) 0 &&
    allowedOccupancy (upperCount p 0 ⟨n+1,by omega⟩) 0

private def initialAll (pools : List (CompactSeamProfile (n+1))) (x count : Nat) : Bool :=
  if inside : x < n then pools.all fun p => allowedOccupancy (upperCount p 0 ⟨x,by omega⟩) count
  else true

private theorem initialAll_exact (pools : List (CompactSeamProfile (n+1))) (x count : Nat) (inside : x < n) :
    initialAll pools x count = true ↔
      ∀ p ∈ pools, allowedOccupancy (upperCount p 0 ⟨x,by omega⟩) count = true := by
  simp only [initialAll,dif_pos inside,List.all_eq_true]

private theorem row_window (row : Nat → Bool) (valid : Valid n row) :
    windowCount (n+1) row = tripleReading row :=
  windowCount_untrimmed (n+1) row (fun x outside => valid.1 x (by omega))

private theorem padded_window (row : Nat → Bool) (valid : Valid n row) (x : Nat) (past : n ≤ x) :
    tripleReading row x = 0 := by
  simp [tripleReading,tripleCount,bit,valid.1 x past,valid.1 (x+1) (by omega),valid.1 (x+2) (by omega)]

private theorem ready_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand (n+1)) :
    ready rule (makeCompactSeamProfile rule band 0) = true ↔
      band.checkSeparator rule 0 = true ∧
      (∀ t, 0 < t → t < separatorHorizon (n+1) → ∀ x : Fin (n+2),
        rule false ((band.run rule t).contribution 1 x.val) = false) ∧
      allowedOccupancy (band.contribution 1 n) 0 = true ∧
      allowedOccupancy (band.contribution 1 (n+1)) 0 = true := by
  let cache := makeCompactSeamProfile rule band 0
  have horizon : 0 < separatorHorizon (n+1) := by unfold separatorHorizon; omega
  have flag := (compact_quiet rule band 0).trans (profile_quiet rule supported band 0)
  unfold ready
  change (cache.quiet && _ && _ && _) = true ↔ _
  rw [show cache.quiet = band.checkSeparator rule 0 from flag]
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,mem_finRange,true_implies]
  constructor
  · rintro ⟨⟨⟨quiet,late⟩,padding1⟩,padding2⟩
    refine ⟨quiet,fun t positive early x => ?_,?_,?_⟩
    · have dark := late t early
      rw [show (t == 0) = false by simp [show t ≠ 0 by omega],Bool.false_or] at dark
      have read := List.all_eq_true.mp dark x (mem_finRange x)
      rwa [upperCount_exact rule supported band quiet t early x,Bool.not_eq_true'] at read
    · rw [upperCount_exact rule supported band quiet 0 horizon] at padding1
      exact padding1
    · rw [upperCount_exact rule supported band quiet 0 horizon] at padding2
      exact padding2
  · rintro ⟨quiet,late,padding1,padding2⟩
    refine ⟨⟨⟨quiet,fun t early => ?_⟩,?_⟩,?_⟩
    · by_cases zero : t = 0
      · simp [zero]
      · rw [show (t == 0) = false by simp [zero],Bool.false_or]
        apply List.all_eq_true.mpr
        intro x _
        rw [upperCount_exact rule supported band quiet t early x,Bool.not_eq_true']
        exact late t (by omega) early x
    · rw [upperCount_exact rule supported band quiet 0 horizon]
      exact padding1
    · rw [upperCount_exact rule supported band quiet 0 horizon]
      exact padding2

/-- Conditions on a list of opposing donors. Every request is tested on
    the same sparse row, including when two donors constrain one window. -/
theorem joint_conditions (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (opposing : List (MovingBand (n+1))) (row : Nat → Bool) (valid : Valid n row) :
    let pools := opposing.map fun band => makeCompactSeamProfile rule band 0
    (∀ b ∈ opposing, checkPair rule 0 (windowDonor (n+1) row) b = true) ↔
      pools.all (ready rule) = true ∧
      ∀ x, x < n → (decide (tripleReading row x ≤ 1) && initialAll pools x (tripleReading row x)) = true := by
  let pools := opposing.map fun band => makeCompactSeamProfile rule band 0
  dsimp only
  change _ ↔ pools.all (ready rule) = true ∧ _
  have intact := row_window row valid
  have sparse : ∀ x, windowCount (n+1) row x ≤ 1 := intact.symm ▸ valid.2
  have horizon : 0 < separatorHorizon (n+1) := by unfold separatorHorizon; omega
  have useContext (band : MovingBand (n+1)) :
      checkPair rule 0 (windowDonor (n+1) row) band = true ↔ band.checkSeparator rule 0 = true ∧
        (∀ t, 0 < t → t < separatorHorizon (n+1) → ∀ x : Fin (n+2),
          rule false ((band.run rule t).contribution 1 x.val) = false) ∧
        (∀ x : Fin (n+2), allowedOccupancy (band.contribution 1 x.val) (tripleReading row x.val) = true) := by
    simpa only [intact,horizon,true_implies] using
      checkPair_iff_spaced_requirements rule supported band row sparse
  constructor
  · intro all
    have carry (band : MovingBand (n+1)) (mem : band ∈ opposing) := (useContext band).mp (all band mem)
    constructor
    · apply List.all_eq_true.mpr
      intro p listed
      obtain ⟨band,mem,rfl⟩ := List.mem_map.mp listed
      obtain ⟨quiet,late,initial⟩ := carry band mem
      apply (ready_exact rule supported band).mpr
      refine ⟨quiet,late,?_,?_⟩
      · simpa only [Fin.val_mk,padded_window row valid n (by omega)] using initial ⟨n,by omega⟩
      · simpa only [Fin.val_mk,padded_window row valid (n+1) (by omega)] using initial ⟨n+1,by omega⟩
    · intro x fits
      apply Bool.and_eq_true_iff.mpr
      refine ⟨decide_eq_true (valid.2 _),(initialAll_exact _ _ _ fits).mpr ?_⟩
      intro p listed
      obtain ⟨band,mem,rfl⟩ := List.mem_map.mp listed
      obtain ⟨quiet,_,initial⟩ := carry band mem
      simpa only [upperCount_exact rule supported band quiet 0 horizon,run,Fin.val_mk] using
        initial ⟨x,by omega⟩
  · rintro ⟨flags,front⟩ band mem
    have inPools : makeCompactSeamProfile rule band 0 ∈ pools := List.mem_map.mpr ⟨band,mem,rfl⟩
    obtain ⟨quiet,late,tail1,tail2⟩ := (ready_exact rule supported band).mp
      (List.all_eq_true.mp flags _ inPools)
    apply (useContext band).mpr
    refine ⟨quiet,late,fun x => ?_⟩
    by_cases fits : x.val < n
    · have passed := (initialAll_exact _ _ _ fits).mp (Bool.and_eq_true_iff.mp (front _ fits)).2 _ inPools
      simpa only [upperCount_exact rule supported band quiet 0 horizon,run,Fin.val_mk] using passed
    · rw [padded_window row valid x.val (by omega)]
      have tail : x.val = n ∨ x.val = n+1 := by have := x.isLt; omega
      rcases tail with first|second
      · simpa only [first] using tail1
      · simpa only [second] using tail2


/-- Construction can reject. On success the returned finite rank has a
    total decoder and determines the single witness used by all contexts. -/
def solveJoint (rule : Rule) (opposing : List (MovingBand (n+1))) : Option (Fin (count n)) :=
  let pools := opposing.map fun band => makeCompactSeamProfile rule band 0
  if pools.all (ready rule) then
    match found : solveRequests (initialAll pools) n with
    | none => none
    | some bits =>
      some (encode n (fun i => bits[i]?.getD false) (solveRequests_sound _ _ _ found).1)
  else none

theorem solveJoint_sound (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (opposing : List (MovingBand (n+1))) (code : Fin (count n))
    (found : solveJoint rule opposing = some code) :
    ∀ b ∈ opposing, checkPair rule 0 (donor n code) b = true := by
  let pools := opposing.map fun band => makeCompactSeamProfile rule band 0
  unfold solveJoint at found
  dsimp only at found
  split at found
  · rename_i flags
    split at found
    · contradiction
    · rename_i bits pick
      let row := fun i : Nat => bits[i]?.getD false
      have result := solveRequests_sound (initialAll pools) n bits pick
      have rank : encode n row result.1 = code := Option.some.inj found
      have decoded : decode n code = row := rank ▸ decode_encode n row result.1
      unfold donor
      rw [decoded]
      exact (joint_conditions rule supported opposing row result.1).mpr ⟨flags,result.2⟩
  · contradiction

theorem solveJoint_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (opposing : List (MovingBand (n+1))) :
    (solveJoint rule opposing).isSome = true ↔
      ∃ code : Fin (count n), ∀ b ∈ opposing, checkPair rule 0 (donor n code) b = true := by
  constructor
  · intro found
    obtain ⟨code,equal⟩ := Option.isSome_iff_exists.mp found
    exact ⟨code,solveJoint_sound rule supported opposing code equal⟩
  · rintro ⟨code,good⟩
    let pools := opposing.map fun band => makeCompactSeamProfile rule band 0
    have ⟨flags,initial⟩ := (joint_conditions rule supported opposing _ (decode_valid n code)).mp good
    have haveRow := solveRequests_complete (initialAll pools) n _ (decode_valid n code) initial
    unfold solveJoint
    dsimp only
    rw [if_pos flags]
    split
    · rename_i none
      dsimp only [pools] at haveRow
      simp [none] at haveRow
    · rfl

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand.SpacedSeam

import CVLab.MovingBandSeamCapacity
import CVLab.SeamCountDifference
import CVLab.SeamCountSupport

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand
namespace OneStepSeam

open CVLab.ContiguousSeam.CountTransfer (Pair CountSpec fits fits_iff_rows fits_congr
  ValidSuffix valid_suffix_iff asColumn emitSuffix emitSuffix_length emitSuffix_read edgeBits)
open CVLab.ContiguousSeam.CountTransfer.Difference (restoreAny restoreAny_sound restoreAny_complete)
open CVLab.ContiguousSeam.CountTransfer.SupportedCounts (CountMask Accepted acceptsCounts supports supports_length
  supports_iff supports_replay)

def Admissible (width : Nat) (row : Nat → Bool) : Prop :=
  ∀ x, windowCount width row x ≤ 2

private theorem admissible_inside (width : Nat) (row : Nat → Bool)
    (first : ∀ x : Fin (width+1), windowCount width row x.val ≤ 2) : Admissible width row := by
  intro x
  by_cases inside : x < width+1
  · exact first ⟨x,inside⟩
  · rw [windowCount_as_triple]
    simp [tripleReading,tripleCount,bit,inside,show ¬x+1 < width+1 by omega,show ¬x+2 < width+1 by omega]

private theorem birth_eq_three (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (n : Nat) (small : n ≤ 4) : rule false n = (n == 3) := by
  have casesByCount : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases supported with rfl|rfl <;> rcases casesByCount with rfl|rfl|rfl|rfl|rfl <;> decide

private def permits (lowerCount : Nat) : CountSpec := fun upperCount =>
  decide (upperCount ≤ 2) && (lowerCount + upperCount != 3)

private def pairChecks (width : Nat) (a b : Nat → Bool) : List (CountSpec × CountSpec) :=
  (List.range (width+1)).map fun j => (permits (windowCount width a j),permits (windowCount width b j))

private def checks (width : Nat) (a : Nat → Bool) : List CountSpec :=
  (List.range (width+1)).map fun j => permits (windowCount width a j)

private theorem left_checks (width : Nat) (a b : Nat → Bool) :
    (pairChecks width a b).map Prod.fst = checks width a := by
  simp [pairChecks,checks,List.map_map,Function.comp_def]

private theorem right_checks (width : Nat) (a b : Nat → Bool) :
    (pairChecks width a b).map Prod.snd = checks width b := by
  simp [pairChecks,checks,List.map_map,Function.comp_def]

private theorem checks_length (width : Nat) (row : Nat → Bool) : (checks width row).length = width+1 := by
  simp [checks]

private theorem fits_checks (width : Nat) (a upper : Nat → Bool) :
    fits (checks width a) upper ↔ ∀ x : Fin (width+1),
      permits (windowCount width a x.val) (tripleReading upper x.val) = true := by
  rw [fits_iff_rows]
  have indexed (x : Fin (checks width a).length) :
      (checks width a)[x] = permits (windowCount width a x.val) := by
    change (checks width a)[x.val]'x.isLt = _
    simp only [checks,List.getElem_map,List.getElem_range]
  simp only [indexed,tripleReading]
  constructor <;> intro all x
  · exact all ⟨x.val,by simpa only [checks_length] using x.isLt⟩
  · exact all ⟨x.val,by simpa only [checks_length] using x.isLt⟩

private theorem fits_physical (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (positive : 0 < width) (below upper : Nat → Bool)
    (belowLegal : Admissible width below) (padded : ∀ x, width+1 ≤ x → upper x = false) :
    fits (checks width below) upper ↔
      Admissible width upper ∧ checkPair rule 0 (windowDonor width below) (windowContext width upper) = true := by
  have identity := windowCount_untrimmed width upper (fun x outside => padded x (by omega))
  rw [fits_checks,← identity]
  constructor
  · intro accepted
    have legal : Admissible width upper := admissible_inside width upper (fun x =>
      of_decide_eq_true (Bool.and_eq_true_iff.mp (accepted x)).1)
    refine ⟨legal,(oneStepRows_compatible rule supported width positive _ _ belowLegal legal).mpr ?_⟩
    intro x
    rw [birth_eq_three rule supported _ (by have := belowLegal x.val; have := legal x.val; omega)]
    exact Bool.eq_false_iff.mpr (fun h => by
      have acceptedBit := (Bool.and_eq_true_iff.mp (accepted x)).2
      simp [bne,h] at acceptedBit)
  · rintro ⟨legal,accepted⟩ x
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (legal x.val),?_⟩
    have no := (oneStepRows_compatible rule supported width positive _ _ belowLegal legal).mp accepted x
    rw [birth_eq_three rule supported _ (by have := belowLegal x.val; have := legal x.val; omega)] at no
    simp [bne,no]

private def finish : Pair := (false,false)

private def truncateRow (size : Nat) (row : Nat → Bool) : Nat → Bool :=
  fun x => if x < size then row x else false

private theorem windowCount_truncate (width : Nat) (row : Nat → Bool) :
    windowCount width (truncateRow (width+1) row) = windowCount width row := by
  have padded (x : Nat) (outside : width < x) : truncateRow (width+1) row x = false := if_neg (by omega)
  rw [windowCount_untrimmed width _ padded]
  exact (windowCount_as_triple width row).symm

private def pairEnds (ending : Pair) : Bool := ending == finish

/-- Canonical key for compatibility with all one-step opposing rows. -/
def contextCode (width : Nat) (donor : Nat → Bool) : List CountMask :=
  supports (checks width donor) (fun _ => true) pairEnds

@[simp] theorem contextCode_length (width : Nat) (donor : Nat → Bool) :
    (contextCode width donor).length = width+1 := by rw [contextCode,supports_length,checks_length]

def contextAccept (code : List CountMask) (context : Nat → Bool) : Bool :=
  acceptsCounts code (truncateRow code.length context)

theorem contextAccept_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (positive : 0 < width) (donor upper : Nat → Bool) (legal : Admissible width donor) :
    contextAccept (contextCode width donor) upper = true ↔
      Admissible width upper ∧ checkPair rule 0 (windowDonor width donor) (windowContext width upper) = true := by
  let row := truncateRow (width+1) upper
  have pad (x : Nat) (outside : width+1 ≤ x) : row x = false := if_neg (by omega)
  have ending : edgeBits row (checks width donor).length = finish := by
    simp only [checks_length,edgeBits,finish,pad (width+1) (by omega),pad (width+1+1) (by omega)]
  have contextSame := windowContext_congr width row upper (fun _ inside => if_pos inside)
  have conditions : Admissible width row ↔ Admissible width upper := by
    simp only [Admissible,row,windowCount_truncate]
  unfold contextAccept
  simp only [contextCode_length]
  change acceptsCounts (supports (checks width donor) (fun _ => true) pairEnds) row = true ↔ _
  have replay := supports_replay (checks width donor) (fun _ => true) pairEnds row
  simp only [pairEnds,ending,beq_self_eq_true,true_and,Accepted] at replay
  rw [← replay,fits_physical rule supported width positive donor row legal pad,conditions,contextSame]

/-- Normalizing the constraints makes equality of keys equivalent to
    agreement on every one-step context, including unreachable counts. -/
theorem contextCode_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (positive : 0 < width) (a b : Nat → Bool)
    (aLegal : Admissible width a) (bLegal : Admissible width b) :
    contextCode width a = contextCode width b ↔ ∀ upper, Admissible width upper →
      checkPair rule 0 (windowDonor width a) (windowContext width upper) =
        checkPair rule 0 (windowDonor width b) (windowContext width upper) := by
  constructor
  · intro equal upper legal
    apply Bool.eq_iff_iff.mpr
    have left := contextAccept_exact rule supported width positive a upper aLegal
    have right := contextAccept_exact rule supported width positive b upper bLegal
    rw [equal] at left
    simpa only [legal,true_and] using left.symm.trans right
  · intro same
    apply (supports_iff (checks width a) (checks width b) (fun _ => true) pairEnds
      (by rw [checks_length,checks_length])).mpr
    intro upper
    unfold Accepted pairEnds
    simp only [checks_length,beq_iff_eq,true_and]
    by_cases stop : edgeBits upper (width+1) = finish
    · simp only [stop,true_and]
      let row := truncateRow (width+1) upper
      have pad (x : Nat) (after : width+1 ≤ x) : row x = false := if_neg (by omega)
      have lo : upper (width+1) = false := congrArg Prod.fst stop
      have hi : upper (width+1+1) = false := congrArg Prod.snd stop
      have agree (x : Nat) (inside : x < width+1+2) : upper x = row x := by
        by_cases early : x < width+1
        · exact (if_pos early).symm
        · rw [pad x (by omega)]
          have last : x = width+1 ∨ x = width+1+1 := by omega
          rcases last with rfl|rfl
          · exact lo
          · exact hi
      have compare (donor : Nat → Bool) (legal : Admissible width donor) :
          fits (checks width donor) upper ↔ Admissible width row ∧
            checkPair rule 0 (windowDonor width donor) (windowContext width row) = true := by
        rw [fits_congr (checks width donor) upper row (fun x inside => agree x (by rwa [checks_length] at inside)),
          fits_physical rule supported width positive donor row legal pad]
      rw [compare a aLegal,compare b bLegal]
      constructor
      · rintro ⟨legal,accepted⟩
        exact ⟨legal,(same row legal).symm.trans accepted⟩
      · rintro ⟨legal,accepted⟩
        exact ⟨legal,(same row legal).trans accepted⟩
    · simp [stop]

private theorem padded_output (width : Nat) (start : Pair) (bits : List Bool)
    (size : bits.length = width+1) (endPair : edgeBits (asColumn start bits) (width+1) = finish) :
    ∀ x, width+1 ≤ x → asColumn start bits x = false := by
  intro x after
  by_cases first : x = width+1
  · exact first ▸ congrArg Prod.fst endPair
  · by_cases second : x = width+2
    · exact second ▸ congrArg Prod.snd endPair
    · have beyond : (start.1::start.2::bits).length ≤ x := by
        simp only [List.length_cons,size]
        omega
      unfold asColumn
      simp [List.getElem?_eq_none beyond,List.getD]

/-- Find a one-step context accepted by the first donor and rejected by
    the second. The returned list contains the row and two dark padding bits. -/
def distinguishFrom (width : Nat) (accept reject : Nat → Bool) : Option (List Bool) :=
  (restoreAny (pairChecks width accept reject) finish).map fun (start,tail) => start.1::start.2::tail

theorem distinguishFrom_sound (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (positive : 0 < width) (a b : Nat → Bool)
    (aLegal : Admissible width a) (bLegal : Admissible width b)
    (bits : List Bool) (found : distinguishFrom width a b = some bits) :
    let row := fun i => bits.getD i false
    Admissible width row ∧
      checkPair rule 0 (windowDonor width a) (windowContext width row) = true ∧
      checkPair rule 0 (windowDonor width b) (windowContext width row) = false := by
  unfold distinguishFrom at found
  obtain ⟨⟨start,tail⟩,selected,rfl⟩ := Option.map_eq_some'.mp found
  obtain ⟨yes,no⟩ := restoreAny_sound _ _ _ _ selected
  rw [left_checks] at yes
  rw [right_checks] at no
  obtain ⟨size,last,fitsA⟩ := (valid_suffix_iff ..).mp yes
  have widthSize := checks_length width a
  rw [widthSize] at size last
  let row := asColumn start tail
  have pad := padded_output width start tail size last
  have ⟨legal,accepted⟩ := (fits_physical rule supported width positive a row aLegal pad).mp fitsA
  refine ⟨legal,accepted,Bool.eq_false_iff.mpr (fun acceptedB => no ?_)⟩
  apply (valid_suffix_iff ..).mpr
  rw [checks_length]
  exact ⟨size,last,(fits_physical rule supported width positive b row bLegal pad).mpr ⟨legal,acceptedB⟩⟩

theorem distinguishFrom_complete (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (positive : 0 < width) (a b : Nat → Bool)
    (aLegal : Admissible width a) (bLegal : Admissible width b)
    (upper : Nat → Bool) (legal : Admissible width upper)
    (yes : checkPair rule 0 (windowDonor width a) (windowContext width upper) = true)
    (no : checkPair rule 0 (windowDonor width b) (windowContext width upper) = false) :
    (distinguishFrom width a b).isSome = true := by
  let row := truncateRow (width+1) upper
  have same : windowContext width row = windowContext width upper := by
    exact windowContext_congr width row upper (fun x inside => if_pos inside)
  have pad (x : Nat) (outside : width+1 ≤ x) : row x = false := if_neg (by omega)
  have sameCount : windowCount width row = windowCount width upper := windowCount_truncate width upper
  have rowLegal : Admissible width row := by
    unfold Admissible at legal ⊢
    rwa [sameCount]
  let start := edgeBits row 0
  let tail := emitSuffix (width+1) row
  have read (x : Nat) (inside : x < width+1+2) : asColumn start tail x = row x :=
    emitSuffix_read (width+1) row x inside
  have endpoint : edgeBits (asColumn start tail) (width+1) = finish := by
    simp only [edgeBits,finish,read (width+1) (by omega),read (width+1+1) (by omega),
      pad (width+1) (by omega),pad (width+1+1) (by omega)]
  have equivalent (donor : Nat → Bool) (donorLegal : Admissible width donor) :
      ValidSuffix (checks width donor) start tail finish ↔
        checkPair rule 0 (windowDonor width donor) (windowContext width upper) = true := by
    rw [valid_suffix_iff,checks_length]
    simp only [tail,emitSuffix_length,endpoint,true_and]
    rw [fits_congr (checks width donor) _ row (fun x inside => read x (by simpa only [checks_length] using inside)),
      fits_physical rule supported width positive donor row donorLegal pad,same]
    simp only [rowLegal,true_and]
  have restoring := restoreAny_complete (pairChecks width a b) finish start tail
    (by rw [left_checks]; exact (equivalent a aLegal).mpr yes)
    (by rw [right_checks,equivalent b bLegal,no]; decide)
  simpa only [distinguishFrom,Option.isSome_map'] using restoring

/-- Return one context along with which side accepts it. -/
def distinguish (width : Nat) (a b : Nat → Bool) : Option (Bool × List Bool) :=
  ((distinguishFrom width a b).map (true,·)).orElse fun _ => (distinguishFrom width b a).map (false,·)

theorem distinguish_sound (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (positive : 0 < width) (a b : Nat → Bool)
    (aLegal : Admissible width a) (bLegal : Admissible width b)
    (acceptA : Bool) (bits : List Bool) (found : distinguish width a b = some (acceptA,bits)) :
    let row := fun i => bits.getD i false
    Admissible width row ∧
      checkPair rule 0 (windowDonor width a) (windowContext width row) = acceptA ∧
      checkPair rule 0 (windowDonor width b) (windowContext width row) = !acceptA := by
  unfold distinguish at found
  cases result : distinguishFrom width a b with
  | none =>
    simp only [result,Option.map_none,Option.none_orElse] at found
    obtain ⟨witness,selected,equal⟩ := Option.map_eq_some'.mp found
    cases equal
    obtain ⟨legal,yes,no⟩ := distinguishFrom_sound rule supported width positive b a bLegal aLegal _ selected
    exact ⟨legal,no,yes⟩
  | some witness =>
    simp only [result,Option.map_some,Option.some_orElse,Option.some.injEq] at found
    cases found
    exact distinguishFrom_sound rule supported width positive a b aLegal bLegal _ result

theorem distinguish_iff_equivalent (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (positive : 0 < width) (a b : Nat → Bool)
    (aLegal : Admissible width a) (bLegal : Admissible width b) :
    distinguish width a b = none ↔ ∀ upper, Admissible width upper →
      checkPair rule 0 (windowDonor width a) (windowContext width upper) =
        checkPair rule 0 (windowDonor width b) (windowContext width upper) := by
  constructor
  · intro none upper legal
    cases first : checkPair rule 0 (windowDonor width a) (windowContext width upper) <;>
      cases second : checkPair rule 0 (windowDonor width b) (windowContext width upper)
    · rfl
    · have yes := distinguishFrom_complete rule supported width positive b a bLegal aLegal upper legal second first
      cases left : distinguishFrom width a b <;> cases right : distinguishFrom width b a <;>
        simp [distinguish,left,right,Option.orElse] at none yes
    · have yes := distinguishFrom_complete rule supported width positive a b aLegal bLegal upper legal first second
      cases left : distinguishFrom width a b <;> simp [distinguish,left,Option.orElse] at none yes
    · rfl
  · intro same
    cases result : distinguish width a b with
    | none => rfl
    | some witness =>
      obtain ⟨side,bits⟩ := witness
      obtain ⟨legal,aSide,bSide⟩ := distinguish_sound rule supported width positive a b aLegal bLegal side bits result
      have equal := same _ legal
      rw [aSide,bSide] at equal
      cases side <;> contradiction

end OneStepSeam
end CVLab.CausalColumnSeam.ExteriorCut.MovingBand

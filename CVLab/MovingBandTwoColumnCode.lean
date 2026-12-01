import CVLab.MovingBandSeamProfiles
import CVLab.InteractionExamples

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand

abbrev TwoColumnCode := Option (Fin 3)

private theorem count_zero (donor : MovingBand 1) (y : Int) : donor.contribution y 0 < 3 := by
  have off : donor.read 2 y = false := by simp [read]
  unfold contribution
  simp only [Nat.zero_add,off,tripleCount,bit]
  split <;> split <;> decide

private theorem count_one (donor : MovingBand 1) (y : Int) : donor.contribution y 1 < 2 := by
  have off2 : donor.read 2 y = false := by simp [read]
  have off3 : donor.read 3 y = false := by simp [read]
  unfold contribution
  simp only [show 1+1 = 2 from rfl,show 1+2 = 3 from rfl,off2,off3,tripleCount,bit]
  split <;> decide

/-- The easternmost test can never see three neighbors on this width. -/
def twoColumnCode (rule : Rule) (cut : Int) (above : Bool) (donor : MovingBand 1) : TwoColumnCode :=
  if donor.checkSeparator rule cut then
    let row := if above then cut+1 else cut-1
    some ⟨donor.contribution row 0,count_zero donor row⟩
  else none

def twoColumnCompatible (rule : Rule) (left right : TwoColumnCode) : Bool :=
  match left,right with
  | some a,some b => !(rule false (a.val+b.val))
  | _,_ => false

theorem twoColumn_compatible_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (cut : Int) (a b : MovingBand 1) :
    twoColumnCompatible rule (twoColumnCode rule cut false a) (twoColumnCode rule cut true b) =
      checkPair rule cut a b := by
  apply Bool.eq_iff_iff.mpr
  rw [checkPair_iff_contributions rule supported]
  by_cases aa : a.checkSeparator rule cut = true
  · by_cases bb : b.checkSeparator rule cut = true
    · simp only [twoColumnCode, aa,bb,if_true,Bool.false_eq_true,if_false,twoColumnCompatible,
        Bool.not_eq_true',true_and,Fin.val_mk,separatorHorizon]
      constructor
      · intro edge t ht x
        have zero : t = 0 := by omega
        subst t
        have col : x.val = 0 ∨ x.val = 1 := by have := x.isLt; omega
        rcases col with e|e
        · simpa [run,e] using edge
        · rw [e]
          have left := count_one (a.run rule 0) (cut-1)
          have right := count_one (b.run rule 0) (cut+1)
          have small : (a.run rule 0).contribution (cut-1) 1 + (b.run rule 0).contribution (cut+1) 1 = 0 ∨
              (a.run rule 0).contribution (cut-1) 1 + (b.run rule 0).contribution (cut+1) 1 = 1 ∨
              (a.run rule 0).contribution (cut-1) 1 + (b.run rule 0).contribution (cut+1) 1 = 2 := by omega
          rcases small with h|h|h <;> rw [h] <;> rcases supported with rfl|rfl <;> decide
      · intro law
        exact law 0 (by decide) (0 : Fin 2)
    · simp [twoColumnCode,aa,bb,twoColumnCompatible]
  · simp [twoColumnCode,aa,twoColumnCompatible]

private def countDonor (above : Bool) (count : Fin 3) : MovingBand 1 :=
  fun y x => decide (y = if above then 1 else -1) && decide (x.val < count.val)

private theorem countDonor_code (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (above : Bool) (count : Fin 3) :
    twoColumnCode rule 0 above (countDonor above count) = some count := by
  have both : ∀ count : Fin 3,
      twoColumnCode rule 0 false (countDonor false count) = some count ∧
      twoColumnCode rule 0 true (countDonor true count) = some count := by
    rcases supported with rfl|rfl <;> decide +kernel
  cases above
  · exact (both count).1
  · exact (both count).2

private theorem codes_distinct (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : TwoColumnCode) (same : ∀ count : Fin 3,
      twoColumnCompatible rule a (some count) = twoColumnCompatible rule b (some count)) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      have law : ∀ i : Fin 3, twoColumnCompatible rule none (some (0 : Fin 3)) ≠
          twoColumnCompatible rule (some i) (some (0 : Fin 3)) := by
        rcases supported with rfl|rfl <;> decide +kernel
      exact False.elim (law b (same 0))
  | some a =>
    cases b with
    | none =>
      have law : ∀ i : Fin 3, twoColumnCompatible rule (some i) (some (0 : Fin 3)) ≠
          twoColumnCompatible rule none (some (0 : Fin 3)) := by
        rcases supported with rfl|rfl <;> decide +kernel
      exact False.elim (law a (same 0))
    | some b =>
      have law : ∀ i j : Fin 3, (∀ count : Fin 3,
          twoColumnCompatible rule (some i) (some count) =
          twoColumnCompatible rule (some j) (some count)) → i = j := by
        rcases supported with rfl|rfl <;> decide +kernel
      exact congrArg some (law a b same)

theorem twoColumn_outgoing_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : MovingBand 1) : SameOutgoing rule 0 a b ↔ twoColumnCode rule 0 false a = twoColumnCode rule 0 false b := by
  constructor
  · intro same
    apply codes_distinct rule supported
    intro count
    rw [← countDonor_code rule supported true count,
      twoColumn_compatible_exact rule supported,twoColumn_compatible_exact rule supported]
    exact same _
  · intro same c
    rw [← twoColumn_compatible_exact rule supported 0 a c,← twoColumn_compatible_exact rule supported 0 b c,same]

theorem twoColumnCompatible_comm (rule : Rule) (a b : TwoColumnCode) :
    twoColumnCompatible rule a b = twoColumnCompatible rule b a := by
  cases a <;> cases b <;> simp [twoColumnCompatible,Nat.add_comm]

theorem twoColumn_incoming_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : MovingBand 1) : SameIncoming rule 0 a b ↔ twoColumnCode rule 0 true a = twoColumnCode rule 0 true b := by
  constructor
  · intro same
    apply codes_distinct rule supported
    intro count
    rw [twoColumnCompatible_comm rule (twoColumnCode rule 0 true a),
      twoColumnCompatible_comm rule (twoColumnCode rule 0 true b),← countDonor_code rule supported false count,
      twoColumn_compatible_exact rule supported,twoColumn_compatible_exact rule supported]
    exact same _
  · intro same c
    rw [← twoColumn_compatible_exact rule supported 0 c a,← twoColumn_compatible_exact rule supported 0 c b,same]

private def rejected : MovingBand 1 := fun y x => y == 0 && x.val == 0

private def codeAt (i : Fin 4) : TwoColumnCode := if zero : i.val = 0 then none else some ⟨i.val-1,by omega⟩

private theorem codeAt_injective (a b : Fin 4) (same : codeAt a = codeAt b) : a = b := by
  have law : ∀ a b : Fin 4, codeAt a = codeAt b → a = b := by decide +kernel
  exact law a b same

private def realizeAt (i : Fin 4) : MovingBand 1 := (codeAt i).elim rejected (countDonor false)

private theorem realizeAt_code (rule : Rule) (supported : rule = life ∨ rule = highLife) (i : Fin 4) :
    twoColumnCode rule 0 false (realizeAt i) = codeAt i := by
  unfold realizeAt
  cases selected : codeAt i with
  | none => rcases supported with rfl|rfl <;> decide +kernel
  | some count => exact countDonor_code rule supported false count

theorem twoColumn_code_lower (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (classes : Nat) (encode : MovingBand 1 → Fin classes)
    (accept : Fin classes → MovingBand 1 → Bool)
    (exactly : ∀ a b, accept (encode a) b = checkPair rule 0 a b) :
    4 ≤ classes := by
  let codes := (List.finRange 4).map (encode ∘ realizeAt)
  have distinct : codes.Nodup := by
    apply List.pairwise_map.mpr
    refine (finRange_distinct 4).imp (fun {i j} ne same => ne ?_)
    apply codeAt_injective
    have equal := (twoColumn_outgoing_iff rule supported (realizeAt i) (realizeAt j)).mp (fun b => by
      rw [← exactly,← exactly]
      exact congrArg (accept · b) same)
    rwa [realizeAt_code rule supported,realizeAt_code rule supported] at equal
  have count := nodup_length_of_subset codes (List.finRange classes) distinct
    (fun code _ => mem_finRange code)
  simpa only [codes,List.length_map,List.length_finRange] using count

private def codeIndex : TwoColumnCode → Fin 4
  | none => 0
  | some count => count.succ

private theorem codeAt_index (c : TwoColumnCode) : codeAt (codeIndex c) = c := by
  cases c with
  | none => rfl
  | some n =>
    unfold codeAt codeIndex
    rw [dif_neg (by simp)]
    congr 1

theorem twoColumn_code_capacity (rule : Rule) (supported : rule = life ∨ rule = highLife) (classes : Nat) :
    (∃ (encode : MovingBand 1 → Fin classes) (accept : Fin classes → MovingBand 1 → Bool),
      ∀ a b, accept (encode a) b = checkPair rule 0 a b) ↔ 4 ≤ classes := by
  constructor
  · rintro ⟨encode,accept,exactly⟩
    exact twoColumn_code_lower rule supported classes encode accept exactly
  · intro room
    let encode (a : MovingBand 1) : Fin classes := (codeIndex (twoColumnCode rule 0 false a)).castLE room
    let accept (code : Fin classes) (b : MovingBand 1) :=
      if fits : code.val < 4 then twoColumnCompatible rule (codeAt ⟨code.val,fits⟩) (twoColumnCode rule 0 true b)
      else false
    refine ⟨encode,accept,?_⟩
    intro a b
    have limit := (codeIndex (twoColumnCode rule 0 false a)).isLt
    unfold encode accept
    rw [dif_pos (by exact limit)]
    change twoColumnCompatible rule (codeAt (codeIndex (twoColumnCode rule 0 false a)))
      (twoColumnCode rule 0 true b) = _
    rw [codeAt_index,twoColumn_compatible_exact rule supported]

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand

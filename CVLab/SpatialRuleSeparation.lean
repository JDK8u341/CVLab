import CVLab.Certificates.SpatialRecognizersData

namespace CVLab

open BoundaryMachine

@[nospecialize] private def advancePairs (a b : Array (Array Nat)) (alphabet : List (Fin 128)) (pairs : List (Nat × Nat)) :
    List (Nat × Nat) :=
  spatialDistinct ((0,0) :: pairs.flatMap fun state =>
    alphabet.map fun label => (spatialTableAdvance a label state.1, spatialTableAdvance b label state.2))

@[nospecialize] def checkSpatialAgreement (a b : Array (Array Nat)) (alphabet : List (Fin 128)) :
    Nat → List (Nat × Nat) → Bool
  | 0, pairs => pairs.all fun state => decide ((state.1 != 0) = (state.2 != 0))
  | n + 1, pairs => (pairs.all fun state => decide ((state.1 != 0) = (state.2 != 0))) &&
      checkSpatialAgreement a b alphabet n (advancePairs a b alphabet pairs)

private theorem checkSpatialAgreement_sound (a b : Array (Array Nat)) (alphabet : List (Fin 128))
    (covers : ∀ label, label ∈ alphabet ∨
      ∀ incoming : Fin 6, spatialTableGet a label incoming = 0 ∧ spatialTableGet b label incoming = 0)
    (n : Nat) (pairs : List (Nat × Nat)) (verified : checkSpatialAgreement a b alphabet n pairs = true)
    (init : Nat × Nat) (inSet : init ∈ pairs) (word : List (Fin 128)) (size : word.length ≤ n) :
    (spatialMaskMachine a).emit ((spatialMaskMachine a).run init.1 word) =
      (spatialMaskMachine b).emit ((spatialMaskMachine b).run init.2 word) := by
  induction word generalizing n pairs init with
  | nil =>
    cases n with
    | zero => exact of_decide_eq_true (List.all_eq_true.mp verified init inSet)
    | succ n =>
      simp only [checkSpatialAgreement, Bool.and_eq_true] at verified
      exact of_decide_eq_true (List.all_eq_true.mp verified.1 init inSet)
  | cons label rest ih =>
    cases n with
    | zero => simp at size
    | succ n =>
      let step := (spatialTableAdvance a label init.1, spatialTableAdvance b label init.2)
      have known : step ∈ advancePairs a b alphabet pairs := by
        rw [advancePairs, mem_spatialDistinct]
        rcases covers label with member | allZero
        · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨init, inSet, List.mem_map.mpr ⟨label, member, rfl⟩⟩)
        · have zeroA : spatialTableAdvance a label init.1 = 0 :=
            SpatialCompression.tableMask_emptyRow a label _ (fun m => (allZero m).1)
          have zeroB : spatialTableAdvance b label init.2 = 0 :=
            SpatialCompression.tableMask_emptyRow b label _ (fun m => (allZero m).2)
          have same : step = (0,0) := Prod.ext zeroA zeroB
          exact same ▸ List.mem_cons_self ..
      simp only [checkSpatialAgreement, Bool.and_eq_true] at verified
      exact ih n _ verified.2 step known (by simpa using size)

private def sharedAlphabet : List (Fin 128) := lifeSpatialCompression.letters

private theorem alphabet_checked : ∀ label : Fin 128, label ∈ sharedAlphabet ∨
    ∀ incoming : Fin 6, spatialTableGet lifeSpatialTable label incoming = 0 ∧
      spatialTableGet highLifeSpatialTable label incoming = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem short_agreement_checked :
    checkSpatialAgreement lifeSpatialTable highLifeSpatialTable sharedAlphabet 3 [(1,1)] = true := by
  decide +kernel

theorem planarOneStep_rules_agree_through_three (word : List (Fin 128)) (short : word.length ≤ 3) :
    PlanarOneStep life fourSlotSeeds (fun i : Fin word.length => word[i.val]) ↔
      PlanarOneStep highLife fourSlotSeeds (fun i : Fin word.length => word[i.val]) := by
  have same := checkSpatialAgreement_sound lifeSpatialTable highLifeSpatialTable sharedAlphabet
    alphabet_checked 3 [(1,1)] short_agreement_checked (1,1) (by simp) word.reverse (by simpa using short)
  have lifeRead := spatialMaskMachine_exact life (Or.inl rfl) word.reverse
  have highRead := spatialMaskMachine_exact highLife (Or.inr rfl) word.reverse
  have rewriteReverse (rule : Rule) :
      SpatialRightReading rule word.reverse ↔ PlanarOneStep rule fourSlotSeeds (fun i : Fin word.length => word[i.val]) := by
    unfold SpatialRightReading
    have rev : word.reverse.reverse = word := List.reverse_reverse word
    exact congrArg (fun labels : List (Fin 128) =>
      PlanarOneStep rule fourSlotSeeds (fun i : Fin labels.length => labels[i.val])) rev |> Iff.of_eq
  rw [← rewriteReverse life, ← rewriteReverse highLife]
  exact lifeRead.symm.trans ((Iff.of_eq (congrArg (· = true) same)).trans highRead)

def spatialRuleSeparatingWord : List (Fin 128) := [32,68,4,32]

/-- The shortest difference in the one-step public languages occurs at four tiles. -/
theorem planarOneStep_four_separates :
    let word := spatialRuleSeparatingWord
    ¬ PlanarOneStep life fourSlotSeeds (fun i : Fin word.length => word[i.val]) ∧
      PlanarOneStep highLife fourSlotSeeds (fun i : Fin word.length => word[i.val]) := by
  dsimp only
  rw [planarOneStep_iff_spatialMask life fourSlotSeeds fourSlotSeeds_silent,
    planarOneStep_iff_spatialMask highLife fourSlotSeeds fourSlotSeeds_silent,
    checkedSpatialWord_exact life (Or.inl rfl), checkedSpatialWord_exact highLife (Or.inr rfl)]
  decide +kernel

end CVLab

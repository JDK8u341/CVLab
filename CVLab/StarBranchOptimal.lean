import CVLab.StarBranch

namespace CVLab

def setStarArm (arms : StarArms) (arm : Fin 3) (state : StarArmState arm) : StarArms :=
  fun i => if h : i = arm then h.symm ▸ state else arms i

@[simp] theorem setStarArm_at (arms : StarArms) (arm : Fin 3) (state : StarArmState arm) :
    setStarArm arms arm state arm = state := by simp [setStarArm]

@[simp] theorem setStarArm_else (arms : StarArms) (arm i : Fin 3) (state : StarArmState arm) (other : i ≠ arm) :
    setStarArm arms arm state i = arms i := by simp [setStarArm, other]

def starZeroArms : StarArms :=
  fun _ => ⟨0,Nat.pow_pos (by decide)⟩

def StarArmEquivalent (rule : Rule) (steps : Nat) (arm : Fin 3) (a b : StarArmState arm) : Prop :=
  ∀ central arms, starRead rule steps central (setStarArm arms arm a) =
    starRead rule steps central (setStarArm arms arm b)

theorem starHistoryCode_preserves (rule : Rule) (steps : Nat) (arm : Fin 3) (a b : StarArmState arm)
    (same : starHistoryCode steps arm a = starHistoryCode steps arm b) : StarArmEquivalent rule steps arm a b := by
  intro central arms
  have codes : (fun i => starHistoryCode steps i (setStarArm arms arm a i)) =
      (fun i => starHistoryCode steps i (setStarArm arms arm b i)) := by
    funext i
    by_cases atArm : i = arm
    · subst i
      simpa using same
    · simp [setStarArm_else _ _ _ _ atArm]
  rw [← starRead_depth rule steps central (setStarArm arms arm a), ← starRead_depth rule steps central (setStarArm arms arm b),
    codes]

private theorem starSmallWidth (arm : Fin 3) : 2 ≤ (starArmSites arm).length :=
  (by decide +kernel : ∀ i : Fin 3, 2 ≤ (starArmSites i).length) arm

theorem starHistoryCode_representative (depth : Nat) (arm : Fin 3) (code : Fin (2 ^ depth))
    (shallow : depth ≤ (starArmSites arm).length) :
    starHistoryCode depth arm (starHistoryRepresentative depth arm code) = code := by
  have bound := Nat.lt_of_lt_of_le code.isLt (Nat.pow_le_pow_right (by decide) shallow)
  apply Fin.ext
  change (code.val % 2 ^ (starArmSites arm).length) % 2 ^ depth = code.val
  rw [Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt code.isLt]

private def starProbes : List StarCenter := [3,5,7,9]

private def starProfile (rule : Rule) (depth : Nat) (arm : Fin 3) (code : Fin (2 ^ depth)) : Nat :=
  starProbes.foldr (fun central suffix =>
    (starRead rule depth central (setStarArm starZeroArms arm (starHistoryRepresentative depth arm code))).val +
      16 * suffix) 0

private def starOneProbeData : Array (Array Nat) :=
  #[#[2304,15123], #[2304,23889], #[2304,45979]]

private def starTwoProbeData : Array (Array Nat) :=
  #[#[0,2819,768,15107], #[0,3408,1280,23888], #[0,47883,2816,48059]]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem starOneProbe_checked (arm : Fin 3) (value : Fin 2) :
    starProfile life 1 arm value = starOneProbeData[arm.val]![value.val]! ∧
      starProfile highLife 1 arm value = starOneProbeData[arm.val]![value.val]! :=
  (by decide +kernel : ∀ (i : Fin 3) (x : Fin 2),
    starProfile life 1 i x = starOneProbeData[i.val]![x.val]! ∧
      starProfile highLife 1 i x = starOneProbeData[i.val]![x.val]!) arm value

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem starTwoProbe_checked (arm : Fin 3) (value : Fin 4) :
    starProfile life 2 arm value = starTwoProbeData[arm.val]![value.val]! ∧
      starProfile highLife 2 arm value = starTwoProbeData[arm.val]![value.val]! :=
  (by decide +kernel : ∀ (i : Fin 3) (x : Fin 4),
    starProfile life 2 i x = starTwoProbeData[i.val]![x.val]! ∧
      starProfile highLife 2 i x = starTwoProbeData[i.val]![x.val]!) arm value

private theorem starProfile_injective (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (depth : Nat) (small : depth = 1 ∨ depth = 2) (arm : Fin 3) (a b : Fin (2 ^ depth))
    (same : starProfile rule depth arm a = starProfile rule depth arm b) : a = b := by
  rcases small with rfl | rfl
  · have injective : ∀ (i : Fin 3) (a b : Fin 2),
        starOneProbeData[i.val]![a.val]! = starOneProbeData[i.val]![b.val]! → a = b := by decide +kernel
    apply injective arm
    rcases supported with rfl | rfl
    · simpa only [(starOneProbe_checked arm a).1, (starOneProbe_checked arm b).1] using same
    · simpa only [(starOneProbe_checked arm a).2, (starOneProbe_checked arm b).2] using same
  · have injective : ∀ (i : Fin 3) (a b : Fin 4),
        starTwoProbeData[i.val]![a.val]! = starTwoProbeData[i.val]![b.val]! → a = b := by decide +kernel
    apply injective arm
    rcases supported with rfl | rfl
    · simpa only [(starTwoProbe_checked arm a).1, (starTwoProbe_checked arm b).1] using same
    · simpa only [(starTwoProbe_checked arm a).2, (starTwoProbe_checked arm b).2] using same

/-- At one and two updates the causal prefix is exactly the contextual equivalence class. -/
theorem starArm_equiv_iff (rule : Rule) (supported : rule = life ∨ rule = highLife) (steps : Nat)
    (small : steps = 1 ∨ steps = 2) (arm : Fin 3) (a b : StarArmState arm) :
    StarArmEquivalent rule steps arm a b ↔ starHistoryCode steps arm a = starHistoryCode steps arm b := by
  refine ⟨?_, starHistoryCode_preserves rule steps arm a b⟩
  intro agrees
  have depthFits : steps ≤ (starArmSites arm).length := by
    have width := starSmallWidth arm
    omega
  let leftCode := starHistoryCode steps arm a
  let rightCode := starHistoryCode steps arm b
  let leftRep := starHistoryRepresentative steps arm leftCode
  let rightRep := starHistoryRepresentative steps arm rightCode
  have left : StarArmEquivalent rule steps arm leftRep a :=
    starHistoryCode_preserves rule steps arm _ _ (starHistoryCode_representative steps arm leftCode depthFits)
  have right : StarArmEquivalent rule steps arm b rightRep :=
    starHistoryCode_preserves rule steps arm _ _ (starHistoryCode_representative steps arm rightCode depthFits).symm
  apply starProfile_injective rule supported steps small arm
  have reports (central : StarCenter) :
      starRead rule steps central (setStarArm starZeroArms arm leftRep) =
        starRead rule steps central (setStarArm starZeroArms arm rightRep) :=
    (left central starZeroArms).trans ((agrees central starZeroArms).trans (right central starZeroArms))
  have sameRead : (fun central suffix =>
      (starRead rule steps central (setStarArm starZeroArms arm leftRep)).val + 16 * suffix) =
    (fun central suffix =>
      (starRead rule steps central (setStarArm starZeroArms arm rightRep)).val + 16 * suffix) := by
    funext central suffix
    rw [reports central]
  exact congrArg (fun observer => starProbes.foldr observer 0) sameRead

theorem starArm_code_lower (rule : Rule) (supported : rule = life ∨ rule = highLife) (steps : Nat)
    (small : steps = 1 ∨ steps = 2) (arm : Fin 3) (encode : StarArmState arm → Fin classes)
    (preserves : ∀ a b, encode a = encode b → StarArmEquivalent rule steps arm a b) : 2 ^ steps ≤ classes := by
  have depthFits : steps ≤ (starArmSites arm).length := by
    have width := starSmallWidth arm
    omega
  let representative := starHistoryRepresentative steps arm
  let codes := (List.finRange (2 ^ steps)).map (encode ∘ representative)
  have distinct : codes.Nodup := by
    apply List.pairwise_map.mpr
    refine (finRange_distinct _).imp (fun apart same => apart ?_)
    have agree := preserves _ _ same
    have observed := (starArm_equiv_iff rule supported steps small arm _ _).mp agree
    change starHistoryCode steps arm (starHistoryRepresentative steps arm _) =
      starHistoryCode steps arm (starHistoryRepresentative steps arm _) at observed
    rw [starHistoryCode_representative _ _ _ depthFits, starHistoryCode_representative _ _ _ depthFits] at observed
    exact observed
  have bound := nodup_length_of_subset codes (List.finRange classes) distinct (fun c _ => mem_finRange c)
  simpa only [codes, List.length_map, List.length_finRange] using bound

set_option maxRecDepth 15000 in
theorem starRules_differ :
    starRead life 1 14 (fun i => starHistoryRepresentative 1 i 1) = 14 ∧
      starRead highLife 1 14 (fun i => starHistoryRepresentative 1 i 1) = 15 := by decide +kernel

end CVLab

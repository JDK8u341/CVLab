import CVLab.AdjacentPast
import CVLab.FeedbackLifting

namespace CVLab

def adjacentPastPrefix (a b : Bool) : List AdjacentSeamLetter :=
  [(0, if a then 3 else 1), (0, if b then 2 else 0), (0,0), (0,0)]

def adjacentPaddedPast (a b : Bool) (padding : Nat) : List AdjacentSeamLetter :=
  adjacentPastPrefix a b ++ List.replicate padding (0,0)

private def leftCorner (a b : Bool) : List (Fin 512) :=
  if b then [0] else if a then [0,27] else [0,27,54,182,210]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
private theorem corner_prefixes (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ∀ a b : Bool, adjacentPastLeft rule (adjacentPastPrefix a b) = leftCorner a b ∧
      adjacentPastRight rule (adjacentPastPrefix a b) = [0] := by
  rcases supported with rfl | rfl <;> decide +kernel

private theorem corner_loops (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    (∀ a b : Bool, adjacentPastLeftStep rule (leftCorner a b) (0,0) = leftCorner a b) ∧
      adjacentPastRightStep rule [0] (0,0) = [0] := by
  rcases supported with rfl | rfl <;> decide +kernel

theorem adjacent_paddedPast_endpoints (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b : Bool) (padding : Nat) :
    adjacentPastLeft rule (adjacentPaddedPast a b padding) = leftCorner a b ∧
      adjacentPastRight rule (adjacentPaddedPast a b padding) = [0] := by
  have first := corner_prefixes rule supported a b
  have fixed := corner_loops rule supported
  have loopLeft (n : Nat) : (List.replicate n ((0,0) : AdjacentSeamLetter)).foldl
      (adjacentPastLeftStep rule) (leftCorner a b) = leftCorner a b := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.foldl_cons, fixed.1 a b, ih]
  have loopRight (n : Nat) : (List.replicate n ((0,0) : AdjacentSeamLetter)).foldl
      (adjacentPastRightStep rule) [0] = [0] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.foldl_cons, fixed.2, ih]
  constructor
  · change List.foldl (adjacentPastLeftStep rule) fourSlotSeeds
      (adjacentPastPrefix a b ++ List.replicate padding (0,0)) = _
    rw [List.foldl_append]
    change List.foldl (adjacentPastLeftStep rule) (adjacentPastLeft rule (adjacentPastPrefix a b))
      (List.replicate padding (0,0)) = _
    rw [first.1, loopLeft]
  · change List.foldl (adjacentPastRightStep rule) fourSlotSeeds
      (adjacentPastPrefix a b ++ List.replicate padding (0,0)) = _
    rw [List.foldl_append]
    change List.foldl (adjacentPastRightStep rule) (adjacentPastRight rule (adjacentPastPrefix a b))
      (List.replicate padding (0,0)) = _
    rw [first.2, loopRight]

theorem adjacentPast_corners_feasible (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b : Bool) (padding : Nat) :
    adjacentPastPossible rule (adjacentPaddedPast a b padding) (0,0) := by
  obtain ⟨left, right⟩ := adjacent_paddedPast_endpoints rule supported a b padding
  rw [adjacentPastPossible_iff, left, right]
  cases a <;> cases b <;> decide

/-- Some legal records with identical final seam report differ on whether a specified endpoint is possible. -/
theorem adjacentPast_corners_target (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b : Bool) (padding : Nat) :
    adjacentPastPossible rule (adjacentPaddedPast a b padding) (54,0) ↔ a = false ∧ b = false := by
  obtain ⟨left, right⟩ := adjacent_paddedPast_endpoints rule supported a b padding
  rw [adjacentPastPossible_iff, left, right]
  cases a <;> cases b <;> decide

def pastSuffix {Letter : Type} (size : Nat) (word : List Letter) : List Letter :=
  word.drop (word.length - size)

private theorem paddedPast_suffix (a b : Bool) (k : Nat) :
    pastSuffix k (adjacentPaddedPast a b k) = List.replicate k (0,0) := by
  have len : (adjacentPastPrefix a b).length = 4 := rfl
  simp only [pastSuffix, adjacentPaddedPast, List.length_append, len, List.length_replicate, Nat.add_sub_cancel]
  conv => lhs; arg 1; rw [← len]
  exact List.drop_left

/-- Even knowing the total duration and the current seam report, no fixed suffix determines all endpoints. -/
theorem adjacentPast_no_fixed_suffix (rule : Rule) (supported : rule = life ∨ rule = highLife) (k : Nat) :
    ∃ first second : List AdjacentSeamLetter,
      first.length = second.length ∧ pastSuffix k first = pastSuffix k second ∧
      adjacentPastPossible rule first (0,0) ∧ adjacentPastPossible rule second (0,0) ∧
      adjacentPastPossible rule first (54,0) ∧ ¬ adjacentPastPossible rule second (54,0) ∧
      adjacentSeamReport (54,0) = adjacentSeamReport (0,0) := by
  refine ⟨adjacentPaddedPast false false k, adjacentPaddedPast true true k,
    by simp [adjacentPaddedPast, adjacentPastPrefix], ?_,
    adjacentPast_corners_feasible rule supported false false k, adjacentPast_corners_feasible rule supported true true k,
    (adjacentPast_corners_target rule supported false false k).mpr ⟨rfl,rfl⟩, ?_, by decide +kernel⟩
  · rw [paddedPast_suffix, paddedPast_suffix]
  · intro possible
    exact Bool.noConfusion ((adjacentPast_corners_target rule supported true true k).mp possible).1

/-- Exact membership on these four realizable logs has nonzero mixed GF(2) difference,
even after an arbitrarily long common suffix. -/
theorem adjacentPast_not_time_separable (rule : Rule) (supported : rule = life ∨ rule = highLife) (padding : Nat) :
    ¬ ∃ first second : Bool → Bool, ∀ a b : Bool,
      adjacentPastPossible rule (adjacentPaddedPast a b padding) (54,0) ↔ Bool.xor (first a) (second b) = true := by
  rintro ⟨first, second, reads⟩
  have value (a b : Bool) : Bool.xor (first a) (second b) = (!a && !b) := by
    apply Bool.eq_iff_iff.mpr
    rw [← reads a b, adjacentPast_corners_target rule supported a b padding]
    cases a <;> cases b <;> decide
  have identity := separate_observations_four_corners first second false true false true
  rw [value false false, value false true, value true false, value true true] at identity
  contradiction

end CVLab

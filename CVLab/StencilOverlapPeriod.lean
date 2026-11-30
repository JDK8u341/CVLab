import CVLab.StencilProjectionPaths

namespace CVLab.StencilCompletion

private theorem iterate_advance {α : Type} (f : α → α) (n : Nat) (x : α) :
    iterate f n (f x) = f (iterate f n x) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg f ih

theorem scanForward_repeat (tables : Row3 → EdgeTable) (start : SeamSet) (n : Nat) :
    scanForward tables start (overlapWord n) = iterate (blockForward tables) n start := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [overlapWord,scanForward_append,ih,iterate]
    exact iterate_advance (blockForward tables) n start

theorem scanBackward_repeat (tables : Row3 → EdgeTable) (finish : SeamSet) (n : Nat) :
    scanBackward tables finish (overlapWord n) = iterate (blockBackward tables) n finish := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [overlapWord,scanBackward_append,ih]
    rfl

theorem overlapWord_append (first second : Nat) :
    overlapWord (first+second) = overlapWord first ++ overlapWord second := by
  induction first with
  | zero => simp only [Nat.zero_add,overlapWord,List.nil_append]
  | succ first ih =>
    rw [Nat.succ_add,overlapWord,ih,overlapWord,List.append_assoc]

private theorem overlap_split (j k : Nat) (phase : Fin 3) :
    overlapWord (j+1+k) =
      (overlapWord j ++ verticalBlock.take phase.val) ++
        verticalBlock[phase.val] :: (verticalBlock.drop (phase.val+1) ++ overlapWord k) := by
  have assemble : verticalBlock =
      verticalBlock.take phase.val ++ verticalBlock[phase.val] :: verticalBlock.drop (phase.val+1) := by
    have h : phase.val < verticalBlock.length := phase.isLt
    rw [← List.drop_eq_getElem_cons h,List.take_append_drop]
  rw [show j+1+k = j+(1+k) by omega,overlapWord_append j (1+k),Nat.add_comm 1 k,overlapWord]
  change overlapWord j ++ (verticalBlock ++ overlapWord k) = _
  conv => lhs; rw [assemble]
  simp only [List.append_assoc,List.cons_append]

theorem fullPhaseRigid (tables : Row3 → EdgeTable) (left right : Nat)
    (leftFixed : blockForward tables (iterate (blockForward tables) left fullSeamSet) =
      iterate (blockForward tables) left fullSeamSet)
    (rightFixed : blockBackward tables (iterate (blockBackward tables) right fullSeamSet) =
      iterate (blockBackward tables) right fullSeamSet)
    (bounded : ∀ j k, j ≤ left → k ≤ right → ∀ phase, rigidPhase tables j k phase)
    (j k : Nat) (phase : Fin 3) : rigidPhase tables j k phase := by
  unfold rigidPhase phaseLeft phaseRight
  rw [iterate_truncate (blockForward tables) fullSeamSet left leftFixed j,
    iterate_truncate (blockBackward tables) fullSeamSet right rightFixed k]
  exact bounded _ _ (Nat.min_le_right ..) (Nat.min_le_right ..) phase

/-- It suffices to verify one bounded grid of local projections to
    rule out nonzero XOR periods at every positive length. -/
theorem overlap_noPeriod_of_profiles (high : Bool) (tables : Row3 → EdgeTable)
    (valid : ValidEdgeTables high tables)
    (rigid : ∀ j k phase, rigidPhase tables j k phase)
    (n : Nat) (nonempty : 0 < n) : NoXorPeriod (stripReadout high n) := by
  rw [stripReadout_transfer]
  intro delta period
  have wordNonempty : 0 < (overlapWord n).length := by rw [overlapWord_length]; omega
  apply zero_of_all_triples (overlapWord n).length wordNonempty delta
  intro i
  have inside : i.val < 3*n := by simpa only [overlapWord_length] using i.isLt
  let j := i.val/3
  let k := n-1-j
  let phase : Fin 3 := ⟨i.val%3,Nat.mod_lt _ (by decide)⟩
  have splitCount : j+1+k = n := by dsimp [j,k]; omega
  let pre := overlapWord j ++ verticalBlock.take phase.val
  let suf := verticalBlock.drop (phase.val+1) ++ overlapWord k
  have cut : overlapWord n = pre ++ verticalBlock[phase.val] :: suf :=
    (congrArg overlapWord splitCount.symm).trans (overlap_split j k phase)
  have preLength : pre.length = i.val := by
    have ph := phase.isLt
    simp only [pre,List.length_append,overlapWord_length,List.length_take]
    change 3*j + min phase.val 3 = i.val
    rw [Nat.min_eq_left (by omega : phase.val ≤ 3)]
    dsimp [j,phase]
    omega
  have checked : rigidProjection (tables verticalBlock[phase.val])
      (scanForward tables fullSeamSet pre) (scanBackward tables fullSeamSet suf) := by
    simp only [pre,suf,scanForward_append,scanBackward_append,scanForward_repeat,scanBackward_repeat]
    exact rigid j k phase
  have cleared := zero_of_rigid_projection high tables valid (overlapWord n) pre suf _ cut delta period checked
  rw [preLength] at cleared
  exact cleared

end CVLab.StencilCompletion

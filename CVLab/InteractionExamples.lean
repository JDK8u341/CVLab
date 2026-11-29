import CVLab.InteractionLocality
import CVLab.FiniteBoard

namespace CVLab

private theorem finRange_distinct (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    constructor
    · intro found
      obtain ⟨i, _, eq⟩ := List.mem_map.mp found
      have value := congrArg Fin.val eq
      simp at value
    · apply List.pairwise_map.mpr
      exact ih.imp fun different equal => different (Fin.succ_inj.mp equal)

private theorem finSlotDegree {State : Fin n → Type} (f : Observation (∀ i, State i)) : SlotDegree n f := by
  simpa only [List.length_finRange] using slotDegree_of_complete_support (List.finRange n) mem_finRange f

def rectMask (width height : Nat) (p : Point) : Bool :=
  decide (inRect (0, 0) width height p)

def finiteRow (n : Nat) (states : Fin n → Bool) (x : Int) : Bool :=
  if inside : 0 ≤ x ∧ x < (n : Int) then states ⟨x.toNat, (Int.toNat_lt inside.1).mpr inside.2⟩ else false

def rowCenter (rule : Rule) (time : Nat) (states : Fin (2 * time + 1) → Bool) : Bool :=
  maskedEvolve rule (rectMask (2 * time + 1) 1) time (rowConfig (finiteRow _ states)) (time, 0)

theorem rowCenter_agrees_erosion (rule : Rule) (supported : rule = life ∨ rule = highLife) (time : Nat)
    (states : Fin (2 * time + 1) → Bool) :
    rowCenter rule time states = iterate rowErode time (finiteRow _ states) time := by
  unfold rowCenter
  have masks : agreeWithin time ((time : Int), 0) (rectMask (2 * time + 1) 1) oneRow := by
    intro q near
    simp only [within] at near
    have lower : 0 ≤ q.1 := by omega
    have upper : q.1 < (↑(2 * time + 1) : Int) := by omega
    have same : inRect (0, 0) (2 * time + 1) 1 q ↔ q.2 = 0 := by
      simp only [inRect, Int.zero_add, Int.natCast_one]
      omega
    apply Bool.eq_iff_iff.mpr
    exact (Iff.of_eq decide_eq_true_eq).trans (same.trans beq_iff_eq.symm)
  rw [maskedEvolve_local rule _ _ _ _ _ _ masks (fun _ _ => rfl), maskedEvolve_row rule supported]
  rfl

theorem rowCenter_truth (rule : Rule) (supported : rule = life ∨ rule = highLife) (time : Nat)
    (states : Fin (2 * time + 1) → Bool) :
    rowCenter rule time states = (List.finRange (2 * time + 1)).all states := by
  rw [rowCenter_agrees_erosion rule supported]
  apply Bool.eq_iff_iff.mpr
  rw [iterate_rowErode, List.all_eq_true]
  constructor
  · intro all i _
    have bound : (i.val : Int) < (↑(2 * time + 1) : Int) := by exact_mod_cast i.isLt
    have xValid : 0 ≤ (i.val : Int) ∧ (i.val : Int) < (↑(2 * time + 1) : Int) := ⟨by omega, bound⟩
    have cell := all i.val (by omega) (by omega)
    have atIndex : (⟨(i.val : Int).toNat, (Int.toNat_lt xValid.1).mpr xValid.2⟩ :
        Fin (2 * time + 1)) = i := Fin.ext (by change (i.val : Int).toNat = i.val; omega)
    simpa only [finiteRow, dif_pos xValid, atIndex] using cell
  · intro all x low high
    have valid : 0 ≤ x ∧ x < (↑(2 * time + 1) : Int) := by omega
    let i : Fin (2*time+1) := ⟨x.toNat, (Int.toNat_lt valid.1).mpr valid.2⟩
    simpa only [finiteRow, dif_pos valid] using all i (mem_finRange i)

/-- No uniform bound on interaction order is possible even for the dead-clipped row. -/
theorem rowCenter_exact_slot_degree (rule : Rule) (supported : rule = life ∨ rule = highLife) (time : Nat) :
    SlotDegree (2 * time + 1) (rowCenter rule time) ∧
      ∀ degree, degree < 2 * time + 1 → ¬ SlotDegree degree (rowCenter rule time) := by
  have form : rowCenter rule time = fun states => (List.finRange (2 * time + 1)).all states :=
    funext (rowCenter_truth rule supported time)
  rw [form]
  constructor
  · exact finSlotDegree _
  · intro degree small
    exact slotDegree_all_lower _ (finRange_distinct _) degree (by simpa using small)

def finiteColumnsOutput {n : Nat} (rule : Rule) (time : Nat) (p : Point) :
    Observation (Fin n → Int → Bool) :=
  fun states => evolve rule time (fun q => finiteRow n (fun column => states column q.2) q.1) p

/-- Each initial column slot has a single optional live site. -/
def columnCubeOutput {n : Nat} (rows : Fin n → Int) (rule : Rule) (time : Nat) (p : Point) :
    Observation (Fin n → Bool) :=
  fun states => finiteColumnsOutput rule time p (fun column y => (y == rows column) && states column)

private def columnChanges (n : Nat) : List (SlotChange (fun _ : Fin n => Bool)) :=
  (List.finRange n).map booleanChange

private theorem exact_slot_degree_of_cube (f : Observation (Fin n → Bool))
    (obstruction : slotDifferences (columnChanges n) f (fun _ => false) = true) :
    SlotDegree n f ∧ ∀ degree, degree < n → ¬ SlotDegree degree f := by
  constructor
  · exact finSlotDegree _
  · intro degree small low
    have distinct : ((columnChanges n).map SlotChange.slot).Nodup := by
      simpa [columnChanges, List.map_map, Function.comp_def, booleanChange] using finRange_distinct n
    have zero := slotDegree_annihilated low (columnChanges n) distinct (by simpa [columnChanges] using small)
    rw [zero] at obstruction
    contradiction

def fiveColumnOutput (rule : Rule) : Observation (Fin 5 → Bool) :=
  columnCubeOutput (fun column => if column.val < 2 then 0 else 1) rule 2 (2, 1)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
theorem fiveColumn_exact_slot_degree (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    SlotDegree 5 (fiveColumnOutput rule) ∧ ∀ degree, degree < 5 → ¬ SlotDegree degree (fiveColumnOutput rule) := by
  apply exact_slot_degree_of_cube
  rcases supported with rfl | rfl <;> decide +kernel

def sevenColumnOutput (rule : Rule) : Observation (Fin 7 → Bool) :=
  columnCubeOutput (fun column => if column.val = 3 then 1 else 0) rule 3 (3, 1)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 45000000 in
theorem sevenColumn_exact_slot_degree (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    SlotDegree 7 (sevenColumnOutput rule) ∧ ∀ degree, degree < 7 → ¬ SlotDegree degree (sevenColumnOutput rule) := by
  apply exact_slot_degree_of_cube
  rcases supported with rfl | rfl <;> decide +kernel

theorem five_full_columns_exact_degree (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    SlotDegree 5 (finiteColumnsOutput (n := 5) rule 2 (2, 1)) ∧
      ∀ degree, degree < 5 → ¬ SlotDegree degree (finiteColumnsOutput (n := 5) rule 2 (2, 1)) := by
  refine ⟨finSlotDegree _, ?_⟩
  intro degree small assumed
  apply (fiveColumn_exact_slot_degree rule supported).2 degree small
  exact slotDegree_pullback (fun column alive y => (y == (if column.val < 2 then 0 else 1 : Int)) && alive) assumed

theorem seven_full_columns_exact_degree (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    SlotDegree 7 (finiteColumnsOutput (n := 7) rule 3 (3, 1)) ∧
      ∀ degree, degree < 7 → ¬ SlotDegree degree (finiteColumnsOutput (n := 7) rule 3 (3, 1)) := by
  refine ⟨finSlotDegree _, ?_⟩
  intro degree small assumed
  apply (sevenColumn_exact_slot_degree rule supported).2 degree small
  exact slotDegree_pullback (fun column alive y => (y == (if column.val = 3 then 1 else 0 : Int)) && alive) assumed

end CVLab

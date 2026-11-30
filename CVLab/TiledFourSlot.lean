import CVLab.FourSlotNetwork
import CVLab.IndependentHistory
import CVLab.Locality

namespace CVLab

def tileOffset {copies : Nat} (stride : Nat) (i : Fin copies) : Point := ((stride : Int) * i.val, 0)

def tileInput (state : Fin 512) (command : Fin 2) : Config :=
  fun p => decodeSites fourSlotBoard.cells state p || decodeSites fourSlotBoard.inlet command p

/-- The only live inputs are the translated owned cells and the independently driven inlet of each tile. -/
def placedFourSlotConfig {copies : Nat} (stride : Nat) (states : Fin copies → Fin 512)
    (commands : Fin copies → Fin 2) : Config :=
  fun p => (List.finRange copies).any fun i => shift (tileOffset stride i) (tileInput (states i) (commands i)) p

private theorem active_x (p : Point) (active : p ∈ fourSlotBoard.cells ++ fourSlotBoard.inlet) :
    0 ≤ p.1 ∧ p.1 ≤ 2 := by
  have checked : (fourSlotBoard.cells ++ fourSlotBoard.inlet).all
      (fun q => decide (0 ≤ q.1 ∧ q.1 ≤ 2)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked p active)

theorem fourSlot_owned_x (p : Point) (owned : p ∈ fourSlotBoard.cells) : 0 ≤ p.1 ∧ p.1 ≤ 2 :=
  active_x p (List.mem_append_left _ owned)

theorem fourSlot_outlet_x (p : Point) (outlet : p ∈ fourSlotBoard.outlet) : 0 ≤ p.1 ∧ p.1 ≤ 2 := by
  have checked : fourSlotBoard.outlet.all (fun q => decide (0 ≤ q.1 ∧ q.1 ≤ 2)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked p outlet)

private theorem input_off_tile (state : Fin 512) (command : Fin 2) (p : Point)
    (outside : ¬ (0 ≤ p.1 ∧ p.1 ≤ 2)) : tileInput state command p = false := by
  have absent : p ∉ fourSlotBoard.cells ++ fourSlotBoard.inlet := fun member => outside (active_x p member)
  have noCell : p ∉ fourSlotBoard.cells := fun member => absent (List.mem_append_left _ member)
  have noDriver : p ∉ fourSlotBoard.inlet := fun member => absent (List.mem_append_right _ member)
  simp [tileInput, decodeSites_outside _ _ noCell, decodeSites_outside _ _ noDriver]

private theorem agreement_near_tile {copies : Nat} (states : Fin copies → Fin 512) (commands : Fin copies → Fin 2)
    (i : Fin copies) (p : Point) (xBound : 0 ≤ p.1 ∧ p.1 ≤ 2) :
    agreeWithin 1 (add p (tileOffset 4 i)) (placedFourSlotConfig 4 states commands)
      (shift (tileOffset 4 i) (tileInput (states i) (commands i))) := by
  intro q near
  apply Bool.eq_iff_iff.mpr
  unfold placedFourSlotConfig
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j, _, live⟩
    by_cases same : j = i
    · simpa only [same] using live
    · have values : (j.val : Int) ≠ (i.val : Int) := by
        intro equal
        apply same
        apply Fin.ext
        exact Int.ofNat_inj.mp equal
      have outside : ¬ (0 ≤ (sub q (tileOffset 4 j)).1 ∧ (sub q (tileOffset 4 j)).1 ≤ 2) := by
        simp only [within, add, sub, tileOffset] at near ⊢
        omega
      have dead := input_off_tile (states j) (commands j) _ outside
      exact False.elim ((by decide : false ≠ true) (dead.symm.trans live))
  · intro live
    exact ⟨i, mem_finRange i, live⟩

theorem sub_add_offset (p offset : Point) : sub (add p offset) offset = p := by
  apply Prod.ext <;> simp [add, sub]

/-- Monolithic planar update on periodically translated tiles. Unowned cells are clamped at each step. -/
def placedFourSlotMachine (copies stride : Nat) (rule : Rule) :
    BoundaryMachine (Fin copies → Fin 512) (Fin copies → Fin 2) (Fin copies → Fin 128) where
  emit states i := encodeSites fourSlotBoard.outlet
    (fun p => placedFourSlotConfig stride states (fun _ => 0) (add p (tileOffset stride i)))
  advance commands states i := encodeSites fourSlotBoard.cells
    (fun p => step rule (placedFourSlotConfig stride states commands) (add p (tileOffset stride i)))

abbrev tiledFourSlotMachine (copies : Nat) (rule : Rule) := placedFourSlotMachine copies 4 rule

theorem tiledFourSlotMachine_independent (copies : Nat) (rule : Rule) :
    tiledFourSlotMachine copies rule = independentMachine (fun _ : Fin copies => fourSlotSource rule) := by
  have emits (states : Fin copies → Fin 512) :
      (tiledFourSlotMachine copies rule).emit states = (independentMachine (fun _ : Fin copies => fourSlotSource rule)).emit states := by
    funext i
    simp only [tiledFourSlotMachine, placedFourSlotMachine, independentMachine, feedbackMachine, fourSlotSource, patchMachine]
    apply encodeSites_congr
    intro p output
    have atSite := agreement_near_tile states (fun _ => 0) i p (fourSlot_outlet_x p output) (add p (tileOffset 4 i)) (by omega)
    rw [shift, sub_add_offset] at atSite
    have ambientOff : decodeSites fourSlotBoard.inlet (0 : Fin 2) p = false := by
      change (0 : Nat).testBit (fourSlotBoard.inlet.idxOf p) = false
      exact Nat.zero_testBit _
    simpa [tileInput, ambientOff] using atSite
  have advances (commands : Fin copies → Fin 2) (states : Fin copies → Fin 512) :
      (tiledFourSlotMachine copies rule).advance commands states =
        (independentMachine (fun _ : Fin copies => fourSlotSource rule)).advance commands states := by
    funext i
    simp only [tiledFourSlotMachine, placedFourSlotMachine, independentMachine, feedbackMachine, fourSlotSource, patchMachine]
    apply encodeSites_congr
    intro p owned
    have localStep := step_local rule (agreement_near_tile states commands i p (fourSlot_owned_x p owned))
    rw [step_shift, shift, sub_add_offset] at localStep
    exact localStep
  exact (BoundaryMachine.mk.injEq ..).mpr ⟨funext (fun commands => funext (advances commands)), funext emits⟩

def fourSlotPairValues {α : Type} (left right : α) (tile : Fin 2) : α := if tile = 0 then left else right

/-- At stride three, each occupied horizontal band belongs to exactly one tile. -/
theorem placedFourSlot_at_tile {copies : Nat} (states : Fin copies → Fin 512) (commands : Fin copies → Fin 2)
    (i : Fin copies) (p : Point) (inside : 0 ≤ p.1 ∧ p.1 ≤ 2) :
    placedFourSlotConfig 3 states commands (add p (tileOffset 3 i)) = tileInput (states i) (commands i) p := by
  apply Bool.eq_iff_iff.mpr
  unfold placedFourSlotConfig
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j, _, live⟩
    by_cases same : j = i
    · simpa only [same, shift, sub_add_offset] using live
    · have different : (j.val : Int) ≠ (i.val : Int) :=
        fun eq => same (Fin.ext (Int.ofNat_inj.mp eq))
      have outside : ¬ (0 ≤ (sub (add p (tileOffset 3 i)) (tileOffset 3 j)).1 ∧
          (sub (add p (tileOffset 3 i)) (tileOffset 3 j)).1 ≤ 2) := by
        simp only [sub, add, tileOffset]
        omega
      rw [shift, input_off_tile _ _ _ outside] at live
      contradiction
  · intro live
    exact ⟨i, mem_finRange i, by simpa only [shift, sub_add_offset] using live⟩

theorem placedFourSlot_outside_chain {copies : Nat} (states : Fin copies → Fin 512) (commands : Fin copies → Fin 2)
    (p : Point) (outside : p.1 < 0 ∨ 3 * (copies : Int) ≤ p.1) :
    placedFourSlotConfig 3 states commands p = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  obtain ⟨j, _, alive⟩ := List.any_eq_true.mp live
  have off : ¬ (0 ≤ (sub p (tileOffset 3 j)).1 ∧ (sub p (tileOffset 3 j)).1 ≤ 2) := by
    have bound := j.isLt
    simp only [sub, tileOffset]
    omega
  rw [shift, input_off_tile _ _ _ off] at alive
  contradiction

/-- Reducing the spacing by one couples the two tiles in one step, witnessed with the drivers off. -/
theorem adjacentFourSlot_interaction (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let initial : Fin 2 → Fin 512 := fourSlotPairValues 0 7
    let quiet : Fin 2 → Fin 2 := fun _ => 0
    (placedFourSlotMachine 2 3 rule).advance quiet initial 0 = 256 ∧
      (tiledFourSlotMachine 2 rule).advance quiet initial 0 = 0 := by
  rcases supported with rfl | rfl <;> decide +kernel

end CVLab

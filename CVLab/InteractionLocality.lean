import CVLab.SlotInteraction
import CVLab.Locality

namespace CVLab

universe u v

/-- Update inside the mask, setting all other sites to false after every generation. -/
def maskedEvolve (rule : Rule) (mask : Point → Bool) : Nat → Config → Config
  | 0, config => config
  | t + 1, config => fun p => mask p && step rule (maskedEvolve rule mask t config) p

theorem maskedEvolve_local (rule : Rule) (mask otherMask : Point → Bool) (time : Nat) (p : Point)
    (x y : Config) (sameMask : agreeWithin time p mask otherMask) (sameCells : agreeWithin time p x y) :
    maskedEvolve rule mask time x p = maskedEvolve rule otherMask time y p := by
  induction time generalizing p with
  | zero => exact sameCells p (by omega)
  | succ time ih =>
    simp only [maskedEvolve, sameMask p (by omega)]
    congr 1
    apply step_local rule
    intro q near
    exact ih q (fun z closest => sameMask z (by omega)) (fun z closest => sameCells z (by omega))

section

variable {Index : Type v} {State : Index → Type u}

/-- A fixed choice of slot owns each site, and can read that site only from its own state. -/
def assembleSlots (owner : Point → Index) (read : (p : Point) → State (owner p) → Bool)
    (states : ∀ i, State i) : Config :=
  fun p => read p (states (owner p))

theorem evolve_slot_degree (rule : Rule) (owner : Point → Index)
    (read : (p : Point) → State (owner p) → Bool) (time : Nat) (p : Point) (slots : List Index)
    (covers : ∀ q, within time p q → owner q ∈ slots) :
    SlotDegree slots.length (fun states => evolve rule time (assembleSlots owner read states) p) := by
  apply slotDegree_of_support (slots := slots)
  intro a b same
  apply evolve_local rule time
  intro q near
  exact congrArg (read q) (same (owner q) (covers q near))

theorem maskedEvolve_slot_degree (rule : Rule) (mask : Point → Bool) (owner : Point → Index)
    (read : (p : Point) → State (owner p) → Bool) (time : Nat) (p : Point) (slots : List Index)
    (covers : ∀ q, within time p q → owner q ∈ slots) :
    SlotDegree slots.length (fun states => maskedEvolve rule mask time (assembleSlots owner read states) p) := by
  apply slotDegree_of_support (slots := slots)
  intro a b same
  apply maskedEvolve_local rule mask mask time p _ _ (fun _ _ => rfl)
  intro q near
  exact congrArg (read q) (same (owner q) (covers q near))

end

def columnsInCone (time : Nat) (x : Int) : List Int :=
  (List.range (2 * time + 1)).map fun (offset : Nat) => x - time + offset

theorem column_in_cone (time : Nat) (p q : Point) (near : within time p q) :
    q.1 ∈ columnsInCone time p.1 := by
  unfold columnsInCone
  apply List.mem_map.mpr
  let offset := (q.1 - (p.1 - time)).toNat
  refine ⟨offset, List.mem_range.mpr ?_, ?_⟩
  · unfold offset
    omega
  · unfold offset
    omega

theorem evolve_column_degree {ColumnState : Int → Type u}
    (rule : Rule) (read : (p : Point) → ColumnState p.1 → Bool) (time : Nat) (p : Point) :
    SlotDegree (2 * time + 1)
      (fun states => evolve rule time (assembleSlots Prod.fst read states) p) := by
  simpa only [columnsInCone, List.length_map, List.length_range] using
    evolve_slot_degree rule Prod.fst read time p (columnsInCone time p.1)
      (fun q near => column_in_cone time p q near)

def oneRow : Point → Bool := fun p => p.2 == 0

def rowConfig (row : Int → Bool) : Config := fun p => oneRow p && row p.1

def rowErode (row : Int → Bool) (x : Int) : Bool := row (x - 1) && row x && row (x + 1)

theorem step_of_row (rule : Rule) (supported : rule = life ∨ rule = highLife) (row : Int → Bool) (x : Int) :
    step rule (rowConfig row) (x, 0) = rowErode row x := by
  have previous : x + (-1) = x - 1 := by omega
  have below : ((0 : Int) + -1 == 0) = false := by decide
  have above : ((0 : Int) + 1 == 0) = false := by decide
  simp only [step, neighborCount, moore, add, rowConfig, oneRow, previous, Int.add_zero, below, above,
    beq_self_eq_true, Bool.true_and, Bool.false_and, List.filter_cons, List.filter_nil, Bool.false_eq_true, if_false]
  unfold rowErode
  rcases supported with rfl | rfl <;>
    cases row (x - 1) <;> cases row x <;> cases row (x + 1) <;> rfl

theorem maskedEvolve_row (rule : Rule) (supported : rule = life ∨ rule = highLife) (row : Int → Bool)
    (time : Nat) :
    maskedEvolve rule oneRow time (rowConfig row) = rowConfig (iterate rowErode time row) := by
  induction time with
  | zero => rfl
  | succ time ih =>
    funext p
    obtain ⟨x, y⟩ := p
    by_cases line : y = 0
    · subst y
      simp [maskedEvolve, ih, rowConfig, oneRow, iterate, step_of_row rule supported]
    · have dead : (y == (0 : Int)) = false := by
        cases check : (y == (0 : Int))
        · rfl
        · exact (line (beq_iff_eq.mp check)).elim
      simp [maskedEvolve, rowConfig, oneRow, dead]

theorem iterate_rowErode (time : Nat) (row : Int → Bool) (x : Int) :
    iterate rowErode time row x = true ↔ ∀ z : Int, x - time ≤ z → z ≤ x + time → row z = true := by
  induction time generalizing x with
  | zero =>
    simp only [iterate, Int.natCast_zero, Int.sub_zero, Int.add_zero]
    exact ⟨fun live z low high => by simpa [show z = x by omega] using live, fun live => live x (by omega) (by omega)⟩
  | succ time ih =>
    simp only [iterate, rowErode, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨⟨left, center⟩, right⟩ z low high
      by_cases before : z < x
      · exact left z (by omega) (by omega)
      · by_cases after : x < z
        · exact right z (by omega) (by omega)
        · exact center z (by omega) (by omega)
    · intro all
      exact ⟨⟨fun z low high => all z (by omega) (by omega), fun z low high => all z (by omega) (by omega)⟩,
        fun z low high => all z (by omega) (by omega)⟩

end CVLab

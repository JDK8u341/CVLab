import CVLab.QuadrantFrames

namespace CVLab

abbrev JunctionAssignment := Fin 4 → Bool

/- Three input corners and the opposite quadrant's output at the next time. -/
def junctionSite (i : Fin 4) : SpacetimeSite :=
  match i.val with
  | 0 => (0, (-1, -1))
  | 1 => (0, (-1, 0))
  | 2 => (0, (0, -1))
  | _ => (1, (0, 0))

def junctionTrace (events : JunctionAssignment) : Trace := fun s =>
  ((s == junctionSite 0) && events 0) || ((s == junctionSite 1) && events 1) ||
    ((s == junctionSite 2) && events 2) || ((s == junctionSite 3) && events 3)

def JunctionValid (events : JunctionAssignment) : Prop :=
  events 3 = (events 0 && events 1 && events 2)

private def junctionEvents (a b c d : Bool) : JunctionAssignment := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

theorem junction_distinct_owners (i j : Fin 4) :
    quadrantOwner (junctionSite i) = quadrantOwner (junctionSite j) → i = j :=
  (by decide : ∀ i j : Fin 4, quadrantOwner (junctionSite i) = quadrantOwner (junctionSite j) → i = j) i j

theorem junction_is_life_check (events : JunctionAssignment) :
    (SpacetimeSystem life).holds (0, (0,0)) (junctionTrace events) ↔ JunctionValid events := by
  have table : ∀ a b c d : Bool, (SpacetimeSystem life).holds (0, (0, 0))
      (junctionTrace (junctionEvents a b c d)) ↔ d = (a && b && c) := by
    change ∀ a b c d : Bool, (junctionTrace (junctionEvents a b c d) (1, (0, 0)) =
      step life (layer (junctionTrace (junctionEvents a b c d)) 0) (0, 0)) ↔ d = (a && b && c)
    decide +kernel
  have equal : junctionEvents (events 0) (events 1) (events 2) (events 3) = events := by
    funext i
    have listed : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      exact (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
    rcases listed with rfl | rfl | rfl | rfl <;> rfl
  have checked := table (events 0) (events 1) (events 2) (events 3)
  rwa [equal] at checked

private def badJunction : JunctionAssignment := junctionEvents true true true false

private def repairJunction (i : Fin 4) : JunctionAssignment := fun j =>
  if i = j then !(badJunction j) else badJunction j

private theorem repair_valid (i : Fin 4) : JunctionValid (repairJunction i) := by
  have all : ∀ i : Fin 4, JunctionValid (repairJunction i) := by unfold JunctionValid; decide
  exact all i

/-- A conjunction of tests on proper subsets of the four original port bits cannot implement this check. -/
theorem junction_requires_four_ports {Test : Type} (accepts : Test → JunctionAssignment → Prop)
    (omits : ∀ test, ∃ i, ∀ a b, (∀ j, j ≠ i → a j = b j) → (accepts test a ↔ accepts test b))
    (keepsLegal : ∀ a, (SpacetimeSystem life).holds (0, (0, 0)) (junctionTrace a) → ∀ test, accepts test a) :
    ∃ a, ¬ (SpacetimeSystem life).holds (0, (0, 0)) (junctionTrace a) ∧ (∀ test, accepts test a) := by
  refine ⟨badJunction, ?_, ?_⟩
  · intro accepted
    have fail := (junction_is_life_check badJunction).mp accepted
    change (false : Bool) = true at fail
    contradiction
  · intro test
    obtain ⟨i, invariant⟩ := omits test
    apply (invariant (repairJunction i) badJunction ?_).mp
      (keepsLegal _ ((junction_is_life_check _).mpr (repair_valid i)) test)
    intro j different
    have reverse : i ≠ j := Ne.symm different
    simp [repairJunction, reverse]

theorem junction_can_use_auxiliary (events : JunctionAssignment) :
    JunctionValid events ↔ ∃ middle : Bool,
      middle = (events 0 && events 1) ∧ events 3 = (middle && events 2) := by
  constructor
  · intro valid
    exact ⟨events 0 && events 1, rfl, valid⟩
  · rintro ⟨middle, rfl, valid⟩
    exact valid

end CVLab

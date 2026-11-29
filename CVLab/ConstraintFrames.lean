import Std

namespace CVLab

universe u v w x y

/- A constraint may read variables anywhere in a fragment, including across time slices. -/
structure ConstraintSystem (Site : Type u) (Check : Type v) (Value : Type w) where
  support : Check → List Site
  holds : Check → (Site → Value) → Prop
  depends : ∀ check a b, (∀ site ∈ support check, a site = b site) → (holds check a ↔ holds check b)

namespace ConstraintSystem

variable {Site : Type u} {Check : Type v} {Value : Type w}
variable {Slot : Type x} {Inner : Slot → Type y}
variable (system : ConstraintSystem Site Check Value)

def ValidOn (enabled : Check → Prop) (assignment : Site → Value) : Prop :=
  ∀ check, enabled check → system.holds check assignment

def InSlot (owner : Site → Option Slot) (i : Slot) (check : Check) : Prop :=
  ∀ site ∈ system.support check, owner site = some i

def External (owner : Site → Option Slot) (check : Check) : Prop :=
  ¬ ∃ i, system.InSlot owner i check

/- A port is an owned variable read by an enabled constraint not wholly inside a slot. -/
def Port (enabled : Check → Prop) (owner : Site → Option Slot) (i : Slot) (site : Site) : Prop :=
  owner site = some i ∧ ∃ check, enabled check ∧ system.External owner check ∧ site ∈ system.support check

def fill (owner : Site → Option Slot) (background : Site → Value) (patch : Slot → Site → Value)
    (site : Site) : Value :=
  match owner site with
  | none => background site
  | some i => patch i site

def Ready (enabled : Check → Prop) (owner : Site → Option Slot) (background : Site → Value) : Prop :=
  ∀ check, enabled check → system.External owner check → system.holds check background

def Fits (enabled : Check → Prop) (owner : Site → Option Slot) (background : Site → Value)
    (i : Slot) (patch : Site → Value) : Prop :=
  (∀ site, system.Port enabled owner i site → patch site = background site) ∧
  (∀ check, enabled check → system.InSlot owner i check → system.holds check patch)

theorem fill_internal (owner : Site → Option Slot) (background : Site → Value) (patch : Slot → Site → Value)
    (i : Slot) (check : Check) (inside : system.InSlot owner i check) :
    system.holds check (fill owner background patch) ↔ system.holds check (patch i) := by
  apply system.depends
  intro site member
  simp [fill, inside site member]

theorem fill_external (enabled : Check → Prop) (owner : Site → Option Slot)
    (background : Site → Value) (patch : Slot → Site → Value)
    (boundary : ∀ i site, system.Port enabled owner i site → patch i site = background site)
    (check : Check) (used : enabled check) (outside : system.External owner check) :
    system.holds check (fill owner background patch) ↔ system.holds check background := by
  apply system.depends
  intro site member
  cases chosen : owner site with
  | none => simp [fill, chosen]
  | some i =>
    simpa only [fill, chosen] using boundary i site ⟨chosen, check, used, outside, member⟩

theorem fill_iff (enabled : Check → Prop) (owner : Site → Option Slot)
    (background : Site → Value) (patch : Slot → Site → Value)
    (boundary : ∀ i site, system.Port enabled owner i site → patch i site = background site) :
    system.ValidOn enabled (fill owner background patch) ↔
      system.Ready enabled owner background ∧ (∀ i, system.Fits enabled owner background i (patch i)) := by
  classical
  constructor
  · intro valid
    refine ⟨fun check used outside => (system.fill_external enabled owner background patch boundary check used outside).mp
      (valid check used), fun i => ⟨boundary i, ?_⟩⟩
    intro check used inside
    exact (system.fill_internal owner background patch i check inside).mp (valid check used)
  · rintro ⟨ready, fits⟩ check used
    by_cases contained : ∃ i, system.InSlot owner i check
    · obtain ⟨i, inside⟩ := contained
      exact (system.fill_internal owner background patch i check inside).mpr ((fits i).2 check used inside)
    · exact (system.fill_external enabled owner background patch boundary check used contained).mpr (ready check used contained)

theorem fill_sound (enabled : Check → Prop) (owner : Site → Option Slot)
    (background : Site → Value) (patch : Slot → Site → Value)
    (ready : system.Ready enabled owner background) (fits : ∀ i, system.Fits enabled owner background i (patch i)) :
    system.ValidOn enabled (fill owner background patch) :=
  (system.fill_iff enabled owner background patch (fun i => (fits i).1)).mpr ⟨ready, fits⟩

structure Frame (Slot : Type x) where
  enabled : Check → Prop
  owner : Site → Option Slot
  background : Site → Value
  ready : system.Ready enabled owner background

def Frame.Filling {system : ConstraintSystem Site Check Value} (frame : system.Frame Slot) (i : Slot) :=
  {assignment : Site → Value // system.Fits frame.enabled frame.owner frame.background i assignment}

def Frame.close {system : ConstraintSystem Site Check Value} (frame : system.Frame Slot)
    (patch : ∀ i, frame.Filling i) : Site → Value :=
  fill frame.owner frame.background (fun i => (patch i).val)

theorem Frame.close_valid {system : ConstraintSystem Site Check Value} (frame : system.Frame Slot)
    (patch : ∀ i, frame.Filling i) : system.ValidOn frame.enabled (frame.close patch) :=
  system.fill_sound _ _ _ _ frame.ready (fun i => (patch i).property)

def refineOwner (outer : Site → Option Slot) (inner : ∀ i, Site → Option (Inner i))
    (site : Site) : Option (Sigma Inner) :=
  (outer site).bind fun i => (inner i site).map (Sigma.mk i)

/-- Simultaneous nested substitution agrees with the flattened substitution. -/
theorem fill_nested (outer : Site → Option Slot) (inner : ∀ i, Site → Option (Inner i))
    (background : Site → Value) (childBackground : Slot → Site → Value)
    (patch : ∀ i, Inner i → Site → Value) :
    fill outer background (fun i => fill (inner i) (childBackground i) (patch i)) =
      fill (refineOwner outer inner) (fill outer background childBackground) (fun i => patch i.1 i.2) := by
  funext site
  cases chosen : outer site with
  | none => simp [fill, refineOwner, chosen]
  | some i =>
    cases chosenInner : inner i site <;> simp [fill, refineOwner, chosen, chosenInner]

/-- Refine any number of slots without rechecking the parent's external constraints. -/
theorem fill_nested_sound (enabled : Check → Prop) (outer : Site → Option Slot)
    (inner : ∀ i, Site → Option (Inner i)) (background : Site → Value) (childBackground : Slot → Site → Value)
    (patch : ∀ i, Inner i → Site → Value)
    (ready : system.Ready enabled outer background)
    (fixed : ∀ i site, system.Port enabled outer i site → inner i site = none)
    (agrees : ∀ i site, system.Port enabled outer i site → childBackground i site = background site)
    (childReady : ∀ i, system.Ready (fun k => enabled k ∧ system.InSlot outer i k) (inner i) (childBackground i))
    (childFits : ∀ i j, system.Fits (fun k => enabled k ∧ system.InSlot outer i k)
      (inner i) (childBackground i) j (patch i j)) :
    system.ValidOn enabled
      (fill (refineOwner outer inner) (fill outer background childBackground) (fun i => patch i.1 i.2)) := by
  rw [← fill_nested]
  apply system.fill_sound enabled outer background _ ready
  intro i
  refine ⟨?_, ?_⟩
  · intro site visible
    simpa only [fill, fixed i site visible] using agrees i site visible
  · intro check used inside
    exact system.fill_sound _ _ _ _ (childReady i) (childFits i) check ⟨used, inside⟩

end ConstraintSystem

end CVLab

import CVLab.IntervalCoverAvoidance
import CVLab.IntervalCoverValues

namespace CVLab.IntervalCover

variable {allowed after : Nat → Nat → Prop} {price : Nat → Nat → Nat → Nat} {slots : Nat}

private abbrev Overrides := Std.TreeMap (Nat × Nat) Nat

private def storedValue (overrides : Overrides) (key : Nat × Nat) (initial : Unit → Nat) : Nat :=
  match overrides[key]? with
  | some value => value
  | none => initial ()

-- Store the base as data so copying a snapshot shares the base reader itself.
private structure InitialValues (slots : Nat) where
  read : ∀ s w, 0 < w → s+w ≤ slots → Nat

/-- One immutable base chart and one persistent map of revised interval values.
Reading a snapshot does not traverse preceding snapshots. -/
structure ValueSnapshot (allowed : Nat → Nat → Prop) (price : Nat → Nat → Nat → Nat) (slots : Nat) where
  private base : InitialValues slots
  private overrides : Overrides
  private exact : ∀ s w p f,
    IsMinimumValue allowed price s w (storedValue overrides (s,w) (fun _ => base.read s w p f))

def ValueSnapshot.get (snapshot : ValueSnapshot allowed price slots) (s w : Nat)
    (positive : 0 < w) (fits : s+w ≤ slots) : MinimumValue allowed price s w :=
  MinimumValue.ofIsMinimum
    (storedValue snapshot.overrides (s,w) (fun _ => snapshot.base.read s w positive fits))
    (snapshot.exact s w positive fits)

def ValueSnapshot.reader (snapshot : ValueSnapshot allowed price slots) : ValueReader allowed price slots :=
  ⟨snapshot.get⟩

def ValueSnapshot.overrideCount (snapshot : ValueSnapshot allowed price slots) : Nat :=
  snapshot.overrides.size

def Chart.valueSnapshot (chart : Chart allowed price slots) : ValueSnapshot allowed price slots :=
  ⟨⟨fun s w p f => (chart.spanMinimum s w p f).value⟩,∅,fun s w p f => by
    exact ⟨chart.spanMinimum s w p f,rfl⟩⟩

private theorem fold_stored (updates : List ((Nat × Nat) × Nat)) (old : Overrides) (key : Nat × Nat)
    (initial : Unit → Nat) (Valid : Nat → Prop)
    (each : ∀ v, (key,v) ∈ updates → Valid v)
    (prior : (∀ v, (key,v) ∉ updates) → Valid (storedValue old key initial)) :
    Valid (storedValue (updates.foldl (fun table (key,value) => table.insert key value) old) key initial) := by
  induction updates generalizing old with
  | nil => exact prior (fun _ => List.not_mem_nil)
  | cons entry rest ih =>
    obtain ⟨other,new⟩ := entry
    rw [List.foldl_cons]
    apply ih _ (fun v hit => each v (List.mem_cons_of_mem _ hit))
    intro noLater
    by_cases same : other = key
    · subst other
      have safe := each new (by simp)
      simpa [storedValue] using safe
    · have different : compare other key ≠ .eq := fun eq => same (Std.compare_eq_iff_eq.mp eq)
      have oldSafe := prior (fun v hit => by
        rcases List.mem_cons.mp hit with head | tail
        · exact same (congrArg Prod.fst head).symm
        · exact noLater v tail)
      simpa [storedValue,Std.TreeMap.getElem?_insert,different] using oldSafe

/-- Write certified changed values and retain the original base and all other entries. -/
def ValueSnapshot.withChanges (source : ValueSnapshot allowed price slots)
    (updates : List ((Nat × Nat) × Nat))
    (certifies : ∀ s w, 0 < w → s+w ≤ slots → ∀ v, ((s,w),v) ∈ updates →
      IsMinimumValue after price s w v)
    (stable : ∀ s w p f, (∀ v, ((s,w),v) ∉ updates) →
      IsMinimumValue after price s w (source.get s w p f).value) :
    ValueSnapshot after price slots :=
  ⟨source.base,updates.foldl (fun table (key,value) => table.insert key value) source.overrides,
    fun s w p f =>
      fold_stored updates source.overrides (s,w) (fun _ => source.base.read s w p f)
        (IsMinimumValue after price s w) (certifies s w p f) (stable s w p f)⟩

end CVLab.IntervalCover

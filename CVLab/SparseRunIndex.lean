import CVLab.MonotoneSearch
import CVLab.SparseRunSearch

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse.SparseInterval.Runs

structure LayoutIndex where
  entries : Array Ends
  descending : ∀ i j (a : i < entries.size) (b : j < entries.size), i < j → (entries[j]'b).2+2 ≤ (entries[i]'a).1
  live : ∀ i (lt : i < entries.size), (entries[i]'lt).1 ≤ (entries[i]'lt).2

def Plan.index (plan : Plan) (checked : plan.Separated) : LayoutIndex :=
  ⟨plan.runs.toArray,fun i j a b order => List.pairwise_iff_getElem.mp checked.1 i j
    (by simpa using a) (by simpa using b) order,
    fun i lt => (checked.2 _ (List.getElem_mem (by simpa using lt))).1⟩

private def LayoutIndex.past (index : LayoutIndex) (y : Int) (i : Nat) : Bool :=
  (index.entries[i]?.map fun e => decide (e.1 ≤ y)).getD true

private theorem LayoutIndex.past_at (index : LayoutIndex) (y : Int) (i : Nat) (lt : i < index.entries.size) :
    index.past y i = true ↔ (index.entries[i]'lt).1 ≤ y := by
  simp [LayoutIndex.past,lt]

private theorem LayoutIndex.monotone (index : LayoutIndex) (y : Int) (i j : Nat)
    (le : i ≤ j) (before : index.past y i = true) : index.past y j = true := by
  by_cases jIn : j < index.entries.size
  · by_cases same : i = j
    · rwa [← same]
    · have iIn : i < index.entries.size := by omega
      have apart := index.descending i j iIn jIn (by omega)
      have yAfter := (index.past_at y i iIn).mp before
      have live := index.live j jIn
      exact (index.past_at y j jIn).mpr (by omega)
  · simp [LayoutIndex.past,Array.getElem?_eq_none (Nat.le_of_not_lt jIn)]

/-- The actual binary search used by lookup, including its probe count. -/
def LayoutIndex.searchRow (index : LayoutIndex) (y : Int) : MonotoneSearch.Result :=
  MonotoneSearch.search (index.past y) 0 index.entries.size

theorem LayoutIndex.probe_bound (index : LayoutIndex) (y : Int) (budget : Nat)
    (small : index.entries.size < 2^budget) : (index.searchRow y).comparisons ≤ budget :=
  MonotoneSearch.comparison_bound _ budget 0 index.entries.size (by simpa using small)

theorem LayoutIndex.logarithmic_probes (index : LayoutIndex) (y : Int) :
    (index.searchRow y).comparisons ≤ index.entries.size.log2+1 := by
  apply index.probe_bound y
  by_cases nonempty : index.entries.size = 0
  · simp [nonempty]
  · exact (Nat.log2_lt nonempty).mp (by omega)

def LayoutIndex.lookup (index : LayoutIndex) (y : Int) : Option Ends :=
  index.entries[(index.searchRow y).index]?.filter (covers · y)

theorem LayoutIndex.lookup_exact (index : LayoutIndex) (y : Int) (ends : Ends) :
    index.lookup y = some ends ↔ ends ∈ index.entries ∧ covers ends y = true := by
  unfold lookup
  let pos := (index.searchRow y).index
  change (index.entries[pos]?).filter (covers · y) = some ends ↔ _
  rw [Option.filter_eq_some]
  constructor
  · rintro ⟨atPos,fits⟩
    exact ⟨Array.mem_iff_getElem?.mpr ⟨pos,atPos⟩,fits⟩
  · rintro ⟨mem,fits⟩
    obtain ⟨k,lt,key⟩ := Array.mem_iff_getElem.mp mem
    have spec := MonotoneSearch.search_spec (index.past y) (index.monotone y)
      0 index.entries.size (Nat.zero_le _)
    change _ ∧ pos ≤ index.entries.size ∧ _ at spec
    have within := (covers_true ends y).mp fits
    have kOn := (index.past_at y k lt).mpr (key.symm ▸ within.1)
    have posLe : pos ≤ k := by
      apply Nat.le_of_not_gt
      intro not
      rw [spec.2.2.1 k (Nat.zero_le _) not] at kOn
      contradiction
    have same : pos = k := by
      by_cases earlier : pos < k
      · have posLt : pos < index.entries.size := by omega
        have posOn := (index.past_at y pos posLt).mp (spec.2.2.2 pos (Nat.le_refl _) posLt)
        have apart := index.descending pos k posLt lt earlier
        rw [key] at apart
        omega
      · omega
    exact ⟨by rw [same,Array.getElem?_eq_getElem lt,key]; rfl,fits⟩

theorem Plan.index_lookup (plan : Plan) (checked : plan.Separated) (y : Int) :
    (plan.index checked).lookup y = plan.runs.find? (covers · y) := by
  cases found : plan.runs.find? (covers · y) with
  | none =>
    cases got : (plan.index checked).lookup y with
    | none => rfl
    | some ends =>
      obtain ⟨mem,covered⟩ := (LayoutIndex.lookup_exact ..).mp got
      have listed : ends ∈ plan.runs := by simpa [Plan.index] using mem
      exact False.elim (List.find?_eq_none.mp found ends listed covered)
  | some ends =>
    apply (LayoutIndex.lookup_exact ..).mpr
    refine ⟨?_,List.find?_some (p := fun e : Ends => covers e y) found⟩
    have listed : ends ∈ plan.runs := List.mem_of_find?_eq_some found
    simpa [Plan.index] using listed

structure LocatedRow where
  row : Int
  ends : Option Ends
  deriving Repr

/-- A single row lookup may be reused at any number of times. -/
def LayoutIndex.locate (index : LayoutIndex) (row : Int) : LocatedRow :=
  ⟨row,index.lookup row⟩

def LocatedRow.read (located : LocatedRow) (time : Nat) : Observation :=
  located.ends.elim dark fun ends => seen (phasePredict time ends.1 ends.2) located.row

def LayoutIndex.observe (index : LayoutIndex) (probe : Probe) : Observation :=
  (index.locate probe.row).read probe.time

theorem Plan.index_observe (plan : Plan) (checked : plan.Separated) (probe : Probe) :
    (plan.index checked).observe probe = plan.observe probe := by
  simp only [LayoutIndex.observe,LayoutIndex.locate,LocatedRow.read,Plan.observe,Plan.index_lookup]
  cases plan.runs.find? (covers · probe.row) <;> rfl

theorem Plan.index_physical (plan : Plan) (checked : plan.Separated) (probe : Probe)
    (high : Bool) (column : Int) :
    (plan.index checked).observe probe =
      seen (physicalTracks high (installs column plan.seed) column probe.time) probe.row :=
  (plan.index_observe checked probe).trans (plan.observe_physical checked probe high column)

end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse.SparseInterval.Runs

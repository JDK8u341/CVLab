import CVLab.MonotoneSearch
import CVLab.FiniteSeamReader
import Std.Data.TreeSet.Lemmas

namespace CVLab.WidthPartitions

/-- Width comparisons on positive integer arc lengths. -/
inductive Atom where
  | below (bound : Nat)
  | equal (width : Nat)
  deriving DecidableEq, Repr

def Atom.test (a : Atom) (width : Nat) : Bool :=
  match a with
  | .below bound => decide (width < bound)
  | .equal point => width == point

def Atom.cuts : Atom → List Nat
  | .below b => [b]
  | .equal b => [b,b+1]

/-- Sorted change points. The left endpoint of the first class is implicit. -/
structure Directory where
  cuts : Array Nat
  ordered : cuts.toList.Pairwise (· < ·)
  positive : ∀ c ∈ cuts, 1 < c

private def points (atoms : List Atom) : List Nat :=
  (atoms.flatMap Atom.cuts).filter fun c => decide (1 < c)

def generate (atoms : List Atom) : Directory := by
  let set := Std.TreeSet.ofList (points atoms) compare
  refine ⟨set.toList.toArray,?_,?_⟩
  · rw [List.toList_toArray]
    exact Std.TreeSet.ordered_toList.imp (fun h => Nat.compare_eq_lt.mp h)
  · intro c used
    have found : c ∈ set.toList := by simpa using used
    have input := List.contains_iff_mem.mp (Std.TreeSet.mem_ofList.mp (Std.TreeSet.mem_toList.mp found))
    exact of_decide_eq_true (List.mem_filter.mp input).2

theorem mem_generate (atoms : List Atom) (c : Nat) :
    c ∈ (generate atoms).cuts ↔ 1 < c ∧ ∃ a ∈ atoms, c ∈ a.cuts := by
  simp only [generate,Array.mem_toArray,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.contains_iff_mem,
    points,List.mem_filter,List.mem_flatMap,decide_eq_true_eq,and_comm]

theorem boundary_changes (atoms : List Atom) {c : Nat} (cut : c ∈ (generate atoms).cuts) :
    ∃ a ∈ atoms, a.test (c-1) ≠ a.test c := by
  obtain ⟨positive,a,listed,event⟩ := (mem_generate _ _).mp cut
  refine ⟨a,listed,?_⟩
  cases a with
  | below b =>
    have same : c = b := by simpa [Atom.cuts] using event
    subst b
    simp [Atom.test,show c-1 < c by omega]
  | equal b =>
    simp only [Atom.cuts,List.mem_cons,List.not_mem_nil,or_false] at event
    rcases event with rfl | rfl
    · simp [Atom.test,show c-1 ≠ c by omega]
    · simp [Atom.test]

namespace Directory

def size (d : Directory) : Nat := d.cuts.size+1

theorem size_generate (atoms : List Atom) : (generate atoms).size ≤ 2*atoms.length+1 := by
  have atMost (a : Atom) : a.cuts.length ≤ 2 := by cases a <;> simp [Atom.cuts]
  have input : (atoms.flatMap Atom.cuts).length ≤ 2*atoms.length := by
    induction atoms with
    | nil => simp
    | cons a rest ih =>
      have single := atMost a
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have filtered : (points atoms).length ≤ 2*atoms.length :=
    Nat.le_trans (List.length_filter_le _ (atoms.flatMap Atom.cuts)) input
  have distinct := Std.TreeSet.size_ofList_le (cmp := compare) (l := points atoms)
  have limit := Nat.le_trans distinct filtered
  simpa only [size,generate,List.size_toArray,Std.TreeSet.length_toList] using Nat.add_le_add_right limit 1

def lower (d : Directory) (i : Fin d.size) : Nat :=
  if atStart : i.val = 0 then 1 else d.cuts[i.val-1]'(by have h := i.isLt; unfold size at h; omega)

def upper (d : Directory) (i : Fin d.size) : Option Nat := d.cuts[i.val]?

def Contains (d : Directory) (i : Fin d.size) (width : Nat) : Prop :=
  d.lower i ≤ width ∧ ∀ limit, d.upper i = some limit → width < limit

private theorem cut_lt (d : Directory) (i j : Nat) (hi : i < d.cuts.size) (hj : j < d.cuts.size)
    (before : i < j) : d.cuts[i] < d.cuts[j] := by
  have order := List.pairwise_iff_getElem.mp d.ordered i j (by simpa using hi) (by simpa using hj) before
  simpa using order

theorem lower_positive (d : Directory) (i : Fin d.size) : 0 < d.lower i := by
  unfold lower
  split
  · decide
  · have h := i.isLt
    unfold size at h
    have bound : i.val-1 < d.cuts.size := by omega
    have above := d.positive d.cuts[i.val-1] (Array.getElem_mem bound)
    omega

theorem upper_before (d : Directory) (i j : Fin d.size) (before : i.val < j.val) :
    ∃ limit, d.upper i = some limit ∧ limit ≤ d.lower j := by
  have last := j.isLt
  unfold size at last
  have hi : i.val < d.cuts.size := by omega
  have hj : j.val-1 < d.cuts.size := by omega
  refine ⟨d.cuts[i.val],Array.getElem?_eq_getElem hi,?_⟩
  rw [lower,dif_neg (by omega)]
  have le : i.val ≤ j.val-1 := by omega
  cases Nat.eq_or_lt_of_le le with
  | inl same => simp [same]
  | inr lt => exact Nat.le_of_lt (d.cut_lt _ _ hi hj lt)

theorem contains_unique (d : Directory) (i j : Fin d.size) {w : Nat}
    (first : d.Contains i w) (second : d.Contains j w) : i = j := by
  apply Fin.ext
  by_cases before : i.val < j.val
  · obtain ⟨c,cut,le⟩ := d.upper_before i j before
    have less := first.2 c cut
    have lower := second.1
    omega
  by_cases after : j.val < i.val
  · obtain ⟨c,cut,le⟩ := d.upper_before j i after
    have less := second.2 c cut
    have lower := first.1
    omega
  omega

private def after (d : Directory) (width j : Nat) : Bool :=
  if h : j < d.cuts.size then decide (width < d.cuts[j]) else true

private theorem after_exact (d : Directory) (width j : Nat) (bound : j < d.cuts.size) :
    d.after width j = true ↔ width < d.cuts[j] := by simp [after,bound]

private theorem after_mono (d : Directory) (width i j : Nat) (le : i ≤ j) (hit : d.after width i = true) :
    d.after width j = true := by
  by_cases bound : j < d.cuts.size
  · rcases Nat.eq_or_lt_of_le le with rfl | before
    · exact hit
    · have earlier := Nat.lt_trans before bound
      exact (d.after_exact width j bound).mpr (Nat.lt_trans ((d.after_exact width i earlier).mp hit)
        (d.cut_lt _ _ earlier bound before))
  · simp [after,bound]

def search (d : Directory) (width : Nat) : MonotoneSearch.Result :=
  MonotoneSearch.search (d.after width) 0 d.cuts.size

theorem search_comparisons (d : Directory) (width budget : Nat) (small : d.cuts.size < 2^budget) :
    (d.search width).comparisons ≤ budget :=
  MonotoneSearch.comparison_bound _ _ _ _ (by simpa using small)

private theorem search_spec (d : Directory) (width : Nat) :
    let i := (d.search width).index
    i ≤ d.cuts.size ∧ (∀ j, j < i → d.after width j = false) ∧
      (∀ j, i ≤ j → j < d.cuts.size → d.after width j = true) := by
  have result := MonotoneSearch.search_spec (d.after width) (d.after_mono width) 0 d.cuts.size (Nat.zero_le _)
  exact ⟨result.2.1,fun j lt => result.2.2.1 j (Nat.zero_le _) lt,result.2.2.2⟩

/-- The first cut strictly above the width. Width zero maps to the first class;
the semantic properties and placements use positive widths. -/
def label (d : Directory) (width : Nat) : Fin d.size :=
  ⟨(d.search width).index,Nat.lt_succ_of_le (d.search_spec width).1⟩

theorem label_contains (d : Directory) (width : Nat) (positive : 0 < width) : d.Contains (d.label width) width := by
  let i := d.label width
  have result := d.search_spec width
  change i.val ≤ d.cuts.size ∧ (∀ j, j < i.val → d.after width j = false) ∧
    (∀ j, i.val ≤ j → j < d.cuts.size → d.after width j = true) at result
  constructor
  · change d.lower i ≤ width
    unfold lower
    split
    · omega
    · rename_i nonzero
      have inRange := i.isLt
      unfold size at inRange
      have bound : i.val-1 < d.cuts.size := by omega
      have off := result.2.1 (i.val-1) (by omega)
      exact Nat.le_of_not_gt (fun on => Bool.false_ne_true (off.symm.trans ((d.after_exact _ _ bound).mpr on)))
  · intro lim atLim
    have bound : i.val < d.cuts.size := by
      by_cases yes : i.val < d.cuts.size
      · exact yes
      · change d.cuts[i.val]? = some lim at atLim
        rw [Array.getElem?_eq_none (Nat.le_of_not_gt yes)] at atLim
        contradiction
    change d.cuts[i.val]? = some lim at atLim
    rw [Array.getElem?_eq_getElem bound,Option.some.injEq] at atLim
    exact atLim ▸ (d.after_exact _ _ bound).mp (result.2.2 _ (Nat.le_refl _) bound)

theorem label_eq_of_contains (d : Directory) (i : Fin d.size) {width : Nat} (fits : d.Contains i width) :
    d.label width = i :=
  d.contains_unique _ _ (d.label_contains width (Nat.lt_of_lt_of_le (d.lower_positive i) fits.1)) fits

theorem lower_contained (d : Directory) (i : Fin d.size) : d.Contains i (d.lower i) := by
  refine ⟨Nat.le_refl _,?_⟩
  intro lim hit
  change d.cuts[i.val]? = some lim at hit
  have bound : i.val < d.cuts.size := by
    by_cases yes : i.val < d.cuts.size
    · exact yes
    · rw [Array.getElem?_eq_none (Nat.le_of_not_gt yes)] at hit
      contradiction
  rw [Array.getElem?_eq_getElem bound,Option.some.injEq] at hit
  subst lim
  unfold lower
  split
  · exact d.positive _ (Array.getElem_mem bound)
  · exact d.cut_lt _ _ (by omega) bound (by omega)

theorem label_lower (d : Directory) (i : Fin d.size) : d.label (d.lower i) = i :=
  d.label_eq_of_contains i (d.lower_contained i)

theorem cut_read (d : Directory) (width : Nat) (j : Fin d.cuts.size) :
    width < d.cuts[j.val] ↔ (d.label width).val ≤ j.val := by
  have result := d.search_spec width
  exact ⟨fun on => Nat.le_of_not_gt (fun h => Bool.false_ne_true
    ((result.2.1 j.val h).symm.trans ((d.after_exact _ _ j.isLt).mpr on))),
    fun le => (d.after_exact _ _ j.isLt).mp (result.2.2 _ le j.isLt)⟩

end Directory

theorem atom_agrees (atoms : List Atom) (a : Atom) (used : a ∈ atoms) {x y : Nat}
    (positiveX : 0 < x) (positiveY : 0 < y) (same : (generate atoms).label x = (generate atoms).label y) :
    a.test x = a.test y := by
  let d := generate atoms
  have compareAt (c : Nat) (which : c ∈ a.cuts) : x < c ↔ y < c := by
    by_cases small : c ≤ 1
    · omega
    have stored : c ∈ d.cuts := (mem_generate _ _).mpr ⟨by omega,a,used,which⟩
    obtain ⟨i,hi,atI⟩ := Array.mem_iff_getElem.mp stored
    have left := d.cut_read x ⟨i,hi⟩
    have right := d.cut_read y ⟨i,hi⟩
    change d.label x = d.label y at same
    rw [same] at left
    simpa only [atI,Fin.val_mk] using left.trans right.symm
  cases a with
  | below c => exact Bool.eq_iff_iff.mpr (by simpa [Atom.test] using compareAt c (by simp [Atom.cuts]))
  | equal c =>
    have first := compareAt c (by simp [Atom.cuts])
    have next := compareAt (c+1) (by simp [Atom.cuts])
    apply Bool.eq_iff_iff.mpr
    simp only [Atom.test,beq_iff_eq]
    omega

theorem atom_at_representative (atoms : List Atom) (a : Atom) (used : a ∈ atoms) (width : Nat)
    (positive : 0 < width) :
    a.test ((generate atoms).lower ((generate atoms).label width)) = a.test width :=
  atom_agrees atoms a used ((generate atoms).lower_positive _) positive ((generate atoms).label_lower _)

/-- Every generated interval is necessary if codes have interval fibers and
must decode all declared comparisons on positive widths. -/
theorem interval_code_injective (atoms : List Atom) {Code : Type u} (encode : Nat → Code)
    (decode : Atom → Code → Bool)
    (interval : ∀ {x y z}, x ≤ y → y ≤ z → encode x = encode z → encode y = encode x)
    (reads : ∀ a ∈ atoms, ∀ w, 0 < w → decode a (encode w) = a.test w) :
    ∀ i j : Fin (generate atoms).size,
      encode ((generate atoms).lower i) = encode ((generate atoms).lower j) → i = j := by
  let d := generate atoms
  have separated (i j : Fin d.size) (before : i.val < j.val) (same : encode (d.lower i) = encode (d.lower j)) : False := by
    obtain ⟨cut,upper,le⟩ := d.upper_before i j before
    have listed : cut ∈ d.cuts := Array.mem_iff_getElem?.mpr ⟨i.val,upper⟩
    obtain ⟨atom,used,different⟩ := boundary_changes atoms listed
    have left := (d.lower_contained i).2 cut upper
    have positive := d.lower_positive i
    have beforeCut : encode (cut-1) = encode (d.lower i) := interval (by omega) (by omega) same
    have afterCut : encode cut = encode (d.lower i) := interval (by omega) le same
    apply different
    rw [← reads atom used (cut-1) (by omega),← reads atom used cut (by omega),beforeCut,afterCut]
  intro i j same
  apply Fin.ext
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun h => separated j i h same.symm))
    (Nat.le_of_not_gt (fun h => separated i j h same))

abbrev Profile (atoms : List Atom) := Fin atoms.length → Bool

def profile (atoms : List Atom) (width : Nat) : Profile atoms :=
  fun i => atoms[i.val].test width

theorem profile_at_representative (atoms : List Atom) (width : Nat) (positive : 0 < width) :
    profile atoms ((generate atoms).lower ((generate atoms).label width)) = profile atoms width := by
  funext i
  exact atom_at_representative atoms _ (List.getElem_mem i.isLt) width positive

/-- A local seam specification may inspect exactly its declared width atoms. -/
structure Program (atoms : List Atom) (channels : Nat) where
  emit : Profile atoms → Profile atoms → Bool
  observe : Profile atoms → Profile atoms → Bool → Fin channels → Option Bool

def Program.compileWith (program : Program atoms k) (order : Fin n → Fin (generate atoms).size) :
    FiniteSeamReader.Reader n k :=
  let d := generate atoms
  let tests := atoms.toArray
  let profiles := Vector.ofFn fun i =>
    let width := d.lower (order i)
    Vector.ofFn fun j : Fin atoms.length => (tests[j.val]'(by
      change j.val < atoms.toArray.size
      simpa only [List.size_toArray] using j.isLt)).test width
  let atClass (i : Fin n) : Profile atoms := fun j => profiles[i.val][j.val]
  ⟨fun a b => program.emit (atClass a) (atClass b),
    fun a b pulse channel => program.observe (atClass a) (atClass b) pulse channel⟩

theorem Program.compileWith_emit (program : Program atoms k) (order : Fin n → Fin (generate atoms).size)
    (a b : Fin n) : (program.compileWith order).emit a b =
      program.emit (profile atoms ((generate atoms).lower (order a))) (profile atoms ((generate atoms).lower (order b))) := by
  simp [compileWith,Vector.getElem_ofFn] <;> rfl

theorem Program.compileWith_observe (program : Program atoms k) (order : Fin n → Fin (generate atoms).size)
    (a b : Fin n) (pulse : Bool) (channel : Fin k) : (program.compileWith order).observe a b pulse channel =
      program.observe (profile atoms ((generate atoms).lower (order a))) (profile atoms ((generate atoms).lower (order b)))
        pulse channel := by
  simp [compileWith,Vector.getElem_ofFn] <;> rfl

def Program.compile (program : Program atoms k) : FiniteSeamReader.Reader (generate atoms).size k :=
  program.compileWith id

theorem Program.emit_exact (program : Program atoms k) (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    program.compile.emit ((generate atoms).label a) ((generate atoms).label b) =
      program.emit (profile atoms a) (profile atoms b) := by
  simp only [compile,compileWith_emit,id_eq]
  rw [profile_at_representative atoms a ha,profile_at_representative atoms b hb]

theorem Program.observe_exact (program : Program atoms k) (a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (pulse : Bool) (channel : Fin k) :
    program.compile.observe ((generate atoms).label a) ((generate atoms).label b) pulse channel =
      program.observe (profile atoms a) (profile atoms b) pulse channel := by
  simp only [compile,compileWith_observe,id_eq]
  rw [profile_at_representative atoms a ha,profile_at_representative atoms b hb]

end CVLab.WidthPartitions

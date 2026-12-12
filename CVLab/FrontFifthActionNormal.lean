import CVLab.FrontFifthSegmentEquality

namespace CVLab.FrontFifth.History

open Segment

namespace ChangePoints

def prev (i : Fin n) : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩

def changed [DecidableEq α] (f : Fin n → α) (i : Fin n) : Bool :=
  if i.val = 0 then false else decide (f i ≠ f (prev i))

def Descending (points : List (Fin n)) : Prop :=
  points.Pairwise (fun a b => b.val < a.val)

/-- A finite set containing every change. Extra samples are allowed. -/
structure Search [DecidableEq α] (f : Fin n → α) where
  points : List (Fin n)
  sorted : Descending points
  complete : ∀ i, changed f i = true → i ∈ points

def Search.support [DecidableEq α] {f : Fin n → α} (search : Search f) : List (Fin n) :=
  search.points.filter (changed f)

theorem Search.mem_support [DecidableEq α] {f : Fin n → α} (search : Search f) (i : Fin n) :
    i ∈ search.support ↔ changed f i = true := by
  simp only [Search.support,List.mem_filter]
  exact ⟨And.right,fun h => ⟨search.complete i h,h⟩⟩

theorem Search.support_sorted [DecidableEq α] {f : Fin n → α} (search : Search f) :
    Descending search.support :=
  search.sorted.filter _

theorem Search.support_length_le [DecidableEq α] {f : Fin n → α} (search : Search f) :
    search.support.length ≤ search.points.length :=
  List.length_filter_le ..

private theorem descending_eq {a b : List (Fin n)} (sa : Descending a) (sb : Descending b)
    (same : ∀ x, x ∈ a ↔ x ∈ b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => exact False.elim (List.not_mem_nil ((same y).mpr List.mem_cons_self))
  | cons x xs ih =>
    cases b with
    | nil => exact False.elim (List.not_mem_nil ((same x).mp List.mem_cons_self))
    | cons y ys =>
      obtain ⟨xLower,orderA⟩ := List.pairwise_cons.mp sa
      obtain ⟨yLower,orderB⟩ := List.pairwise_cons.mp sb
      have sameHead : x = y := by
        by_cases eq : x = y
        · exact eq
        · have xy := (List.mem_cons.mp ((same x).mp List.mem_cons_self)).resolve_left eq
          have yx := (List.mem_cons.mp ((same y).mpr List.mem_cons_self)).resolve_left (Ne.symm eq)
          have := xLower _ yx
          have := yLower _ xy
          omega
      subst y
      apply congrArg (List.cons x)
      apply ih orderA orderB
      intro i
      constructor
      · intro seen
        have before := xLower _ seen
        exact (List.mem_cons.mp ((same i).mp (List.mem_cons_of_mem _ seen))).resolve_left
          (fun eq => by rw [eq] at before; omega)
      · intro seen
        have before := yLower _ seen
        exact (List.mem_cons.mp ((same i).mpr (List.mem_cons_of_mem _ seen))).resolve_left
          (fun eq => by rw [eq] at before; omega)

@[nospecialize] def Search.entries [DecidableEq α] {f : Fin n → α} (search : Search f) : List (Fin n × α) :=
  search.points.filterMap fun i =>
    if i.val = 0 then none else
    let value := f i
    if value = f (prev i) then none else some (i,value)

theorem Search.entries_eq_map [DecidableEq α] {f : Fin n → α} (search : Search f) :
    search.entries = search.support.map fun i => (i,f i) := by
  simp only [Search.entries,Search.support]
  generalize search.points = points
  induction points with
  | nil => rfl
  | cons i rest ih =>
    by_cases zero : i.val = 0
    · simp only [List.filterMap_cons,if_pos zero,changed,List.filter_cons,Bool.false_eq_true,if_false,ih]
    · by_cases same : f i = f (prev i)
      · simp only [List.filterMap_cons,if_neg zero,if_pos same,changed,ne_eq,same,not_true_eq_false,
          decide_false,List.filter_cons,Bool.false_eq_true,if_false,if_true,ih]
      · simp only [List.filterMap_cons,if_neg zero,if_neg same,changed,decide_eq_true same,
          List.filter_cons,if_true,List.map_cons,ih]

theorem Search.entries_eq [DecidableEq α] {f g : Fin n → α} (a : Search f) (b : Search g)
    (same : ∀ i, f i = g i) : a.entries = b.entries := by
  have fn : f = g := funext same
  subst g
  have supportEq := descending_eq a.support_sorted b.support_sorted (fun i =>
    (a.mem_support i).trans (b.mem_support i).symm)
  simp only [Search.entries_eq_map,supportEq]

def lookup (initial : α) (entries : List (Fin n × α)) (query : Fin n) : α :=
  match entries with
  | [] => initial
  | (i,value)::tail => if i.val ≤ query.val then value else lookup initial tail query

theorem lookup_congr (initial : α) (entries : List (Fin n × α)) (i j : Fin n)
    (matchAll : ∀ p ∈ entries.map Prod.fst, p.val ≤ i.val ↔ p.val ≤ j.val) :
    lookup initial entries i = lookup initial entries j := by
  induction entries with
  | nil => rfl
  | cons entry tail ih =>
    have included := matchAll entry.1 List.mem_cons_self
    have rest p (mem : p ∈ tail.map Prod.fst) := matchAll p (List.mem_cons_of_mem _ mem)
    by_cases yes : entry.1.val ≤ i.val
    · simp only [lookup,if_pos yes,if_pos (included.mp yes)]
    · simp only [lookup,if_neg yes,if_neg (fun h => yes (included.mpr h)),ih rest]

private theorem lookup_present {f : Fin n → α} (points : List (Fin n)) (order : Descending points)
    (initial : α) (i : Fin n) (hit : i ∈ points) :
    lookup initial (points.map fun j => (j,f j)) i = f i := by
  induction points with
  | nil => contradiction
  | cons head tail ih =>
    rcases List.mem_cons.mp hit with eq | inside
    · subst head
      simp [lookup]
    · obtain ⟨larger,sorted⟩ := List.pairwise_cons.mp order
      have after := larger _ inside
      simp only [List.map_cons,lookup,if_neg (by omega : ¬ head.val ≤ i.val)]
      exact ih sorted inside

private theorem lookup_prev {f : Fin n → α} (points : List (Fin n)) (initial : α)
    (i : Fin n) (absent : i ∉ points) :
    lookup initial (points.map fun j => (j,f j)) i =
      lookup initial (points.map fun j => (j,f j)) (prev i) := by
  induction points with
  | nil => rfl
  | cons head tail ih =>
    have other : head.val ≠ i.val := fun eq => absent (List.mem_cons.mpr (Or.inl (Fin.ext eq.symm)))
    have same : (head.val ≤ i.val) ↔ (head.val ≤ (prev i).val) := by
      change (head.val ≤ i.val) ↔ (head.val ≤ i.val-1)
      omega
    by_cases before : head.val ≤ i.val
    · simp only [List.map_cons,lookup,if_pos before,if_pos (same.mp before)]
    · simp only [List.map_cons,lookup,if_neg before,if_neg (fun h => before (same.mpr h))]
      exact ih (fun h => absent (List.mem_cons_of_mem _ h))

private theorem lookup_before {f : Fin n → α} (points : List (Fin n)) (initial : α) (i : Fin n)
    (above : ∀ j ∈ points, ¬ j.val ≤ i.val) :
    lookup initial (points.map fun j => (j,f j)) i = initial := by
  induction points with
  | nil => rfl
  | cons j tail ih =>
    simp only [List.map_cons,lookup,if_neg (above j List.mem_cons_self)]
    exact ih (fun x hx => above x (List.mem_cons_of_mem _ hx))

theorem Search.lookup_exact [DecidableEq α] {f : Fin n → α} (search : Search f)
    (zero : Fin n) (isZero : zero.val = 0) (i : Fin n) :
    lookup (f zero) search.entries i = f i := by
  rw [search.entries_eq_map]
  generalize idx : i.val = k
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    by_cases atZero : i.val = 0
    · have allDark (j : Fin n) (used : j ∈ search.support) : ¬ j.val ≤ i.val := by
        have hit := (search.mem_support j).mp used
        intro small
        have jZero : j.val = 0 := by omega
        simp [changed,jZero] at hit
      have zeroRead := lookup_before (f := f) _ (f zero) i allDark
      exact zeroRead.trans (congrArg f (Fin.ext (by omega)))
    · by_cases actual : i ∈ search.support
      · exact lookup_present _ search.support_sorted _ i actual
      · have quiet : f i = f (prev i) := by
          apply Decidable.byContradiction
          intro neq
          exact actual ((search.mem_support i).mpr (by simp [changed,atZero,neq]))
        rw [lookup_prev _ _ _ actual,quiet]
        exact ih (prev i).val (by dsimp [prev]; omega) (prev i) rfl

/-- The descending interval ending at `upperIndex`, with at most `upperIndex` positive indices. -/
def window (upperIndex length : Nat) (fit : upperIndex < n) : List (Fin n) :=
  List.ofFn fun i : Fin length => ⟨upperIndex-i.val,by omega⟩

theorem window_sorted (upperIndex length : Nat) (fit : upperIndex < n) (bound : length ≤ upperIndex) :
    Descending (window upperIndex length fit) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j fi fj lt
  have li : i < length := by simpa [window] using fi
  have lj : j < length := by simpa [window] using fj
  simp only [window,List.getElem_ofFn]
  omega

theorem mem_window (upperIndex length : Nat) (fit : upperIndex < n) (i : Fin n)
    (upper : i.val ≤ upperIndex) (lower : upperIndex-i.val < length) : i ∈ window upperIndex length fit := by
  apply List.mem_ofFn.mpr
  refine ⟨⟨upperIndex-i.val,lower⟩,Fin.ext ?_⟩
  change upperIndex-(upperIndex-i.val) = i.val
  omega

end ChangePoints

namespace OrdinalAction

open ChangePoints

abbrev Long (t : Nat) := Fin (2*t-6)

def zeroLong (late : 28 ≤ t) : Long t := ⟨0,by omega⟩

private def readRamp (shortCount : Nat) (shift : Nat) (i : Long t) : OrdinalCode shortCount t :=
  .inl (longIndex i shift)

private def rampEnd (t shift : Nat) : Nat := 2*t-7-shift

private theorem ramp_changed (shortCount : Nat) (late : 28 ≤ t) (shift : Nat) (i : Long t) :
    changed (readRamp shortCount shift) i = true ↔ 0 < i.val ∧ i.val ≤ rampEnd t shift := by
  have pos := i.isLt
  by_cases zero : i.val = 0
  · simp [changed,zero]
  · simp only [changed,if_neg zero,decide_eq_true_eq,readRamp,ne_eq,Sum.inl.injEq]
    change ¬ longIndex i shift = longIndex (prev i) shift ↔ _
    rw [← Fin.val_inj]
    change min (2*t-7) (i.val+shift) ≠ min (2*t-7) (i.val-1+shift) ↔
      0 < i.val ∧ i.val ≤ 2*t-7-shift
    omega

private def rampSearch (shortCount : Nat) (late : 28 ≤ t) (shift : Nat) : Search (readRamp shortCount (t := t) shift) := by
  let upperIndex := rampEnd t shift
  have fit : upperIndex < 2*t-6 := by dsimp [upperIndex,rampEnd]; omega
  refine ⟨window upperIndex upperIndex fit,window_sorted upperIndex upperIndex fit (Nat.le_refl _),?_⟩
  intro i hit
  obtain ⟨lo,hi⟩ := (ramp_changed shortCount late shift i).mp hit
  exact mem_window upperIndex upperIndex fit i hi (by omega)

private def evaluate (ordinal : OrdinalAdvance shortCount t) (form : SegmentForm)
    (i : Long t) : OrdinalCode shortCount t :=
  form.runWith ordinal.machine (.inl i)

private def mixedSearch (ordinal : OrdinalAdvance shortCount t) (leading : Nat)
    (tail : List FrontStream.Block) : Search (evaluate ordinal (.mixed leading tail)) := by
  let upperIndex := SegmentForm.center t leading
  have fit : upperIndex < 2*t-6 := by have := ordinal.late; dsimp [upperIndex,SegmentForm.center]; omega
  refine ⟨window upperIndex (min 15 upperIndex) fit,window_sorted upperIndex _ fit (Nat.min_le_right ..),?_⟩
  intro i hit
  have nonzero : i.val ≠ 0 := by
    intro zero
    simp [changed,zero] at hit
  have distinct : evaluate ordinal (.mixed leading tail) i ≠
      evaluate ordinal (.mixed leading tail) (prev i) := by
    simpa only [changed,if_neg nonzero,decide_eq_true_eq] using hit
  have upper : i.val ≤ upperIndex := by
    apply Classical.byContradiction
    intro above
    apply distinct
    change (SegmentForm.mixed leading tail).runWith ordinal.machine (.inl i) =
      (SegmentForm.mixed leading tail).runWith ordinal.machine (.inl (prev i))
    rw [SegmentForm.mixed_highWith ordinal _ _ _ (by omega),SegmentForm.mixed_highWith ordinal _ _ _ (by
      change upperIndex ≤ i.val-1
      omega)]
  have lower : upperIndex-i.val < 15 := by
    apply Classical.byContradiction
    intro below
    apply distinct
    change (SegmentForm.mixed leading tail).runWith ordinal.machine (.inl i) =
      (SegmentForm.mixed leading tail).runWith ordinal.machine (.inl (prev i))
    rw [SegmentForm.mixed_lowWith ordinal _ _ _ (by omega),SegmentForm.mixed_lowWith ordinal _ _ _ (by
      change 15 ≤ upperIndex-(i.val-1)
      omega)]
  exact mem_window upperIndex (min 15 upperIndex) fit i upper (by omega)

/-- The long component either has at most fifteen true changes or has a
    capped additive ramp with more than fifteen changes. -/
inductive LongAction (shortCount : Nat) (t : Nat)
  | ramp (shift : Nat)
  | changes (initial : OrdinalCode shortCount t) (entries : List (Long t × OrdinalCode shortCount t))
  deriving DecidableEq

def LongAction.run (i : Long t) : LongAction shortCount t → OrdinalCode shortCount t
  | .ramp shift => readRamp shortCount shift i
  | .changes initial entries => lookup initial entries i

private def fromSearch (late : 28 ≤ t) (f : Long t → OrdinalCode shortCount t) (search : Search f) :
    LongAction shortCount t :=
  .changes (f (zeroLong late)) search.entries

private def buildRamp (shortCount : Nat) (late : 28 ≤ t) (shift : Nat) : LongAction shortCount t :=
  if 15 < rampEnd t shift then .ramp shift
  else fromSearch late (readRamp shortCount shift) (rampSearch shortCount late shift)

private theorem fromSearch_exact (late : 28 ≤ t) (f : Long t → OrdinalCode shortCount t) (search : Search f)
    (i : Long t) : (fromSearch late f search).run i = f i :=
  search.lookup_exact (zeroLong late) rfl i

private def compileLong (ordinal : OrdinalAdvance shortCount t) : SegmentForm → LongAction shortCount t
  | .live shift => buildRamp shortCount ordinal.late shift
  | .mixed leading tail => fromSearch ordinal.late (evaluate ordinal (.mixed leading tail))
      (mixedSearch ordinal leading tail)

private theorem compileLong_exact (ordinal : OrdinalAdvance shortCount t) (form : SegmentForm) (i : Long t) :
    (compileLong ordinal form).run i = evaluate ordinal form i := by
  cases form with
  | live shift =>
    simp only [compileLong,buildRamp]
    have exactRamp : readRamp shortCount shift i = evaluate ordinal (.live shift) i :=
      (SegmentForm.live_longWith ordinal i shift).symm
    split
    · exact exactRamp
    · exact (fromSearch_exact ..).trans exactRamp
  | mixed leading tail => exact fromSearch_exact ..

private theorem rampSearch_length (shortCount : Nat) (late : 28 ≤ t) (shift : Nat) :
    (rampSearch shortCount late shift).points.length = rampEnd t shift := by
  simp only [rampSearch,window,List.length_ofFn]

private theorem ramp_entries_length (shortCount : Nat) (late : 28 ≤ t) (shift : Nat) :
    (rampSearch shortCount late shift).entries.length = rampEnd t shift := by
  let search := rampSearch shortCount late shift
  suffices all : search.support = search.points by
    simp only [search,Search.entries_eq_map,List.length_map,all,rampSearch_length]
  apply List.filter_eq_self.mpr
  intro i existsIn
  unfold search rampSearch window at existsIn
  obtain ⟨j,equal⟩ := List.mem_ofFn.mp existsIn
  have eq := congrArg (fun q : Long t => q.val) equal
  have := j.isLt
  change rampEnd t shift-j.val = i.val at eq
  exact (ramp_changed shortCount late shift i).mpr (by omega)

private theorem fromSearch_eq (late : 28 ≤ t) (f g : Long t → OrdinalCode shortCount t)
    (a : Search f) (b : Search g) (same : ∀ i, f i = g i) :
    fromSearch late f a = fromSearch late g b := by
  unfold fromSearch
  rw [same (zeroLong late),a.entries_eq b same]

/-- A normal long component carries a wide ramp or exactly the true change points
    of a function that has a short certified search list. -/
inductive LongAction.Normal (late : 28 ≤ t) : LongAction shortCount t → Prop
  | ramp (shift : Nat) (wide : 15 < rampEnd t shift) : Normal late (.ramp shift)
  | sparse {f : Long t → OrdinalCode shortCount t} (search : Search f) (bound : search.points.length ≤ 15) :
    Normal late (fromSearch late f search)

private theorem buildRamp_normal (shortCount : Nat) (late : 28 ≤ t) (shift : Nat) :
    (buildRamp shortCount late shift).Normal late := by
  unfold buildRamp
  split
  · exact .ramp _ (by assumption)
  · apply LongAction.Normal.sparse
    rw [rampSearch_length]
    omega

private theorem buildRamp_exact (shortCount : Nat) (late : 28 ≤ t) (shift : Nat) (i : Long t) :
    (buildRamp shortCount late shift).run i = readRamp shortCount shift i := by
  unfold buildRamp
  split
  · rfl
  · exact fromSearch_exact ..

private theorem compileLong_normal (ordinal : OrdinalAdvance shortCount t) (form : SegmentForm) :
    (compileLong ordinal form).Normal ordinal.late := by
  cases form with
  | live shift => exact buildRamp_normal ..
  | mixed leading tail =>
    apply LongAction.Normal.sparse
    simp only [mixedSearch,window,List.length_ofFn,Nat.min_le_left]

private theorem wide_ne_sparse (shortCount : Nat) (late : 28 ≤ t) (shift : Nat)
    (wide : 15 < rampEnd t shift) (f : Long t → OrdinalCode shortCount t) (search : Search f)
    (bound : search.points.length ≤ 15) (same : ∀ i, readRamp shortCount shift i = f i) : False := by
  have eq := congrArg List.length ((rampSearch shortCount late shift).entries_eq search same)
  rw [ramp_entries_length] at eq
  change rampEnd t shift = search.entries.length at eq
  have kept := search.support_length_le
  simp only [Search.entries_eq_map,List.length_map] at eq
  omega

theorem LongAction.normal_ext (late : 28 ≤ t) {a b : LongAction shortCount t}
    (na : a.Normal late) (nb : b.Normal late)
    (same : ∀ i, a.run i = b.run i) : a = b := by
  cases na with
  | ramp x wideX =>
    cases nb with
    | ramp y wideY =>
      have bottom : readRamp shortCount x (zeroLong late) = readRamp shortCount y (zeroLong late) := same _
      have values := congrArg Fin.val (Sum.inl.inj bottom)
      change min (2*t-7) (0+x) = min (2*t-7) (0+y) at values
      unfold rampEnd at wideX wideY
      exact congrArg LongAction.ramp (by omega)
    | sparse search bound =>
      exact False.elim (wide_ne_sparse shortCount late x wideX _ search bound
        (fun i => (same i).trans (fromSearch_exact ..)))
  | sparse search bound =>
    cases nb with
    | ramp y wideY =>
      exact False.elim (wide_ne_sparse shortCount late y wideY _ search bound
        (fun i => (same i).symm.trans (fromSearch_exact ..)))
    | sparse other otherBound =>
      exact fromSearch_eq late _ _ search other (fun i =>
        (fromSearch_exact ..).symm.trans ((same i).trans (fromSearch_exact ..)))

/-- A shareable key built independently for each input. Every short history
    uses the same fixed order, and the long component is canonical. -/
structure Key (shortCount : Nat) (t : Nat) where
  short : Vector (OrdinalCode shortCount t) (shortCount)
  long : LongAction shortCount t
  deriving DecidableEq

def Key.run (key : Key shortCount t) : OrdinalCode shortCount t → OrdinalCode shortCount t
  | .inl i => key.long.run i
  | .inr i => key.short[i.val]

def compile (ordinal : OrdinalAdvance shortCount t) (form : SegmentForm) : Key shortCount t :=
  ⟨Vector.ofFn (fun i => form.runWith ordinal.machine (.inr i)),compileLong ordinal form⟩

theorem compile_normal (ordinal : OrdinalAdvance shortCount t) (form : SegmentForm) :
    (compile ordinal form).long.Normal ordinal.late :=
  compileLong_normal ordinal form

theorem compile_exact (ordinal : OrdinalAdvance shortCount t) (form : SegmentForm)
    (code : OrdinalCode shortCount t) : (compile ordinal form).run code = form.runWith ordinal.machine code := by
  cases code with
  | inl i => exact compileLong_exact ordinal form i
  | inr i => simp only [compile,Key.run,Vector.getElem_ofFn]

theorem Key.normal_ext (late : 28 ≤ t) {a b : Key shortCount t}
    (na : a.long.Normal late) (nb : b.long.Normal late) (same : ∀ i, a.run i = b.run i) : a = b := by
  have shortEq : a.short = b.short := by
    apply Vector.ext
    intro i fit
    exact same (.inr ⟨i,fit⟩)
  have longEq := LongAction.normal_ext late na nb (fun i => same (.inl i))
  cases a
  cases b
  congr

theorem compile_eq_iff (ordinal : OrdinalAdvance shortCount t) (a b : SegmentForm) :
    compile ordinal a = compile ordinal b ↔ ∀ i, a.runWith ordinal.machine i = b.runWith ordinal.machine i := by
  constructor
  · intro same i
    rw [← compile_exact ordinal a i,← compile_exact ordinal b i,same]
  · intro same
    apply Key.normal_ext ordinal.late (compileLong_normal ordinal a) (compileLong_normal ordinal b)
    intro i
    simp only [compile_exact,same]

/-- The last breakpoint stored in a sparse long component. -/
def LongAction.sparseLast : LongAction s t → Option Nat
  | .ramp _ => none
  | .changes _ entries => entries.head?.map (fun e => e.1.val)

theorem compile_mixed_sparseLast (ordinal : OrdinalAdvance s t) (leading : Nat)
    (tail : List FrontStream.Block) {f : Long t → OrdinalCode s t} (search : Search f)
    (same : ∀ i, (SegmentForm.mixed leading tail).runWith ordinal.machine (.inl i) = f i) :
    (compile ordinal (.mixed leading tail)).long.sparseLast =
      search.entries.head?.map (fun e => e.1.val) := by
  change (mixedSearch ordinal leading tail).entries.head?.map _ = _
  rw [Search.entries_eq _ search same]

theorem compile_mixed_anchor_bounds (ordinal : OrdinalAdvance s t) (leading : Nat)
    (tail : List FrontStream.Block) (position : Nat)
    (anchor : (compile ordinal (.mixed leading tail)).long.sparseLast = some position) :
    0 < position ∧ position ≤ SegmentForm.center t leading ∧
      SegmentForm.center t leading-position < 15 := by
  let search := mixedSearch ordinal leading tail
  change search.entries.head?.map (fun e => e.1.val) = some position at anchor
  rw [Search.entries_eq_map,List.head?_map,Option.map_map] at anchor
  cases first : search.support.head? with
  | none => simp [first] at anchor
  | some i =>
    have value : i.val = position := by simpa only [first,Option.map,Function.comp_apply,Option.some.injEq] using anchor
    obtain ⟨rest,head⟩ := List.head?_eq_some_iff.mp first
    have mem : i ∈ search.support := by simp [head]
    have point := (List.mem_filter.mp mem).1
    have fit : SegmentForm.center t leading < 2*t-6 := by
      have := ordinal.late
      unfold SegmentForm.center
      omega
    change i ∈ ChangePoints.window (SegmentForm.center t leading)
      (min 15 (SegmentForm.center t leading)) fit at point
    obtain ⟨j,eq⟩ := List.mem_ofFn.mp point
    have := j.isLt
    have posEq : SegmentForm.center t leading-j.val = position :=
      (congrArg Fin.val eq).trans value
    omega

/-- Expose natural-number change positions for comparisons across
    representations. The sparse encoding remains injective. -/
def Key.sparseDescriptor (key : Key s t) :
    Option ((OrdinalCode s t) × List (Nat × OrdinalCode s t) × Vector (OrdinalCode s t) s) :=
  match key.long with
  | .ramp _ => none
  | .changes first entries => some (first,entries.map (fun e => (e.1.val,e.2)),key.short)

theorem Key.sparseDescriptor_inj {a b : Key s t} (present : a.sparseDescriptor.isSome = true)
    (same : a.sparseDescriptor = b.sparseDescriptor) : a = b := by
  obtain ⟨aShort,aLong⟩ := a
  obtain ⟨bShort,bLong⟩ := b
  cases aLong with
  | ramp _ => contradiction
  | changes aFirst aEntries =>
    cases bLong with
    | ramp _ => contradiction
    | changes bFirst bEntries =>
      simp only [Key.sparseDescriptor,Option.some.injEq,Prod.mk.injEq] at same
      obtain ⟨first,entries,short⟩ := same
      let project (e : Long t × OrdinalCode s t) : Nat × OrdinalCode s t := (e.1.val,e.2)
      have injective (a b : Long t × OrdinalCode s t) (h : project a = project b) : a = b :=
        Prod.ext (Fin.ext (congrArg Prod.fst h)) (congrArg (fun p : Nat × OrdinalCode s t => p.2) h)
      have eq : aEntries = bEntries := (List.map_inj_right injective).mp entries
      rw [first,eq,short]

theorem compile_mixed_descriptor (ordinal : OrdinalAdvance s t) (leading : Nat)
    (tail : List FrontStream.Block) {f : Long t → OrdinalCode s t} (search : Search f)
    (same : ∀ i, (SegmentForm.mixed leading tail).runWith ordinal.machine (.inl i) = f i) :
    (compile ordinal (.mixed leading tail)).sparseDescriptor = some (f (zeroLong ordinal.late),
      search.entries.map (fun e => (e.1.val,e.2)),(compile ordinal (.mixed leading tail)).short) := by
  have eq := fromSearch_eq ordinal.late _ _ (mixedSearch ordinal leading tail) search same
  change (compile ordinal (.mixed leading tail)).long =
    .changes (f (zeroLong ordinal.late)) search.entries at eq
  unfold Key.sparseDescriptor
  rw [eq]

/-- The canonical key of the constant function with the given output. -/
def uniform (shortCount : Nat) (output : OrdinalCode shortCount t) : Key shortCount t :=
  ⟨Vector.replicate shortCount output,.changes output []⟩

theorem uniform_run (output : OrdinalCode s t) (input : OrdinalCode s t) :
    (uniform s output).run input = output := by
  cases input <;> simp only [uniform,Key.run,LongAction.run,lookup,Vector.getElem_replicate]

theorem compile_uniform_iff (ordinal : OrdinalAdvance s t) (form : SegmentForm)
    (output : OrdinalCode s t) :
    compile ordinal form = uniform s output ↔ ∀ code, (compile ordinal form).run code = output := by
  constructor
  · intro eq code
    rw [eq,uniform_run]
  · intro same
    let f : Long t → OrdinalCode s t := fun _ => output
    let search : Search f := ⟨[],List.Pairwise.nil,by
      intro i changeAt
      simp [changed,f] at changeAt⟩
    have normal : (uniform s output).long.Normal ordinal.late := by
      change (fromSearch ordinal.late f search).Normal ordinal.late
      exact .sparse search (by change 0 ≤ 15; decide)
    apply Key.normal_ext ordinal.late (compileLong_normal ordinal form) normal
    intro code
    rw [uniform_run,same]

def compileSummary (ordinal : OrdinalAdvance shortCount t) (input : Summary) : Key shortCount t :=
  compile ordinal (SegmentForm.ofSummary input)

theorem compileSummary_exact (ordinal : OrdinalAdvance shortCount t) (input : Summary)
    (code : OrdinalCode shortCount t) : (compileSummary ordinal input).run code = ordinal.machine.applySummary input code :=
  (compile_exact ..).trans (SegmentForm.ofSummary_runWith ..)

theorem compileSummary_eq_iff (ordinal : OrdinalAdvance shortCount t) (a b : Summary) :
    compileSummary ordinal a = compileSummary ordinal b ↔
      ∀ i, ordinal.machine.applySummary a i = ordinal.machine.applySummary b i := by
  simp only [compileSummary,compile_eq_iff,SegmentForm.ofSummary_runWith]

private theorem sparse_bounds (late : 28 ≤ t) {initial : OrdinalCode shortCount t} {entries}
    (form : (LongAction.changes initial entries).Normal late) :
    Descending (entries.map Prod.fst) ∧ entries.length ≤ 15 := by
  cases form with
  | sparse search bound =>
    constructor
    · simpa only [Search.entries_eq_map,List.map_map,Function.comp_def,List.map_id'] using search.support_sorted
    · simp only [Search.entries_eq_map,List.length_map]
      exact Nat.le_trans search.support_length_le bound

theorem LongAction.entries_le (late : 28 ≤ t) {initial : OrdinalCode shortCount t} {entries}
    (form : (LongAction.changes initial entries).Normal late) : entries.length ≤ 15 :=
  (sparse_bounds late form).2

private def afterSparse (key : Key shortCount t) (initial : OrdinalCode shortCount t)
    (entries : List (Long t × OrdinalCode shortCount t)) (sorted : Descending (entries.map Prod.fst)) :
    Search (fun i => key.run (lookup initial entries i)) := by
  refine ⟨entries.map Prod.fst,sorted,fun i hit => ?_⟩
  by_cases listed : i ∈ entries.map Prod.fst
  · exact listed
  · have unchanged : lookup initial entries i = lookup initial entries (prev i) := by
      apply lookup_congr
      intro p used
      have apart : p.val ≠ i.val := fun same => listed ((Fin.ext same).subst used)
      change (p.val ≤ i.val) ↔ (p.val ≤ i.val-1)
      omega
    simp [changed,unchanged] at hit

private def translatePoint (shift : Nat) (p : Long t) : Option (Long t) :=
  if shift < p.val then some ⟨p.val-shift,by have := p.isLt; omega⟩ else none

private theorem translatePoint_sorted (shift : Nat) (points : List (Long t)) (sorted : Descending points) :
    Descending (points.filterMap (translatePoint shift)) := by
  apply List.Pairwise.filterMap (translatePoint shift) _ sorted
  intro a b order u first v second
  have value (x y : Long t) (hit : y ∈ translatePoint shift x) :
      shift < x.val ∧ y.val = x.val-shift := by
    by_cases before : shift < x.val
    · simp only [Option.mem_def,translatePoint,if_pos before,Option.some.injEq] at hit
      subst y
      exact ⟨before,rfl⟩
    · simp [translatePoint,before] at hit
  obtain ⟨alo,au⟩ := value a u first
  obtain ⟨blo,bv⟩ := value b v second
  omega

private def afterRamp (shift : Nat) (initial : OrdinalCode shortCount t)
    (entries : List (Long t × OrdinalCode shortCount t)) (sorted : Descending (entries.map Prod.fst)) :
    Search (fun i => lookup initial entries (longIndex i shift)) := by
  let points := entries.map Prod.fst
  let shifted := points.filterMap (translatePoint shift)
  refine ⟨shifted,translatePoint_sorted shift points sorted,fun i hit => ?_⟩
  by_cases listed : i ∈ shifted
  · exact listed
  · have nonzero : i.val ≠ 0 := by
      intro zero
      simp [changed,zero] at hit
    have unchanged : lookup initial entries (longIndex i shift) =
        lookup initial entries (longIndex (prev i) shift) := by
      apply lookup_congr
      intro p used
      have bound := p.isLt
      change (p.val ≤ min (2*t-7) (i.val+shift)) ↔
        p.val ≤ min (2*t-7) (i.val-1+shift)
      suffices apart : p.val ≠ i.val+shift by omega
      intro eq
      have beyond : shift < p.val := by omega
      have translated : translatePoint shift p = some i := by
        simp only [translatePoint,if_pos beyond,Option.some.injEq]
        apply Fin.ext
        change p.val-shift = i.val
        omega
      exact listed (List.mem_filterMap.mpr ⟨p,used,translated⟩)
    simp [changed,unchanged] at hit

/-- A comparison key with the erased invariants needed for composition. -/
structure Certified (shortCount : Nat) (t : Nat) (late : 28 ≤ t) where
  key : Key shortCount t
  normal : key.long.Normal late

def Certified.ofSummary (ordinal : OrdinalAdvance shortCount t) (input : Summary) :
    Certified shortCount t ordinal.late :=
  ⟨compileSummary ordinal input,compileLong_normal ordinal _⟩

private def composeLong (late : 28 ≤ t) (a b : LongAction shortCount t)
    (short : Vector (OrdinalCode shortCount t) (shortCount))
    (na : a.Normal late) (nb : b.Normal late) : {result : LongAction shortCount t // result.Normal late} := by
  cases a with
  | changes initial entries =>
    let bounds := sparse_bounds late na
    let search := afterSparse ⟨short,b⟩ initial entries bounds.1
    exact ⟨fromSearch late _ search,.sparse search (by simpa [search,afterSparse] using bounds.2)⟩
  | ramp shift =>
    cases b with
    | ramp next => exact ⟨buildRamp shortCount late (shift+next),buildRamp_normal ..⟩
    | changes initial entries =>
      let bounds := sparse_bounds late nb
      let search := afterRamp shift initial entries bounds.1
      have limit : search.points.length ≤ 15 := by
        have kept := List.length_filterMap_le (translatePoint shift) (entries.map Prod.fst)
        rw [List.length_map] at kept
        exact Nat.le_trans kept bounds.2
      exact ⟨fromSearch late _ search,.sparse search limit⟩

private theorem composeLong_exact (late : 28 ≤ t) (a : LongAction shortCount t) (b : Key shortCount t)
    (na : a.Normal late) (nb : b.long.Normal late) (i : Long t) :
    (composeLong late a b.long b.short na nb).val.run i = b.run (a.run i) := by
  cases a with
  | changes initial entries =>
    exact fromSearch_exact late _ (afterSparse b initial entries (sparse_bounds late na).1) i
  | ramp shift =>
    cases b with
    | mk short long =>
      cases long with
      | changes initial entries =>
        exact fromSearch_exact late _ (afterRamp shift initial entries (sparse_bounds late nb).1) i
      | ramp next =>
        change (buildRamp shortCount late (shift+next)).run i = .inl (longIndex (longIndex i shift) next)
        rw [buildRamp_exact,readRamp]
        apply congrArg Sum.inl
        apply Fin.ext
        change min (2*t-7) (i.val+(shift+next)) =
          min (2*t-7) (min (2*t-7) (i.val+shift)+next)
        omega

/-- Compose two prepared actions directly. The right action receives the
    result of the left action. -/
def Certified.thenDo (a b : Certified shortCount t late) : Certified shortCount t late :=
  let long := composeLong late a.key.long b.key.long b.key.short a.normal b.normal
  ⟨⟨Vector.ofFn (fun i => b.key.run (a.key.run (.inr i))),long.val⟩,long.property⟩

theorem Certified.thenDo_exact (a b : Certified shortCount t late) (code : OrdinalCode shortCount t) :
    (a.thenDo b).key.run code = b.key.run (a.key.run code) := by
  cases code with
  | inl i => exact composeLong_exact late a.key.long b.key a.normal b.normal i
  | inr i => simp only [Certified.thenDo,Key.run,Vector.getElem_ofFn]

theorem Certified.extensional {a b : Certified shortCount t late} (same : ∀ i, a.key.run i = b.key.run i) :
    a = b := by
  have eq := Key.normal_ext late a.normal b.normal same
  cases a
  cases b
  cases eq
  rfl

theorem Certified.thenDo_assoc (a b c : Certified shortCount t late) :
    (a.thenDo b).thenDo c = a.thenDo (b.thenDo c) := by
  apply Certified.extensional
  simp only [Certified.thenDo_exact,implies_true]

theorem Certified.ofSummary_append (ordinal : OrdinalAdvance shortCount t) (a b : Summary) :
    ofSummary ordinal (Segment.append 8 a b) =
      (ofSummary ordinal a).thenDo (ofSummary ordinal b) := by
  apply Certified.extensional
  simp only [thenDo_exact,ofSummary,compileSummary_exact,Segment.GuardedAdvance.applySummary_append,implies_true]

end OrdinalAction

namespace ActionNormal

abbrev Long := OrdinalAction.Long
abbrev Short (high : Bool) (t : Nat) := Fin (6+correction high (phaseOf t))

abbrev LongAction (high : Bool) (t : Nat) := OrdinalAction.LongAction (6+correction high (phaseOf t)) t
abbrev Key (high : Bool) (t : Nat) := OrdinalAction.Key (6+correction high (phaseOf t)) t
abbrev Certified (high : Bool) (t : Nat) (late : 28 ≤ t) :=
  OrdinalAction.Certified (6+correction high (phaseOf t)) t late

namespace LongAction
export OrdinalAction.LongAction (ramp changes normal_ext entries_le)

abbrev run (i : Long t) (action : LongAction high t) := OrdinalAction.LongAction.run i action

abbrev Normal (late : 28 ≤ t) (action : LongAction high t) := OrdinalAction.LongAction.Normal late action
end LongAction

namespace Key
export OrdinalAction.Key (normal_ext)

abbrev run (key : Key high t) := OrdinalAction.Key.run key
end Key

namespace Certified
export OrdinalAction.Certified (thenDo_exact extensional thenDo_assoc)

abbrev thenDo (a b : Certified high t late) := OrdinalAction.Certified.thenDo a b
end Certified

def compile (program : BlockProgram high t) (late : 28 ≤ t) (form : SegmentForm) : Key high t :=
  OrdinalAction.compile (fiveOrdinal program late) form

theorem compile_exact (program : BlockProgram high t) (late : 28 ≤ t) (form : SegmentForm)
    (code : CompactCode high t) : (compile program late form).run code = form.run program late code :=
  OrdinalAction.compile_exact (fiveOrdinal program late) form code

theorem compile_eq_iff (program : BlockProgram high t) (late : 28 ≤ t) (a b : SegmentForm) :
    compile program late a = compile program late b ↔ ∀ i, a.run program late i = b.run program late i :=
  OrdinalAction.compile_eq_iff (fiveOrdinal program late) a b

def compileSummary (program : BlockProgram high t) (late : 28 ≤ t) (input : Summary) : Key high t :=
  OrdinalAction.compileSummary (fiveOrdinal program late) input

theorem compileSummary_exact (program : BlockProgram high t) (late : 28 ≤ t) (input : Summary)
    (code : CompactCode high t) : (compileSummary program late input).run code = input.applyTo program late code :=
  OrdinalAction.compileSummary_exact (fiveOrdinal program late) input code

theorem compileSummary_eq_iff (program : BlockProgram high t) (late : 28 ≤ t) (a b : Summary) :
    compileSummary program late a = compileSummary program late b ↔
      ∀ i, a.applyTo program late i = b.applyTo program late i :=
  OrdinalAction.compileSummary_eq_iff (fiveOrdinal program late) a b

def Certified.ofSummary (program : BlockProgram high t) (late : 28 ≤ t) (input : Summary) :
    Certified high t late :=
  ⟨compileSummary program late input,(OrdinalAction.Certified.ofSummary (fiveOrdinal program late) input).normal⟩

theorem Certified.ofSummary_append (program : BlockProgram high t) (late : 28 ≤ t) (a b : Summary) :
    ofSummary program late (Segment.append 8 a b) =
      (ofSummary program late a).thenDo (ofSummary program late b) :=
  OrdinalAction.Certified.ofSummary_append (fiveOrdinal program late) a b

end ActionNormal

end CVLab.FrontFifth.History

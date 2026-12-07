import CVLab.IntervalCoverErasure

namespace CVLab.IntervalCover

variable {allowed : Nat → Nat → Prop} {price : Nat → Nat → Nat → Nat}
variable {slots start length erasedStart erasedWidth : Nat}

/-- Some plan of the same minimum price omits the specified cached leaf. -/
def Minimum.Avoids (minimum : Minimum allowed price start length) (s w : Nat) : Prop :=
  ∃ tree : IntervalCover allowed start length, tree.cost price = minimum.value ∧ tree.usesCache s w = false

theorem Minimum.avoids_of_chosen (minimum : Minimum allowed price start length)
    (absent : minimum.tree.usesCache erasedStart erasedWidth = false) : minimum.Avoids erasedStart erasedWidth :=
  ⟨minimum.tree,minimum.exactCost.symm,absent⟩

/-- Every cached leaf in this tree passes the same rejection test. -/
def Admits (tree : IntervalCover allowed start length) (reject : Nat → Nat → Bool) : Prop :=
  ∀ s w, (s,w) ∈ tree.cacheLeaves → reject s w = false

def Minimum.AvoidsWhere (minimum : Minimum allowed price start length) (reject : Nat → Nat → Bool) : Prop :=
  ∃ tree : IntervalCover allowed start length, tree.cost price = minimum.value ∧ tree.Admits reject

private theorem admits_join (left : IntervalCover allowed start l)
    (right : IntervalCover allowed (start+l) r) (reject : Nat → Nat → Bool) :
    (.join left right : IntervalCover allowed start (l+r)).Admits reject ↔
      left.Admits reject ∧ right.Admits reject := by
  simp only [Admits,cacheLeaves,List.mem_append,or_imp,forall_and]

private theorem admits_cached (positive : 0 < length) (hit : allowed start length)
    (reject : Nat → Nat → Bool) :
    (.cached positive hit : IntervalCover allowed start length).Admits reject ↔ reject start length = false := by
  simp only [Admits,cacheLeaves,List.mem_singleton,Prod.mk.injEq]
  exact ⟨fun admits => admits start length ⟨rfl,rfl⟩,fun safe _ _ ⟨rfl,rfl⟩ => safe⟩

private theorem cost_castWidth (tree : IntervalCover allowed start length) (same : length = other) :
    (same ▸ tree).cost price = tree.cost price := by cases same; rfl

private theorem admits_castWidth (tree : IntervalCover allowed start length) (same : length = other)
    (reject : Nat → Nat → Bool) : (same ▸ tree).Admits reject ↔ tree.Admits reject := by cases same; rfl

def Chart.spanMinimum (chart : Chart allowed price slots) (s w : Nat)
    (positive : 0 < w) (fits : s+w ≤ slots) : Minimum allowed price s w :=
  (by omega : (w-1)+1 = w) ▸ chart.get ⟨w-1,by omega⟩ ⟨s,by simp; omega⟩

@[simp] theorem Chart.spanMinimum_root (chart : Chart allowed price (slots+1))
    (positive : 0 < slots+1) (fits : 0+(slots+1) ≤ slots+1) :
    chart.spanMinimum 0 (slots+1) positive fits = chart.root := by
  simp [spanMinimum,Chart.root]

theorem Chart.spanMinimum_congr (chart : Chart allowed price slots)
    (field : ∀ {s w}, Minimum allowed price s w → α)
    {s w t v : Nat} (ps : 0 < w) (fs : s+w ≤ slots) (pt : 0 < v) (ft : t+v ≤ slots)
    (sameStart : s = t) (sameWidth : w = v) :
    field (chart.spanMinimum s w ps fs) = field (chart.spanMinimum t v pt ft) := by
  subst t
  subst v
  rfl

private theorem avoids_outside (minimum : Minimum allowed price start length)
    (outside : ¬ (start ≤ erasedStart ∧ erasedStart+erasedWidth ≤ start+length)) :
    minimum.Avoids erasedStart erasedWidth := by
  apply minimum.avoids_of_chosen
  apply Bool.eq_false_iff.mpr
  intro hit
  have ⟨begins,_,ends⟩ := minimum.tree.cacheLeaves_within ((minimum.tree.usesCache_iff _ _).mp hit)
  exact outside ⟨begins,ends⟩

/-- Read a certified optimum without storing a selected plan at runtime. -/
structure ValueReader (allowed : Nat → Nat → Prop) (price : Nat → Nat → Nat → Nat) (slots : Nat) where
  get : ∀ s w, 0 < w → s+w ≤ slots → MinimumValue allowed price s w

def Chart.valueReader (chart : Chart allowed price slots) : ValueReader allowed price slots :=
  ⟨fun s w p f => (chart.spanMinimum s w p f).valueCertificate⟩

def MinimumValue.AvoidsWhere (minimum : MinimumValue allowed price start length) (reject : Nat → Nat → Bool) : Prop :=
  ∃ tree : IntervalCover allowed start length, tree.cost price = minimum.value ∧ tree.Admits reject

private theorem ValueReader.get_congr (reader : ValueReader allowed price slots)
    (field : ∀ {s w}, MinimumValue allowed price s w → α)
    {s w t v : Nat} (ps : 0 < w) (fs : s+w ≤ slots) (pt : 0 < v) (ft : t+v ≤ slots)
    (sameStart : s = t) (sameWidth : w = v) :
    field (reader.get s w ps fs) = field (reader.get t v pt ft) := by
  subst t
  subst v
  rfl

private def knownPrice (reader : ValueReader allowed price slots) (s w : Nat) (positive : 0 < w)
    (fits : s+w ≤ slots) (cut : Fin (w-1)) : Nat :=
  let l := cut.val+1
  let r := w-l
  have bound := cut.isLt
  (reader.get s l (by omega) (by omega)).value +
    (reader.get (s+l) r (by omega) (by omega)).value + price s l r

def ValueReader.tiedAlternatives (reader : ValueReader allowed price slots) (available : (s w : Nat) → Decidable (allowed s w))
    (reject : Nat → Nat → Bool) (s w : Nat) (positive : 0 < w) (fits : s+w ≤ slots)
    (earlier : ∀ s' w', 0 < w' → w' < w → s ≤ s' → s'+w' ≤ slots → Bool) : Bool :=
  let old := (reader.get s w positive fits).value
  w == 1 ||
    (old == 0 && !reject s w && @decide (allowed s w) (available s w)) ||
    (List.finRange (w-1)).any (fun cut =>
      let l := cut.val+1
      let r := w-l
      have bound := cut.isLt
      knownPrice reader s w positive fits cut == old &&
        earlier s l (by omega) (by omega) (by omega) (by omega) &&
          earlier (s+l) r (by omega) (by omega) (by omega) (by omega))

theorem ValueReader.tiedAlternatives_iff (reader : ValueReader allowed price slots)
    (available : (s w : Nat) → Decidable (allowed s w)) (reject : Nat → Nat → Bool) (s w : Nat)
    (positive : 0 < w) (fits : s+w ≤ slots)
    (earlier : ∀ s' w', 0 < w' → w' < w → s ≤ s' → s'+w' ≤ slots → Bool)
    (exact : ∀ s' w' p h lo f, earlier s' w' p h lo f = true ↔ (reader.get s' w' p f).AvoidsWhere reject) :
    reader.tiedAlternatives available reject s w positive fits earlier = true ↔
      (reader.get s w positive fits).AvoidsWhere reject := by
  simp only [tiedAlternatives,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    decide_eq_true_eq,List.any_eq_true,List.finRange,List.mem_ofFn,exists_eq,true_and,exact]
  constructor
  · rintro ((one | ⟨⟨zero,other⟩,hit⟩) | ⟨cut,⟨⟨tied,left⟩,right⟩⟩)
    · subst w
      have zero := (reader.get s 1 positive fits).lowerBound (.leaf s)
      exact ⟨.leaf s,by simp only [cost] at zero ⊢; omega,by simp [Admits,cacheLeaves]⟩
    · exact ⟨.cached positive hit,zero.symm,(admits_cached positive hit reject).mpr other⟩
    · let l := cut.val+1
      let r := w-l
      have bound := cut.isLt
      have sizes : l+r = w := by dsimp [l,r]; omega
      obtain ⟨a,pa,ha⟩ := left
      obtain ⟨b,pb,hb⟩ := right
      let plan := IntervalCover.join a b
      have planPrice : plan.cost price = (reader.get s w positive fits).value := by
        change a.cost price+b.cost price+price s l r = _
        rw [pa,pb]
        exact tied
      have absent : plan.Admits reject := (admits_join a b reject).mpr ⟨ha,hb⟩
      exact ⟨sizes ▸ plan,(cost_castWidth plan sizes).trans planPrice,
        (admits_castWidth plan sizes reject).mpr absent⟩
  · rintro ⟨plan,tied,absent⟩
    have complete {n : Nat} (plan : IntervalCover allowed s n) (width : n = w)
        (tied : plan.cost price = (reader.get s w positive fits).value)
        (absent : plan.Admits reject) :
        (w = 1 ∨ ((reader.get s w positive fits).value = 0 ∧ reject s w = false) ∧ allowed s w) ∨
          ∃ cut : Fin (w-1),
            (knownPrice reader s w positive fits cut = (reader.get s w positive fits).value ∧
              (reader.get s (cut.val+1) (by omega) (by have bound := cut.isLt; omega)).AvoidsWhere reject) ∧
                (reader.get (s+(cut.val+1)) (w-(cut.val+1))
                  (by have bound := cut.isLt; omega) (by have bound := cut.isLt; omega)).AvoidsWhere reject := by
      cases plan with
      | leaf => exact .inl (.inl width.symm)
      | cached positiveLeaf hit =>
        apply Or.inl
        apply Or.inr
        have safe := (admits_cached positiveLeaf hit reject).mp absent
        exact ⟨⟨tied.symm,width ▸ safe⟩,width ▸ hit⟩
      | @join _ l r a b =>
        apply Or.inr
        have lp := a.positive
        have rp := b.positive
        let cut : Fin (w-1) := ⟨l-1,by omega⟩
        have splitL : cut.val+1 = l := by dsimp [cut]; omega
        have splitR : w-(cut.val+1) = r := by omega
        refine ⟨cut,?_⟩
        have good := (admits_join a b reject).mp absent
        have sum := tied
        change a.cost price+b.cost price+price s l r = _ at sum
        let ml := reader.get s l lp (by omega)
        let mr := reader.get (s+l) r rp (by omega)
        obtain ⟨mlTree,mlCost⟩ := ml.attained
        obtain ⟨mrTree,mrCost⟩ := mr.attained
        have low := (reader.get s w positive fits).lowerBound (width ▸ IntervalCover.join mlTree mrTree)
        have leL := ml.lowerBound a
        have leR := mr.lowerBound b
        have low' : (reader.get s w positive fits).value ≤ ml.value+mr.value+price s l r := by
          rw [cost_castWidth] at low
          simpa only [cost,mlCost,mrCost] using low
        have optL : a.cost price = ml.value := by omega
        have optR : b.cost price = mr.value := by omega
        have bound := cut.isLt
        have leftFits : s+(cut.val+1) ≤ slots := by omega
        have rightFits : (s+(cut.val+1))+(w-(cut.val+1)) ≤ slots := by omega
        have startR : s+(cut.val+1) = s+l := by omega
        have eqPrice : knownPrice reader s w positive fits cut =
            (reader.get s w positive fits).value := by
          have leftValue := reader.get_congr (fun m => m.value) (by omega) leftFits lp (by omega) rfl splitL
          have rightValue := reader.get_congr (fun m => m.value) (by omega) rightFits rp (by omega) startR splitR
          unfold knownPrice
          dsimp only
          dsimp only at leftValue rightValue
          rw [leftValue,rightValue,congr (congrArg (price s) splitL) splitR]
          change ml.value+mr.value+price s l r = _
          omega
        have leftAvoids := reader.get_congr (fun m => m.AvoidsWhere reject) (by omega) leftFits lp (by omega) rfl splitL
        have rightAvoids := reader.get_congr (fun m => m.AvoidsWhere reject) (by omega) rightFits rp (by omega) startR splitR
        exact ⟨⟨eqPrice,leftAvoids.mpr ⟨a,optL,good.1⟩⟩,rightAvoids.mpr ⟨b,optR,good.2⟩⟩
    exact complete plan rfl tied absent

def Chart.tiedAlternatives (chart : Chart allowed price slots) (available : (s w : Nat) → Decidable (allowed s w))
    (reject : Nat → Nat → Bool) (s w : Nat) (positive : 0 < w) (fits : s+w ≤ slots)
    (earlier : ∀ t v, 0 < v → v < w → s ≤ t → t+v ≤ slots → Bool) : Bool :=
  chart.valueReader.tiedAlternatives available reject s w positive fits earlier

theorem Chart.tiedAlternatives_iff (chart : Chart allowed price slots)
    (available : (s w : Nat) → Decidable (allowed s w)) (reject : Nat → Nat → Bool) (s w : Nat)
    (positive : 0 < w) (fits : s+w ≤ slots)
    (earlier : ∀ t v, 0 < v → v < w → s ≤ t → t+v ≤ slots → Bool)
    (exact : ∀ t v p h lo f, earlier t v p h lo f = true ↔ (chart.spanMinimum t v p f).AvoidsWhere reject) :
    chart.tiedAlternatives available reject s w positive fits earlier = true ↔
      (chart.spanMinimum s w positive fits).AvoidsWhere reject :=
  chart.valueReader.tiedAlternatives_iff available reject s w positive fits earlier exact

private def rejectOne (x y s w : Nat) : Bool := (s,w) == (x,y)

private theorem avoidsWhere_one (minimum : Minimum allowed price start length) (x y : Nat) :
    minimum.AvoidsWhere (rejectOne x y) ↔ minimum.Avoids x y := by
  have one (tree : IntervalCover allowed start length) :
      tree.Admits (rejectOne x y) ↔ tree.usesCache x y = false := by
    constructor
    · intro every
      apply Bool.eq_false_iff.mpr
      intro hit
      have impossible := every x y ((tree.usesCache_iff _ _).mp hit)
      simp [rejectOne] at impossible
    · intro safe a b member
      apply Bool.eq_false_iff.mpr
      intro hit
      have same : (a,b) = (x,y) := beq_iff_eq.mp hit
      rw [same] at member
      exact (Bool.eq_false_iff.mp safe) ((tree.usesCache_iff _ _).mpr member)
  simp only [Minimum.AvoidsWhere,Minimum.Avoids,one]

private def firstStart (x y w : Nat) : Nat := x+y-w

private def starts (slots x y w : Nat) : Nat :=
  min (x+1) (slots+1-w) - firstStart x y w

private theorem span_fits (i : Fin (starts slots x y w)) :
    firstStart x y w+i.val+w ≤ slots := by
  have room := i.isLt
  unfold starts at room
  have hi := Nat.min_le_right (x+1) (slots+1-w)
  omega

private def readRow (row : Array Bool) (x y s w : Nat) : Bool :=
  if s ≤ x ∧ x+y ≤ s+w then row[s-firstStart x y w]?.getD true else true

private structure Prefix (chart : Chart allowed price slots) (x y filled : Nat) where
  rows : Vector (Array Bool) filled
  cells : Nat
  exact : ∀ (d : Fin filled) s (fits : s+(d.val+1) ≤ slots),
    readRow (rows.get d) x y s (d.val+1) = true ↔ (chart.spanMinimum s (d.val+1) (by omega) fits).Avoids x y

private def Prefix.empty (chart : Chart allowed price slots) (x y : Nat) : Prefix chart x y 0 :=
  ⟨#v[],0,fun d => d.elim0⟩

private def Prefix.read {chart : Chart allowed price slots} (state : Prefix chart x y filled)
    (s w : Nat) (positive : 0 < w) (smaller : w ≤ filled) : Bool :=
  readRow (state.rows.get ⟨w-1,by omega⟩) x y s w

private theorem Prefix.read_iff {chart : Chart allowed price slots} (state : Prefix chart x y filled)
    (s w : Nat) (positive : 0 < w) (smaller : w ≤ filled) (fits : s+w ≤ slots) :
    state.read s w positive smaller = true ↔ (chart.spanMinimum s w positive fits).Avoids x y := by
  let d : Fin filled := ⟨w-1,by omega⟩
  have width : d.val+1 = w := by dsimp [d]; omega
  have prior := state.exact d s (by omega)
  have same := chart.spanMinimum_congr (fun m => m.Avoids x y) (by omega) (by omega) positive fits rfl width
  change readRow (state.rows.get d) x y s w = true ↔ _
  dsimp only at same
  rw [← same]
  simpa only [width] using prior

private def Prefix.push {chart : Chart allowed price slots} (state : Prefix chart x y filled)
    (available : (s w : Nat) → Decidable (allowed s w)) : Prefix chart x y (filled+1) :=
  let choose (i : Fin (starts slots x y (filled+1))) :=
    chart.tiedAlternatives available (rejectOne x y) (firstStart x y (filled+1)+i.val) (filled+1)
      (by omega) (span_fits i) (fun s w positive below _ _ => state.read s w positive (by omega))
  let row := Array.ofFn choose
  ⟨state.rows.push row,state.cells+row.size,fun d s fits => by
    by_cases previous : d.val < filled
    · change readRow (state.rows.push row)[d.val] x y s (d.val+1) = true ↔ _
      rw [Vector.getElem_push_lt previous]
      exact state.exact ⟨d.val,previous⟩ s fits
    · have latest : d = ⟨filled,Nat.lt_succ_self filled⟩ := Fin.ext (by
        change d.val = filled
        have bound := d.isLt
        omega)
      subst d
      change readRow (state.rows.push row)[filled] x y s (filled+1) = true ↔ _
      rw [Vector.getElem_push_eq]
      by_cases contains : s ≤ x ∧ x+y ≤ s+(filled+1)
      · have first : firstStart x y (filled+1) ≤ s := by unfold firstStart; omega
        have inRow : s-firstStart x y (filled+1) < starts slots x y (filled+1) := by
          unfold starts
          omega
        have offset : firstStart x y (filled+1)+(s-firstStart x y (filled+1)) = s := by omega
        simp only [readRow,contains,if_true,row,Array.getElem?_ofFn,inRow,dif_pos,Option.getD_some,choose]
        have exactAt := chart.tiedAlternatives_iff available (rejectOne x y)
          (firstStart x y (filled+1)+(s-firstStart x y (filled+1))) (filled+1)
          (by omega) (span_fits ⟨_,inRow⟩) _
          (fun s w p h _ f => (state.read_iff s w p (by omega) f).trans (avoidsWhere_one _ x y).symm)
        have same := chart.spanMinimum_congr (fun m => m.Avoids x y) (by omega) (span_fits ⟨_,inRow⟩)
          (by omega) fits offset rfl
        dsimp only at same
        rw [← same]
        exact exactAt.trans (avoidsWhere_one _ x y)
      · have safe := avoids_outside (chart.spanMinimum s (filled+1) (by omega) fits) contains
        simp [readRow,contains,safe]⟩

private def Prefix.finish {chart : Chart allowed price slots}
    (available : (s w : Nat) → Decidable (allowed s w))
    (state : Prefix chart x y filled) :
    (remaining : Nat) → filled+remaining = slots → Prefix chart x y slots
  | 0, done => (by omega : filled = slots) ▸ state
  | n+1, done => finish available (state.push available) n (by omega)
termination_by remaining => remaining

structure ErasureCheck (minimum : Minimum allowed price start length) (s w : Nat) where
  avoids : Bool
  chosenAvoids : Bool
  cells : Nat
  exact : avoids = true ↔ minimum.Avoids s w
  exactChosen : chosenAvoids = !minimum.tree.usesCache s w

/-- Test whether a minimum survives the deletion, allowing all tied splits.
Only smaller intervals containing the erased span need a memo entry. -/
def Chart.checkErasure (chart : Chart allowed price (slots+1))
    (available : (s w : Nat) → Decidable (allowed s w)) (s w : Nat) :
    ErasureCheck chart.root s w :=
  if absent : chart.root.tree.usesCache s w = false then
    ⟨true,true,0,by simp [chart.root.avoids_of_chosen absent],by simp [absent]⟩
  else
    let answers := (Prefix.empty chart s w).finish available (slots+1) (Nat.zero_add _)
    ⟨answers.read 0 (slots+1) (by omega) (by omega),false,answers.cells,
      by simpa only [Chart.spanMinimum_root] using answers.read_iff 0 (slots+1) (by omega) (by omega) (by omega),
      by cases used : chart.root.tree.usesCache s w <;> simp_all⟩

theorem ErasureCheck.avoids_iff_value_eq {after : Nat → Nat → Prop}
    {minimum : Minimum allowed price start length} (checked : ErasureCheck minimum erasedStart erasedWidth)
    (computed : Minimum after price start length) (erases : Erases allowed after erasedStart erasedWidth) :
    checked.avoids = true ↔ computed.value = minimum.value :=
  checked.exact.trans (minimum.value_eq_afterErase_iff computed erases).symm

def ErasureCheck.retainedValue {after : Nat → Nat → Prop}
    {minimum : Minimum allowed price start length} (checked : ErasureCheck minimum erasedStart erasedWidth)
    (hit : checked.avoids = true) (erases : Erases allowed after erasedStart erasedWidth) :
    MinimumValue after price start length :=
  ⟨minimum.value,by
    obtain ⟨tree,same,absent⟩ := checked.exact.mp hit
    let accepts := (erasure_compatible_iff tree erases).mpr absent
    exact ⟨tree.mapCaches accepts,(mapCaches_cost tree accepts price).trans same⟩,
    minimum.lowerBound_afterErase erases⟩

structure ErasureWork where
  chosenReused : Bool
  checkedCells : Nat
  rebuilt : Bool
  repairedCells : Nat := 0
  splitPrices : Nat := 0
  deriving Repr

/-- Return the exact new value, rebuilding only after a proved strict increase. -/
def Chart.valueAfterCheckingErasure {after : Nat → Nat → Prop} (chart : Chart allowed price (slots+1))
    (available : (s w : Nat) → Decidable (allowed s w)) (s w : Nat)
    (erases : Erases allowed after s w) (fallback : Unit → Minimum after price 0 (slots+1)) :
    MinimumValue after price 0 (slots+1) × ErasureWork :=
  let checked := chart.checkErasure available s w
  if hit : checked.avoids = true then
    (checked.retainedValue hit erases,{chosenReused := checked.chosenAvoids,checkedCells := checked.cells,rebuilt := false})
  else ((fallback ()).valueCertificate,{chosenReused := checked.chosenAvoids,checkedCells := checked.cells,rebuilt := true})

@[simp] theorem Chart.valueAfterCheckingErasure_chosen {after : Nat → Nat → Prop}
    (chart : Chart allowed price (slots+1)) (available : (s w : Nat) → Decidable (allowed s w))
    (s w : Nat) (erases : Erases allowed after s w) (fallback : Unit → Minimum after price 0 (slots+1)) :
    (chart.valueAfterCheckingErasure available s w erases fallback).2.chosenReused =
      !chart.root.tree.usesCache s w := by
  unfold valueAfterCheckingErasure
  dsimp only
  split <;> exact (chart.checkErasure available s w).exactChosen

theorem Chart.valueAfterCheckingErasure_rebuilt {after : Nat → Nat → Prop}
    (chart : Chart allowed price (slots+1)) (available : (s w : Nat) → Decidable (allowed s w))
    (s w : Nat) (erases : Erases allowed after s w) (fallback : Unit → Minimum after price 0 (slots+1)) :
    (chart.valueAfterCheckingErasure available s w erases fallback).2.rebuilt = true ↔
      chart.root.value < (fallback ()).value := by
  let checked := chart.checkErasure available s w
  have exact := checked.avoids_iff_value_eq (fallback ()) erases
  have monotone := chart.root.lowerBound_afterErase erases (fallback ()).tree
  rw [← (fallback ()).exactCost] at monotone
  by_cases hit : (chart.checkErasure available s w).avoids = true
  · have same := exact.mp hit
    simp [valueAfterCheckingErasure,hit,same]
  · have different : (fallback ()).value ≠ chart.root.value := fun same => hit (exact.mpr same)
    simp [valueAfterCheckingErasure,hit,show chart.root.value < (fallback ()).value by omega]

@[simp] theorem Chart.root_usesCache_cast {other : Nat → Nat → Nat → Nat} (same : price = other)
    (chart : Chart allowed price (slots+1)) (s w : Nat) :
    (same ▸ chart : Chart allowed other (slots+1)).root.tree.usesCache s w =
      chart.root.tree.usesCache s w := by cases same; rfl

private theorem unit_cost_without_cache (tree : IntervalCover allowed start length)
    (empty : tree.cacheLeaves = []) : tree.cost (fun _ _ _ => 1) = length-1 := by
  induction tree with
  | leaf => rfl
  | cached => simp [cacheLeaves] at empty
  | join left right ihLeft ihRight =>
    have ⟨emptyL,emptyR⟩ := List.append_eq_nil_iff.mp (show left.cacheLeaves ++ right.cacheLeaves = [] from empty)
    have positiveL := left.positive
    have positiveR := right.positive
    rw [cost,ihLeft emptyL,ihRight emptyR]
    omega

private theorem unit_bound_three (tree : IntervalCover (fun s w => w = 2 ∧ s ≤ 1) start length)
    (width : length = 3) : 1 ≤ tree.cost (fun _ _ _ => 1) := by
  cases tree with
  | leaf => omega
  | cached _ hit => omega
  | join => simp only [cost]; omega

/-- Avoidance of two names individually can require incompatible optima. -/
theorem individually_avoidable :
    ∃ minimum : Minimum (fun s w => w = 2 ∧ s ≤ 1) (fun _ _ _ => 1) 0 3,
      minimum.Avoids 0 2 ∧ minimum.Avoids 1 2 ∧
        ∀ tree : IntervalCover (fun s w => w = 2 ∧ s ≤ 1) 0 3,
          tree.usesCache 0 2 = false → tree.usesCache 1 2 = false →
            minimum.value < tree.cost (fun _ _ _ => 1) := by
  let right : IntervalCover (fun s w => w = 2 ∧ s ≤ 1) 0 3 :=
    .join (.leaf 0) (.cached (start := 1) (length := 2) (by decide) ⟨rfl,by decide⟩)
  let left : IntervalCover (fun s w => w = 2 ∧ s ≤ 1) 0 3 :=
    .join (.cached (start := 0) (length := 2) (by decide) ⟨rfl,by decide⟩) (.leaf 2)
  let minimum : Minimum (fun s w => w = 2 ∧ s ≤ 1) (fun _ _ _ => 1) 0 3 :=
    ⟨⟨right,1,rfl⟩,fun tree => unit_bound_three tree rfl⟩
  refine ⟨minimum,⟨right,rfl,rfl⟩,⟨left,rfl,rfl⟩,fun tree avoidsL avoidsR => ?_⟩
  have empty : tree.cacheLeaves = [] := by
    cases listed : tree.cacheLeaves with
    | nil => rfl
    | cons head tail =>
      obtain ⟨s,w⟩ := head
      have hit : (s,w) ∈ tree.cacheLeaves := by simp [listed]
      have ⟨two,location⟩ := tree.cacheLeaves_allowed hit
      subst w
      have either : s = 0 ∨ s = 1 := by omega
      rcases either with rfl | rfl
      · simp [(tree.usesCache_iff _ _).mpr hit] at avoidsL
      · simp [(tree.usesCache_iff _ _).mpr hit] at avoidsR
  rw [unit_cost_without_cache tree empty]
  decide

end CVLab.IntervalCover

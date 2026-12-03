import CVLab.ThresholdPieceAntichain

namespace CVLab.ThresholdSeamClosure.GroupBudget.CoveredWidth

open EndpointSignatures
open IndependentChainConditionalBudget (Port Layout)
open MarkerInterface (Name)

variable {m : Nat} {widths : Fin m → Nat}

private def spanLength (a : Group widths) : Nat := a.place.coord a.gaps+1-a.place.coord 0

private def spanNames (a : Group widths) : List (Name m) :=
  (List.range (spanLength a)).map (fun k => (a.lane,a.place.coord 0+k))

private theorem span_mem (a : Group widths) (p : Name m) :
    p ∈ spanNames a ↔ p.1 = a.lane ∧ a.place.coord 0 ≤ p.2 ∧ p.2 ≤ a.place.coord a.gaps := by
  obtain ⟨i,x⟩ := p
  simp only [spanNames,List.mem_map,List.mem_range,Prod.mk.injEq,spanLength]
  constructor
  · rintro ⟨k,cap,rfl,rfl⟩
    exact ⟨rfl,by omega,by omega⟩
  · rintro ⟨rfl,lo,hi⟩
    exact ⟨x-a.place.coord 0,by omega,rfl,by omega⟩

private theorem span_inside (a : Group widths) {p : Name m} (used : p ∈ spanNames a) :
    EndpointSignatures.Range.Internal a.piece p.2 := by
  obtain ⟨_,lo,hi⟩ := (span_mem a p).mp used
  exact ⟨Nat.le_trans (a.place.inside 0 (Nat.zero_le _)).1 lo,
    Nat.lt_of_le_of_lt (Nat.succ_le_succ hi) (a.place.inside a.gaps (Nat.le_refl _)).2⟩

private def readNames (outer : List (Port widths)) : List (Name m) := (outer.map portName).eraseDups

private theorem read_mem (outer : List (Port widths)) (p : Name m) :
    p ∈ readNames outer ↔ ∃ q ∈ outer, portName q = p := by
  simp only [readNames,List.eraseDups,eraseDupsLoop_member,List.not_mem_nil,or_false,List.mem_map]

private theorem span_list_distinct (rows : List (Group widths)) (apart : rows.Pairwise Group.Separate) :
    (rows.flatMap spanNames).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,apart.imp ?_⟩
  · intro a _
    apply List.pairwise_map.mpr
    exact List.nodup_range.imp (fun diff eq => diff (Nat.add_left_cancel (congrArg Prod.snd eq)))
  · intro a b separated p fromA q fromB same
    subst q
    have ⟨loA,hiA⟩ := span_inside a fromA
    have ⟨loB,hiB⟩ := span_inside b fromB
    rcases separated with lane | before | after
    · exact lane (((span_mem a p).mp fromA).1.symm.trans ((span_mem b p).mp fromB).1)
    · omega
    · omega

private theorem portName_eq {p q : Port widths} (eq : portName p = portName q) : p = q := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  have lane := congrArg Prod.fst eq
  change i = j at lane
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext (congrArg Prod.snd eq))

/-- Count the disjoint spans and the distinct external reads. Do not materialize any span. -/
def check (rows : List (Group widths)) (outer : List (Port widths)) : Bool :=
  (rows.map spanLength).sum + (readNames outer).length ==
    IndependentChainConditionalBudget.total widths

theorem check_exact (rows : List (Group widths)) (outer : List (Port widths))
    (apart : rows.Pairwise Group.Separate) (outside : separatedFrom rows outer) :
    check rows outer = true ↔ JointGap.Covers rows outer := by
  let layout := Layout.build widths
  let all := (List.finRange layout.size).map layout.name
  let claimed := rows.flatMap spanNames ++ readNames outer
  have separate : claimed.Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨span_list_distinct rows apart,eraseDupsLoop_distinct _ [] List.Pairwise.nil,?_⟩
    intro p left q right equal
    subst q
    obtain ⟨a,used,inside⟩ := List.mem_flatMap.mp left
    obtain ⟨port,listed,same⟩ := (read_mem outer p).mp right
    subst p
    exact outside a used port listed ((span_mem a _).mp inside).1 (span_inside a inside)
  have allDistinct : all.Nodup := by
    apply List.pairwise_map.mpr
    exact (finRange_distinct _).imp (fun diff eq => diff (layout.distinct (portName_eq eq)))
  have present (p : Port widths) : portName p ∈ all := by
    obtain ⟨i,same⟩ := layout.covers p
    exact List.mem_map.mpr ⟨i,mem_finRange i,congrArg portName same⟩
  have bounded : ∀ name ∈ claimed, name ∈ all := by
    intro p used
    rcases List.mem_append.mp used with internal | external
    · obtain ⟨a,_,contains⟩ := List.mem_flatMap.mp internal
      have lane := ((span_mem a p).mp contains).1
      have upper := (span_inside a contains).2
      have cap := a.cap
      obtain ⟨i,x⟩ := p
      change i = a.lane at lane
      subst i
      have fit : x < widths a.lane := by omega
      exact present ⟨a.lane,⟨x,fit⟩⟩
    · obtain ⟨p,_,rfl⟩ := (read_mem outer _).mp external
      exact present p
  have reads (p : Port widths) : portName p ∈ claimed ↔
      p ∈ outer ∨ ∃ a ∈ rows, p.1 = a.lane ∧ a.place.coord 0 ≤ p.2.val ∧ p.2.val ≤ a.place.coord a.gaps := by
    simp only [claimed,List.mem_append,List.mem_flatMap,span_mem,read_mem]
    constructor
    · rintro (span | ⟨q,used,same⟩)
      · exact .inr span
      · exact .inl (portName_eq same ▸ used)
    · rintro (external | span)
      · exact .inr ⟨p,external,rfl⟩
      · exact .inl span
  have count : check rows outer = true ↔ claimed.length = all.length := by
    have allCount : all.length = IndependentChainConditionalBudget.total widths := by
      simp [all,layout,Layout.build,IndependentChainConditionalBudget.joinSlots_length]
    simp [check,claimed,List.length_flatMap,spanNames,allCount]
  rw [count]
  constructor
  · intro eq p
    apply (reads p).mp
    by_cases used : portName p ∈ claimed
    · exact used
    · have short := nodup_length_of_subset claimed (all.erase (portName p)) separate
        (fun q member => (List.mem_erase_of_ne (a := q) (b := portName p) (fun h =>
          used (h ▸ member))).mpr (bounded q member))
      rw [List.length_erase_of_mem (present p)] at short
      have nonempty := List.length_pos_iff_exists_mem.mpr ⟨_,present p⟩
      omega
  · intro cover
    apply Nat.le_antisymm (nodup_length_of_subset claimed all separate bounded)
    apply nodup_length_of_subset all claimed allDistinct
    intro name used
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp used
    exact (reads (layout.port j)).mpr (cover _)

private def decideContains : (ranges : QuotaBoxSearch.Box) → (qs : List Nat) →
    Decidable (QuotaBoxSearch.Contains ranges qs)
  | [], [] => isTrue trivial
  | [], _::_ => isFalse id
  | _::_, [] => isFalse id
  | a::rest, q::qs =>
    letI := decideContains rest qs
    inferInstanceAs (Decidable (a.lo ≤ q ∧ q ≤ a.hi ∧ QuotaBoxSearch.Contains rest qs))

/-- The exact interior solver is enabled only when the endpoint count certifies coverage. -/
def solve (seams : List (Seam widths)) (items : List (FixedEnds widths)) (outer : List (Port widths))
    (qs : List Nat) : Option Nat :=
  if checked : SharedQuota.valid seams items outer then
    letI := decideContains (SharedQuota.box items) qs
    if fit : QuotaBoxSearch.Contains (SharedQuota.box items) qs then
      if check (SharedQuota.groups items qs) outer then
        some (PieceAntichain.interiorWidth seams items outer qs fit checked)
      else none
    else none
  else none

theorem solve_exact (seams : List (Seam widths)) (layout : Layout widths)
    (items : List (FixedEnds widths)) (outer : List (Port widths)) (qs : List Nat) :
    let domain := QuotaBoxSearch.Contains (SharedQuota.box items) qs
    let covers := JointGap.Covers (SharedQuota.groups items qs) outer
    match solve seams items outer qs with
    | none => ¬ (SharedQuota.valid seams items outer = true ∧ domain ∧ covers)
    | some result => SharedQuota.valid seams items outer = true ∧ domain ∧ covers ∧
        result = SharedQuota.cost seams items outer qs := by
  unfold solve
  dsimp only
  by_cases valid : SharedQuota.valid seams items outer = true
  · rw [dif_pos valid]
    by_cases fit : QuotaBoxSearch.Contains (SharedQuota.box items) qs
    · rw [dif_pos fit]
      obtain ⟨_,apart,outside⟩ := SharedQuota.safe_all seams layout items outer valid qs fit
      let coverage := check_exact (SharedQuota.groups items qs) outer apart outside
      by_cases checked : check (SharedQuota.groups items qs) outer = true
      · rw [if_pos checked]
        have covered := coverage.mp checked
        exact ⟨valid,fit,covered,PieceAntichain.interiorWidth_exact seams layout items outer qs fit valid covered⟩
      · rw [if_neg checked]
        exact fun good => checked (coverage.mpr good.2.2)
    · rw [dif_neg fit]
      exact fun good => fit good.2.1
  · rw [dif_neg valid]
    exact fun good => valid good.1

end CVLab.ThresholdSeamClosure.GroupBudget.CoveredWidth

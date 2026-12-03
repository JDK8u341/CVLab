import CVLab.ThresholdCoveredWidth

namespace CVLab.ThresholdSeamClosure.GroupBudget.CoveredWidth

open EndpointSignatures
open IndependentChainConditionalBudget (Port Layout)
open PieceAntichain (gapWeight quotas_length)
open QuotaBoxSearch (Contains)

variable {m : Nat} {widths : Fin m → Nat}

private theorem in_span (items : List (FixedEnds widths)) (qs : List Nat) (fits : Contains (SharedQuota.box items) qs)
    (p : Port widths) :
    (∃ a ∈ SharedQuota.groups items qs, p.1 = a.lane ∧ a.place.coord 0 ≤ p.2.val ∧ p.2.val ≤ a.place.coord a.gaps) ↔
    (∃ a ∈ items, p.1 = a.lane ∧ a.first ≤ p.2.val ∧ p.2.val ≤ a.last) := by
  induction items generalizing qs with
  | nil => simp [SharedQuota.groups]
  | cons a tail ih =>
    cases qs with
    | nil => exact False.elim fits
    | cons q rest =>
      have first : (a.group q).place.coord 0 = a.first := balancedCoord_first ..
      have last : (a.group q).place.coord (a.group q).gaps = a.last :=
        balancedCoord_last _ _ _ (a.gaps_pos q) (Nat.le_of_lt a.ordered)
      change (∃ b ∈ a.group q::SharedQuota.groups tail rest, p.1 = b.lane ∧ b.place.coord 0 ≤ p.2.val ∧
        p.2.val ≤ b.place.coord b.gaps) ↔ _
      simp only [List.mem_cons,exists_prop,or_and_right,exists_or,exists_eq_left,first,last,ih rest fits.2.2]
      rfl

theorem coverage_invariant (items : List (FixedEnds widths)) (outer : List (Port widths))
    (qs rs : List Nat) (fitQ : Contains (SharedQuota.box items) qs) (fitR : Contains (SharedQuota.box items) rs) :
    JointGap.Covers (SharedQuota.groups items qs) outer ↔ JointGap.Covers (SharedQuota.groups items rs) outer := by
  unfold JointGap.Covers
  simp only [in_span items qs fitQ,in_span items rs fitR]

structure Prepared (seams : List (Seam widths)) (items : List (FixedEnds widths)) (outer : List (Port widths)) where
  relation : Fin items.length → Fin items.length → Bool
  relation_exact : relation = PieceCompatibility.comparisons seams items
  admitted : SharedQuota.valid seams items outer = true
  covered : ∀ qs, Contains (SharedQuota.box items) qs → JointGap.Covers (SharedQuota.groups items qs) outer

/-- Validate fixed spans once and cache the complete conflict comparison matrix. -/
def prepare (seams : List (Seam widths)) (items : List (FixedEnds widths)) (outer : List (Port widths)) :
    Option (Prepared seams items outer) :=
  let low := QuotaBoxSearch.lows (SharedQuota.box items)
  if accepted : SharedQuota.valid seams items outer then
    if complete : check (SharedQuota.groups items low) outer then
      let compare := PieceCompatibility.comparisons seams items
      let matrix : Vector (Vector Bool items.length) items.length :=
        Vector.ofFn (fun i => Vector.ofFn (compare i))
      some ⟨fun i j => (matrix.get i).get j,by
        funext i j
        simp [matrix,compare,Vector.get],accepted,by
        have safe := (GroupBudget.check_exact ..).mp accepted
        have covers := (check_exact _ _ safe.2.1 safe.2.2).mp complete
        exact fun qs fits =>
          (coverage_invariant items outer low qs (QuotaBoxSearch.lows_in _) fits).mp covers⟩
    else none
  else none

theorem prepare_exact (seams : List (Seam widths)) (items : List (FixedEnds widths)) (outer : List (Port widths)) :
    (prepare seams items outer).isSome = true ↔ SharedQuota.valid seams items outer = true ∧
      JointGap.Covers (SharedQuota.groups items (QuotaBoxSearch.lows (SharedQuota.box items))) outer := by
  unfold prepare
  dsimp only
  by_cases valid : SharedQuota.valid seams items outer = true
  · rw [dif_pos valid]
    have safe := (GroupBudget.check_exact ..).mp valid
    have support := check_exact _ _ safe.2.1 safe.2.2
    by_cases counted : check (SharedQuota.groups items (QuotaBoxSearch.lows (SharedQuota.box items))) outer = true
    · rw [dif_pos counted]
      simp [valid,support.mp counted]
    · rw [dif_neg counted]
      simp only [Option.isSome_none,Bool.false_eq_true,valid,true_and,false_iff]
      exact fun cover => counted (support.mpr cover)
  · simp [valid]

section Trial

variable {seams : List (Seam widths)} {items : List (FixedEnds widths)} {outer : List (Port widths)}

theorem Prepared.order (p : Prepared seams items outer) : WeightedChainDecomposition.Order p.relation :=
  p.relation_exact.symm ▸ PieceAntichain.order seams items outer p.admitted

private def weightsFor (items : List (FixedEnds widths)) (qs : List Nat) (fits : Contains (SharedQuota.box items) qs) :
    Vector Nat items.length :=
  let masses : Vector Nat items.length := ⟨(items.map (fun a => a.capacity-1)).toArray,by simp⟩
  let counts : Vector Nat items.length := ⟨qs.toArray,by simpa using quotas_length items qs fits⟩
  Vector.ofFn fun i => masses.get i / counts.get i

private theorem weightsFor_exact (items : List (FixedEnds widths)) (qs : List Nat)
    (fits : Contains (SharedQuota.box items) qs) : (weightsFor items qs fits).get = gapWeight items qs fits := by
  funext i
  simp [weightsFor,gapWeight,Vector.get,List.get_eq_getElem]

structure Trial (p : Prepared seams items outer) where
  quotas : List Nat
  fits : Contains (SharedQuota.box items) quotas
  weights : Vector Nat items.length
  weights_exact : weights.get = gapWeight items quotas fits
  state : WeightedAntichain.State p.relation weights.get
  /-- An absent count means the optimum was reused without starting a flow search. -/
  searched : Option Nat
  /-- Augmentations in a trial which ran out of allowance before the cold restart. -/
  abandoned : Nat

def Prepared.start (p : Prepared seams items outer) (qs : List Nat) : Option (Trial p) :=
  letI := decideContains (SharedQuota.box items) qs
  if fits : Contains (SharedQuota.box items) qs then
    let w := weightsFor items qs fits
    let state := WeightedAntichain.start p.relation w.get p.order
    some ⟨qs,fits,w,weightsFor_exact items qs fits,state,some state.optimum.augmentations,0⟩
  else none

/-- Change quotas with an optional allowance for trying the old matching before a cold restart. -/
def Trial.update {p : Prepared seams items outer} (previous : Trial p) (qs : List Nat)
    (attempts : Option Nat := none) : Option (Trial p) :=
  letI := decideContains (SharedQuota.box items) qs
  if fits : Contains (SharedQuota.box items) qs then
    let w := weightsFor items qs fits
    if same : previous.weights = w then
      some ⟨qs,fits,w,weightsFor_exact items qs fits,same ▸ previous.state,none,0⟩
    else
      let run : WeightedAntichain.Restart p.relation w.get :=
        match attempts with
        | none => ⟨WeightedAntichain.reweight p.order previous.state w.get,0⟩
        | some limit => WeightedAntichain.reweightBounded p.order previous.state w.get limit
      some ⟨qs,fits,w,weightsFor_exact items qs fits,run.state,some run.state.optimum.augmentations,run.abandoned⟩
  else none

def Trial.width {p : Prepared seams items outer} (state : Trial p) : Nat :=
  WeightedAntichain.value state.weights.get state.state.optimum.keep

theorem Trial.width_exact {p : Prepared seams items outer} (trial : Trial p) (layout : Layout widths) :
    trial.width = SharedQuota.cost seams items outer trial.quotas := by
  rw [← PieceAntichain.interiorWidth_exact seams layout items outer trial.quotas trial.fits p.admitted
    (p.covered _ trial.fits)]
  let equivalent : WeightedAntichain.Optimum (PieceCompatibility.comparisons seams items)
      (gapWeight items trial.quotas trial.fits) :=
    p.relation_exact ▸ trial.weights_exact ▸ trial.state.optimum
  have same : trial.width = WeightedAntichain.value (gapWeight items trial.quotas trial.fits) equivalent.keep := by
    unfold Trial.width
    have eq (r : Fin items.length → Fin items.length → Bool) (w : Fin items.length → Nat)
        (rEq : r = PieceCompatibility.comparisons seams items) (wEq : w = gapWeight items trial.quotas trial.fits)
        (a : WeightedAntichain.Optimum r w) :
        WeightedAntichain.value w a.keep =
        WeightedAntichain.value (gapWeight items trial.quotas trial.fits) (rEq ▸ wEq ▸ a).keep := by
      cases rEq
      cases wEq
      rfl
    exact eq _ _ p.relation_exact trial.weights_exact trial.state.optimum
  rw [same]
  exact WeightedAntichain.Optimum.value_eq ..

theorem Prepared.start_exact (p : Prepared seams items outer) (qs : List Nat) :
    match p.start qs with
    | none => ¬ Contains (SharedQuota.box items) qs
    | some r => r.quotas = qs := by
  unfold Prepared.start
  dsimp only
  by_cases fit : Contains (SharedQuota.box items) qs
  · rw [dif_pos fit]
  · rw [dif_neg fit]
    exact fit

theorem Trial.update_exact {p : Prepared seams items outer} (old : Trial p) (qs : List Nat)
    (attempts : Option Nat := none) :
    match old.update qs attempts with
    | none => ¬ Contains (SharedQuota.box items) qs
    | some r => r.quotas = qs := by
  unfold Trial.update
  dsimp only
  by_cases fit : Contains (SharedQuota.box items) qs
  · rw [dif_pos fit]
    by_cases same : old.weights = weightsFor items qs fit
    · rw [dif_pos same]
    · rw [dif_neg same]
  · rw [dif_neg fit]
    exact fit

theorem Trial.update_reuses {p : Prepared seams items outer} (old : Trial p) (qs : List Nat)
    (fits : Contains (SharedQuota.box items) qs)
    (sameWeights : gapWeight items qs fits = gapWeight items old.quotas old.fits) (attempts : Option Nat := none) :
    ∃ next, old.update qs attempts = some next ∧ next.searched = none ∧ next.width = old.width := by
  have same : old.weights = weightsFor items qs fits := by
    apply Vector.ext
    intro i hi
    exact congrFun (old.weights_exact.trans (sameWeights.symm.trans (weightsFor_exact items qs fits).symm)) ⟨i,hi⟩
  unfold Trial.update
  dsimp only
  rw [dif_pos fits]
  rw [dif_pos same]
  refine ⟨_,rfl,rfl,?_⟩
  unfold Trial.width
  have preserve (w : Vector Nat items.length) (h : old.weights = w) :
      WeightedAntichain.value w.get (h ▸ old.state).optimum.keep = old.width := by
    cases h
    rfl
  exact preserve _ same

theorem Trial.update_work {p : Prepared seams items outer} (old : Trial p) (qs : List Nat) (attempts : Nat)
    {next fresh : Trial p} (changed : old.update qs (some attempts) = some next)
    (started : p.start qs = some fresh) :
    next.abandoned+next.searched.getD 0 ≤ attempts+fresh.searched.getD 0 := by
  have sameQuota := old.update_exact qs (some attempts)
  rw [changed] at sameQuota
  have fits : Contains (SharedQuota.box items) qs := sameQuota ▸ next.fits
  unfold Trial.update at changed
  unfold Prepared.start at started
  dsimp only at changed started
  rw [dif_pos fits] at changed started
  obtain rfl := Option.some.inj started
  by_cases same : old.weights = weightsFor items qs fits
  · rw [dif_pos same] at changed
    obtain rfl := Option.some.inj changed
    exact Nat.zero_le _
  · rw [dif_neg same] at changed
    obtain rfl := Option.some.inj changed
    exact WeightedAntichain.reweightBounded_work p.order old.state _ attempts

structure CheckedTrial (p : Prepared seams items outer) where
  trial : Trial p
  remainingBound : Nat
  repairSkipped : Bool
  rounds_le : trial.searched.getD 0 ≤ remainingBound
  reuse_exact : trial.searched = none ↔ remainingBound = 0

/-- Try an exact matching and antichain certificate before building a new residual network. -/
def Trial.updateChecked {p : Prepared seams items outer} (previous : Trial p) (qs : List Nat) :
    Option (CheckedTrial p) :=
  letI := decideContains (SharedQuota.box items) qs
  if fits : Contains (SharedQuota.box items) qs then
    let w := weightsFor items qs fits
    if same : previous.weights = w then
      some ⟨⟨qs,fits,w,weightsFor_exact items qs fits,same ▸ previous.state,none,0⟩,0,true,Nat.le_refl 0,
        ⟨fun _ => rfl,fun _ => rfl⟩⟩
    else
      let run := WeightedAntichain.reweightChecked p.order previous.state w.get
      let searched := if run.reused then none else some run.state.optimum.augmentations
      some ⟨⟨qs,fits,w,weightsFor_exact items qs fits,run.state,searched,0⟩,run.remainingBound,run.repairSkipped,by
        change searched.getD 0 ≤ run.remainingBound
        unfold searched
        split
        · exact Nat.zero_le _
        · exact run.rounds_le,by
        change searched = none ↔ run.remainingBound = 0
        rw [← run.reuse_exact]
        unfold searched
        cases run.reused <;> simp⟩
  else none

theorem Trial.updateChecked_exact {p : Prepared seams items outer} (old : Trial p) (qs : List Nat) :
    match old.updateChecked qs with
    | none => ¬ Contains (SharedQuota.box items) qs
    | some r => r.trial.quotas = qs := by
  unfold Trial.updateChecked
  dsimp only
  by_cases fit : Contains (SharedQuota.box items) qs
  · rw [dif_pos fit]
    by_cases same : old.weights = weightsFor items qs fit
    · rw [dif_pos same]
    · rw [dif_neg same]
  · rw [dif_neg fit]
    exact fit

/-- Compare a new quota vector with a target using the cached optimum as a certificate. -/
def Trial.compareTarget {p : Prepared seams items outer} (old : Trial p) (qs : List Nat) (target : Nat) :
    Option WeightedAntichain.TargetDecision :=
  letI := decideContains (SharedQuota.box items) qs
  if fits : Contains (SharedQuota.box items) qs then
    some (WeightedAntichain.compareTarget p.order old.state (weightsFor items qs fits).get target)
  else none

theorem Trial.compareTarget_exact {p : Prepared seams items outer} (old : Trial p) (layout : Layout widths)
    (qs : List Nat) (target : Nat) :
    match old.compareTarget qs target with
    | none => ¬ Contains (SharedQuota.box items) qs
    | some d => d.within = true ↔ SharedQuota.cost seams items outer qs ≤ target := by
  unfold Trial.compareTarget
  by_cases fits : Contains (SharedQuota.box items) qs
  · rw [dif_pos fits]
    let w := weightsFor items qs fits
    let state := WeightedAntichain.start p.relation w.get p.order
    let fresh : Trial p := ⟨qs,fits,w,weightsFor_exact items qs fits,state,some state.optimum.augmentations,0⟩
    rw [← fresh.width_exact layout]
    exact WeightedAntichain.compareTarget_exact p.order old.state w.get target state.optimum
  · rw [dif_neg fits]
    exact fits

/-- Shared quota search with one persistent certificate for all queried corners. -/
def Trial.searchTarget {p : Prepared seams items outer} (old : Trial p) (budget target : Nat) :
    QuotaBoxSearch.Result :=
  QuotaBoxSearch.solveByTarget (fun qs => ((old.compareTarget qs target).map (·.within)).getD false)
    budget (SharedQuota.box items)

theorem Trial.searchTarget_exact {p : Prepared seams items outer} (old : Trial p) (layout : Layout widths)
    (budget target : Nat) : QuotaBoxSearch.Correct (SharedQuota.cost seams items outer) budget target
      (SharedQuota.box items) (old.searchTarget budget target).point := by
  apply QuotaBoxSearch.solveByTarget_exact
  · intro qs fits
    have correct := old.compareTarget_exact layout qs target
    cases decision : old.compareTarget qs target with
    | none =>
      rw [decision] at correct
      exact (correct fits).elim
    | some d => simpa [decision] using correct
  · exact SharedQuota.cost_monotone seams layout items outer p.admitted
  · exact SharedQuota.cost_stable seams layout items outer p.admitted

theorem Trial.width_physical {p : Prepared seams items outer} (trial : Trial p) (layout : Layout widths)
    (source : List (Fin layout.size)) (addresses : source.map layout.port =
      (SharedQuota.groups items trial.quotas).flatMap Group.markers ++ outer)
    (rule : Rule) (rules : rule = life ∨ rule = highLife) (clock budget : Nat) :
    PhysicalSecondBatchBudget seams layout rule clock source budget ↔ trial.width ≤ budget := by
  rw [trial.width_exact layout]
  rw [← PieceAntichain.interiorWidth_exact seams layout items outer trial.quotas trial.fits p.admitted
    (p.covered _ trial.fits)]
  exact PieceAntichain.interiorWidth_physical seams layout items outer trial.quotas trial.fits p.admitted
    (p.covered _ trial.fits) source addresses rule rules clock budget

end Trial
end CVLab.ThresholdSeamClosure.GroupBudget.CoveredWidth

import CVLab.QuotaBoxSearch
import CVLab.ThresholdQuotaNormalize
import CVLab.ThresholdGroupCheck
import CVLab.MonotoneSearch

namespace CVLab.ThresholdSeamClosure.GroupBudget.SharedQuota

open EndpointSignatures
open IndependentChainConditionalBudget (Port Layout)
open QuotaNormalize (Safe)
open QuotaBoxSearch (Box Contains Le)

variable {m : Nat} {widths : Fin m → Nat}

def box (items : List (FixedEnds widths)) : Box :=
  items.map (fun s => ⟨s.capacity-1,1,s.capacity,by decide,s.capacity_pos⟩)

def groups (items : List (FixedEnds widths)) (quotas : List Nat) : List (Group widths) :=
  List.zipWith FixedEnds.group items quotas

def cost (seams : List (Seam widths)) (items : List (FixedEnds widths)) (outer : List (Port widths))
    (quotas : List Nat) : Nat :=
  compressedWidth seams (groups items quotas) outer

private theorem antitone_quotients (bs : Box) (x y : List Nat) (insideX : Contains bs x)
    (insideY : Contains bs y) (order : Le x y) :
    Le (QuotaBoxSearch.quotient bs y) (QuotaBoxSearch.quotient bs x) := by
  induction bs generalizing x y with
  | nil => trivial
  | cons row rest ih =>
    cases x with
    | nil => exact False.elim insideX
    | cons a xs =>
      cases y with
      | nil => exact False.elim insideY
      | cons b ys =>
        exact ⟨Nat.div_le_div_left order.1 (Nat.lt_of_lt_of_le row.positive insideX.1),
          ih xs ys insideX.2.2 insideY.2.2 order.2⟩

private theorem quotient_width_tail (seams : List (Seam widths)) (layout : Layout widths)
    (items : List (FixedEnds widths)) (outer : List (Port widths)) (tail : List (Group widths))
    (xs ys : List Nat) (fitsX : Contains (box items) xs) (fitsY : Contains (box items) ys)
    (order : Le (QuotaBoxSearch.quotient (box items) ys) (QuotaBoxSearch.quotient (box items) xs))
    (safe : Safe seams (groups items xs ++ tail) outer) :
    Safe seams (groups items ys ++ tail) outer ∧
      compressedWidth seams (groups items ys ++ tail) outer ≤ compressedWidth seams (groups items xs ++ tail) outer := by
  induction items generalizing xs ys tail with
  | nil => exact ⟨safe,Nat.le_refl _⟩
  | cons s rest ih =>
    cases xs with
    | nil => exact False.elim fitsX
    | cons x xs =>
      cases ys with
      | nil => exact False.elim fitsY
      | cons y ys =>
        let a := s.group y
        let outside := groups rest xs ++ tail
        change Safe seams (s.group x::outside) outer at safe
        have context := QuotaNormalize.compatible_of_safe s seams x outside outer safe
        have bound : gapSize (s.gaps y) s.capacity ≤ gapSize (s.gaps x) s.capacity := by
          have hx : 0 < x ∧ x ≤ s.capacity := ⟨fitsX.1,fitsX.2.1⟩
          have hy : 0 < y ∧ y ≤ s.capacity := ⟨fitsY.1,fitsY.2.1⟩
          rw [s.gaps_exact _ hy.1 hy.2,s.gaps_exact _ hx.1 hx.2,
            gapSize_eq_div hy.1 s.capacity_pos,gapSize_eq_div hx.1 s.capacity_pos]
          exact Nat.succ_le_succ order.1
        have headScore := s.cost_of_gap_le seams layout outside outer context x y bound
        have new : Safe seams (a::outside) outer := s.context seams outside outer context y
        have swapOld : List.Perm (a::outside) (groups rest xs ++ a::tail) := by
          simpa only [List.append_assoc,List.singleton_append,outside] using
            (List.perm_append_singleton a (groups rest xs)).symm.append_right tail
        have fromTail := ih (a::tail) xs ys fitsX.2.2 fitsY.2.2 order.2 (new.perm swapOld)
        have swapNew : List.Perm (groups rest ys ++ a::tail) (a::(groups rest ys++tail)) := by
          simpa only [List.append_assoc,List.singleton_append] using
            (List.perm_append_singleton a (groups rest ys)).append_right tail
        change Safe seams (a::(groups rest ys++tail)) outer ∧
          compressedWidth seams (a::(groups rest ys++tail)) outer ≤
            compressedWidth seams (s.group x::outside) outer
        refine ⟨fromTail.1.perm swapNew,?_⟩
        calc
          _ = compressedWidth seams (groups rest ys ++ a::tail) outer :=
            (QuotaNormalize.score_perm seams layout outer fromTail.1 swapNew).symm
          _ ≤ compressedWidth seams (groups rest xs ++ a::tail) outer := fromTail.2
          _ = compressedWidth seams (a::outside) outer :=
            (QuotaNormalize.score_perm seams layout outer new swapOld).symm
          _ ≤ _ := headScore

theorem quotient_width (seams : List (Seam widths)) (layout : Layout widths)
    (items : List (FixedEnds widths)) (outer : List (Port widths)) (xs ys : List Nat)
    (fitsX : Contains (box items) xs) (fitsY : Contains (box items) ys)
    (order : Le (QuotaBoxSearch.quotient (box items) ys) (QuotaBoxSearch.quotient (box items) xs))
    (safe : Safe seams (groups items xs) outer) :
    Safe seams (groups items ys) outer ∧ cost seams items outer ys ≤ cost seams items outer xs := by
  simpa only [List.append_nil,cost] using quotient_width_tail seams layout items outer [] xs ys fitsX fitsY order
    (by rwa [List.append_nil])

def valid (seams : List (Seam widths)) (items : List (FixedEnds widths)) (outer : List (Port widths)) : Bool :=
  check seams (groups items (QuotaBoxSearch.lows (box items))) outer

theorem safe_all (seams : List (Seam widths)) (layout : Layout widths) (items : List (FixedEnds widths))
    (outer : List (Port widths)) (good : valid seams items outer = true)
    (xs : List Nat) (fits : Contains (box items) xs) : Safe seams (groups items xs) outer := by
  let low := QuotaBoxSearch.lows (box items)
  have lowFits := QuotaBoxSearch.lows_in (box items)
  have safe : Safe seams (groups items low) outer := (check_exact ..).mp good
  have h := antitone_quotients (box items) low xs lowFits fits (QuotaBoxSearch.lower _ _ fits)
  exact (quotient_width seams layout items outer low xs lowFits fits h safe).1

private theorem same_quotients (values : List Nat) : Le values values := by
  induction values with
  | nil => trivial
  | cons x xs ih => exact ⟨Nat.le_refl _,ih⟩

theorem cost_monotone (seams : List (Seam widths)) (layout : Layout widths) (items : List (FixedEnds widths))
    (outer : List (Port widths)) (good : valid seams items outer = true) :
    QuotaBoxSearch.MonotoneOn (cost seams items outer) (box items) := by
  intro x y fitsX fitsY order
  exact (quotient_width seams layout items outer x y fitsX fitsY (antitone_quotients _ _ _ fitsX fitsY order)
    (safe_all seams layout items outer good x fitsX)).2

theorem cost_stable (seams : List (Seam widths)) (layout : Layout widths) (items : List (FixedEnds widths))
    (outer : List (Port widths)) (good : valid seams items outer = true) :
    QuotaBoxSearch.StableOn (cost seams items outer) (box items) := by
  intro x y fitsX fitsY equal
  have order : Le (QuotaBoxSearch.quotient (box items) x) (QuotaBoxSearch.quotient (box items) y) := by
    rw [equal]
    exact same_quotients _
  have back : Le (QuotaBoxSearch.quotient (box items) y) (QuotaBoxSearch.quotient (box items) x) := by
    rw [equal]
    exact same_quotients _
  have a := (quotient_width seams layout items outer x y fitsX fitsY back
    (safe_all seams layout items outer good x fitsX)).2
  have b := (quotient_width seams layout items outer y x fitsY fitsX order
    (safe_all seams layout items outer good y fitsY)).2
  exact Nat.le_antisymm b a

/-- After validation, a failed target search is distinct from an invalid group description. -/
def search (seams : List (Seam widths)) (items : List (FixedEnds widths)) (outer : List (Port widths))
    (budget target : Nat) : Option QuotaBoxSearch.Result :=
  if valid seams items outer then some (QuotaBoxSearch.solve (cost seams items outer) budget target (box items))
  else none

theorem search_exact (seams : List (Seam widths)) (layout : Layout widths) (items : List (FixedEnds widths))
    (outer : List (Port widths)) (budget target : Nat) :
    match search seams items outer budget target with
    | none => valid seams items outer = false
    | some r => valid seams items outer = true ∧
      QuotaBoxSearch.Correct (cost seams items outer) budget target (box items) r.point := by
  unfold search
  cases v : valid seams items outer
  · simp [v]
  · simp only [v,if_true]
    exact ⟨trivial,QuotaBoxSearch.solve_exact _ _ _ _ (cost_monotone seams layout items outer v)
      (cost_stable seams layout items outer v)⟩

structure Optimum where
  quotas : List Nat
  width : Nat
  comparisons : Nat
  finalSearch : QuotaBoxSearch.Result
  deriving Repr

def optimize (seams : List (Seam widths)) (items : List (FixedEnds widths)) (outer : List (Port widths))
    (budget : Nat) : Option Optimum :=
  let domain := box items
  let measure := cost seams items outer
  if valid seams items outer && decide ((QuotaBoxSearch.lows domain).sum ≤ budget) then
    let trial (target : Nat) := QuotaBoxSearch.solve measure budget target domain
    let answer := MonotoneSearch.search (fun target => (trial target).point.isSome) 0 (measure (QuotaBoxSearch.lows domain))
    let result := trial answer.index
    result.point.map (fun qs => ⟨qs,answer.index,answer.comparisons,result⟩)
  else none

theorem optimize_exact (seams : List (Seam widths)) (layout : Layout widths) (items : List (FixedEnds widths))
    (outer : List (Port widths)) (budget : Nat) :
    let domain := box items
    let measure := cost seams items outer
    match optimize seams items outer budget with
    | none => valid seams items outer = false ∨ budget < (QuotaBoxSearch.lows domain).sum
    | some r => valid seams items outer = true ∧ Contains domain r.quotas ∧ r.quotas.sum ≤ budget ∧
      r.width = measure r.quotas ∧
      ∀ other, Contains domain other → other.sum ≤ budget → r.width ≤ measure other := by
  let domain := box items
  let measure := cost seams items outer
  let low := QuotaBoxSearch.lows domain
  let trial (target : Nat) := QuotaBoxSearch.solve measure budget target domain
  let pred (target : Nat) := (trial target).point.isSome
  by_cases ready : (valid seams items outer && decide (low.sum ≤ budget)) = true
  · have ⟨accepted,room⟩ := Bool.and_eq_true_iff.mp ready
    have lowBound : low.sum ≤ budget := of_decide_eq_true room
    have certified (target : Nat) := QuotaBoxSearch.solve_exact measure budget target domain
      (cost_monotone seams layout items outer accepted) (cost_stable seams layout items outer accepted)
    have hit (target : Nat) : pred target = true ↔ ∃ xs, QuotaBoxSearch.Feasible measure budget target domain xs := by
      have spec := certified target
      change QuotaBoxSearch.Correct measure budget target domain (trial target).point at spec
      cases h : (trial target).point with
      | none =>
        rw [h] at spec
        exact ⟨fun yes => by simp [pred,h] at yes,fun good => False.elim (spec good)⟩
      | some qs =>
        rw [h] at spec
        exact ⟨fun _ => ⟨qs,spec⟩,fun _ => by simp [pred,h]⟩
    have growing (i j : Nat) (order : i ≤ j) (found : pred i = true) : pred j = true := by
      obtain ⟨qs,whereAt,fits,bound⟩ := (hit i).mp found
      exact (hit j).mpr ⟨qs,whereAt,fits,Nat.le_trans bound order⟩
    let best := MonotoneSearch.search pred 0 (measure low)
    have bounds := MonotoneSearch.search_spec pred growing 0 (measure low) (Nat.zero_le _)
    have enough : pred best.index = true := by
      by_cases smaller : best.index < measure low
      · exact bounds.2.2.2 _ (Nat.le_refl _) smaller
      · have equal : best.index = measure low := Nat.le_antisymm bounds.2.1 (Nat.le_of_not_gt smaller)
        rw [equal]
        exact (hit _).mpr ⟨low,QuotaBoxSearch.lows_in domain,lowBound,Nat.le_refl _⟩
    have minimum (other : List Nat) (ok : Contains domain other) (fits : other.sum ≤ budget) :
        best.index ≤ measure other := by
      by_cases earlier : measure other < best.index
      · have no := bounds.2.2.1 (measure other) (Nat.zero_le _) earlier
        have yes := (hit (measure other)).mpr ⟨other,ok,fits,Nat.le_refl _⟩
        rw [yes] at no
        contradiction
      · exact Nat.le_of_not_gt earlier
    have spec := certified best.index
    change QuotaBoxSearch.Correct measure budget best.index domain (trial best.index).point at spec
    unfold optimize
    dsimp only
    rw [if_pos (show (valid seams items outer && decide ((QuotaBoxSearch.lows (box items)).sum ≤ budget)) = true from ready)]
    change match (trial best.index).point.map (fun qs => Optimum.mk qs best.index best.comparisons (trial best.index)) with
      | none => _
      | some r => _
    cases found : (trial best.index).point with
    | none => simp [pred,found] at enough
    | some qs =>
      rw [found] at spec
      exact ⟨accepted,spec.1,spec.2.1,Nat.le_antisymm (minimum qs spec.1 spec.2.1) spec.2.2,minimum⟩
  · unfold optimize
    rw [if_neg ready]
    cases accepted : valid seams items outer
    · exact .inl rfl
    · exact .inr (Nat.lt_of_not_ge (fun enough => ready (Bool.and_eq_true_iff.mpr ⟨accepted,decide_eq_true enough⟩)))

theorem optimize_comparisons (seams : List (Seam widths)) (items : List (FixedEnds widths))
    (outer : List (Port widths)) {budget : Nat} {r : Optimum} {bits : Nat}
    (found : optimize seams items outer budget = some r)
    (small : cost seams items outer (QuotaBoxSearch.lows (box items)) < 2^bits) :
    r.comparisons ≤ bits ∧ r.finalSearch.calls ≤ 2*r.finalSearch.visited := by
  unfold optimize at found
  dsimp only at found
  split at found
  · obtain ⟨quotas,_,rfl⟩ := Option.map_eq_some'.mp found
    exact ⟨MonotoneSearch.comparison_bound _ bits 0 _ (by simpa only [Nat.sub_zero] using small),
      QuotaBoxSearch.solve_calls ..⟩
  · contradiction

theorem reads_length (items : List (FixedEnds widths)) (quotas : List Nat)
    (fits : Contains (box items) quotas) :
    ((groups items quotas).flatMap Group.markers).length = quotas.sum+items.length := by
  induction items generalizing quotas with
  | nil =>
    cases quotas with
    | nil => rfl
    | cons _ _ => exact False.elim fits
  | cons s rest ih =>
    cases quotas with
    | nil => exact False.elim fits
    | cons q qs =>
      have used : (s.group q).gaps = q := s.gaps_exact q fits.1 fits.2.1
      change ((s.group q).markers ++ (groups rest qs).flatMap Group.markers).length = _
      rw [List.length_append,ih qs fits.2.2]
      simp only [Group.markers,List.length_map,List.length_finRange,used,List.sum_cons,List.length_cons]
      omega

theorem optimize_physical (seams : List (Seam widths)) (layout : Layout widths) (items : List (FixedEnds widths))
    (outer : List (Port widths)) {budget : Nat} {r : Optimum}
    (found : optimize seams items outer budget = some r) (source : List (Fin layout.size))
    (addresses : source.map layout.port = (groups items r.quotas).flatMap Group.markers ++ outer)
    (rule : Rule) (rules : rule = life ∨ rule = highLife) (clock second : Nat) :
    (PhysicalSecondBatchBudget seams layout rule clock source second ↔ r.width ≤ second) ∧
      source.length ≤ budget+items.length+outer.length := by
  have spec := optimize_exact seams layout items outer budget
  dsimp only at spec
  rw [found] at spec
  obtain ⟨checked,inside,first,widthEq,_⟩ := spec
  obtain ⟨admitted,apart,outside⟩ := safe_all seams layout items outer checked r.quotas inside
  constructor
  · rw [width_physical seams layout source rule rules clock second,addresses,widthEq]
    unfold cost
    rw [compressedWidth_exact seams layout _ _ admitted apart outside]
  · have lengths := congrArg List.length addresses
    rw [List.length_map,List.length_append,reads_length items r.quotas inside] at lengths
    omega

/-- Compare with arbitrary group layouts, keeping the prescribed endpoints and group identities. -/
def SameEnds (items : List (FixedEnds widths)) (placed : List (Group widths)) : Prop :=
  match items,placed with
  | [],[] => True
  | s::rest,a::tail =>
    a.lane = s.lane ∧ a.piece = s.piece ∧ a.place.coord 0 = s.first ∧
      a.place.coord a.gaps = s.last ∧ SameEnds rest tail
  | _,_ => False

private theorem balanced_placements (items : List (FixedEnds widths)) (placed : List (Group widths))
    (matching : SameEnds items placed) :
    Contains (box items) (placed.map Group.gaps) ∧
      placed.map Group.balance = groups items (placed.map Group.gaps) := by
  induction items generalizing placed with
  | nil =>
    cases placed with
    | nil => exact ⟨trivial,rfl⟩
    | cons _ _ => exact False.elim matching
  | cons s rest ih =>
    cases placed with
    | nil => exact False.elim matching
    | cons a tail =>
      obtain ⟨lane,piece,left,right,more⟩ := matching
      obtain ⟨inside,equal⟩ := ih tail more
      have positive : 0 < a.gaps := Nat.zero_lt_of_lt a.widest.isLt
      have enough : a.gaps ≤ s.capacity := by
        have length := a.place.quota_fits
        rwa [left,right] at length
      refine ⟨⟨positive,enough,inside⟩,?_⟩
      have head : a.balance = s.group a.gaps := by
        have gaps := s.gaps_exact a.gaps positive enough
        rcases s with ⟨l,p,cap,f,z,inF,inZ,ordered⟩
        dsimp only at lane piece left right
        subst l
        subst p
        subst f
        subst z
        unfold Group.balance FixedEnds.group
        congr 1
        exact gaps.symm
      change a.balance::(tail.map Group.balance) = s.group a.gaps::groups rest (tail.map Group.gaps)
      rw [head,equal]

theorem optimize_le_placements (seams : List (Seam widths)) (layout : Layout widths) (items : List (FixedEnds widths))
    (outer : List (Port widths)) {budget : Nat} {r : Optimum}
    (found : optimize seams items outer budget = some r) (placed : List (Group widths))
    (matching : SameEnds items placed) (within : (placed.map Group.gaps).sum ≤ budget)
    (safe : Safe seams placed outer) :
    r.width ≤ EndpointSignatures.width seams (placed.flatMap Group.markers ++ outer) := by
  have spec := optimize_exact seams layout items outer budget
  dsimp only at spec
  rw [found] at spec
  obtain ⟨inside,equal⟩ := balanced_placements items placed matching
  refine Nat.le_trans (spec.2.2.2.2 _ inside within) ?_
  unfold cost
  rw [← equal]
  exact compressed_balance seams layout placed outer safe.1 safe.2.1 safe.2.2

end CVLab.ThresholdSeamClosure.GroupBudget.SharedQuota

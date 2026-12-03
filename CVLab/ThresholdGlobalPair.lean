import CVLab.ThresholdPairOptimizer
import CVLab.ThresholdSingleProbe
import CVLab.ThresholdTwoProbe

namespace CVLab.ThresholdSeamClosure.GlobalPair

open EndpointSignatures
open Fiber (Geometry)
open Projection (Range)
open IndependentChainConditionalBudget (Layout Port)
open IndependentGliderQueries (Thresholds)

variable {m : Nat} {widths : Fin m → Nat} {seams : List (Seam widths)}

abbrev Candidate (widths : Fin m → Nat) := (Port widths × Port widths) × Nat

def score (seams : List (Seam widths)) (p q : Port widths) : Nat := width seams [p,q]

private theorem pair_congr (g : Geometry seams) (layout : Layout widths) (p q p' q' : Port widths)
    (first : Twins seams (portName p) (portName p')) (second : Twins seams (portName q) (portName q')) :
    score seams p q = score seams p' q' := by
  obtain ⟨i,atI⟩ := layout.covers p
  obtain ⟨j,atJ⟩ := layout.covers q
  obtain ⟨i',atI'⟩ := layout.covers p'
  obtain ⟨j',atJ'⟩ := layout.covers q'
  have cost (u v : Bool) : ProbeAxis.charge g [(p,u),(q,v)] = ProbeAxis.charge g [(p',u),(q',v)] := by
    unfold ProbeAxis.charge
    rw [g.compile_congr _ [(p',u),(q',v)] (by
      intro t legal
      rw [TwoProbe.matches_pair,TwoProbe.matches_pair,
        show SingleProbe.bit t p = SingleProbe.bit t p' from (twins_exact ..).mp first t legal,
        show SingleProbe.bit t q = SingleProbe.bit t q' from (twins_exact ..).mp second t legal])]
  have bound (b : Nat) : score seams p q ≤ b ↔ score seams p' q' ≤ b := by
    have a := ProbeAxis.charges_bound g layout i j b
    have c := ProbeAxis.charges_bound g layout i' j' b
    rw [atI,atJ] at a
    rw [atI',atJ'] at c
    unfold score
    simp only [a,c,cost]
  exact Nat.le_antisymm ((bound _).mpr (Nat.le_refl _)) ((bound _).mp (Nat.le_refl _))

private theorem width_mono (seams : List (Seam widths)) (layout : Layout widths)
    (small large : List (Port widths)) (included : ∀ p ∈ small, p ∈ large) :
    width seams large ≤ width seams small := by
  let index (p : Port widths) := Classical.choose (layout.covers p)
  have indexed (p : Port widths) : layout.port (index p) = p := Classical.choose_spec (layout.covers p)
  have mapped (xs : List (Port widths)) : (xs.map index).map layout.port = xs := by
    rw [List.map_map]
    simp [Function.comp_def,indexed]
  have h := width_mono_outer seams layout (small := small.map index) (large := large.map index) (by
    intro k listed
    obtain ⟨p,used,rfl⟩ := List.mem_map.mp listed
    exact List.mem_map_of_mem (included p used))
  rwa [mapped,mapped] at h

private theorem score_swap (seams : List (Seam widths)) (layout : Layout widths) (p q : Port widths) :
    score seams p q = score seams q p :=
  Nat.le_antisymm (width_mono _ layout [q,p] [p,q] (by simp [or_comm]))
    (width_mono _ layout [p,q] [q,p] (by simp [or_comm]))

private theorem score_repeat (g : Geometry seams) (layout : Layout widths) (p : Port widths) :
    score seams p p = SingleProbe.worst g p := by
  obtain ⟨i,h⟩ := layout.covers p
  rw [← h,SingleProbe.worst_eq_width g layout]
  exact Nat.le_antisymm
    (width_mono _ layout [_] [_,_] (by simp))
    (width_mono _ layout [_,_] [_] (by simp))

private def endpointAxis (e : {a // a ∈ endpoints seams []}) : ProbeAxis seams :=
  .fixed ⟨e.val.1,⟨e.val.2,endpoints_bound seams [] e.property⟩⟩

private def laneAxes (seams : List (Seam widths)) (i : Fin m) : List (ProbeAxis seams) :=
  (supported seams [] i).attach.filterMap fun r =>
    if live : r.val.lo+1 < r.val.hi then some (.internal i r.val r.property live) else none

/-- Every marker lies in a listed axis or is equivalent to a listed endpoint. -/
def axes (seams : List (Seam widths)) : List (ProbeAxis seams) :=
  (endpoints seams []).attach.map endpointAxis ++ (List.finRange m).flatMap (laneAxes seams)

theorem axes_length (seams : List (Seam widths)) : (axes seams).length ≤ m+4*seams.length := by
  have ends : (endpoints seams []).length ≤ 2*seams.length := by simpa using endpoints_length seams []
  have intervals : ((List.finRange m).flatMap (supported seams [])).length ≤ m+2*seams.length := by
    simpa [supported,augmented] using Projection.compile_total_length seams (fun _ => 0) widths
  have pieceCount (is : List (Fin m)) : (is.flatMap (laneAxes seams)).length ≤ (is.flatMap (supported seams [])).length := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.flatMap_cons,List.length_append]
      apply Nat.add_le_add _ ih
      unfold laneAxes
      rw [← List.length_attach (l := supported seams [] i)]
      exact List.length_filterMap_le ..
  simp only [axes,List.length_append,List.length_map,List.length_attach]
  have := Nat.le_trans (pieceCount (List.finRange m)) intervals
  omega

theorem axes_cover (seams : List (Seam widths)) (p : Port widths) :
    ∃ a ∈ axes seams, ∃ x : Fin (a.span+1), Twins seams (portName p) (portName (a.port x)) := by
  rcases endpoint_or_internal seams [] p.1 p.2.isLt with ⟨e,listed,twin⟩ | ⟨r,valid,inside⟩
  · let a := endpointAxis (seams := seams) ⟨e,listed⟩
    exact ⟨a,List.mem_append_left _ (List.mem_map_of_mem (List.mem_attach ..)),a.first,twin⟩
  · have live : r.lo+1 < r.hi := by have ⟨_,_⟩ := inside; omega
    let a : ProbeAxis seams := .internal p.1 r valid live
    let x : Fin (a.span+1) := ⟨p.2.val-r.lo,by
      change p.2.val-r.lo < r.hi-2-r.lo+1
      have ⟨_,_⟩ := inside
      omega⟩
    have candidate : a ∈ axes seams := List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨p.1,mem_finRange _,List.mem_filterMap.mpr ⟨⟨r,valid⟩,List.mem_attach ..,by simp [live,a]⟩⟩)
    refine ⟨a,candidate,x,(twins_exact ..).mpr (fun t _ => ?_)⟩
    have coordinate : r.lo+(p.2.val-r.lo) = p.2.val := Nat.add_sub_of_le inside.1
    change MarkerInterface.bit t (p.1,p.2.val) = MarkerInterface.bit t (p.1,r.lo+(p.2.val-r.lo))
    rw [coordinate]

private theorem fixed_listed {p : Port widths} (listed : (ProbeAxis.fixed p : ProbeAxis seams) ∈ axes seams) :
    portName p ∈ endpoints seams [] := by
  rcases List.mem_append.mp listed with endp | lane
  · obtain ⟨e,_,same⟩ := List.mem_map.mp endp
    have equal : portName p = e.val := (congrArg portName (ProbeAxis.fixed.inj same)).symm
    rw [equal]
    exact e.property
  · obtain ⟨i,_,e⟩ := List.mem_flatMap.mp lane
    obtain ⟨r,_,h⟩ := List.mem_filterMap.mp e
    split at h
    · cases Option.some.inj h
    · contradiction

/-- If two listed axes are not separated, they are the very same feasible piece. -/
private theorem axes_separated (a b : ProbeAxis seams) (listedA : a ∈ axes seams) (listedB : b ∈ axes seams) :
    a.Separated b ∨ a = b := by
  cases a with
  | fixed p =>
    cases b with
    | fixed q => exact .inl trivial
    | internal j r valid live =>
      apply Or.inl
      change p.1 ≠ j ∨ p.2.val < r.lo ∨ r.hi ≤ p.2.val+1
      by_cases eq : p.1 = j
      · have named := fixed_listed listedA
        have bad : ¬ EndpointSignatures.Range.Internal r p.2.val := by
          intro hit
          apply internal_not_endpoint seams [] j (supported_piece seams [] valid) hit
          unfold portName at named
          rwa [← eq]
        unfold EndpointSignatures.Range.Internal at bad
        omega
      · exact .inl eq
  | internal i r valid live =>
    cases b with
    | fixed p =>
      apply Or.inl
      change p.1 ≠ i ∨ p.2.val < r.lo ∨ r.hi ≤ p.2.val+1
      by_cases eq : p.1 = i
      · have named := fixed_listed listedB
        have bad : ¬ EndpointSignatures.Range.Internal r p.2.val := by
          intro hit
          apply internal_not_endpoint seams [] i (supported_piece seams [] valid) hit
          unfold portName at named
          rwa [← eq]
        unfold EndpointSignatures.Range.Internal at bad
        omega
      · exact .inl eq
    | internal j s checked liveS =>
      by_cases eq : i = j
      · subst j
        change (i ≠ i ∨ r.hi ≤ s.lo ∨ s.hi ≤ r.lo) ∨
          ProbeAxis.internal i r valid live = ProbeAxis.internal i s checked liveS
        by_cases before : r.hi ≤ s.lo
        · exact .inl (.inr (.inl before))
        · by_cases after : s.hi ≤ r.lo
          · exact .inl (.inr (.inr after))
          · have same := pieces_unique seams [] i (supported_piece seams [] valid)
              (supported_piece seams [] checked) (max r.lo s.lo)
              ⟨Nat.le_max_left ..,by omega⟩ ⟨Nat.le_max_right ..,by omega⟩
            cases same
            exact .inr rfl
      · exact .inl (.inl eq)

def separatedBest (g : Geometry seams) (a b : ProbeAxis seams) : Candidate widths :=
  let result := ProbeAxis.optimize a.span b.span (ProbeAxis.profile g a b) (ProbeAxis.profile_rates g a b)
  ((a.port result.1.1,b.port result.1.2),result.2)

theorem separatedBest_exact (g : Geometry seams) (layout : Layout widths) (a b : ProbeAxis seams)
    (apart : a.Separated b) :
    let result := separatedBest g a b
    result.2 = score seams result.1.1 result.1.2 ∧
      ∀ (x : Fin (a.span+1)) (y : Fin (b.span+1)), result.2 ≤ score seams (a.port x) (b.port y) := by
  let result := ProbeAxis.optimize a.span b.span (ProbeAxis.profile g a b) (ProbeAxis.profile_rates g a b)
  have fit := ProbeAxis.optimize_exact a.span b.span (ProbeAxis.profile g a b) (ProbeAxis.profile_rates g a b)
  change ProbeAxis.peak (ProbeAxis.profile g a b) result.1.1.val result.1.2.val = result.2 ∧ _ at fit
  refine ⟨?_,fun x y => ?_⟩
  · exact fit.1.symm.trans (ProbeAxis.profile_eq_width g layout a b apart _ _)
  · rw [score,← ProbeAxis.profile_eq_width g layout a b apart]
    exact fit.2 x y

private def withinBest (g : Geometry seams) (lane : Fin m) (r : Range) (valid : r ∈ supported seams [] lane)
    (room : r.lo+2 < r.hi) : Candidate widths :=
  let output := TwoProbe.bestWithin g lane r valid room
  have inside : EndpointSignatures.Range.Internal r output.1 ∧ EndpointSignatures.Range.Internal r output.2.1 := by
    have ⟨a,b,_,_⟩ := TwoProbe.bestWithin_exact g lane r valid room
    exact ⟨a,b⟩
  ((SingleProbe.interiorPort lane r valid output.1 inside.1,
    SingleProbe.interiorPort lane r valid output.2.1 inside.2),output.2.2)

private theorem withinBest_exact (g : Geometry seams) (layout : Layout widths) (lane : Fin m) (r : Range)
    (valid : r ∈ supported seams [] lane) (room : r.lo+2 < r.hi) :
    let c := withinBest g lane r valid room
    c.2 = score seams c.1.1 c.1.2 ∧ ∀ (x y : Nat) (atX : EndpointSignatures.Range.Internal r x)
      (atY : EndpointSignatures.Range.Internal r y), x < y →
        c.2 ≤ score seams (SingleProbe.interiorPort lane r valid x atX) (SingleProbe.interiorPort lane r valid y atY) := by
  let c := withinBest g lane r valid room
  obtain ⟨left,right,order,best,below⟩ := TwoProbe.bestWithin_exact g lane r valid room
  obtain ⟨i,atI⟩ := layout.covers c.1.1
  obtain ⟨j,atJ⟩ := layout.covers c.1.2
  have widthAt := TwoProbe.worst_eq_width g layout lane valid left right order i j atI atJ
  rw [atI,atJ] at widthAt
  refine ⟨best.symm.trans widthAt,fun x y atX atY order => ?_⟩
  obtain ⟨u,atU⟩ := layout.covers (SingleProbe.interiorPort lane r valid x atX)
  obtain ⟨v,atV⟩ := layout.covers (SingleProbe.interiorPort lane r valid y atY)
  have h := TwoProbe.worst_eq_width g layout lane valid atX atY order u v atU atV
  rw [atU,atV] at h
  exact Nat.le_trans (below x y atX atY order) (Nat.le_of_eq h)

private def sameCandidate (g : Geometry seams) : ProbeAxis seams → Option (Candidate widths)
  | .fixed _ => none
  | .internal lane r valid _ =>
    if room : r.lo+2 < r.hi then some (withinBest g lane r valid room) else none

private def crossCandidate (g : Geometry seams) (a b : ProbeAxis seams) : Option (Candidate widths) :=
  if a.Separated b then some (separatedBest g a b) else none

private def repeatedCandidate (g : Geometry seams) : Option (Candidate widths) :=
  (SingleProbe.best g).map (fun (p,n) => ((p,p),n))

/-- The optimizer considers pairs of entire regions and the same-region optima. -/
def candidates (g : Geometry seams) : List (Candidate widths) :=
  let regions := axes seams
  (repeatedCandidate g).toList ++ regions.filterMap (sameCandidate g) ++
    regions.flatMap (fun a => regions.filterMap (crossCandidate g a))

theorem candidates_length (g : Geometry seams) :
    (candidates g).length ≤ 1+(m+4*seams.length)+(m+4*seams.length)^2 := by
  let regions := axes seams
  let n := regions.length
  have bound := axes_length seams
  have single : (repeatedCandidate g).toList.length ≤ 1 := by cases repeatedCandidate g <;> simp
  have inner : (regions.filterMap (sameCandidate g)).length ≤ n := List.length_filterMap_le ..
  have cross (xs : List (ProbeAxis seams)) :
      (xs.flatMap (fun a => regions.filterMap (crossCandidate g a))).length ≤ xs.length*n := by
    induction xs with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      exact Nat.le_trans (Nat.add_le_add (List.length_filterMap_le ..) ih) (Nat.le_of_eq (Nat.add_comm ..))
  change ((repeatedCandidate g).toList ++ regions.filterMap (sameCandidate g) ++
    regions.flatMap (fun a => regions.filterMap (crossCandidate g a))).length ≤ _
  simp only [List.length_append]
  have count := Nat.add_le_add (Nat.add_le_add single inner) (cross regions)
  exact Nat.le_trans count (Nat.add_le_add (Nat.add_le_add_left bound _) (by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul bound bound))

private theorem repeated_exact (g : Geometry seams) (layout : Layout widths) :
    match repeatedCandidate g with
    | none => Port widths → False
    | some c => c.2 = score seams c.1.1 c.1.2 ∧ ∀ p, c.2 ≤ score seams p p := by
  have correct := SingleProbe.best_exact g
  unfold repeatedCandidate
  cases h : SingleProbe.best g with
  | none => rw [h] at correct; exact correct
  | some c =>
    obtain ⟨p,b⟩ := c
    rw [h] at correct
    exact ⟨correct.1.trans (score_repeat g layout p).symm,fun q =>
      Nat.le_trans (correct.2 q) (Nat.le_of_eq (score_repeat g layout q).symm)⟩

theorem candidates_score (g : Geometry seams) (layout : Layout widths) (c : Candidate widths) (listed : c ∈ candidates g) :
    c.2 = score seams c.1.1 c.1.2 := by
  rcases List.mem_append.mp listed with inner | cross
  · rcases List.mem_append.mp inner with repeated | within
    · have h := Option.mem_iff.mp (Option.mem_toList.mp repeated)
      have spec := repeated_exact g layout
      rw [h] at spec
      exact spec.1
    · obtain ⟨a,_,chosen⟩ := List.mem_filterMap.mp within
      cases a with
      | fixed p => simp [sameCandidate] at chosen
      | internal lane r valid live =>
        change (if room : r.lo+2 < r.hi then some (withinBest g lane r valid room) else none) = some c at chosen
        split at chosen
        · rename_i room
          cases Option.some.inj chosen
          exact (withinBest_exact g layout lane r valid room).1
        · contradiction
  · obtain ⟨a,_,got⟩ := List.mem_flatMap.mp cross
    obtain ⟨b,_,chosen⟩ := List.mem_filterMap.mp got
    unfold crossCandidate at chosen
    split at chosen
    · rename_i apart
      cases Option.some.inj chosen
      exact (separatedBest_exact g layout a b apart).1
    · contradiction

private theorem covers_score (g : Geometry seams) (layout : Layout widths) (p q : Port widths) :
    ∃ c ∈ candidates g, c.2 ≤ score seams p q := by
  obtain ⟨a,aListed,x,pTwin⟩ := axes_cover seams p
  obtain ⟨b,bListed,y,qTwin⟩ := axes_cover seams q
  rw [pair_congr g layout _ _ _ _ pTwin qTwin]
  rcases axes_separated a b aListed bListed with apart | equal
  · refine ⟨separatedBest g a b,List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨a,aListed,List.mem_filterMap.mpr ⟨b,bListed,if_pos apart⟩⟩),?_⟩
    exact (separatedBest_exact g layout a b apart).2 x y
  subst b
  have repeated (port : Port widths) : ∃ c ∈ candidates g, c.2 ≤ score seams port port := by
    have spec := repeated_exact g layout
    cases result : repeatedCandidate g with
    | none => rw [result] at spec; exact False.elim (spec port)
    | some c =>
      rw [result] at spec
      refine ⟨c,List.mem_append_left _ (List.mem_append_left _ ?_),spec.2 port⟩
      simp [result]
  by_cases same : x = y
  · subst y
    exact repeated _
  cases a with
  | fixed port =>
    exact repeated port
  | internal lane r valid live =>
    have different : x.val ≠ y.val := fun h => same (Fin.ext h)
    have xInside := ProbeAxis.inside r live x
    have yInside := ProbeAxis.inside r live y
    have room : r.lo+2 < r.hi := by have := xInside.2; have := yInside.2; omega
    refine ⟨withinBest g lane r valid room,List.mem_append_left _ (List.mem_append_right _ ?_),?_⟩
    · exact List.mem_filterMap.mpr ⟨_,aListed,dif_pos room⟩
    · have opt := (withinBest_exact g layout lane r valid room).2
      by_cases ordered : x.val < y.val
      · exact opt _ _ xInside yInside (by omega)
      · change _ ≤ score seams (SingleProbe.interiorPort lane r valid _ xInside)
            (SingleProbe.interiorPort lane r valid _ yInside)
        rw [score_swap seams layout]
        exact opt _ _ yInside xInside (by omega)

/-- Exact first-batch optimizer for two reads, allowing a repeated marker. -/
def best (g : Geometry seams) : Option (Candidate widths) := LeastScore.select (candidates g)

theorem best_exact (g : Geometry seams) (layout : Layout widths) :
    match best g with
    | none => Port widths → False
    | some c => c.2 = score seams c.1.1 c.1.2 ∧ ∀ p q, c.2 ≤ score seams p q := by
  have h := LeastScore.select_exact (candidates g)
  cases result : best g with
  | none =>
    change LeastScore.select (candidates g) = none at result
    rw [result] at h
    intro p
    obtain ⟨c,seen,_⟩ := covers_score g layout p p
    rw [h] at seen
    contradiction
  | some c =>
    change LeastScore.select (candidates g) = some c at result
    rw [result] at h
    refine ⟨candidates_score g layout c h.1,fun p q => ?_⟩
    obtain ⟨choice,seen,bound⟩ := covers_score g layout p q
    exact Nat.le_trans (h.2 choice seen) bound

/-- For a nonempty interface the returned reads are optimal among all batches of length at most two. -/
theorem best_physical (g : Geometry seams) (layout : Layout widths) {c : Candidate widths}
    (found : best g = some c) (rule : Rule) (supported : rule = life ∨ rule = highLife) (time : Nat) :
    (∃ i j : Fin layout.size, layout.port i = c.1.1 ∧ layout.port j = c.1.2 ∧
      PhysicalSecondBatchBudget seams layout rule time [i,j] c.2) ∧
      ∀ outer budget, outer.length ≤ 2 → PhysicalSecondBatchBudget seams layout rule time outer budget → c.2 ≤ budget := by
  have optimum := best_exact g layout
  rw [found] at optimum
  obtain ⟨i,atI⟩ := layout.covers c.1.1
  obtain ⟨j,atJ⟩ := layout.covers c.1.2
  constructor
  · refine ⟨i,j,atI,atJ,(width_physical seams layout [i,j] rule supported time _).mpr ?_⟩
    simp only [List.map_cons,List.map_nil,atI,atJ]
    exact Nat.le_of_eq optimum.1.symm
  · intro outer budget limited physical
    have small := (width_physical seams layout outer rule supported time budget).mp physical
    apply Nat.le_trans ?_ small
    cases outer with
    | nil =>
      rw [optimum.1]
      exact width_mono seams layout [] [c.1.1,c.1.2] (by simp)
    | cons a rest =>
      cases rest with
      | nil =>
        exact Nat.le_trans (optimum.2 (layout.port a) (layout.port a))
          (width_mono seams layout [_] [_,_] (by simp))
      | cons b tail =>
        cases tail with
        | nil => exact optimum.2 (layout.port a) (layout.port b)
        | cons k tail => simp at limited

end CVLab.ThresholdSeamClosure.GlobalPair

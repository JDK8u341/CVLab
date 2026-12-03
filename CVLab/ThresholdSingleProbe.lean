import CVLab.ThresholdSingleProbeProfile
import CVLab.LeastScore

namespace CVLab.ThresholdSeamClosure.SingleProbe

open EndpointSignatures
open Fiber (Geometry)
open Projection (Range)
open IndependentChainConditionalBudget (Port Layout)
open IndependentGliderQueries (Thresholds)
open MarkerInterface (Name)

variable {m : Nat} {widths : Fin m → Nat} {seams : List (Seam widths)}

/-- A minimizer of the maximum of two unit-slope branch costs on a discrete span. -/
def balance (yes no span : Nat) : Nat := min span ((no-yes)/2)

theorem balance_le_span (yes no span : Nat) : balance yes no span ≤ span :=
  Nat.min_le_left ..

theorem balance_optimal (yes no span x : Nat) (within : x ≤ span) :
    max (yes+balance yes no span) (no-balance yes no span) ≤ max (yes+x) (no-x) := by
  let d := balance yes no span
  change max (yes+d) (no-d) ≤ max (yes+x) (no-x)
  by_cases above : no ≤ yes
  · have zero : d = 0 := by simp [d,balance,Nat.sub_eq_zero_of_le above]
    exact Nat.max_le.mpr ⟨by rw [zero]; exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_max_left ..),
      Nat.le_trans (Nat.sub_le ..) (Nat.le_trans above (Nat.le_trans (Nat.le_add_right ..) (Nat.le_max_left ..)))⟩
  · have half : d ≤ (no-yes)/2 := Nat.min_le_right ..
    by_cases earlier : x ≤ d
    · have a : yes+d ≤ no-x := by omega
      have b : no-d ≤ no-x := by omega
      exact Nat.le_trans (Nat.max_le.mpr ⟨a,b⟩) (Nat.le_max_right ..)
    · have unclipped : d = (no-yes)/2 := by
        unfold d balance
        by_cases clipped : span ≤ (no-yes)/2
        · have filled : d = span := Nat.min_eq_left clipped
          omega
        · exact Nat.min_eq_right (by omega)
      have a : yes+d ≤ yes+x := by omega
      have b : no-d ≤ yes+x := by omega
      exact Nat.le_trans (Nat.max_le.mpr ⟨a,b⟩) (Nat.le_max_left ..)

private def firstInside {r : Range} (live : r.lo+1 < r.hi) :
    EndpointSignatures.Range.Internal r r.lo := ⟨Nat.le_refl _,live⟩

private theorem offsetInside {r : Range} (live : r.lo+1 < r.hi) (d : Nat) (within : d ≤ r.hi-2-r.lo) :
    EndpointSignatures.Range.Internal r (r.lo+d) :=
  ⟨Nat.le_add_right ..,by omega⟩

private def atOffset (lane : Fin m) (r : Range) (valid : r ∈ supported seams [] lane)
    (live : r.lo+1 < r.hi) (d : Nat) (within : d ≤ r.hi-2-r.lo) : Port widths :=
  interiorPort lane r valid (r.lo+d) (offsetInside live d within)

private theorem offsetScore (g : Geometry seams) (lane : Fin m) (r : Range)
    (valid : r ∈ supported seams [] lane) (live : r.lo+1 < r.hi) (d : Nat)
    (within : d ≤ r.hi-2-r.lo) :
    let first := interiorPort lane r valid r.lo (firstInside live)
    worst g (atOffset lane r valid live d within) = max (cost g first true+d) (cost g first false-d) := by
  dsimp only [worst,atOffset]
  have yes := true_cost_difference g lane valid (firstInside live) (offsetInside live d within)
    (Nat.le_add_right ..)
  have no := false_cost_difference g lane valid (firstInside live) (offsetInside live d within)
    (Nat.le_add_right ..)
  rw [Nat.add_sub_cancel_left] at yes no
  rw [yes,no,Nat.add_sub_cancel]

/-- Score from the two plans at the first marker of the interval. -/
def interiorBest (g : Geometry seams) (lane : Fin m) (r : Range)
    (valid : r ∈ supported seams [] lane) (live : r.lo+1 < r.hi) : Port widths × Nat :=
  let first := interiorPort lane r valid r.lo (firstInside live)
  let yes := cost g first true
  let no := cost g first false
  let d := balance yes no (r.hi-2-r.lo)
  (atOffset lane r valid live d (balance_le_span ..), max (yes+d) (no-d))

theorem interiorBest_score (g : Geometry seams) (lane : Fin m) (r : Range)
    (valid : r ∈ supported seams [] lane) (live : r.lo+1 < r.hi) :
    (interiorBest g lane r valid live).2 = worst g (interiorBest g lane r valid live).1 :=
  (offsetScore g lane r valid live _ (balance_le_span ..)).symm

theorem interiorBest_optimal (g : Geometry seams) (lane : Fin m) (r : Range)
    (valid : r ∈ supported seams [] lane) (live : r.lo+1 < r.hi)
    (x : Nat) (inside : EndpointSignatures.Range.Internal r x) :
    (interiorBest g lane r valid live).2 ≤ worst g (interiorPort lane r valid x inside) := by
  have within : x-r.lo ≤ r.hi-2-r.lo := by
    obtain ⟨_,_⟩ := inside
    omega
  have portEq : atOffset lane r valid live (x-r.lo) within = interiorPort lane r valid x inside := by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Fin.ext
      exact Nat.add_sub_of_le inside.1
  rw [← portEq,offsetScore]
  exact balance_optimal _ _ _ _ within

private def endpointPort (a : {a // a ∈ endpoints seams []}) : Port widths :=
  ⟨a.val.1,⟨a.val.2,endpoints_bound seams [] a.property⟩⟩

private def laneCandidates (g : Geometry seams) (lane : Fin m) : List (Port widths × Nat) :=
  (supported seams [] lane).attach.filterMap fun r =>
    if live : r.val.lo+1 < r.val.hi then some (interiorBest g lane r.val r.property live) else none

/-- Enumerate seam endpoints and one optimal candidate per nonempty feasible interior. -/
def candidates (g : Geometry seams) : List (Port widths × Nat) :=
  (endpoints seams []).attach.map (fun a => let p := endpointPort a; (p,worst g p)) ++
    (List.finRange m).flatMap (laneCandidates g)

theorem candidates_score (g : Geometry seams) (c : Port widths × Nat) (listed : c ∈ candidates g) :
    c.2 = worst g c.1 := by
  rcases List.mem_append.mp listed with edge | interior
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp edge
    rfl
  · obtain ⟨lane,_,fromLane⟩ := List.mem_flatMap.mp interior
    obtain ⟨r,_,chosen⟩ := List.mem_filterMap.mp fromLane
    split at chosen
    · rename_i live
      cases Option.some.inj chosen
      exact interiorBest_score g lane r.val r.property live
    · contradiction

theorem candidates_length (g : Geometry seams) :
    (candidates g).length ≤ m+4*seams.length := by
  have limit : (endpoints seams []).length ≤ 2*seams.length := by
    simpa using endpoints_length seams []
  have laneLimit (lane : Fin m) : (laneCandidates g lane).length ≤ (supported seams [] lane).length := by
    unfold laneCandidates
    rw [← List.length_attach (l := supported seams [] lane)]
    exact List.length_filterMap_le ..
  have sumLimit (ls : List (Fin m)) :
      (ls.flatMap (laneCandidates g)).length ≤ (ls.flatMap (supported seams [])).length := by
    induction ls with
    | nil => simp
    | cons i tail ih =>
      simp only [List.flatMap_cons,List.length_append]
      exact Nat.add_le_add (laneLimit i) ih
  have interiorLimit : ((List.finRange m).flatMap (supported seams [])).length ≤ m+2*seams.length := by
    simpa [supported,augmented] using Projection.compile_total_length seams (fun _ => 0) widths
  simp only [candidates,List.length_append,List.length_map,List.length_attach]
  have all := Nat.add_le_add limit (Nat.le_trans (sumLimit (List.finRange m)) interiorLimit)
  omega

theorem candidates_cover (g : Geometry seams) (p : Port widths) :
    ∃ c ∈ candidates g, c.2 ≤ worst g p := by
  rcases endpoint_or_internal seams [] p.1 p.2.isLt with ⟨a,seen,twin⟩ | ⟨r,valid,inside⟩
  · let q := endpointPort (seams := seams) ⟨a,seen⟩
    refine ⟨(q,worst g q),List.mem_append_left _ (List.mem_map_of_mem (List.mem_attach ..)),?_⟩
    exact Nat.le_of_eq (worst_twins g p q twin).symm
  · have live : r.lo+1 < r.hi := by
      obtain ⟨_,_⟩ := inside
      omega
    refine ⟨interiorBest g p.1 r valid live,List.mem_append_right _ ?_,?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨p.1,mem_finRange _,List.mem_filterMap.mpr ?_⟩
      exact ⟨⟨r,valid⟩,List.mem_attach ..,by simp [live]⟩
    · exact interiorBest_optimal g p.1 r valid live p.2.val inside

/-- Exactly one first read, with minimum worst second-batch budget. -/
def best (g : Geometry seams) : Option (Port widths × Nat) := LeastScore.select (candidates g)

theorem best_exact (g : Geometry seams) :
    match best g with
    | none => Port widths → False
    | some (p,budget) => budget = worst g p ∧ ∀ q, budget ≤ worst g q := by
  have h := LeastScore.select_exact (candidates g)
  cases result : best g with
  | none =>
    change LeastScore.select (candidates g) = none at result
    rw [result] at h
    intro p
    obtain ⟨c,seen,_⟩ := candidates_cover g p
    rw [h] at seen
    contradiction
  | some chosen =>
    change LeastScore.select (candidates g) = some chosen at result
    rw [result] at h
    refine ⟨candidates_score g chosen h.1,fun p => ?_⟩
    obtain ⟨c,seen,bound⟩ := candidates_cover g p
    exact Nat.le_trans (h.2 c seen) bound

/-- The two compiled fibers realize the existing exact single-marker width. -/
theorem worst_eq_width (g : Geometry seams) (layout : Layout widths) (p : Fin layout.size) :
    worst g (layout.port p) = width seams [layout.port p] := by
  let port := layout.port p
  have reads (t : Thresholds widths) (i : Fin layout.size) :
      layout.values t i = bit t (layout.port i) := rfl
  have costBound (t : Thresholds widths) (legal : Legal seams t) (answer : Bool)
      (observed : bit t port = answer) : cost g port answer ≤ width seams [port] := by
    have compiled : g.compile ([p].map (fun i => (layout.port i,layout.values t i))) =
        some (probePlan g port answer) := by
      simp only [List.map_cons,List.map_nil,reads,← show port = layout.port p from rfl,observed]
      exact probePlan_eq g port answer
    exact g.count_le_width layout [p] t legal compiled
  apply Nat.le_antisymm
  · exact Nat.max_le.mpr ⟨costBound (zeros widths) (zeros_legal seams) true
      (decide_eq_true (Nat.zero_le _)),costBound (tops widths) (tops_legal seams) false
      (decide_eq_false (Nat.not_le_of_lt port.2.isLt))⟩
  · change width seams ([p].map layout.port) ≤ worst g port
    apply (g.width_le_iff_counts layout [p] _).mpr
    intro t _ plan compiled
    let answer := bit t port
    have same : some (probePlan g port answer) = some plan :=
      (probePlan_eq g port answer).symm.trans compiled
    rw [← Option.some.inj same]
    change cost g port answer ≤ worst g port
    cases answer
    · exact Nat.le_max_right ..
    · exact Nat.le_max_left ..

/-- The returned port minimizes the worst second-batch budget for physical reads in either rule. -/
theorem best_physical (g : Geometry seams) (layout : Layout widths) {p : Port widths} {budget : Nat}
    (found : best g = some (p,budget)) (rule : Rule) (supported : rule = life ∨ rule = highLife) (time : Nat) :
    (∃ i : Fin layout.size, layout.port i = p ∧ PhysicalSecondBatchBudget seams layout rule time [i] budget) ∧
      ∀ i b, PhysicalSecondBatchBudget seams layout rule time [i] b → budget ≤ b := by
  have optimal := best_exact g
  rw [found] at optimal
  obtain ⟨chosen,address⟩ := layout.covers p
  have physical (i : Fin layout.size) (b : Nat) :
      PhysicalSecondBatchBudget seams layout rule time [i] b ↔ worst g (layout.port i) ≤ b := by
    rw [width_physical seams layout [i] rule supported time b]
    exact (congrArg (· ≤ b) (worst_eq_width g layout i)).symm.to_iff
  exact ⟨⟨chosen,address,(physical chosen budget).mpr (by rw [address,← optimal.1]; exact Nat.le_refl _)⟩,
    fun i b bound => Nat.le_trans (optimal.2 _) ((physical i b).mp bound)⟩

end CVLab.ThresholdSeamClosure.SingleProbe

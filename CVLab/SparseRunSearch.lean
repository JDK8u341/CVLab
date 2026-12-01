import CVLab.MinimumFinish
import CVLab.SparseIntervalInverse
import CVLab.OneColumnTimeSchedule

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse.SparseInterval
namespace Runs

open IntervalCells

abbrev Ends := Int × Int

private def candidates (box : Cell) (probes : List Probe) : List (Option Ends) :=
  (subcells box (cuts probes)).map fun c =>
    (IntervalCells.earliest c).filter (score probes)

def firstFinish (box : Cell) (probes : List Probe) : Option Ends :=
  MinimumFinish.select Prod.snd (candidates box probes)

theorem firstFinish_sound (box : Cell) (probes : List Probe) (ends : Ends)
    (found : firstFinish box probes = some ends) :
    Allows box ends.1 ends.2 ∧ score probes ends = true := by
  obtain ⟨cell,listed,picked⟩ := List.mem_map.mp (MinimumFinish.select_sound _ found)
  have ⟨earliest,checked⟩ := Option.filter_eq_some.mp picked
  have inside := (earliest_sound cell _ _ earliest).1
  exact ⟨(subcells_sound box _ cell listed ends ends inside inside).1,checked⟩

theorem firstFinish_bound (box : Cell) (probes : List Probe) (ends : Ends)
    (inside : Allows box ends.1 ends.2) (passes : score probes ends = true) :
    ∃ chosen, firstFinish box probes = some chosen ∧ chosen.2 ≤ ends.2 := by
  obtain ⟨cell,listed,fit⟩ := subcells_complete box (cuts probes) ends inside
  obtain ⟨other,found⟩ := Option.isSome_iff_exists.mp (earliest_complete _ _ _ fit)
  have ⟨otherFit,bound⟩ := earliest_sound _ _ _ found
  have same := (subcells_sound box _ cell listed ends other fit otherFit).2
  rw [score_agrees probes ends other same] at passes
  have stored : some other ∈ candidates box probes := List.mem_map.mpr
    ⟨cell,listed,(Option.filter_eq_some.mpr ⟨found,passes⟩)⟩
  obtain ⟨result,selected,le⟩ := MinimumFinish.select_bound Prod.snd stored
  exact ⟨result,selected,Int.le_trans le (bound ends.1 ends.2 fit)⟩

structure Schedule where
  probes : Array Probe
  lower : Int
  upper : Int

def Schedule.block (s : Schedule) (i j : Nat) : List Probe :=
  (s.probes.extract i j).toList

def Schedule.row (s : Schedule) (i : Nat) : Int :=
  (s.probes[i]?.map Probe.row).getD s.lower

def Schedule.box (s : Schedule) (i j : Nat) : Cell :=
  let lo := if i = 0 then s.lower else s.row (i-1)+1
  let hi := if j < s.probes.size then s.row j-1 else s.upper
  ⟨max s.lower lo,s.row i,s.row (j-1),min s.upper hi,0,s.upper-s.lower⟩

structure Plan where
  finish : Int
  runs : List Ends

def Plan.insert (plan : Plan) (ends : Ends) : Plan :=
  ⟨ends.2,ends::plan.runs⟩

def Schedule.begin (s : Schedule) : Plan := ⟨s.lower-2,[]⟩

def Schedule.skip (s : Schedule) (i j : Nat) : Bool :=
  j == i+1 && (s.probes[i]?.map (fun p => p.accepts.dark)).getD false

def Schedule.extend (s : Schedule) (i j : Nat) (plan : Plan) : Option Plan :=
  let candidate :=
    (firstFinish (withGuard (s.box i j) plan.finish) (s.block i j)).map plan.insert
  MinimumFinish.choose Plan.finish (if s.skip i j then some plan else none) candidate

def Schedule.Step (s : Schedule) (i j : Nat) (before after : Plan) : Prop :=
  (s.skip i j = true ∧ after = before) ∨
    ∃ ends, Allows (withGuard (s.box i j) before.finish) ends.1 ends.2 ∧
      score (s.block i j) ends = true ∧ after = before.insert ends

private theorem Schedule.extend_sound (s : Schedule) (i j : Nat) (before after : Plan)
    (found : s.extend i j before = some after) : s.Step i j before after := by
  rcases MinimumFinish.choose_sound _ found with same|chosen
  · left
    by_cases skip : s.skip i j = true
    · exact ⟨skip,(Option.some.inj (by simpa only [skip,if_true] using same)).symm⟩
    · simp [skip] at same
  · right
    obtain ⟨ends,selected,rfl⟩ := Option.map_eq_some'.mp chosen
    obtain ⟨fit,passes⟩ := firstFinish_sound _ _ _ selected
    exact ⟨ends,fit,passes,rfl⟩

private theorem Schedule.extend_dominate (s : Schedule) (i j : Nat) (before earlier after : Plan)
    (le : earlier.finish ≤ before.finish) (step : s.Step i j before after) :
    ∃ next, s.extend i j earlier = some next ∧ next.finish ≤ after.finish := by
  rcases step with ⟨skip,rfl⟩|⟨ends,fit,passes,rfl⟩
  · obtain ⟨better,selected,bound⟩ := MinimumFinish.choose_bound Plan.finish
      (.inl (if_pos skip) :
       (if s.skip i j then some earlier else none) = some earlier ∨
         ((firstFinish (withGuard (s.box i j) earlier.finish)
           (s.block i j)).map earlier.insert) = some earlier)
    exact ⟨better,selected,Int.le_trans bound le⟩
  · have ⟨base,guard⟩ := (withGuard_exact ..).mp fit
    have newFit : Allows (withGuard (s.box i j) earlier.finish) ends.1 ends.2 :=
      (withGuard_exact ..).mpr ⟨base,by omega⟩
    obtain ⟨candidate,found,small⟩ := firstFinish_bound _ _ _ newFit passes
    have advanced : ((firstFinish (withGuard (s.box i j) earlier.finish)
        (s.block i j)).map earlier.insert) = some (earlier.insert candidate) := by simp [found]
    obtain ⟨better,selected,bound⟩ := MinimumFinish.choose_bound Plan.finish
      (.inr advanced :
       (if s.skip i j then some earlier else none) = some (earlier.insert candidate) ∨ _)
    exact ⟨better,selected,Int.le_trans bound small⟩

def Schedule.model (s : Schedule) : MinimumFinish.Model Plan :=
  ⟨Plan.finish,s.begin,s.extend,s.Step,s.extend_sound,s.extend_dominate⟩

def Schedule.solve (s : Schedule) : Option Plan :=
  MinimumFinish.solve s.model s.probes.size

theorem Schedule.solve_exact (s : Schedule) :
    s.solve.isSome = true ↔ ∃ plan, MinimumFinish.Reach s.model s.probes.size plan := by
  constructor
  · intro found
    obtain ⟨plan,picked⟩ := Option.isSome_iff_exists.mp found
    exact ⟨plan,MinimumFinish.solve_sound _ _ _ picked⟩
  · rintro ⟨_,reach⟩
    obtain ⟨plan,picked,_⟩ := MinimumFinish.solve_dominates _ reach
    exact Option.isSome_iff_exists.mpr ⟨plan,picked⟩

def covers (ends : Ends) (row : Int) : Bool := interval ends.1 ends.2 row

theorem covers_true (ends : Ends) (row : Int) :
    covers ends row = true ↔ ends.1 ≤ row ∧ row ≤ ends.2 := by
  simp [covers,interval]

def Plan.seed (plan : Plan) : Line := fun y => plan.runs.any fun ends => covers ends y

def Plan.observe (plan : Plan) (probe : Probe) : Observation :=
  ((plan.runs.find? (covers · probe.row)).map probe.read).getD dark

def Plan.Separated (plan : Plan) : Prop :=
  plan.runs.Pairwise (fun a b => b.2+2 ≤ a.1) ∧
  ∀ ends ∈ plan.runs, ends.1 ≤ ends.2 ∧ ends.2 ≤ plan.finish

theorem Plan.seed_true (plan : Plan) (y : Int) :
    plan.seed y = true ↔ ∃ ends ∈ plan.runs, ends.1 ≤ y ∧ y ≤ ends.2 := by
  simp only [Plan.seed,List.any_eq_true,covers_true]

private theorem gap_between (plan : Plan) (ordered : plan.Separated) (a b : Ends)
    (aMem : a ∈ plan.runs) (bMem : b ∈ plan.runs) (apart : a ≠ b) :
    a.2+2 ≤ b.1 ∨ b.2+2 ≤ a.1 := by
  have pw := ordered.1
  clear ordered
  revert aMem bMem pw
  generalize plan.runs = runs
  intro aMem bMem pw
  induction runs with
  | nil => simp at aMem
  | cons x xs prior =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp pw
    rcases List.mem_cons.mp aMem with rfl|aTail
    · rcases List.mem_cons.mp bMem with rfl|bTail
      · contradiction
      · exact .inr (first _ bTail)
    · rcases List.mem_cons.mp bMem with rfl|bTail
      · exact .inl (first _ aTail)
      · exact prior aTail bTail rest

theorem Plan.observe_exact (plan : Plan) (ordered : plan.Separated) (probe : Probe) :
    plan.observe probe = seen (run probe.time empty plan.seed) probe.row := by
  unfold Plan.observe
  cases found : plan.runs.find? (covers · probe.row) with
  | none =>
    have blank : plan.seed probe.row = false := by
      apply Bool.eq_false_iff.mpr
      rintro on
      obtain ⟨ends,listed,inside⟩ := (plan.seed_true _).mp on
      have off := List.find?_eq_none.mp found ends listed
      simp [(covers_true _ _).mpr inside] at off
    exact (Prod.ext (dead_row _ _ blank probe.time).1 (dead_row _ _ blank probe.time).2).symm
  | some ends =>
    have listed := List.mem_of_find?_eq_some found
    have covered : covers ends probe.row = true := List.find?_some (p := fun e : Ends => covers e probe.row) found
    have ⟨lo,hi⟩ := (covers_true ends probe.row).mp covered
    have live (y : Int) (a : ends.1 ≤ y) (b : y ≤ ends.2) : plan.seed y = true :=
      (plan.seed_true y).mpr ⟨ends,listed,a,b⟩
    have quiet (y : Int) (edge : y = ends.1-1 ∨ y = ends.2+1) : plan.seed y = false := by
      apply Bool.eq_false_iff.mpr
      rintro on
      obtain ⟨other,mem,inside⟩ := (plan.seed_true _).mp on
      by_cases same : other = ends
      · subst other
        omega
      · have split := gap_between plan ordered other ends mem listed same
        omega
    have exactPair := isolateRun_exact plan.seed ends.1 ends.2 live (quiet _ (.inl rfl))
      (quiet _ (.inr rfl)) probe.time probe.row lo hi
    change seen (phasePredict probe.time ends.1 ends.2) probe.row = _
    rw [phasePredict_exact]
    exact Prod.ext exactPair.1.symm exactPair.2.symm

theorem Plan.observe_physical (plan : Plan) (ordered : plan.Separated) (probe : Probe)
    (high : Bool) (column : Int) :
    plan.observe probe = seen (physicalTracks high (installs column plan.seed) column probe.time) probe.row := by
  rw [TimeSchedule.installs_score]
  exact plan.observe_exact ordered probe

theorem Plan.insert_separated (plan : Plan) (prior : plan.Separated) (ends : Ends)
    (size : ends.1 ≤ ends.2) (gap : plan.finish+2 ≤ ends.1) : (plan.insert ends).Separated := by
  refine ⟨List.pairwise_cons.mpr ⟨?_,prior.1⟩,?_⟩
  · intro other listed
    have := (prior.2 other listed).2
    omega
  · intro other listed
    rcases List.mem_cons.mp listed with rfl|tail
    · exact ⟨size,Int.le_refl _⟩
    · have claim := prior.2 other tail
      exact ⟨claim.1,by change other.2 ≤ ends.2; omega⟩

theorem Plan.observe_of_finish (plan : Plan) (ordered : plan.Separated) (probe : Probe)
    (after : plan.finish < probe.row) : plan.observe probe = dark := by
  have off : ∀ ends ∈ plan.runs, covers ends probe.row = false := by
    intro ends listed
    apply Bool.eq_false_iff.mpr
    intro alive
    have inside := (covers_true _ _).mp alive
    have bound := (ordered.2 ends listed).2
    omega
  unfold Plan.observe
  rw [List.find?_eq_none.mpr (fun ends mem => Bool.eq_false_iff.mp (off ends mem))]
  rfl

theorem Plan.observe_insert (plan : Plan) (ends : Ends) (probe : Probe) :
    (plan.insert ends).observe probe =
      if covers ends probe.row then probe.read ends else plan.observe probe := by
  simp only [observe,insert,List.find?_cons]
  cases same : covers ends probe.row <;> simp [same]

def Schedule.Ordered (s : Schedule) : Prop :=
  ∀ i j, i < j → j < s.probes.size → s.row i ≤ s.row j

def Schedule.InBounds (s : Schedule) : Prop :=
  ∀ i, i < s.probes.size → s.lower ≤ s.row i ∧ s.row i ≤ s.upper

private theorem Schedule.row_at (s : Schedule) (i : Nat) (lt : i < s.probes.size) :
    s.row i = (s.probes[i]'lt).row := by
  simp [Schedule.row,lt]

private theorem Schedule.block_has (s : Schedule) {i j k : Nat} (a : i ≤ k) (b : k < j)
    (c : j ≤ s.probes.size) : s.probes[k]'(by omega) ∈ s.block i j := by
  unfold Schedule.block
  apply List.mem_iff_getElem.mpr
  refine ⟨k-i,by simp [Nat.min_eq_left c]; omega,?_⟩
  simp only [Array.getElem_toList,Array.getElem_extract]
  congr 1
  omega

private theorem Schedule.block_length (s : Schedule) (i j : Nat) :
    (s.block i j).length = min j s.probes.size-i := by
  simp [Schedule.block]
  omega

private theorem Schedule.block_member (s : Schedule) {i j : Nat} (probe : Probe) (mem : probe ∈ s.block i j) :
    ∃ k, i ≤ k ∧ k < j ∧ ∃ lt : k < s.probes.size, s.probes[k]'lt = probe := by
  obtain ⟨k,lt,value⟩ := List.mem_iff_getElem.mp mem
  have bound := s.block_length i j
  have kBound : i+k < min j s.probes.size := by omega
  simp only [Schedule.block,Array.getElem_toList,Array.getElem_extract] at value
  exact ⟨i+k,by omega,by omega,by omega,value⟩

private theorem Schedule.skips (s : Schedule) (i j : Nat) (lt : i < s.probes.size)
    (skip : s.skip i j = true) : j = i+1 ∧ (s.probes[i]'lt).accepts.dark = true := by
  simpa [Schedule.skip,lt] using skip

private theorem Schedule.row_mono (s : Schedule) (ordered : s.Ordered) {i j : Nat}
    (le : i ≤ j) (lt : j < s.probes.size) : s.row i ≤ s.row j := by
  by_cases same : i = j
  · subst i
    omega
  · exact ordered i j (by omega) lt

private theorem Schedule.box_inside (s : Schedule) (ordered : s.Ordered) {i j : Nat} (_lt : i < j)
    (hi : j ≤ s.probes.size) (ends : Ends)
    (fit : Allows (s.box i j) ends.1 ends.2) (k : Nat)
    (low : i ≤ k) (high : k < j) : covers ends (s.row k) = true := by
  have first := s.row_mono ordered low (by omega)
  have last := s.row_mono ordered (j := j-1) (i := k) (by omega) (by omega)
  exact (covers_true ..).mpr ⟨Int.le_trans fit.2.1 first,Int.le_trans last fit.2.2.1⟩

private theorem Schedule.box_before (s : Schedule) (ordered : s.Ordered) {i j : Nat} (hi : i < s.probes.size)
    (ends : Ends) (fit : Allows (s.box i j) ends.1 ends.2) (k : Nat) (before : k < i) :
    covers ends (s.row k) = false := by
  have near := s.row_mono ordered (j := i-1) (i := k) (by omega) (by omega)
  have lower := fit.1
  change max s.lower (if i = 0 then s.lower else s.row (i-1)+1) ≤ ends.1 at lower
  rw [if_neg (by omega)] at lower
  apply Bool.eq_false_iff.mpr
  intro h
  have := ((covers_true ..).mp h).1
  omega

private theorem Schedule.box_after (s : Schedule) (ordered : s.Ordered) {i j : Nat}
    (ends : Ends) (fit : Allows (s.box i j) ends.1 ends.2) (k : Nat)
    (after : j ≤ k) (lt : k < s.probes.size) : ends.2 < s.row k := by
  have next := s.row_mono ordered after lt
  have upper := fit.2.2.2.1
  change ends.2 ≤ min s.upper (if j < s.probes.size then s.row j-1 else s.upper) at upper
  rw [if_pos (by omega)] at upper
  omega

private def Schedule.Prefix (s : Schedule) (n : Nat) (plan : Plan) : Prop :=
  plan.Separated ∧
  (∀ k, n ≤ k → k < s.probes.size → plan.finish < s.row k) ∧
  ∀ k (lt : k < s.probes.size), k < n →
    (s.probes[k]'lt).accepts.test (plan.observe (s.probes[k]'lt)) = true

private theorem Schedule.reach_prefix (s : Schedule) (ordered : s.Ordered) (bounded : s.InBounds)
    {n : Nat} {plan : Plan} (reach : MinimumFinish.Reach s.model n plan) (endIn : n ≤ s.probes.size) :
    s.Prefix n plan := by
  induction reach with
  | start =>
    refine ⟨⟨List.Pairwise.nil,by simp [Schedule.model,Schedule.begin]⟩,?_,by omega⟩
    intro k _ lt
    have bound := (bounded k lt).1
    change s.lower-2 < _
    omega
  | @step i j before after move _ step prior =>
    obtain ⟨separated,ending,checked⟩ := prior (by omega)
    rcases step with ⟨skip,same⟩|⟨ends,allowed,passes,rfl⟩
    · subst after
      obtain ⟨jump,darkOK⟩ := s.skips i j (by omega) skip
      refine ⟨separated,fun k le lt => ending k (by omega) lt,?_⟩
      intro k lt old
      by_cases past : k < i
      · exact checked k lt past
      · have same : k = i := by omega
        subst k
        have outside : before.finish < (s.probes[i]'lt).row := by
          rw [← s.row_at i lt]
          exact ending i (Nat.le_refl _) lt
        rw [before.observe_of_finish separated _ outside]
        exact darkOK
    · obtain ⟨fit,guard⟩ := (withGuard_exact ..).mp allowed
      refine ⟨before.insert_separated separated ends (by have span : 0 ≤ ends.2-ends.1 := fit.2.2.2.2.1; omega) guard,
        fun k le lt => s.box_after ordered ends fit k le lt,?_⟩
      intro k lt past
      rw [Plan.observe_insert]
      by_cases beforeBlock : k < i
      · have out := s.box_before ordered (by omega : i < s.probes.size) ends fit k beforeBlock
        rw [s.row_at k lt] at out
        simpa only [out,Bool.false_eq_true,if_false] using checked k lt beforeBlock
      · have inside := s.box_inside ordered move endIn ends fit k (by omega) past
        rw [s.row_at k lt] at inside
        rw [if_pos inside]
        exact List.all_eq_true.mp passes _ (s.block_has (by omega) past endIn)

theorem Schedule.solve_replays (s : Schedule) (ordered : s.Ordered) (bounded : s.InBounds) (plan : Plan)
    (found : s.solve = some plan) (high : Bool) (column : Int) :
    plan.Separated ∧ ∀ probe ∈ s.probes,
      probe.accepts.test (seen (physicalTracks high (installs column plan.seed) column probe.time) probe.row) = true := by
  have reach := MinimumFinish.solve_sound _ _ _ found
  have ⟨separated,_,checked⟩ := s.reach_prefix ordered bounded reach (Nat.le_refl _)
  refine ⟨separated,?_⟩
  intro probe listed
  obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp listed
  rw [← plan.observe_physical separated]
  exact checked i lt lt

private theorem rightEdge (east : Line) (start : Int) (distance : Nat)
    (on : east start = true) (off : east (start+(distance : Int)) = false) :
    ∃ finish, start ≤ finish ∧ finish < start+(distance : Int) ∧ east (finish+1) = false ∧
      ∀ y, start ≤ y → y ≤ finish → east y = true := by
  induction distance generalizing start with
  | zero => simp [on] at off
  | succ distance prior =>
    cases next : east (start+1) with
    | false =>
      refine ⟨start,Int.le_refl _,by omega,next,?_⟩
      intro y a b
      have : y = start := by omega
      rwa [this]
    | true =>
      obtain ⟨finish,low,high,quiet,live⟩ := prior (start+1) next (by
        rwa [show start+1+(distance : Int) = start+((distance+1 : Nat) : Int) by omega])
      refine ⟨finish,by omega,by omega,quiet,?_⟩
      intro y lowY highY
      by_cases same : y = start
      · rwa [same]
      · exact live y (by omega) highY

private theorem runAt (east : Line) (lower upper y : Int) (lo : lower ≤ y) (hi : y ≤ upper)
    (on : east y = true) (bounded : ∀ x, x < lower ∨ upper < x → east x = false) :
    ∃ ends : Ends, lower ≤ ends.1 ∧ ends.1 ≤ y ∧ y ≤ ends.2 ∧ ends.2 ≤ upper ∧
      east (ends.1-1) = false ∧ east (ends.2+1) = false ∧
      ∀ row, ends.1 ≤ row → row ≤ ends.2 → east row = true := by
  let ahead := (upper+1-y).toNat
  let back := (y-lower+1).toNat
  have forward : y+(ahead : Int) = upper+1 := by dsimp [ahead]; omega
  have backward : -y+(back : Int) = -lower+1 := by dsimp [back]; omega
  obtain ⟨last,l1,l2,l3,l4⟩ := rightEdge east y ahead on (by
    rw [forward]; exact bounded _ (.inr (by omega)))
  obtain ⟨first,f1,f2,f3,f4⟩ := rightEdge (fun x => east (-x)) (-y) back (by simpa using on) (by
    rw [backward]
    exact bounded _ (.inl (by omega)))
  rw [forward] at l2
  rw [backward] at f2
  refine ⟨(-first,last),by omega,by omega,l1,by omega,?_,l3,?_⟩
  · change east (-(first+1)) = false at f3
    rwa [show -(first+1) = -first-1 by omega] at f3
  · intro row a b
    by_cases above : y ≤ row
    · exact l4 row above b
    · have read := f4 (-row) (by omega) (by omega)
      simpa using read

/-- A maximal consecutive block of request indices bounded by a row. -/
private theorem Schedule.cutAt (s : Schedule) (i fuel : Nat) (hi : Int) (sum : i+fuel = s.probes.size) :
    ∃ j, i ≤ j ∧ j ≤ s.probes.size ∧
      (j < s.probes.size → hi < s.row j) ∧ ∀ k, i ≤ k → k < j → s.row k ≤ hi := by
  induction fuel generalizing i with
  | zero => exact ⟨i,Nat.le_refl _,by omega,by omega,by omega⟩
  | succ fuel prior =>
    by_cases fits : s.row i ≤ hi
    · obtain ⟨j,a,b,c,d⟩ := prior (i+1) (by omega)
      refine ⟨j,by omega,b,c,?_⟩
      intro k low high
      by_cases same : k = i
      · rwa [same]
      · exact d k (by omega) high
    · exact ⟨i,Nat.le_refl _,by omega,fun _ => by omega,by omega⟩

private theorem Schedule.reach_from_line (s : Schedule) (east : Line) (ordered : s.Ordered)
    (bounded : s.InBounds) (outside : ∀ x, x < s.lower ∨ s.upper < x → east x = false)
    (passes : ∀ probe ∈ s.probes, probe.accepts.test (seen (run probe.time empty east) probe.row) = true) :
    ∃ plan, MinimumFinish.Reach s.model s.probes.size plan := by
  suffices extension : ∀ remaining i (before : Plan), i+remaining = s.probes.size →
      MinimumFinish.Reach s.model i before →
      east (before.finish+1) = false →
      (∀ k, i ≤ k → k < s.probes.size → before.finish < s.row k) →
      (∀ k, k < i → east (s.row k) = true → s.row k ≤ before.finish) →
      ∃ plan, MinimumFinish.Reach s.model s.probes.size plan by
    apply extension s.probes.size 0 s.begin (by omega) .start
    · apply outside
      left
      change s.lower-2+1 < s.lower
      omega
    · intro k _ lt
      have low := (bounded k lt).1
      change s.lower-2 < _
      omega
    · intro k h
      omega
  intro remaining
  induction remaining using Nat.strongRecOn with
  | ind remaining prior =>
    intro i before sum reach guard future past
    by_cases done : i = s.probes.size
    · subst i
      exact ⟨before,reach⟩
    have iIn : i < s.probes.size := by omega
    have own := s.row_at i iIn
    cases initial : east (s.row i) with
    | false =>
      have pair := dead_row east _ initial (s.probes[i]'iIn).time
      rw [own] at pair
      have read : seen (run (s.probes[i]'iIn).time empty east) (s.probes[i]'iIn).row = dark :=
        Prod.ext pair.1 pair.2
      have accepted := passes (s.probes[i]'iIn) (Array.getElem_mem iIn)
      rw [read] at accepted
      have skip : s.skip i (i+1) = true := by simpa [Schedule.skip,iIn,dark,Mask.test] using accepted
      apply prior (remaining-1) (by omega) (i+1) before (by omega)
        (.step (by omega) reach (.inl ⟨skip,rfl⟩)) guard
      · intro k le lt
        exact future k (by omega) lt
      · intro k lt live
        by_cases same : k = i
        · rw [same,initial] at live
          contradiction
        · exact past k (by omega) live
    | true =>
      obtain ⟨ends,bottom,start,finish,top,quietLow,quietHigh,live⟩ :=
        runAt east s.lower s.upper (s.row i) (bounded i iIn).1 (bounded i iIn).2 initial outside
      have fitsGuard : before.finish+2 ≤ ends.1 := by
        have after := future i (Nat.le_refl _) iIn
        apply Int.le_of_not_gt
        intro fail
        have same := live (before.finish+1) (by omega) (by omega)
        rw [guard] at same
        contradiction
      obtain ⟨j,jLo,jHi,bound,blockFit⟩ := s.cutAt i remaining ends.2 sum
      have move : i < j := by
        apply Nat.lt_of_not_ge
        intro fail
        have same : j = i := by omega
        subst j
        have := bound iIn
        omega
      have blockEnd := blockFit (j-1) (by omega) (by omega)
      have lowerBox : (if i = 0 then s.lower else s.row (i-1)+1) ≤ ends.1 := by
        split
        · exact bottom
        · have prev := s.row_mono ordered (i := i-1) (j := i) (by omega) iIn
          apply Int.le_of_not_gt
          intro fail
          have on := live (s.row (i-1)) (by omega) (by omega)
          have limit := past (i-1) (by omega) on
          omega
      have upperBox : ends.2 ≤ (if j < s.probes.size then s.row j-1 else s.upper) := by
        split
        · have edge := bound (by assumption)
          omega
        · exact top
      have fit : Allows (s.box i j) ends.1 ends.2 := by
        refine ⟨?_,start,blockEnd,?_,?_,?_⟩
        · change max s.lower _ ≤ ends.1
          omega
        · change ends.2 ≤ min s.upper _
          omega
        · change 0 ≤ ends.2-ends.1
          omega
        · change ends.2-ends.1 ≤ s.upper-s.lower
          omega
      have pass : score (s.block i j) ends = true := by
        apply List.all_eq_true.mpr
        intro probe mem
        obtain ⟨k,kLo,kHi,kIn,rfl⟩ := s.block_member probe mem
        have rowLo := s.row_mono ordered kLo kIn
        have rowHi := blockFit k kLo kHi
        rw [s.row_at k kIn] at rowLo rowHi
        have same := isolateRun_exact east ends.1 ends.2 live quietLow quietHigh
          (s.probes[k]'kIn).time (s.probes[k]'kIn).row (Int.le_trans start rowLo) rowHi
        have obs : (s.probes[k]'kIn).read ends =
            seen (run (s.probes[k]'kIn).time empty east) (s.probes[k]'kIn).row := by
          unfold Probe.read
          rw [phasePredict_exact]
          exact Prod.ext same.1.symm same.2.symm
        rw [obs]
        exact passes _ (Array.getElem_mem kIn)
      have next : MinimumFinish.Reach s.model j (before.insert ends) :=
        .step move reach (.inr ⟨ends,(withGuard_exact ..).mpr ⟨fit,fitsGuard⟩,pass,rfl⟩)
      apply prior (s.probes.size-j) (by omega) j (before.insert ends) (by omega) next quietHigh
      · intro k le lt
        exact s.box_after ordered ends fit k le lt
      · intro k le on
        by_cases early : k < i
        · have was := past k early on
          change s.row k ≤ ends.2
          omega
        · exact blockFit k (by omega) le

theorem Schedule.solve_complete (s : Schedule) (ordered : s.Ordered) (bounded : s.InBounds) (east : Line)
    (outside : ∀ x, x < s.lower ∨ s.upper < x → east x = false)
    (passes : ∀ probe ∈ s.probes, probe.accepts.test (seen (run probe.time empty east) probe.row) = true) :
    s.solve.isSome = true :=
  s.solve_exact.mpr (s.reach_from_line east ordered bounded outside passes)

private def byRow (a b : Probe) : Bool := decide (a.row ≤ b.row)

def schedule (probes : List Probe) : Schedule :=
  let limit : Int := radius probes
  ⟨(probes.mergeSort byRow).toArray,-limit,limit⟩

private theorem schedule_mem (probes : List Probe) (probe : Probe) :
    probe ∈ (schedule probes).probes ↔ probe ∈ probes := by
  simp [schedule,List.mem_mergeSort]

private theorem schedule_ordered (probes : List Probe) : (schedule probes).Ordered := by
  intro i j before existsJ
  have existsI : i < (schedule probes).probes.size := by omega
  rw [Schedule.row_at _ i existsI,Schedule.row_at _ j existsJ]
  have sorted := List.sorted_mergeSort (le := byRow)
    (fun a b c ab bc => decide_eq_true (Int.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc)))
    (fun a b => (Int.le_total a.row b.row).elim
      (fun le => by simp [byRow,le]) (fun le => by simp [byRow,le])) probes
  have ij := List.pairwise_iff_getElem.mp sorted i j (by simpa [schedule] using existsI) (by simpa [schedule] using existsJ) before
  exact of_decide_eq_true ij

private theorem schedule_bounds (probes : List Probe) : (schedule probes).InBounds := by
  intro i existsI
  rw [Schedule.row_at _ i existsI]
  have listed := (schedule_mem probes _).mp (Array.getElem_mem existsI)
  have bound := radius_covers probes _ listed
  have abs := Int.natAbs_eq ((schedule probes).probes[i]'existsI).row
  change -(radius probes : Int) ≤ _ ∧ _ ≤ (radius probes : Int)
  omega

def solve (probes : List Probe) : Option Plan := (schedule probes).solve

theorem solve_replays (probes : List Probe) (plan : Plan) (found : solve probes = some plan) (high : Bool)
    (column : Int) :
    plan.Separated ∧ ∀ probe ∈ probes,
      probe.accepts.test (seen (physicalTracks high (installs column plan.seed) column probe.time) probe.row) = true := by
  have ⟨valid,all⟩ := (schedule probes).solve_replays (schedule_ordered probes) (schedule_bounds probes)
    plan found high column
  exact ⟨valid,fun probe listed => all probe ((schedule_mem _ _).mpr listed)⟩

/-- Completeness for arbitrary initial eastern lines follows from clipping only
    in the proof. The program never allocates that clipped line. -/
theorem solve_complete (probes : List Probe) (east : Line)
    (passes : ∀ probe ∈ probes, probe.accepts.test (seen (run probe.time empty east) probe.row) = true) :
    (solve probes).isSome = true := by
  let limit : Int := radius probes
  let clip : Line := fun y => if -limit ≤ y ∧ y ≤ limit then east y else false
  apply (schedule probes).solve_complete (schedule_ordered probes) (schedule_bounds probes) clip
  · intro y outside
    apply if_neg
    change y < -limit ∨ limit < y at outside
    omega
  · intro probe present
    have listed := (schedule_mem probes probe).mp present
    have bound := radius_covers probes probe listed
    have abs := Int.natAbs_eq probe.row
    have agrees := run_local empty clip empty east probe.time probe.row (by
      intro row a b
      refine ⟨rfl,if_pos ?_⟩
      dsimp [limit]
      omega)
    have same : seen (run probe.time empty clip) probe.row = seen (run probe.time empty east) probe.row :=
      Prod.ext agrees.1 agrees.2
    rw [same]
    exact passes _ listed

def PhysicalFits (high : Bool) (column : Int) (probes : List Probe) : Prop :=
  ∃ grid : Config, (∀ p, column+1 < p.1 → grid p = false) ∧
    (∀ y, grid (column,y) = false) ∧ ∀ probe ∈ probes,
      probe.accepts.test (seen (physicalTracks high grid column probe.time) probe.row) = true

theorem solve_physical (high : Bool) (column : Int) (probes : List Probe) :
    (solve probes).isSome = true ↔ PhysicalFits high column probes := by
  constructor
  · intro success
    obtain ⟨plan,found⟩ := Option.isSome_iff_exists.mp success
    refine ⟨installs column plan.seed,?_,?_,(solve_replays probes plan found high column).2⟩
    · intro p beyond
      exact if_neg (by omega)
    · intro y
      exact if_neg (by simp; omega)
  · rintro ⟨grid,eastBlank,westBlank,reads⟩
    apply solve_complete probes (fun y => grid (column+1,y))
    rw [TimeSchedule.physical_score high grid column eastBlank westBlank] at reads
    exact reads

theorem Schedule.candidates_bound (s : Schedule) (i j : Nat) (finish : Int) :
    (subcells (withGuard (s.box i j) finish) (cuts (s.block i j))).length ≤
      (32*s.probes.size+1)*(4*s.probes.size+1)*(36*s.probes.size+1) := by
  have count : (s.block i j).length ≤ s.probes.size := by
    rw [Schedule.block_length]
    omega
  exact Nat.le_trans (search_size ..)
    (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))

private theorem reach_run_count (s : Schedule) {n : Nat} {plan : Plan}
    (reach : MinimumFinish.Reach s.model n plan) : plan.runs.length ≤ n := by
  induction reach with
  | start => exact Nat.le_refl _
  | @step i j before after move _ step prior =>
    rcases step with ⟨_,same⟩|⟨ends,_,_,same⟩
    · subst after
      omega
    · subst after
      change before.runs.length+1 ≤ j
      omega

theorem solve_run_count (probes : List Probe) (plan : Plan) (found : solve probes = some plan) :
    plan.runs.length ≤ probes.length := by
  have reach := MinimumFinish.solve_sound _ _ _ found
  simpa [schedule] using reach_run_count (schedule probes) reach

end Runs
end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse.SparseInterval

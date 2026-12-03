import CVLab.ThresholdTwoProbe
import CVLab.MonotoneSearch

namespace CVLab.ThresholdSeamClosure.ManySpacing

/-- An arbitrary number of increasing positions with every gap in a common interval. -/
def Fits (x : Nat → Nat) (gaps span T F M b : Nat) : Prop :=
  T+x 0 ≤ b ∧ x gaps ≤ span ∧ F ≤ b+x gaps ∧
    ∀ i < gaps, x i+1 ≤ x (i+1) ∧ M+(x (i+1)-x i-1) ≤ b

def minBudget (gaps span T F M : Nat) : Nat :=
  max (max T (if gaps = 0 then 0 else M)) (max (F-span) ((T+F+gaps*M+1)/(gaps+2)))

def place (gaps F M b : Nat) (i : Nat) : Nat :=
  max i (max gaps (F-b) - (gaps-i)*(b-M+1))

private theorem spacing (capacity tail fall i : Nat) :
    max i (tail-(fall+1)* (capacity+1))+1 ≤ max (i+1) (tail-fall*(capacity+1)) ∧
      max (i+1) (tail-fall*(capacity+1)) ≤ max i (tail-(fall+1)*(capacity+1))+(capacity+1) := by
  rw [Nat.add_mul,Nat.one_mul]
  generalize eq : fall*(capacity+1) = z
  simp only [Nat.max_def]
  split <;> split <;> omega

private theorem deltas {x : Nat → Nat} {gaps span T F M b : Nat}
    (fits : Fits x gaps span T F M b) :
    x 0+gaps ≤ x gaps ∧ x gaps ≤ x 0+gaps*(b-M+1) := by
  have all (k : Nat) (hk : k ≤ gaps) :
      x 0+k ≤ x k ∧ x k ≤ x 0+k*(b-M+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨lo,hi⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨increase,cost⟩ := fits.2.2.2 k hk
      constructor
      · omega
      · rw [Nat.succ_mul]
        omega
  exact all gaps (Nat.le_refl _)

private theorem quotient_exact (gaps k b : Nat) :
    (k+1)/(gaps+2) ≤ b ↔ k ≤ b*(gaps+2)+gaps := by
  rw [Nat.div_le_iff_le_mul (by omega : 0 < gaps+2)]
  omega

theorem fits_min {x : Nat → Nat} {gaps span T F M b : Nat} (h : Fits x gaps span T F M b) :
    gaps ≤ span ∧ minBudget gaps span T F M ≤ b := by
  obtain ⟨growth,cap⟩ := deltas h
  obtain ⟨fst,within,lst,localGap⟩ := h
  have goodT : T ≤ b := by omega
  have goodM : (if gaps = 0 then 0 else M) ≤ b := by
    by_cases zero : gaps = 0
    · simp [zero]
    · rw [if_neg zero]
      have := (localGap 0 (Nat.pos_of_ne_zero zero)).2
      omega
  have algebra : T+F+gaps*M ≤ b*(gaps+2)+gaps := by
    by_cases empty : gaps = 0
    · subst gaps
      simp at cap
      rw [Nat.mul_comm b 2]
      omega
    · rw [if_neg empty] at goodM
      have products : gaps*(b-M+1)+gaps*M = gaps*b+gaps := by
        rw [← Nat.mul_add,Nat.add_comm (b-M+1),← Nat.add_assoc,Nat.add_comm M (b-M),Nat.sub_add_cancel goodM,Nat.mul_add,Nat.mul_one]
      rw [Nat.mul_add,Nat.mul_comm b gaps,Nat.mul_comm b 2]
      omega
  exact ⟨by omega, Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨goodT,goodM⟩,Nat.max_le.mpr
    ⟨by omega,(quotient_exact ..).mpr algebra⟩⟩⟩

theorem place_fits (gaps span T F M b : Nat) (room : gaps ≤ span) (large : minBudget gaps span T F M ≤ b) :
    Fits (place gaps F M b) gaps span T F M b := by
  unfold minBudget at large
  simp only [Nat.max_le] at large
  obtain ⟨⟨goodT,goodM⟩,right,total⟩ := large
  have algebra := (quotient_exact ..).mp total
  let last := max gaps (F-b)
  let unit := b-M+1
  have enough : last ≤ (b-T)+gaps*unit := by
    have sequenceRoom : gaps ≤ gaps*unit := by
      have bound := Nat.mul_le_mul_left gaps (show 1 ≤ unit by unfold unit; omega)
      simpa using bound
    have tailRoom : F-b ≤ (b-T)+gaps*unit := by
      by_cases empty : gaps = 0
      · subst gaps
        simp at algebra ⊢
        rw [Nat.mul_comm b 2] at algebra
        omega
      · rw [if_neg empty] at goodM
        have products : gaps*unit+gaps*M = gaps*b+gaps := by
          unfold unit
          rw [← Nat.mul_add,Nat.add_comm (b-M+1),← Nat.add_assoc,Nat.add_comm M (b-M),Nat.sub_add_cancel goodM,Nat.mul_add,Nat.mul_one]
        rw [Nat.mul_add,Nat.mul_comm b gaps,Nat.mul_comm b 2] at algebra
        omega
    exact Nat.max_le.mpr ⟨by omega,tailRoom⟩
  have endValue : place gaps F M b gaps = last := by simp [place,last,← Nat.max_assoc]
  have startValue : place gaps F M b 0 = last-gaps*unit := by simp [place,last,unit]
  refine ⟨by rw [startValue]; omega,by rw [endValue]; exact Nat.max_le.mpr ⟨room,by omega⟩,
    by rw [endValue]; have := Nat.le_max_right gaps (F-b); omega,?_⟩
  intro i listed
  have changed : gaps-i = (gaps-(i+1))+1 := by omega
  have ⟨lo,hi⟩ := spacing (b-M) last (gaps-(i+1)) i
  have lower : place gaps F M b i+1 ≤ place gaps F M b (i+1) := by
    unfold place
    conv => lhs; lhs; rw [changed]
    exact lo
  have upper : place gaps F M b (i+1) ≤ place gaps F M b i+unit := by
    unfold place
    conv => rhs; lhs; rw [changed]
    exact hi
  rw [if_neg (by omega)] at goodM
  exact ⟨lower,by dsimp [unit] at upper; omega⟩

theorem budget_exact (gaps span T F M b : Nat) :
    (∃ x, Fits x gaps span T F M b) ↔ gaps ≤ span ∧ minBudget gaps span T F M ≤ b :=
  ⟨fun ⟨_,found⟩ => fits_min found, fun ⟨room,cost⟩ => ⟨_,place_fits gaps span T F M b room cost⟩⟩

open EndpointSignatures
open Fiber (Matches Geometry)
open Projection (Range)
open IndependentChainConditionalBudget (Port Layout)
open IndependentGliderQueries (Thresholds)

variable {m : Nat} {widths : Fin m → Nat} {seams : List (Seam widths)} {n : Nat}

def transcript (p : Fin (n+1) → Port widths) (t : Thresholds widths) : List (Fiber.Observation widths) :=
  (List.finRange (n+1)).map fun i => (p i,SingleProbe.bit t (p i))

theorem transcript_exact (p : Fin (n+1) → Port widths) (t a : Thresholds widths) :
    Matches (transcript p t) a ↔ ∀ i, SingleProbe.bit a (p i) = SingleProbe.bit t (p i) := by
  constructor
  · intro seen i
    exact seen _ (List.mem_map_of_mem (mem_finRange i))
  · intro all o used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    exact all i

def bitsMono (p : Fin (n+1) → Port widths) : Prop :=
  ∀ t : Thresholds widths, ∀ i j : Fin (n+1), i.val ≤ j.val →
    SingleProbe.bit t (p i) = true → SingleProbe.bit t (p j) = true

private theorem frontier (p : Fin (n+1) → Port widths) (monotone : bitsMono p) (t : Thresholds widths) :
    ∃ k : Nat, k ≤ n+1 ∧
      (∀ (i : Fin (n+1)), i.val < k → SingleProbe.bit t (p i) = false) ∧
      ∀ (i : Fin (n+1)), k ≤ i.val → SingleProbe.bit t (p i) = true := by
  let pred (i : Nat) : Bool := if valid : i < n+1 then SingleProbe.bit t (p ⟨i,valid⟩) else true
  have mono (i j : Nat) (order : i ≤ j) (on : pred i = true) : pred j = true := by
    unfold pred
    split
    · rename_i nj
      have ni : i < n+1 := Nat.lt_of_le_of_lt order nj
      have read : SingleProbe.bit t (p ⟨i,ni⟩) = true := by
        unfold pred at on
        rwa [dif_pos ni] at on
      exact monotone t ⟨i,ni⟩ ⟨j,nj⟩ order read
    · rfl
  let read := MonotoneSearch.search pred 0 (n+1)
  obtain ⟨_,bound,off,on⟩ := MonotoneSearch.search_spec pred mono 0 (n+1) (Nat.zero_le _)
  exact ⟨read.index,bound,
    fun i earlier => by simpa only [pred,dif_pos i.isLt] using off i.val (Nat.zero_le _) earlier,
    fun i later => by simpa only [pred,dif_pos i.isLt] using on i.val later i.isLt⟩

theorem first_fiber (p : Fin (n+1) → Port widths) (mono : bitsMono p) (t : Thresholds widths)
    (read : SingleProbe.bit t (p 0) = true) :
    ∀ a, Matches (transcript p t) a ↔ Matches [(p 0,true)] a := by
  intro a
  rw [transcript_exact,SingleProbe.matches_one]
  constructor
  · intro same
    exact (same 0).trans read
  · intro known i
    exact (mono a 0 i (Nat.zero_le _) known).trans (mono t 0 i (Nat.zero_le _) read).symm

theorem last_fiber (p : Fin (n+1) → Port widths) (mono : bitsMono p) (t : Thresholds widths)
    (read : SingleProbe.bit t (p (Fin.last n)) = false) :
    ∀ a, Matches (transcript p t) a ↔ Matches [(p (Fin.last n),false)] a := by
  intro a
  rw [transcript_exact,SingleProbe.matches_one]
  constructor
  · intro same
    exact (same _).trans read
  · intro known i
    have force (b : Thresholds widths) (off : SingleProbe.bit b (p (Fin.last n)) = false) :
        SingleProbe.bit b (p i) = false :=
      Bool.eq_false_iff.mpr (fun lit => Bool.noConfusion
        (off.symm.trans (mono b i (Fin.last n) (Nat.le_of_lt_succ i.isLt) lit)))
    exact (force a known).trans (force t read).symm

theorem middle_fiber (p : Fin (n+1) → Port widths) (mono : bitsMono p) (t : Thresholds widths) (i : Fin n)
    (off : SingleProbe.bit t (p i.castSucc) = false) (on : SingleProbe.bit t (p i.succ) = true) :
    ∀ a, Matches (transcript p t) a ↔ Matches [(p i.castSucc,false),(p i.succ,true)] a := by
  intro a
  rw [transcript_exact,TwoProbe.matches_pair]
  constructor
  · intro same
    exact ⟨(same _).trans off,(same _).trans on⟩
  · rintro ⟨before,after⟩ j
    by_cases earlier : j.val ≤ i.val
    · have force (b : Thresholds widths) (off : SingleProbe.bit b (p i.castSucc) = false) :
          SingleProbe.bit b (p j) = false := Bool.eq_false_iff.mpr (fun lit =>
        Bool.noConfusion (off.symm.trans (mono b j i.castSucc earlier lit)))
      exact (force a before).trans (force t off).symm
    · have later : i.succ.val ≤ j.val := by
        change i.val+1 ≤ j.val
        omega
      exact (mono a i.succ j later after).trans (mono t i.succ j later on).symm

/-- The only transcript fibers of monotone reads are the endpoint and consecutive brackets. -/
theorem match_bracket (p : Fin (n+1) → Port widths) (monotone : bitsMono p) (t : Thresholds widths) :
    (∀ a, Matches (transcript p t) a ↔ Matches [(p 0,true)] a) ∨
    (∀ a, Matches (transcript p t) a ↔ Matches [(p (Fin.last n),false)] a) ∨
    ∃ i : Fin n, ∀ a, Matches (transcript p t) a ↔ Matches [(p i.castSucc,false),(p i.succ,true)] a := by
  obtain ⟨k,cap,below,above⟩ := frontier p monotone t
  by_cases first : k = 0
  · subst k
    exact .inl (first_fiber p monotone t (above 0 (Nat.zero_le _)))
  by_cases last : k = n+1
  · subst k
    exact .inr (.inl (last_fiber p monotone t (below _ (Fin.last n).isLt)))
  let i : Fin n := ⟨k-1,by omega⟩
  have lo : i.castSucc.val = k-1 := rfl
  have hi : i.succ.val = k := by change k-1+1 = k; omega
  exact .inr (.inr ⟨i,middle_fiber p monotone t i (below _ (by omega)) (above _ (by omega))⟩)

def Budget (g : Geometry seams) (b : Nat) (observed : List (Fiber.Observation widths)) : Prop :=
  ∀ plan : Fiber.Plan seams, g.compile observed = some plan → Fiber.count plan.runs ≤ b

/-- Reducing one group's answers preserves any fixed outside transcript and its joint fiber. -/
theorem transcript_budget_append (g : Geometry seams) (p : Fin (n+1) → Port widths)
    (mono : bitsMono p) (b : Nat) (rest : List (Fiber.Observation widths)) :
    (∀ t, Legal seams t → Matches rest t → Budget g b (transcript p t ++ rest)) ↔
      Budget g b ([(p 0,true)] ++ rest) ∧ Budget g b ([(p (Fin.last n),false)] ++ rest) ∧
        ∀ i : Fin n, Budget g b ([(p i.castSucc,false),(p i.succ,true)] ++ rest) := by
  have rewriteFiber (t : Thresholds widths) (obs : List (Fiber.Observation widths))
      (same : ∀ u, Matches (transcript p t) u ↔ Matches obs u) :
      g.compile (transcript p t ++ rest) = g.compile (obs ++ rest) := by
    apply g.compile_congr
    intro u _
    rw [Fiber.matches_append,Fiber.matches_append,same]
  constructor
  · intro all
    have check (obs : List (Fiber.Observation widths))
        (fiber : ∀ t, Matches obs t → ∀ a, Matches (transcript p t) a ↔ Matches obs a) :
        Budget g b (obs ++ rest) := by
      intro plan compiled
      obtain ⟨legal,matched⟩ := (Fiber.prepare_exact _ _ (g.compile_exact _ compiled).1).1
      obtain ⟨branch,outside⟩ := (Fiber.matches_append ..).mp matched
      exact all plan.ends.least legal outside plan ((rewriteFiber _ _ (fiber _ branch)).trans compiled)
    refine ⟨check _ (fun t h => first_fiber p mono t ((SingleProbe.matches_one ..).mp h)),
      check _ (fun t h => last_fiber p mono t ((SingleProbe.matches_one ..).mp h)),fun i => ?_⟩
    exact check _ (fun t h =>
      let bits := (TwoProbe.matches_pair ..).mp h
      middle_fiber p mono t i bits.1 bits.2)
  · rintro ⟨first,last,middle⟩ t _ _ plan compiled
    rcases match_bracket p mono t with allTrue | allFalse | ⟨i,between⟩
    · exact first plan ((rewriteFiber _ _ allTrue).symm.trans compiled)
    · exact last plan ((rewriteFiber _ _ allFalse).symm.trans compiled)
    · exact middle i plan ((rewriteFiber _ _ between).symm.trans compiled)

theorem transcript_budget (g : Geometry seams) (p : Fin (n+1) → Port widths)
    (mono : bitsMono p) (b : Nat) :
    (∀ t, Legal seams t → Budget g b (transcript p t)) ↔
      Budget g b [(p 0,true)] ∧ Budget g b [(p (Fin.last n),false)] ∧
        ∀ i : Fin n, Budget g b [(p i.castSucc,false),(p i.succ,true)] := by
  simpa [Matches] using transcript_budget_append g p mono b []

/-- A batch budget is equivalent to checking its individual feasible brackets. -/
theorem width_brackets (g : Geometry seams) (layout : Layout widths)
    (reads : Fin (n+1) → Fin layout.size)
    (mono : bitsMono (layout.port ∘ reads)) (b : Nat) :
    let p := layout.port ∘ reads
    width seams ((List.finRange (n+1)).map p) ≤ b ↔
      Budget g b [(p 0,true)] ∧ Budget g b [(p (Fin.last n),false)] ∧
        ∀ i : Fin n, Budget g b [(p i.castSucc,false),(p i.succ,true)] := by
  let p := layout.port ∘ reads
  let outer := (List.finRange (n+1)).map reads
  have same (t : Thresholds widths) :
      outer.map (fun i => (layout.port i,layout.values t i)) = transcript p t := by
    simp only [outer,transcript,List.map_map]
    rfl
  have names : outer.map layout.port = (List.finRange (n+1)).map p := List.map_map
  have bounded := g.width_le_iff_counts layout outer b
  rw [names] at bounded
  simp only [same] at bounded
  exact bounded.trans (transcript_budget g p mono b)

theorem adjacent_mono (x : Nat → Nat) (n : Nat)
    (adjacent : ∀ i < n, x i+1 ≤ x (i+1)) (i j : Nat) (earlier : i ≤ j) (jIn : j ≤ n) : x i ≤ x j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases now : i = j+1
    · subst i
      exact Nat.le_refl _
    · have prev := ih (by omega) (by omega)
      have step := adjacent j (by omega)
      omega

/-- The interval cost formula is exact for any increasing first batch in the piece. -/
theorem width_interval_budget (g : Geometry seams) (layout : Layout widths) (lane : Fin m)
    (r : Range) (valid : r ∈ supported seams [] lane) (room : r.lo+2 < r.hi)
    (x : Nat → Nat) (adjacent : ∀ i < n, x i+1 ≤ x (i+1)) (within : x n ≤ r.hi-2-r.lo)
    (b : Nat) :
    let inside (i : Fin (n+1)) : EndpointSignatures.Range.Internal r (r.lo+x i.val) :=
      ⟨Nat.le_add_right ..,by
        have ordered := adjacent_mono x n adjacent i.val n (by have := i.isLt; omega) (Nat.le_refl _)
        omega⟩
    let p (i : Fin (n+1)) := SingleProbe.interiorPort lane r valid (r.lo+x i.val) (inside i)
    let (T,F,M) := TwoProbe.baseline g lane r valid room
    width seams ((List.finRange (n+1)).map p) ≤ b ↔ Fits x n (r.hi-2-r.lo) T F M b := by
  dsimp only
  let left : EndpointSignatures.Range.Internal r r.lo := ⟨Nat.le_refl _,by omega⟩
  let next : EndpointSignatures.Range.Internal r (r.lo+1) := ⟨Nat.le_succ _,room⟩
  let inside (i : Fin (n+1)) : EndpointSignatures.Range.Internal r (r.lo+x i.val) :=
    ⟨Nat.le_add_right ..,by
      have ordered := adjacent_mono x n adjacent i.val n (by have := i.isLt; omega) (Nat.le_refl _)
      omega⟩
  let p (i : Fin (n+1)) := SingleProbe.interiorPort lane r valid (r.lo+x i.val) (inside i)
  let T := SingleProbe.cost g (SingleProbe.interiorPort lane r valid r.lo left) true
  let F := SingleProbe.cost g (SingleProbe.interiorPort lane r valid r.lo left) false
  let M := Fiber.count (TwoProbe.mixedPlan g lane valid left next (Nat.lt_succ_self _)).runs
  change width seams ((List.finRange (n+1)).map p) ≤ b ↔ Fits x n (r.hi-2-r.lo) T F M b
  let addr (i : Fin (n+1)) := Classical.choose (layout.covers (p i))
  have addr_spec (i : Fin (n+1)) : layout.port (addr i) = p i := Classical.choose_spec (layout.covers (p i))
  have mono : bitsMono (layout.port ∘ addr) := by
    intro t i j sorted first
    have prev := adjacent_mono x n adjacent i.val j.val sorted (by have := j.isLt; omega)
    change SingleProbe.bit t (layout.port (addr i)) = true at first
    change SingleProbe.bit t (layout.port (addr j)) = true
    rw [addr_spec] at first ⊢
    exact TwoProbe.observed_order lane (p i).2 (p j).2 (Nat.add_le_add_left prev _) t first
  have eq : layout.port ∘ addr = p := funext addr_spec
  have widthSpec := width_brackets g layout addr mono b
  dsimp only at widthSpec
  rw [eq] at widthSpec
  rw [widthSpec]
  simp only [Budget]
  have single (q : Port widths) (answer : Bool) :
      (∀ plan : Fiber.Plan seams, g.compile [(q,answer)] = some plan → Fiber.count plan.runs ≤ b) ↔
        SingleProbe.cost g q answer ≤ b := by
    constructor
    · exact fun all => all _ (SingleProbe.probePlan_eq ..)
    · intro fit plan compiled
      have equal := Option.some.inj ((SingleProbe.probePlan_eq g q answer).symm.trans compiled)
      cases equal
      exact fit
  rw [single,single]
  have yes := SingleProbe.true_cost_difference g lane valid left (inside 0) (Nat.le_add_right ..)
  have no := SingleProbe.false_cost_difference g lane valid left (inside (Fin.last n)) (Nat.le_add_right ..)
  have first : SingleProbe.cost g (p 0) true = T+x 0 := by
    change _ = T+x 0
    rw [Nat.add_sub_cancel_left] at yes
    exact yes
  have final : F = SingleProbe.cost g (p (Fin.last n)) false + x n := by
    rw [Nat.add_sub_cancel_left] at no
    exact no
  have mixed (i : Fin n) :
      (∀ plan : Fiber.Plan seams, g.compile [(p i.castSucc,false),(p i.succ,true)] = some plan →
        Fiber.count plan.runs ≤ b) ↔ M+(x (i.val+1)-x i.val-1) ≤ b := by
    have sorted := adjacent i.val i.isLt
    have order : r.lo+x i.castSucc.val < r.lo+x i.succ.val := by
      change r.lo+x i.val < r.lo+x (i.val+1)
      omega
    let plan := TwoProbe.mixedPlan g lane valid (inside i.castSucc) (inside i.succ) order
    have compiled : g.compile [(p i.castSucc,false),(p i.succ,true)] = some plan :=
      TwoProbe.mixedPlan_eq g lane valid (inside i.castSucc) (inside i.succ) order
    have count := TwoProbe.mixed_count g lane valid left next (inside i.castSucc) (inside i.succ) order
    rw [Nat.add_sub_add_left] at count
    constructor
    · intro all
      have fit := all plan compiled
      change Fiber.count plan.runs = M + (x (i.val+1)-x i.val-1) at count
      rwa [count] at fit
    · intro fit other found
      rw [← Option.some.inj (compiled.symm.trans found)]
      change Fiber.count plan.runs ≤ b
      change Fiber.count plan.runs = M + (x (i.val+1)-x i.val-1) at count
      rwa [count]
  simp only [first,mixed,Fits]
  constructor
  · rintro ⟨yes,no,between⟩
    exact ⟨yes,within,by omega,fun i h => ⟨adjacent i h,between ⟨i,h⟩⟩⟩
  · rintro ⟨yes,_,no,between⟩
    exact ⟨yes,by omega,fun i => (between i.val i.isLt).2⟩

/-- Direct placement and budget for exactly n+1 probes inside a feasible interval. -/
def placeWithin (g : Geometry seams) (lane : Fin m) (r : Range) (valid : r ∈ supported seams [] lane)
    (room : r.lo+2 < r.hi) (n : Nat) (available : n ≤ r.hi-2-r.lo) :
    (Fin (n+1) → Port widths) × Nat :=
  let (T,F,M) := TwoProbe.baseline g lane r valid room
  let span := r.hi-2-r.lo
  let b := minBudget n span T F M
  let x := place n F M b
  have fits : Fits x n span T F M b := place_fits n span T F M b available (Nat.le_refl _)
  let inside (i : Fin (n+1)) : EndpointSignatures.Range.Internal r (r.lo+x i.val) :=
    ⟨Nat.le_add_right ..,by
      have adjacent (j : Nat) (hj : j < n) := (fits.2.2.2 j hj).1
      have upper := fits.2.1
      have bound := adjacent_mono x n adjacent i.val n (by have := i.isLt; omega) (Nat.le_refl _)
      dsimp [span] at upper
      omega⟩
  (fun i => SingleProbe.interiorPort lane r valid (r.lo+x i.val) (inside i),b)

theorem placeWithin_sound (g : Geometry seams) (layout : Layout widths) (lane : Fin m) (r : Range)
    (valid : r ∈ supported seams [] lane) (room : r.lo+2 < r.hi) (n : Nat) (available : n ≤ r.hi-2-r.lo) :
    let (ports,b) := placeWithin g lane r valid room n available
    width seams ((List.finRange (n+1)).map ports) = b := by
  let data := TwoProbe.baseline g lane r valid room
  let span := r.hi-2-r.lo
  let b := minBudget n span data.1 data.2.1 data.2.2
  let x := place n data.2.1 data.2.2 b
  have fits : Fits x n span data.1 data.2.1 data.2.2 b :=
    place_fits n span data.1 data.2.1 data.2.2 b available (Nat.le_refl _)
  have adjacent (j : Nat) (hj : j < n) := (fits.2.2.2 j hj).1
  let ports := (placeWithin g lane r valid room n available).1
  let target := width seams ((List.finRange (n+1)).map ports)
  have exactAt (cost : Nat) : target ≤ cost ↔ Fits x n span data.1 data.2.1 data.2.2 cost :=
    width_interval_budget g layout lane r valid room x adjacent fits.2.1 cost
  exact Nat.le_antisymm ((exactAt b).mpr fits) ((fits_min ((exactAt target).mp (Nat.le_refl _))).2)

theorem placeWithin_optimal (g : Geometry seams) (layout : Layout widths) (lane : Fin m) (r : Range)
    (valid : r ∈ supported seams [] lane) (room : r.lo+2 < r.hi) (n : Nat) (available : n ≤ r.hi-2-r.lo)
    (x : Nat → Nat) (adjacent : ∀ i < n, x i+1 ≤ x (i+1)) (within : x n ≤ r.hi-2-r.lo) :
    let inside (i : Fin (n+1)) : EndpointSignatures.Range.Internal r (r.lo+x i.val) :=
      ⟨Nat.le_add_right ..,by
        have ordered := adjacent_mono x n adjacent i.val n (by have := i.isLt; omega) (Nat.le_refl _)
        omega⟩
    let p (i : Fin (n+1)) := SingleProbe.interiorPort lane r valid (r.lo+x i.val) (inside i)
    (placeWithin g lane r valid room n available).2 ≤ width seams ((List.finRange (n+1)).map p) := by
  dsimp only
  exact (fits_min ((width_interval_budget g layout lane r valid room x adjacent within _).mp (Nat.le_refl _))).2

end CVLab.ThresholdSeamClosure.ManySpacing

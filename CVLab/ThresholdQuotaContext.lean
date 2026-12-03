import CVLab.ThresholdPairQuota
import CVLab.ThresholdQuotaNormalize

namespace CVLab.ThresholdSeamClosure.GroupBudget.PairQuota

open IndependentChainConditionalBudget (Port Layout)
open QuotaNormalize (Safe)

variable {m : Nat} {widths : Fin m → Nat}

/-- Eliminating fixed groups preserves the context required to optimize the remaining groups. -/
theorem compress_prefix_safe (seams : List (Seam widths)) (fixed varying : List (Group widths))
    (outer : List (Port widths)) (safe : Safe seams (fixed++varying) outer) :
    Safe (compress seams fixed outer).1 varying (compress seams fixed outer).2 := by
  induction fixed generalizing seams outer with
  | nil => exact safe
  | cons a tail ih =>
    have h : Safe seams (a::(tail++varying)) outer := safe
    obtain ⟨apart,remain⟩ := List.pairwise_cons.mp h.2.1
    have admittedA := h.1 a List.mem_cons_self
    have validated : Safe (seams++a.constraints) (tail++varying) (a.ends++outer) := by
      refine ⟨?_,remain,?_⟩
      · intro b used
        exact Group.survives seams b a (apart b used).symm (h.1 b (List.mem_cons_of_mem _ used)) admittedA
      · intro b used p listed
        rcases List.mem_append.mp listed with ends | others
        · exact b.outside_ends a (apart b used).symm p ends
        · exact h.2.2 b (List.mem_cons_of_mem _ used) p others
    exact ih (seams++a.constraints) (a.ends++outer) validated

theorem compress_score (seams : List (Seam widths)) (fixed : List (Group widths))
    (a b : FixedEnds widths) (outer : List (Port widths)) (x y : Nat) :
    compressedWidth seams (fixed++[a.group x,b.group y]) outer =
      score (compress seams fixed outer).1 a b (compress seams fixed outer).2 x y := by
  simp only [compressedWidth,compress,List.foldl_append,score,FixedEnds.cost]

/-- Optimize two quotas with any number of other groups whose quotas and positions are fixed. -/
def optimizeWithFixed (seams : List (Seam widths)) (fixed : List (Group widths)) (a b : FixedEnds widths)
    (outer : List (Port widths)) (budget : Nat) : Option Result :=
  if check seams (fixed++[a.group 1,b.group 1]) outer then
    let summarized := compress seams fixed outer
    optimize summarized.1 a b summarized.2 budget
  else none

theorem optimizeWithFixed_exact (seams : List (Seam widths)) (layout : Layout widths)
    (fixed : List (Group widths)) (a b : FixedEnds widths) (outer : List (Port widths)) (budget : Nat) :
    let safe := Safe seams (fixed++[a.group 1,b.group 1]) outer
    let measure (x y : Nat) := compressedWidth seams (fixed++[a.group x,b.group y]) outer
    match optimizeWithFixed seams fixed a b outer budget with
    | none => ¬ safe ∨ budget < 2
    | some r => safe ∧ Feasible a b budget r.first r.second ∧ r.bound = measure r.first r.second ∧
      ∀ x y, Feasible a b budget x y → r.bound ≤ measure x y := by
  dsimp only
  unfold optimizeWithFixed
  by_cases checked : check seams (fixed++[a.group 1,b.group 1]) outer = true
  · rw [if_pos checked]
    have accepted : Safe seams (fixed++[a.group 1,b.group 1]) outer := (check_exact ..).mp checked
    let summarized := compress seams fixed outer
    have safe := Context.checked.mp ((check_exact ..).mpr
      (compress_prefix_safe seams fixed [a.group 1,b.group 1] outer accepted))
    have spec := optimize_exact summarized.1 layout a b summarized.2 budget
    cases h : optimize summarized.1 a b summarized.2 budget with
    | none =>
      rw [h] at spec
      exact .inr (spec.resolve_left (fun bad => bad safe))
    | some r =>
      rw [h] at spec
      refine ⟨accepted,spec.2.1,?_,?_⟩
      · rw [compress_score]
        exact spec.2.2.1
      · intro x y fits
        rw [compress_score]
        exact spec.2.2.2 x y fits
  · rw [if_neg checked]
    exact .inl (fun safe => checked ((check_exact ..).mpr safe))

def meets (seams : List (Seam widths)) (fixed : List (Group widths)) (a b : FixedEnds widths)
    (outer : List (Port widths)) (target budget : Nat) : Bool :=
  match optimizeWithFixed seams fixed a b outer budget with
  | none => false
  | some r => decide (r.bound ≤ target)

theorem meets_exact (seams : List (Seam widths)) (layout : Layout widths)
    (fixed : List (Group widths)) (a b : FixedEnds widths) (outer : List (Port widths))
    (safe : Safe seams (fixed++[a.group 1,b.group 1]) outer) (target budget : Nat) :
    meets seams fixed a b outer target budget = true ↔
      ∃ x y, Feasible a b budget x y ∧
        compressedWidth seams (fixed++[a.group x,b.group y]) outer ≤ target := by
  have spec := optimizeWithFixed_exact seams layout fixed a b outer budget
  unfold meets
  cases h : optimizeWithFixed seams fixed a b outer budget with
  | none =>
    rw [h] at spec
    constructor
    · intro impossible
      contradiction
    · rintro ⟨x,y,⟨hx,_,hy,_,total⟩,_⟩
      have small := spec.resolve_left (fun forbid => forbid safe)
      omega
  | some r =>
    rw [h] at spec
    simp only [decide_eq_true_eq]
    exact ⟨fun limit => ⟨r.first,r.second,spec.2.1,by
        have same : r.bound = compressedWidth seams (fixed++[a.group r.first,b.group r.second]) outer :=
          spec.2.2.1
        rwa [← same]⟩,
      fun ⟨x,y,fits,small⟩ => Nat.le_trans (spec.2.2.2 x y fits) small⟩

private def optimistic (seams : List (Seam widths)) (a b : FixedEnds widths)
    (outer : List (Port widths)) (target : Nat) : Nat :=
  ((a.leastQuota seams [b.group b.capacity] outer target).map (·-1)).getD (a.capacity+b.capacity+1)

private theorem optimistic_le (seams : List (Seam widths)) (layout : Layout widths) (a b : FixedEnds widths)
    (outer : List (Port widths)) (safe : Context seams a b outer) (target x : Nat)
    (positive : 0 < x) (fits : x ≤ a.capacity) (good : score seams a b outer x b.capacity ≤ target) :
    optimistic seams a b outer target ≤ x := by
  have spec := a.leastQuota_exact seams layout [b.group b.capacity] outer (safe.left b.capacity) target
  unfold optimistic
  cases h : a.leastQuota seams [b.group b.capacity] outer target with
  | none =>
    rw [h] at spec
    exact False.elim (Nat.not_lt_of_ge good (spec x positive fits))
  | some count =>
    rw [h] at spec
    change count-1 ≤ x
    by_cases early : x < count-1
    · exact False.elim (Nat.not_lt_of_ge good (spec.2.2.2 x positive early))
    · exact Nat.le_of_not_gt early

/-- Give each group the benefit of a fully funded partner to obtain a necessary shared quota. -/
def totalFloor (seams : List (Seam widths)) (fixed : List (Group widths)) (a b : FixedEnds widths)
    (outer : List (Port widths)) (target : Nat) : Nat :=
  let context := compress seams fixed outer
  max 2 (min (a.capacity+b.capacity+1)
    (optimistic context.1 a b context.2 target + optimistic context.1 b a context.2 target))

theorem totalFloor_range (seams : List (Seam widths)) (fixed : List (Group widths)) (a b : FixedEnds widths)
    (outer : List (Port widths)) (target : Nat) :
    2 ≤ totalFloor seams fixed a b outer target ∧ totalFloor seams fixed a b outer target ≤ a.capacity+b.capacity+1 := by
  unfold totalFloor
  exact ⟨Nat.le_max_left ..,Nat.max_le.mpr ⟨by
    have := a.capacity_pos
    have := b.capacity_pos
    omega,Nat.min_le_left ..⟩⟩

theorem totalFloor_lower (seams : List (Seam widths)) (layout : Layout widths)
    (fixed : List (Group widths)) (a b : FixedEnds widths) (outer : List (Port widths))
    (safe : Safe seams (fixed++[a.group 1,b.group 1]) outer) (target x y : Nat)
    (h : Feasible a b (a.capacity+b.capacity) x y)
    (good : compressedWidth seams (fixed++[a.group x,b.group y]) outer ≤ target) :
    totalFloor seams fixed a b outer target ≤ x+y := by
  let c := compress seams fixed outer
  have legal : Context c.1 a b c.2 := Context.checked.mp ((check_exact ..).mpr
    (compress_prefix_safe seams fixed [a.group 1,b.group 1] outer safe))
  rw [compress_score] at good
  change score c.1 a b c.2 x y ≤ target at good
  have leftB := optimistic_le c.1 layout a b c.2 legal target x h.1 h.2.1
    (Nat.le_trans (score_right_mono legal layout x h.2.2.2.1) good)
  have swapped : score c.1 b a c.2 y x ≤ target :=
    Nat.le_trans (Nat.le_of_eq (score_swap legal layout x y).symm) good
  have rightB := optimistic_le c.1 layout b a c.2 legal.swap target y h.2.2.1 h.2.2.2.1
    (Nat.le_trans (score_right_mono legal.swap layout y h.2.1) swapped)
  unfold totalFloor
  exact Nat.max_le.mpr ⟨Nat.add_le_add h.1 h.2.2.1,
    Nat.le_trans (Nat.min_le_right ..) (Nat.add_le_add leftB rightB)⟩

def totalSearch (seams : List (Seam widths)) (fixed : List (Group widths)) (a b : FixedEnds widths)
    (outer : List (Port widths)) (target : Nat) : MonotoneSearch.Result :=
  MonotoneSearch.search (meets seams fixed a b outer target)
    (totalFloor seams fixed a b outer target) (a.capacity+b.capacity+1)

def leastTotal (seams : List (Seam widths)) (fixed : List (Group widths)) (a b : FixedEnds widths)
    (outer : List (Port widths)) (target : Nat) : Option (Nat × Result) :=
  let n := (totalSearch seams fixed a b outer target).index
  if n ≤ a.capacity+b.capacity then
    (optimizeWithFixed seams fixed a b outer n).map (fun r => (n,r))
  else none

/-- Find the smallest shared gap budget meeting a target on the second batch. -/
theorem leastTotal_exact (seams : List (Seam widths)) (layout : Layout widths)
    (fixed : List (Group widths)) (a b : FixedEnds widths) (outer : List (Port widths))
    (safe : Safe seams (fixed++[a.group 1,b.group 1]) outer) (target : Nat) :
    let cap := a.capacity+b.capacity
    let good (x y : Nat) := compressedWidth seams (fixed++[a.group x,b.group y]) outer ≤ target
    match leastTotal seams fixed a b outer target with
    | none => ∀ x y, Feasible a b cap x y → ¬ good x y
    | some (budget,r) =>
      Feasible a b budget r.first r.second ∧
        r.bound = compressedWidth seams (fixed++[a.group r.first,b.group r.second]) outer ∧
        r.bound ≤ target ∧ ∀ x y, Feasible a b cap x y → good x y → budget ≤ x+y := by
  dsimp only
  let cap := a.capacity+b.capacity
  let pred := meets seams fixed a b outer target
  have sound (n : Nat) := meets_exact seams layout fixed a b outer safe target n
  have mono (i j : Nat) (order : i ≤ j) (holds : pred i = true) : pred j = true := by
    obtain ⟨x,y,⟨x0,x1,y0,y1,total⟩,bound⟩ := (sound i).mp holds
    exact (sound j).mpr ⟨x,y,⟨x0,x1,y0,y1,Nat.le_trans total order⟩,bound⟩
  let n := (totalSearch seams fixed a b outer target).index
  let floor := totalFloor seams fixed a b outer target
  have range : floor ≤ cap+1 := (totalFloor_range seams fixed a b outer target).2
  have search := MonotoneSearch.search_spec pred mono floor (cap+1) range
  change floor ≤ n ∧ n ≤ cap+1 ∧ _ at search
  have lower (x y : Nat) (valid : Feasible a b cap x y)
      (under : compressedWidth seams (fixed++[a.group x,b.group y]) outer ≤ target) :
      n ≤ x+y := by
    by_cases earlier : x+y < n
    · have enough := totalFloor_lower seams layout fixed a b outer safe target x y valid under
      obtain ⟨x0,x1,y0,y1,_⟩ := valid
      have no := search.2.2.1 (x+y) enough earlier
      have yes : pred (x+y) = true := (sound _).mpr ⟨x,y,⟨x0,x1,y0,y1,Nat.le_refl _⟩,under⟩
      rw [yes] at no
      contradiction
    · exact Nat.le_of_not_gt earlier
  unfold leastTotal
  by_cases found : n ≤ cap
  · rw [if_pos (show (totalSearch seams fixed a b outer target).index ≤ a.capacity+b.capacity from found)]
    have yes : pred n = true := search.2.2.2 n (Nat.le_refl _) (by omega)
    have spec := optimizeWithFixed_exact seams layout fixed a b outer n
    have flag : (match optimizeWithFixed seams fixed a b outer n with
      | none => false | some r => decide (r.bound ≤ target)) = true := yes
    cases result : optimizeWithFixed seams fixed a b outer n with
    | none => rw [result] at flag; contradiction
    | some r =>
      rw [result] at flag spec
      exact ⟨spec.2.1,spec.2.2.1,of_decide_eq_true flag,lower⟩
  · rw [if_neg (show ¬ (totalSearch seams fixed a b outer target).index ≤ a.capacity+b.capacity from found)]
    intro x y valid under
    have enough := lower x y valid under
    have atMost := valid.2.2.2.2
    omega

theorem totalSearch_calls (seams : List (Seam widths)) (fixed : List (Group widths))
    (a b : FixedEnds widths) (outer : List (Port widths)) (target bits : Nat)
    (small : a.capacity+b.capacity+1-totalFloor seams fixed a b outer target < 2^bits) :
    (totalSearch seams fixed a b outer target).comparisons ≤ bits :=
  MonotoneSearch.comparison_bound _ _ _ _ small

end CVLab.ThresholdSeamClosure.GroupBudget.PairQuota

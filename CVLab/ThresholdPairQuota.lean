import CVLab.QuotientRuns
import CVLab.LeastScore
import CVLab.ThresholdGroupQuota
import CVLab.ThresholdGroupCheck

namespace CVLab.ThresholdSeamClosure.GroupBudget.PairQuota

open EndpointSignatures
open IndependentChainConditionalBudget (Port Layout)

variable {m : Nat} {widths : Fin m → Nat}

structure Context (seams : List (Seam widths)) (a b : FixedEnds widths) (outer : List (Port widths)) : Prop where
  first : a.piece ∈ supported seams [] a.lane
  second : b.piece ∈ supported seams [] b.lane
  separated : (a.group 1).Separate (b.group 1)
  outsideA : OutsidePorts a.lane a.piece outer
  outsideB : OutsidePorts b.lane b.piece outer

variable {seams : List (Seam widths)} {a b : FixedEnds widths} {outer : List (Port widths)}

theorem Context.checked :
    check seams [a.group 1,b.group 1] outer = true ↔ Context seams a b outer := by
  rw [check_exact]
  simp [admitted,separatedFrom]
  constructor
  · rintro ⟨⟨first,second⟩,apart,outsideA,outsideB⟩
    exact ⟨first,second,apart,outsideA,outsideB⟩
  · exact fun c => ⟨⟨c.first,c.second⟩,c.separated,c.outsideA,c.outsideB⟩

theorem Context.swap (safe : Context seams a b outer) : Context seams b a outer :=
  ⟨safe.second,safe.first,safe.separated.symm,safe.outsideB,safe.outsideA⟩

private theorem Context.left_group (safe : Context seams a b outer) (other : Group widths)
    (lane : other.lane = b.lane) (piece : other.piece = b.piece) :
    a.Compatible seams [other] outer := by
  have first : (a.group 1).piece ∈ supported seams [] (a.group 1).lane := safe.first
  have second : other.piece ∈ supported seams [] other.lane := by rw [piece,lane]; exact safe.second
  have apart : (a.group 1).Separate other := by
    unfold Group.Separate
    rw [lane,piece]
    exact safe.separated
  have outsideA : OutsidePorts (a.group 1).lane (a.group 1).piece outer := safe.outsideA
  have outsideB : OutsidePorts other.lane other.piece outer := by rw [lane,piece]; exact safe.outsideB
  simp [FixedEnds.Compatible,admitted,separatedFrom,List.pairwise_cons]
  exact ⟨⟨first,second⟩,apart,outsideA,outsideB⟩

theorem Context.left (safe : Context seams a b outer) (j : Nat) :
    a.Compatible seams [b.group j] outer :=
  safe.left_group _ rfl rfl

def score (seams : List (Seam widths)) (a b : FixedEnds widths) (outer : List (Port widths)) (x y : Nat) : Nat :=
  a.cost seams [b.group y] outer x

theorem score_exact (safe : Context seams a b outer) (layout : Layout widths) (x y : Nat) :
    score seams a b outer x y =
      width seams ((a.group x).markers ++ ((b.group y).markers ++ outer)) := by
  simpa only [score,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
    a.cost_exact seams layout [b.group y] outer (safe.left y) x

theorem score_swap (safe : Context seams a b outer) (layout : Layout widths) (x y : Nat) :
    score seams a b outer x y = score seams b a outer y x := by
  rw [score_exact safe layout,score_exact safe.swap layout]
  exact portSet_width seams layout _ _ (fun p => by simp only [List.mem_append,or_left_comm])

theorem score_left_mono (safe : Context seams a b outer) (layout : Layout widths)
    {x x' : Nat} (y : Nat) (more : x ≤ x') : score seams a b outer x' y ≤ score seams a b outer x y :=
  a.cost_mono seams layout [b.group y] outer (safe.left y) x x' more

theorem score_right_mono (safe : Context seams a b outer) (layout : Layout widths)
    (x : Nat) {y y' : Nat} (more : y ≤ y') : score seams a b outer x y' ≤ score seams a b outer x y := by
  rw [score_swap safe layout x y',score_swap safe layout x y]
  exact score_left_mono safe.swap layout x more

theorem score_left_eq (safe : Context seams a b outer) (layout : Layout widths)
    {x x' : Nat} (y : Nat) (live : 0 < x) (live' : 0 < x')
    (fits : x ≤ a.capacity) (fits' : x' ≤ a.capacity)
    (quotient : (a.capacity-1)/x = (a.capacity-1)/x') :
    score seams a b outer x y = score seams a b outer x' y := by
  apply a.cost_same_gap seams layout [b.group y] outer (safe.left y)
  rw [a.gaps_exact x live fits,a.gaps_exact x' live' fits',gapSize_eq_div live a.capacity_pos,
    gapSize_eq_div live' a.capacity_pos,quotient]

/-- Balanced score is a lower bound for every placement with the given ends and counts. -/
theorem score_le_placements (safe : Context seams a b outer) (layout : Layout widths) {x y : Nat}
    (pa : Placement a.piece x) (pb : Placement b.piece y) (px : 0 < x) (py : 0 < y)
    (aLeft : pa.coord 0 = a.first) (aRight : pa.coord x = a.last)
    (bLeft : pb.coord 0 = b.first) (bRight : pb.coord y = b.last) :
    score seams a b outer x y ≤
      width seams (pa.markers a.lane safe.first ++ (pb.markers b.lane safe.second ++ outer)) := by
  obtain ⟨j,widest⟩ := pb.has_widest py
  let gb : Group widths := ⟨b.lane,b.piece,b.cap,y,pb,j,widest⟩
  have aSafe := safe.left_group gb rfl rfl
  have stepA := a.cost_le_placement seams layout [gb] outer aSafe pa px aLeft aRight safe.first
  have exactA := a.cost_exact seams layout [gb] outer aSafe x
  have stepB := b.cost_le_placement seams layout [a.group x] outer (safe.swap.left x) pb py bLeft bRight safe.second
  have switch :
      width seams (pb.markers b.lane safe.second ++ ((a.group x).markers ++ outer)) =
        width seams ((a.group x).markers ++ (pb.markers b.lane safe.second ++ outer)) :=
    portSet_width seams layout _ _ (fun p => by simp only [List.mem_append,or_left_comm])
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at stepA exactA stepB
  change a.cost seams [gb] outer x ≤ _ at stepA
  rw [exactA] at stepA
  change width seams ((a.group x).markers ++ (pb.markers b.lane safe.second ++ outer)) ≤ _ at stepA
  change score seams b a outer y x ≤ _ at stepB
  rw [score_swap safe.swap layout,switch] at stepB
  exact Nat.le_trans stepB stepA

def spent (a b : FixedEnds widths) (budget : Nat) : Nat := min budget (a.capacity+b.capacity)
def lower (a b : FixedEnds widths) (budget : Nat) : Nat := max 1 (spent a b budget-b.capacity)
def stop (a b : FixedEnds widths) (budget : Nat) : Nat := min a.capacity (spent a b budget-1)+1

def Feasible (a b : FixedEnds widths) (budget x y : Nat) : Prop :=
  0 < x ∧ x ≤ a.capacity ∧ 0 < y ∧ y ≤ b.capacity ∧ x+y ≤ budget

theorem feasible_from (a b : FixedEnds widths) (budget x : Nat)
    (lo : lower a b budget ≤ x) (hi : x < stop a b budget) :
    Feasible a b budget x (spent a b budget-x) := by
  have budgetBand : spent a b budget ≤ budget := Nat.min_le_left ..
  have min : x ≤ min a.capacity (spent a b budget-1) := Nat.le_of_lt_succ hi
  unfold lower at lo
  rw [Nat.max_le] at lo
  have upper := Nat.le_min.mp min
  have positive := a.capacity_pos
  unfold Feasible
  omega

theorem nonempty (a b : FixedEnds widths) (budget : Nat) (enough : 2 ≤ budget) :
    lower a b budget < stop a b budget := by
  have aPos := a.capacity_pos
  have bPos := b.capacity_pos
  have upper : spent a b budget ≤ a.capacity+b.capacity := Nat.min_le_right ..
  have enoughSpent : 2 ≤ spent a b budget := Nat.le_min.mpr ⟨enough,by omega⟩
  unfold lower stop
  apply Nat.lt_succ_of_le
  rw [Nat.max_le]
  exact ⟨Nat.le_min.mpr ⟨aPos,by omega⟩,Nat.le_min.mpr ⟨by omega,by omega⟩⟩

theorem extend (a b : FixedEnds widths) (budget x y : Nat) (fits : Feasible a b budget x y) :
    ∃ p, lower a b budget ≤ p ∧ p < stop a b budget ∧ x ≤ p ∧ y ≤ spent a b budget-p := by
  let s := spent a b budget
  have ⟨xPos,xHi,yPos,yHi,both⟩ := fits
  have lowerS : x+y ≤ s := Nat.le_min.mpr ⟨both,Nat.add_le_add xHi yHi⟩
  have upperS : s ≤ a.capacity+b.capacity := Nat.min_le_right ..
  let p := min a.capacity (s-y)
  have hp1 : x ≤ p := Nat.le_min.mpr ⟨xHi,by omega⟩
  have hp2 := Nat.min_le_right a.capacity (s-y)
  have hp3 : s-b.capacity ≤ p := Nat.le_min.mpr ⟨by omega,by omega⟩
  refine ⟨p,Nat.max_le.mpr ⟨Nat.le_trans xPos hp1,hp3⟩,?_ ,hp1,by omega⟩
  exact Nat.lt_succ_of_le (Nat.le_min.mpr ⟨Nat.min_le_left ..,by omega⟩)

def candidates (a b : FixedEnds widths) (budget : Nat) : List Nat :=
  QuotientRuns.starts (a.capacity-1) (lower a b budget) (stop a b budget)

def pick (seams : List (Seam widths)) (a b : FixedEnds widths) (outer : List (Port widths))
    (budget : Nat) : Option (Nat × Nat) :=
  LeastScore.select ((candidates a b budget).map (fun x => (x,score seams a b outer x (spent a b budget-x))))

structure Result where
  first : Nat
  second : Nat
  bound : Nat
  deriving Repr, BEq

/-- The total budget counts gaps, with one additional mark per group. -/
def optimize (seams : List (Seam widths)) (a b : FixedEnds widths) (outer : List (Port widths))
    (budget : Nat) : Option Result :=
  if check seams [a.group 1,b.group 1] outer then
    (pick seams a b outer budget).map (fun (x,cost) => ⟨x,spent a b budget-x,cost⟩)
  else none

theorem candidate_sound {budget x : Nat} (found : x ∈ candidates a b budget) :
    Feasible a b budget x (spent a b budget-x) := by
  obtain ⟨lo,hi⟩ := QuotientRuns.member _ _ _ x found
  exact feasible_from a b budget x lo hi

theorem candidate_covers (safe : Context seams a b outer) (layout : Layout widths)
    {budget x y : Nat} (fits : Feasible a b budget x y) :
    ∃ p ∈ candidates a b budget, score seams a b outer p (spent a b budget-p) ≤ score seams a b outer x y := by
  obtain ⟨full,lo,hi,leX,leY⟩ := extend a b budget x y fits
  have positive : 0 < lower a b budget := Nat.le_max_left ..
  obtain ⟨start,listed,le,same⟩ := QuotientRuns.covers (a.capacity-1) _ _ full positive lo hi
  have startFits := candidate_sound listed
  have fullFits := feasible_from a b budget full lo hi
  let ys := spent a b budget-start
  let yf := spent a b budget-full
  refine ⟨start,listed,?_⟩
  have stable := score_left_eq safe layout ys startFits.1 fullFits.1 startFits.2.1 fullFits.2.1 same
  rw [stable]
  exact Nat.le_trans (score_right_mono safe layout full (show yf ≤ ys by omega))
    (Nat.le_trans (score_left_mono safe layout yf leX) (score_right_mono safe layout x leY))

private theorem pick_exact (safe : Context seams a b outer) (layout : Layout widths) (budget : Nat) :
    match pick seams a b outer budget with
    | none => budget < 2
    | some (x,bound) => Feasible a b budget x (spent a b budget-x) ∧
      bound = score seams a b outer x (spent a b budget-x) ∧
      ∀ p q, Feasible a b budget p q → bound ≤ score seams a b outer p q := by
  let measure (x : Nat) := (x,score seams a b outer x (spent a b budget-x))
  let items := (candidates a b budget).map measure
  have eq : LeastScore.select items = pick seams a b outer budget := rfl
  have spec := LeastScore.select_exact items
  rw [eq] at spec
  cases result : pick seams a b outer budget with
  | none =>
    rw [result] at spec
    by_cases enough : 2 ≤ budget
    · have interval := nonempty a b budget enough
      have available : lower a b budget ∈ candidates a b budget := by
        rw [candidates,QuotientRuns.starts,if_pos interval]
        exact List.mem_cons_self
      have hit : measure (lower a b budget) ∈ items := List.mem_map_of_mem available
      rw [spec] at hit
      contradiction
    · exact Nat.lt_of_not_ge enough
  | some point =>
    rw [result] at spec
    obtain ⟨listed,small⟩ := spec
    obtain ⟨start,used,equal⟩ := List.mem_map.mp listed
    subst point
    refine ⟨candidate_sound used,rfl,fun x y fits => ?_⟩
    obtain ⟨p,seen,order⟩ := candidate_covers safe layout fits
    have inner : measure p ∈ items := List.mem_map_of_mem seen
    have compared := small (measure p) inner
    dsimp only [measure] at compared ⊢
    exact Nat.le_trans compared order

theorem optimize_exact (seams : List (Seam widths)) (layout : Layout widths)
    (a b : FixedEnds widths) (outer : List (Port widths)) (budget : Nat) :
    match optimize seams a b outer budget with
    | none => ¬ Context seams a b outer ∨ budget < 2
    | some r => Context seams a b outer ∧ Feasible a b budget r.first r.second ∧
      r.bound = score seams a b outer r.first r.second ∧
      ∀ x y, Feasible a b budget x y → r.bound ≤ score seams a b outer x y := by
  unfold optimize
  by_cases checked : check seams [a.group 1,b.group 1] outer = true
  · rw [if_pos checked]
    have safe := (Context.checked).mp checked
    have spec := pick_exact safe layout budget
    cases h : pick seams a b outer budget with
    | none =>
      rw [h] at spec
      exact Or.inr spec
    | some point =>
      rw [h] at spec
      exact ⟨safe,spec⟩
  · rw [if_neg checked]
    exact Or.inl (fun safe => checked (Context.checked.mpr safe))

theorem optimize_le_placements (layout : Layout widths) {budget : Nat} {r : Result}
    (found : optimize seams a b outer budget = some r) {x y : Nat} (fits : Feasible a b budget x y)
    (pa : Placement a.piece x) (pb : Placement b.piece y)
    (aLeft : pa.coord 0 = a.first) (aRight : pa.coord x = a.last)
    (bLeft : pb.coord 0 = b.first) (bRight : pb.coord y = b.last) :
    ∃ safe : Context seams a b outer,
      r.bound ≤ width seams (pa.markers a.lane safe.first ++ (pb.markers b.lane safe.second ++ outer)) := by
  have exact := optimize_exact seams layout a b outer budget
  rw [found] at exact
  exact ⟨exact.1,Nat.le_trans (exact.2.2.2 x y fits)
    (score_le_placements exact.1 layout pa pb fits.1 fits.2.2.1 aLeft aRight bLeft bRight)⟩

theorem optimize_physical (layout : Layout widths) {budget : Nat} {r : Result}
    (found : optimize seams a b outer budget = some r) (source : List (Fin layout.size))
    (addresses : source.map layout.port =
      (a.group r.first).markers ++ ((b.group r.second).markers ++ outer))
    (rule : Rule) (rules : rule = life ∨ rule = highLife) (clock second : Nat) :
    PhysicalSecondBatchBudget seams layout rule clock source second ↔ r.bound ≤ second := by
  have spec := optimize_exact seams layout a b outer budget
  rw [found] at spec
  rw [width_physical seams layout source rule rules clock second,addresses,
    ← score_exact spec.1 layout,← spec.2.2.1]

theorem candidate_count (a b : FixedEnds widths) (budget pivot : Nat) :
    (candidates a b budget).length ≤ pivot+(a.capacity-1)/(pivot+1)+1 := by
  have positive : 0 < lower a b budget := Nat.le_max_left ..
  have bound := QuotientRuns.length_pivot (a.capacity-1) (lower a b budget) (stop a b budget) pivot positive
  unfold candidates
  omega

theorem candidate_count_range (a b : FixedEnds widths) (budget : Nat) :
    (candidates a b budget).length ≤ stop a b budget-lower a b budget :=
  QuotientRuns.length_range ..

theorem candidate_count_square (a b : FixedEnds widths) (budget pivot : Nat)
    (small : a.capacity-1 < (pivot+1)*(pivot+1)) :
    (candidates a b budget).length ≤ 2*pivot+1 := by
  have ratio : (a.capacity-1)/(pivot+1) < pivot+1 :=
    (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ pivot)).mpr small
  have bound := candidate_count a b budget pivot
  omega

end CVLab.ThresholdSeamClosure.GroupBudget.PairQuota

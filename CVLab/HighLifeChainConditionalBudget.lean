import CVLab.HighLifeChainQueries
import CVLab.HighLifeSparseWitnessSpecialize

namespace CVLab.HighLifeRowBlocks.Clause.Chain

variable {n : Nat}

/-- Intersect the current threshold interval with one observed marker. -/
private def boundsStep (sample : Fin n → Bool) (span : Nat × Nat) (i : Fin n) : Nat × Nat :=
  if sample i then (span.1, min span.2 i.val) else (max span.1 (i.val+1), span.2)

def markerBoundsIn (key : List (Fin n)) (sample : Fin n → Bool) (initial : Nat × Nat) : Nat × Nat :=
  key.foldl (boundsStep sample) initial

def markerBounds (outer : List (Fin n)) (t : Fin (n+1)) : Nat × Nat :=
  markerBoundsIn outer (bits t) (0,n)

theorem markerBounds_singleton (i : Fin n) (t : Fin (n+1)) :
    markerBounds [i] t = if bits t i then (0,i.val) else (i.val+1,n) := by
  cases hit : bits t i <;> simp [markerBounds,markerBoundsIn,boundsStep,hit,Nat.min_eq_right (Nat.le_of_lt i.isLt)]

private theorem boundsStep_exact (t w : Fin (n+1)) (span : Nat × Nat) (i : Fin n) :
    (boundsStep (bits t) span i).1 ≤ w.val ∧ w.val ≤ (boundsStep (bits t) span i).2 ↔
      (span.1 ≤ w.val ∧ w.val ≤ span.2) ∧ bits w i = bits t i := by
  cases h : bits t i <;> simp only [boundsStep, h, Bool.false_eq_true, if_false, if_true, Nat.max_le, Nat.le_min] <;>
    simp [bits] <;> omega

theorem markerBoundsIn_exact (outer : List (Fin n)) (t w : Fin (n+1)) (span : Nat × Nat) :
    let result := markerBoundsIn outer (bits t) span
    result.1 ≤ w.val ∧ w.val ≤ result.2 ↔
      (span.1 ≤ w.val ∧ w.val ≤ span.2) ∧ ∀ i ∈ outer, bits w i = bits t i := by
  induction outer generalizing span with
  | nil => simp [markerBoundsIn]
  | cons i tail ih =>
    have tailExact := ih (boundsStep (bits t) span i)
    dsimp only at tailExact
    unfold markerBoundsIn at tailExact ⊢
    dsimp only [List.foldl_cons]
    rw [tailExact, boundsStep_exact]
    simp [and_assoc]

theorem markerBounds_exact (outer : List (Fin n)) (t w : Fin (n+1)) :
    (markerBounds outer t).1 ≤ w.val ∧ w.val ≤ (markerBounds outer t).2 ↔
      outer.map (bits w) = outer.map (bits t) := by
  have exactBounds := markerBoundsIn_exact outer t w (0,n)
  dsimp only at exactBounds
  rw [markerBounds, exactBounds, List.map_inj_left]
  simp [Nat.le_of_lt_succ w.isLt]

theorem markerBoundsIn_congr (key : List (Fin n)) (a b : Fin n → Bool) (initial : Nat × Nat)
    (same : ∀ i ∈ key, a i = b i) :
    markerBoundsIn key a initial = markerBoundsIn key b initial := by
  induction key generalizing initial with
  | nil => rfl
  | cons head tail ih =>
    have answer := same head (by simp)
    have start : boundsStep a initial head = boundsStep b initial head := by simp [boundsStep,answer]
    change markerBoundsIn tail a (boundsStep a initial head) = markerBoundsIn tail b (boundsStep b initial head)
    rw [start]
    exact ih _ (fun i listed => same i (List.mem_cons_of_mem _ listed))

theorem markerBoundsIn_upper (key : List (Fin n)) (sample : Fin n → Bool) (initial : Nat × Nat) :
    (markerBoundsIn key sample initial).2 ≤ initial.2 := by
  induction key generalizing initial with
  | nil => exact Nat.le_refl _
  | cons i tail ih =>
    apply Nat.le_trans (ih (boundsStep sample initial i))
    cases observed : sample i <;> simp [boundsStep,observed,Nat.min_le_left]

/-- Consecutive thresholds make every nonconstant coordinate indispensable in its fiber. -/
theorem interval_markers (lo hi : Nat) (key : List (Fin n)) :
    (∀ a b : Fin (n+1), lo ≤ a.val → a.val ≤ hi → lo ≤ b.val → b.val ≤ hi →
      (∀ i ∈ key, bits a i = bits b i) → a = b) ↔ ∀ i : Fin n, lo ≤ i.val → i.val < hi → i ∈ key := by
  constructor
  · intro determines i above below
    apply Decidable.byContradiction
    intro missing
    let a : Fin (n+1) := ⟨i.val,by omega⟩
    let b : Fin (n+1) := ⟨i.val+1,by omega⟩
    have same := determines a b above (by dsimp [a]; omega) (by dsimp [b]; omega) (by dsimp [b]; omega)
      (fun j mem => by
        have distinct : i.val ≠ j.val := fun eq => missing ((Fin.ext eq).symm ▸ mem)
        have gate : i.val ≤ j.val ↔ i.val+1 ≤ j.val := by omega
        simp [bits,a,b,gate])
    have clash := congrArg Fin.val same
    dsimp [a,b] at clash
    omega
  · intro contains a b lowA highA lowB highB same
    have notEarlier (x y : Fin (n+1)) (lox : lo ≤ x.val) (hiy : y.val ≤ hi)
        (agree : ∀ i ∈ key, bits x i = bits y i) : ¬x.val < y.val := by
      intro lt
      let i : Fin n := ⟨x.val,by omega⟩
      have conflicting := agree i (contains i lox (by dsimp [i]; omega))
      simp [bits, i, Nat.not_le_of_lt lt] at conflicting
    apply Fin.ext
    have ab := notEarlier a b lowA highB same
    have ba := notEarlier b a lowB highA (fun i listed => (same i listed).symm)
    omega


def FiberWidthAtMost (outer : List (Fin n)) (b : Nat) : Prop :=
  ∀ a c : Fin (n+1), a.val ≤ c.val → outer.map (bits a) = outer.map (bits c) → c.val-a.val ≤ b

private theorem markedBetween (outer : List (Fin n)) (a c : Fin (n+1)) (order : a.val ≤ c.val) :
    outer.map (bits a) = outer.map (bits c) ↔ ¬ ∃ i ∈ outer, a.val ≤ i.val ∧ i.val < c.val := by
  rw [List.map_inj_left]
  constructor
  · rintro same ⟨i, listed, lo, hi⟩
    have impossible := same i listed
    simp [bits, lo, Nat.not_le_of_lt hi] at impossible
  · intro none i listed
    have no : ¬(a.val ≤ i.val ∧ i.val < c.val) := fun bad => none ⟨i,listed,bad⟩
    unfold bits
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

private theorem lower_batches (outer : List (Fin n)) {p b : Nat} (cap : outer.length ≤ p)
    (fiber : FiberWidthAtMost outer b) : n+1 ≤ (p+1)*(b+1) := by
  apply Nat.le_of_not_gt
  intro tooSmall
  let size := b+1
  have positive : 0 < size := Nat.succ_pos b
  change (p+1)*size < n+1 at tooSmall
  have covers (j : Fin (p+1)) : j.val ∈ outer.map (fun i => i.val / size) := by
    let lo := j.val * size
    let hi := (j.val + 1) * size
    have before : hi ≤ n := by
      apply Nat.le_trans (Nat.mul_le_mul_right size (Nat.succ_le_of_lt j.isLt))
      omega
    have span : hi = lo + size := by simp [hi, lo, Nat.add_mul]
    let a : Fin (n+1) := ⟨lo,by omega⟩
    let c : Fin (n+1) := ⟨hi,by omega⟩
    have order : a.val ≤ c.val := by dsimp [a,c]; omega
    have witness : ∃ i ∈ outer, a.val ≤ i.val ∧ i.val < c.val := by
      apply Classical.byContradiction
      intro missing
      have work := fiber a c order ((markedBetween outer a c order).mpr missing)
      change hi-lo ≤ b at work
      omega
    obtain ⟨i, listed, after, earlier⟩ := witness
    apply List.mem_map.mpr
    refine ⟨i,listed,Nat.le_antisymm ?_ ?_⟩
    · apply Nat.le_of_lt_succ
      exact (Nat.div_lt_iff_lt_mul positive).mpr earlier
    · exact (Nat.le_div_iff_mul_le positive).mpr after
  have bound := nodup_length_of_subset (List.range (p+1)) (outer.map (fun i => i.val / size))
    List.nodup_range (fun j listed => covers ⟨j,List.mem_range.mp listed⟩)
  simp only [List.length_range, List.length_map] at bound
  omega

/-- Mark the boundary between successive blocks of at most `b+1` thresholds. -/
def balancedMarkers (n p b : Nat) : List (Fin n) :=
  (List.range p).filterMap fun j =>
    let i := (j+1)*(b+1)-1
    if inside : i < n then some ⟨i,inside⟩ else none

theorem balancedMarkers_cost {p b : Nat} (fits : n+1 ≤ (p+1)*(b+1)) :
    (balancedMarkers n p b).length ≤ p ∧ FiberWidthAtMost (balancedMarkers n p b) b := by
  let size := b+1
  have positive : 0 < size := Nat.succ_pos b
  change n+1 ≤ (p+1)*size at fits
  constructor
  · simpa [balancedMarkers] using List.length_filterMap_le (l := List.range p)
      (f := fun j => if h : (j+1)*size-1 < n then some (⟨_,h⟩ : Fin n) else none)
  · intro a c order same
    apply Nat.le_of_not_gt
    intro gap
    let j := a.val / size + 1
    have beyond : a.val < j*size := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)
    have before : j*size ≤ c.val := by
      have prev : a.val/size*size ≤ a.val := Nat.div_mul_le_self _ _
      dsimp only [j]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    let i : Fin n := ⟨j*size-1,by have := c.isLt; omega⟩
    have limit : j < p+1 := by
      apply Nat.lt_of_mul_lt_mul_right (a := size)
      have last := c.isLt
      omega
    have atLeast : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le _)
    have name : j-1+1 = j := by omega
    have listed : i ∈ balancedMarkers n p b := by
      apply List.mem_filterMap.mpr
      refine ⟨j-1, List.mem_range.mpr (by omega), ?_⟩
      rw [name]
      exact dif_pos i.isLt
    exact ((markedBetween _ a c order).mp same) ⟨i,listed,by dsimp [i]; omega,by dsimp [i]; omega⟩

theorem two_stage_budget (n p b : Nat) :
    (∃ outer : List (Fin n), outer.length ≤ p ∧ FiberWidthAtMost outer b) ↔ n+1 ≤ (p+1)*(b+1) := by
  constructor
  · rintro ⟨outer, cap, widths⟩
    exact lower_batches outer cap widths
  · intro fits
    exact ⟨balancedMarkers n p b, balancedMarkers_cost fits⟩

theorem markerBounds_upper (outer : List (Fin n)) (t : Fin (n+1)) :
    (markerBounds outer t).2 ≤ n := markerBoundsIn_upper outer (bits t) (0,n)

def intervalKey {n : Nat} (lo hi : Nat) (inside : hi ≤ n) : List (Fin n) :=
  (List.finRange (hi-lo)).map fun i => ⟨lo+i.val,by have := i.isLt; omega⟩

theorem mem_intervalKey (lo hi : Nat) (inside : hi ≤ n) (i : Fin n) :
    i ∈ intervalKey lo hi inside ↔ lo ≤ i.val ∧ i.val < hi := by
  constructor
  · intro found
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp found
    change lo ≤ lo+j.val ∧ lo+j.val < hi
    have := j.isLt
    omega
  · rintro ⟨low,high⟩
    exact List.mem_map.mpr ⟨⟨i.val-lo,by omega⟩, mem_finRange _, Fin.ext (by dsimp; omega)⟩

theorem intervalKey_distinct (lo hi : Nat) (inside : hi ≤ n) :
    (intervalKey lo hi inside).Nodup := by
  apply List.pairwise_map.mpr
  apply (finRange_distinct (hi-lo)).imp
  intro a b ab same
  apply ab
  apply Fin.ext
  have indices := congrArg Fin.val same
  dsimp at indices
  omega

def allMarkersPlan (n : Nat) : ProjectedWitness n :=
  (WitnessTransfer.identity n).project (summarizeLocal (clauses n) id) (List.finRange n)

private theorem markerRoot_closed (n : Nat) : (summarizeLocal (clauses n) id).Closed := by
  unfold summarizeLocal
  exact summarize_closed _ _

private theorem allMarkersPlan_read {v : Fin n → Bool} (legal : (summarizeLocal (clauses n) id).Accepts v) :
    (allMarkersPlan n).read ((allMarkersPlan n).input v) = (List.finRange n).map v := by
  rw [allMarkersPlan, WitnessTransfer.project_exact _ _ (markerRoot_closed n) _ v legal, WitnessTransfer.run_identity]

private theorem bits_injective {a c : Fin (n+1)} (same : (List.finRange n).map (bits a) = (List.finRange n).map (bits c)) :
    a = c := (fixed_markers (List.finRange n)).mpr mem_finRange a c (List.map_inj_left.mp same)

theorem conditional_key_width (outer : List (Fin n)) (t : Fin (n+1)) :
    let root := summarizeLocal (clauses n) id
    let span := markerBounds outer t
    ((allMarkersPlan n).specialize root outer (bits t)).key.length = span.2-span.1 := by
  dsimp only
  let root := summarizeLocal (clauses n) id
  let span := markerBounds outer t
  let base := allMarkersPlan n
  have legal (t : Fin (n+1)) : root.Accepts (bits t) := (summary_thresholds _).mpr ⟨t,rfl⟩
  let short := (base.specialize root outer (bits t)).key
  have optimal := base.specialize_minimal root (markerRoot_closed n) outer (bits t) (legal t)
  have exactModel (a : Fin (n+1)) : span.1 ≤ a.val ∧ a.val ≤ span.2 ↔ outer.map (bits a) = outer.map (bits t) :=
    markerBounds_exact outer t a
  have criterion (key : List (Fin n)) : base.DeterminesFiber root outer (bits t) key ↔
      ∀ i : Fin n, span.1 ≤ i.val → i.val < span.2 → i ∈ key := by
    rw [← interval_markers]
    constructor
    · intro determines a c lowA highA lowC highC agrees
      have out := determines (bits a) (bits c) (legal a) (legal c)
        ((exactModel a).mp ⟨lowA,highA⟩) ((exactModel c).mp ⟨lowC,highC⟩) agrees
      rw [allMarkersPlan_read (legal a), allMarkersPlan_read (legal c)] at out
      exact bits_injective out
    · intro determines a c acceptA acceptC sameA sameC agrees
      obtain ⟨ta,rfl⟩ := (summary_thresholds a).mp acceptA
      obtain ⟨tc,rfl⟩ := (summary_thresholds c).mp acceptC
      obtain ⟨lowA,highA⟩ := (exactModel ta).mpr sameA
      obtain ⟨lowC,highC⟩ := (exactModel tc).mpr sameC
      rw [determines ta tc lowA highA lowC highC agrees]
  have upper := markerBounds_upper outer t
  let needed := intervalKey span.1 span.2 upper
  have sufficient : base.DeterminesFiber root outer (bits t) needed :=
    (criterion needed).mpr fun i lo hi => (mem_intervalKey ..).mpr ⟨lo,hi⟩
  have necessary : ∀ i ∈ needed, i ∈ short := by
    intro i listed
    obtain ⟨lo,hi⟩ := (mem_intervalKey ..).mp listed
    exact (criterion short).mp optimal.1 i lo hi
  have atLeast := nodup_length_of_subset needed short (intervalKey_distinct ..) necessary
  have atMost := optimal.2 needed sufficient
  simpa [needed, intervalKey, short, span] using Nat.le_antisymm atMost atLeast

theorem fiberWidth_iff_bounds (outer : List (Fin n)) (b : Nat) :
    (∀ t : Fin (n+1), (markerBounds outer t).2-(markerBounds outer t).1 ≤ b) ↔
      FiberWidthAtMost outer b := by
  constructor
  · intro small a c order same
    obtain ⟨lo,hi⟩ := (markerBounds_exact outer a a).mpr rfl
    obtain ⟨loC,hiC⟩ := (markerBounds_exact outer a c).mpr same.symm
    have := small a
    omega
  · intro small t
    let span := markerBounds outer t
    obtain ⟨lo,hi⟩ := (markerBounds_exact outer t t).mpr rfl
    have limit := markerBounds_upper outer t
    let a : Fin (n+1) := ⟨span.1,by dsimp [span]; omega⟩
    let c : Fin (n+1) := ⟨span.2,by dsimp [span]; omega⟩
    have low := (markerBounds_exact outer t a).mp ⟨Nat.le_refl _,Nat.le_trans lo hi⟩
    have high := (markerBounds_exact outer t c).mp ⟨Nat.le_trans lo hi,Nat.le_refl _⟩
    exact small a c (Nat.le_trans lo hi) (low.trans high.symm)

/-- The budget is for two batches of fixed-coordinate requests, with the second batch selected by the first answer. -/
theorem conditional_plan_budget (n p b : Nat) :
    (∃ outer : List (Fin n), outer.length ≤ p ∧ ∀ t : Fin (n+1),
      ((allMarkersPlan n).specialize (summarizeLocal (clauses n) id) outer (bits t)).key.length ≤ b) ↔
      n+1 ≤ (p+1)*(b+1) := by
  rw [← two_stage_budget]
  simp only [conditional_key_width, fiberWidth_iff_bounds]

private theorem square_budget_lower (q x y : Nat) (fits : q*q ≤ x*y) : 2*q ≤ x+y := by
  have impossible (x y : Nat) (below : x < q) (sum : x+y < 2*q) (enough : q*q ≤ x*y) : False := by
    let d := q-x
    have split : q = x+d := by dsimp [d]; omega
    have lim : y ≤ x+2*d := by omega
    have mul := Nat.mul_le_mul_left x lim
    have expand : q*q = x*(x+2*d)+d*d := by
      rw [split, show 2*d = d+d by omega]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d x]
      omega
    have more : 0 < d*d := Nat.mul_pos (by dsimp [d]; omega) (by dsimp [d]; omega)
    omega
  apply Nat.le_of_not_gt
  intro small
  by_cases below : x < q
  · exact impossible x y below small fits
  · exact impossible y x (by omega) (by omega) (by simpa only [Nat.mul_comm y x] using fits)

/-- For a square number of thresholds, equal batch budgets attain the optimal total. -/
theorem square_batch_budget (q : Nat) (positive : 0 < q) :
    (∃ outer : List (Fin (q*q-1)), outer.length ≤ q-1 ∧ FiberWidthAtMost outer (q-1)) ∧
    ∀ p b, (∃ outer : List (Fin (q*q-1)), outer.length ≤ p ∧ FiberWidthAtMost outer b) →
      2*(q-1) ≤ p+b := by
  have count : q*q-1+1 = q*q := by have := Nat.mul_pos positive positive; omega
  have round : q-1+1 = q := by omega
  refine ⟨(two_stage_budget ..).mpr (by simp only [count, round, Nat.le_refl]), ?_⟩
  intro p b budget
  have enough := (two_stage_budget ..).mp budget
  rw [count] at enough
  have minimum := square_budget_lower q (p+1) (b+1) enough
  omega

end CVLab.HighLifeRowBlocks.Clause.Chain

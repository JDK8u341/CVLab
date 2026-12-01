import CVLab.QuietSeamDeadlines
import CVLab.AllTimeColumnSeam

namespace CVLab.CausalColumnSeam.QuietProbe

/-- A typed earliest-arrival slot. Its backward interval of first-step
    responses must fit in the declared seam span. -/
structure Observation (span : Nat) where
  center : Nat
  delay : Nat
  live : Bool
  leftFits : delay ≤ center
  rightFits : center+delay < span

def Observation.lo (q : Observation span) : Nat := q.center-q.delay

def Observation.hi (q : Observation span) : Nat := q.center+q.delay

def Observation.covers (q : Observation span) (i : Nat) : Bool := decide (q.lo ≤ i ∧ i ≤ q.hi)

theorem Observation.inside_span (q : Observation span) {i : Nat} (hi : i ≤ q.hi) : i < span := by
  have bound := q.rightFits
  exact Nat.lt_of_le_of_lt hi bound

def Observation.satisfied (q : Observation span) (clear front : Nat → Bool) : Prop :=
  (∀ i, q.lo ≤ i → i ≤ q.hi → clear i = true) ∧
  if q.live then (∀ i, q.lo ≤ i → i ≤ q.hi → front i = true)
  else (∃ i, q.lo ≤ i ∧ i ≤ q.hi ∧ front i = false)

def coverage (queries : List (Observation span)) (i : Nat) : Bool := queries.any (·.covers i)

def liveCoverage (queries : List (Observation span)) (i : Nat) : Bool :=
  queries.any fun q => q.live && q.covers i

def deadDeadline (queries : List (Observation span)) (i : Nat) : Nat :=
  (queries.map fun q => if !q.live && (q.hi == i) then q.lo+2 else 0).foldr max 0

theorem coverage_iff (queries : List (Observation span)) (i : Nat) :
    coverage queries i = true ↔ ∃ q ∈ queries, q.lo ≤ i ∧ i ≤ q.hi := by
  simp only [coverage,List.any_eq_true,Observation.covers,decide_eq_true_eq]

theorem liveCoverage_iff (queries : List (Observation span)) (i : Nat) :
    liveCoverage queries i = true ↔ ∃ q ∈ queries, q.live = true ∧ q.lo ≤ i ∧ i ≤ q.hi := by
  simp only [liveCoverage,List.any_eq_true,Observation.covers,Bool.and_eq_true_iff,decide_eq_true_eq]

theorem deadDeadline_iff (queries : List (Observation span)) (i rank : Nat) :
    deadDeadline queries i ≤ rank ↔ ∀ q ∈ queries, q.live = false → q.hi = i → q.lo+2 ≤ rank := by
  let piece (q : Observation span) := if !q.live && (q.hi == i) then q.lo+2 else 0
  have pointwise (qs : List (Observation span)) :
      (qs.map piece).foldr max 0 ≤ rank ↔ ∀ q ∈ qs, piece q ≤ rank := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons,List.foldr_cons,Nat.max_le,ih,List.mem_cons]
      constructor
      · rintro ⟨first,rest⟩ r (rfl | member)
        · exact first
        · exact rest r member
      · intro all
        exact ⟨all q (.inl rfl),fun r member => all r (.inr member)⟩
  change (queries.map piece).foldr max 0 ≤ rank ↔ _
  rw [pointwise]
  constructor
  · intro all q member dead time
    simpa [piece,dead,time] using all q member
  · intro all q member
    by_cases dead : (!q.live && (q.hi == i)) = true
    · have hit := Bool.and_eq_true_iff.mp dead
      have wantsDead : q.live = false := by simpa only [Bool.not_eq_true'] using hit.1
      have arrives := beq_iff_eq.mp hit.2
      simpa only [piece,if_pos dead] using all q member wantsDead arrives
    · simp only [piece,if_neg dead,Nat.zero_le]

def bankGuard (queries : List (Observation span)) (clear front : Bool) (i : Nat) : Bool :=
  (!coverage queries i || clear) && (!liveCoverage queries i || front)

private theorem bankGuard_iff (queries : List (Observation span)) (clear front : Bool) (i : Nat) :
    bankGuard queries clear front i = true ↔
    (coverage queries i = true → clear = true) ∧ (liveCoverage queries i = true → front = true) := by
  cases c : coverage queries i <;> cases v : liveCoverage queries i <;> simp [bankGuard,c,v]

theorem slotDeadlines_exact (queries : List (Observation span)) (clear front : Nat → Bool) :
    (∀ i, i < span → bankGuard queries (clear i) (front i) i = true ∧
      deadDeadline queries i ≤ latestDead front (i+1)) ↔
    ∀ q ∈ queries, q.satisfied clear front := by
  constructor
  · intro all q member
    constructor
    · intro i lo hi
      have guard := (bankGuard_iff ..).mp (all i (q.inside_span hi)).1
      exact guard.1 ((coverage_iff _ _).mpr ⟨q,member,lo,hi⟩)
    · cases wants : q.live with
      | false =>
        simp only [wants,Bool.false_eq_true,if_false]
        have deadlines := (deadDeadline_iff ..).mp (all q.hi (q.inside_span (Nat.le_refl _))).2
        obtain ⟨i,lo,hi,dead⟩ := (latestDead_iff front q.lo (q.hi+1)).mp (deadlines q member wants rfl)
        exact ⟨i,lo,by omega,dead⟩
      | true =>
        simp only [wants,if_true]
        intro i lo hi
        have guard := (bankGuard_iff ..).mp (all i (q.inside_span hi)).1
        exact guard.2 ((liveCoverage_iff _ _).mpr ⟨q,member,wants,lo,hi⟩)
  · intro all i bound
    constructor
    · apply (bankGuard_iff ..).mpr
      constructor
      · intro covered
        obtain ⟨q,member,lo,hi⟩ := (coverage_iff _ _).mp covered
        exact (all q member).1 i lo hi
      · intro covered
        obtain ⟨q,member,wants,lo,hi⟩ := (liveCoverage_iff _ _).mp covered
        have live := (all q member).2
        rw [if_pos wants] at live
        exact live i lo hi
    · apply (deadDeadline_iff ..).mpr
      intro q member wants atEnd
      have someDead := (all q member).2
      simp only [wants,Bool.false_eq_true,if_false] at someDead
      obtain ⟨j,lo,hi,dead⟩ := someDead
      exact (latestDead_iff front q.lo (i+1)).mpr ⟨j,lo,by omega,dead⟩

def bankMonitor (high : Bool) (counts : Nat → Nat) (queries : List (Observation span)) (i : Nat) : MonitorRow :=
  let clearRequired := coverage queries i
  let liveRequired := liveCoverage queries i
  let offered := counts i
  let need := deadDeadline queries i
  { test := fun a b c =>
      let live := active high a b c 1 offered
      if (!clearRequired || quiet high a b c) && (!liveRequired || live) then some live else none
    stamp := i+2
    deadline := need }

def rowClear (high : Bool) (rows : Nat → Row) (i : Nat) : Bool :=
  quiet high (rows i) (rows (i+1)) (rows (i+2))

def rowFront (high : Bool) (counts : Nat → Nat) (rows : Nat → Row) (i : Nat) : Bool :=
  active high (rows i) (rows (i+1)) (rows (i+2)) 1 (counts i)

theorem bankMonitor_exact (high : Bool) (counts : Nat → Nat) (queries : List (Observation span))
    (rows : Nat → Row) :
    0 < runRows (bankMonitor high counts queries) rows span ↔
      ∀ q ∈ queries, q.satisfied (rowClear high rows) (rowFront high counts rows) := by
  let front := fun i a b c => active high a b c 1 (counts i)
  change 0 < runRows (deadlineRows (fun i a b c => bankGuard queries (quiet high a b c) (front i a b c) i)
    front (deadDeadline queries)) rows span ↔ _
  rw [deadlineRows_exact]
  exact slotDeadlines_exact queries (rowClear high rows) (rowFront high counts rows)

def solveBank (high : Bool) (counts : Nat → Nat) (queries : List (Observation span)) : Bool :=
  hasRank (scanRanks startRanks ((List.range span).map (bankMonitor high counts queries)))

theorem solveBank_exact (high : Bool) (counts : Nat → Nat) (queries : List (Observation span)) :
    solveBank high counts queries = true ↔
      ∃ rows : Nat → Row, ∀ q ∈ queries, q.satisfied (rowClear high rows) (rowFront high counts rows) := by
  unfold solveBank
  rw [hasRank_rows]
  exact exists_congr (bankMonitor_exact high counts queries)

theorem solveBank_subset (high : Bool) (counts : Nat → Nat) {small big : List (Observation span)}
    (subset : ∀ q ∈ small, q ∈ big) (yes : solveBank high counts big = true) : solveBank high counts small = true := by
  obtain ⟨rows,valid⟩ := (solveBank_exact high counts big).mp yes
  exact (solveBank_exact high counts small).mpr ⟨rows,fun q atSmall => valid q (subset q atSmall)⟩

theorem bankRank_bound (high : Bool) (counts : Nat → Nat) (queries : List (Observation span))
    (length : Nat) (a b : Row) :
    rankAt (scanRanks startRanks ((List.range length).map (bankMonitor high counts queries))) a b ≤ length+1 := by
  let checks := bankMonitor high counts queries
  let tests := (List.range length).map checks
  let top := rankAt (scanRanks startRanks tests) a b
  change top ≤ length+1
  by_cases positive : 0 < top
  · obtain ⟨rank,path,ge⟩ := (scanRanks_exact startRanks_exact tests a b _ positive).mp (Nat.le_refl _)
    obtain ⟨_,rows,_,_,eq⟩ := (scanPaths_reads checks length a b rank).mp path
    let front := fun i a b c => active high a b c 1 (counts i)
    have bound : runRows checks rows length ≤ length+1 :=
      deadlineRows_bound (fun i a b c => bankGuard queries (quiet high a b c) (front i a b c) i)
        front (deadDeadline queries) rows length
    exact Nat.le_trans ge (eq ▸ bound)
  · omega

end CVLab.CausalColumnSeam.QuietProbe

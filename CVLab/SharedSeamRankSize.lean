import CVLab.SharedSeamRanks
import CVLab.PhysicalSeamRank

namespace CVLab.CausalColumnSeam.ExteriorCut.PhysicalRank

/-- Every probe uses the same scan cut and has an elapsed time at most
    the common halo. Its full backward interval at phase one fits in
    the finite seam. -/
structure SharedProbe (n halo : Nat) where
  crossing : CrossingQuery (2*(n+halo)+1) (n+halo)
  phaseFits : crossing.elapsed ≤ halo
  intervalFits : crossing.query.hi+crossing.elapsed < 2*(n+halo)+1

def sharedFollows (probe : SharedProbe n halo) (history : History high n) : Prop :=
  physical probe.crossing.query high (1+probe.crossing.elapsed) 0 (finiteLine (n+halo)) history.rows

private theorem finiteLine_clear (history : History high n) (cut : Nat) (y : Int) :
    clearAt high 1 (finiteLine cut) history.rows y = true := by
  have quiet : probeRule high false 0 = false := by cases high <;> decide
  exact (cleared_independent _ quiet 1 _ _ _ _).trans (history.clear y)

theorem shared_boundary_blank (halo : Nat) (history : History high n) :
    ConditionalRanks.boundary (sampled (halo+1) 0 history.rows) (2*(halo+1)) (n+halo) =
      fun _ => 0 := by
  funext j
  apply history.suffix
  change (n : Int)-1 ≤ 0-((halo+1 : Nat) : Int)+((n+halo+j.val : Nat) : Int)
  omega

private theorem sharedFiniteHistory (history : History high n) (cut : Nat)
    (q : QuietProbe.Observation span) (fits : q.hi < 2*cut+1) :
    physical q high 1 0 (finiteLine cut) history.rows ↔
      if q.live then (∀ i, q.lo ≤ i → i ≤ q.hi → history.front i = true)
      else (∃ i, q.lo ≤ i ∧ i ≤ q.hi ∧ history.front i = false) := by
  have front (i : Nat) (hi : i ≤ q.hi) :
      frontAt high 1 (finiteLine cut) history.rows (0+(i : Int)) = history.front i := by
    rw [Int.zero_add]
    exact finite_front high cut history.rows i (Nat.lt_of_le_of_lt hi fits)
  rw [physical_exact]
  unfold QuietProbe.Observation.satisfied
  rw [and_iff_right (fun i _ _ => finiteLine_clear history cut _)]
  cases live : q.live
  · simp only [if_neg (by decide : ¬ false = true)]
    apply exists_congr
    intro i
    exact ⟨fun ⟨l,r,d⟩ => ⟨l,r,(front i r).symm ▸ d⟩,
      fun ⟨l,r,d⟩ => ⟨l,r,(front i r) ▸ d⟩⟩
  · simp only [if_true]
    exact ⟨fun all i lo hi => (front i hi).symm ▸ all i lo hi,
      fun all i lo hi => (front i hi) ▸ all i lo hi⟩

theorem sharedFollows_rank (probe : SharedProbe n halo) (history : History high n) :
    sharedFollows probe history ↔
      if probe.crossing.query.live then history.rank.val ≤ probe.crossing.query.lo-probe.crossing.elapsed
      else probe.crossing.query.lo-probe.crossing.elapsed < history.rank.val := by
  let crossing := probe.crossing
  let q := crossing.query
  have left : q.delay+crossing.elapsed ≤ q.center := by
    have starts := crossing.starts
    have fits := q.leftFits
    change crossing.elapsed ≤ q.center-q.delay at starts
    omega
  have right : q.center+(q.delay+crossing.elapsed) < 2*(n+halo)+1 := by
    have fits := probe.intervalFits
    change q.center+q.delay+crossing.elapsed < _ at fits
    omega
  let promoted := earlierObservation q crossing.elapsed left right
  have equivalence := physical_earlier_iff q high 1 crossing.elapsed 0 (finiteLine (n+halo))
    history.rows left right (fun j _ => finiteLine_clear history _ j)
  change physical q high (1+crossing.elapsed) 0 (finiteLine (n+halo)) history.rows ↔
    if q.live then history.rank.val ≤ q.lo-crossing.elapsed else q.lo-crossing.elapsed < history.rank.val
  rw [← equivalence,sharedFiniteHistory history _ _ right]
  have lo : promoted.lo = q.lo-crossing.elapsed := by
    change q.center-(q.delay+crossing.elapsed) = q.center-q.delay-crossing.elapsed
    exact (Nat.sub_sub q.center q.delay crossing.elapsed).symm
  have hi : n ≤ promoted.hi := by
    have beyond := crossing.future
    change n+halo ≤ q.center+q.delay at beyond
    change n ≤ q.center+(q.delay+crossing.elapsed)
    omega
  change (if promoted.live then _ else _) ↔ _
  rw [show promoted.live = q.live from rfl]
  have dead : (∃ i, promoted.lo ≤ i ∧ i ≤ promoted.hi ∧ history.front i = false) ↔
      q.lo-crossing.elapsed < history.rank.val := by
    rw [history.rank_lt_iff,← lo]
    constructor
    · rintro ⟨i,beginning,_,unlit⟩
      have before : i < n := by
        apply Nat.lt_of_not_ge
        intro after
        rw [history.front_suffix i after] at unlit
        contradiction
      exact ⟨i,beginning,before,unlit⟩
    · rintro ⟨i,beginning,before,unlit⟩
      exact ⟨i,beginning,by omega,unlit⟩
  cases answer : q.live
  · simpa only [Bool.false_eq_true,if_false] using dead
  · simp only [if_true]
    rw [← Nat.not_lt,← dead]
    have absent (i : Nat) (lo : promoted.lo ≤ i) (hi : i ≤ promoted.hi) :
        history.front i = true ↔ ¬ history.front i = false := by cases history.front i <;> decide
    constructor
    · intro all ⟨i,lo,hi,unlit⟩
      exact (absent i lo hi).mp (all i lo hi) unlit
    · intro none i lo hi
      exact (absent i lo hi).mpr (fun unlit => none ⟨i,lo,hi,unlit⟩)


def sharedDeadProbe (n halo elapsed : Nat) (phaseFits : elapsed ≤ halo) (left : Fin n) : SharedProbe n halo := by
  let q : QuietProbe.Observation (2*(n+halo)+1) :=
    ⟨n+halo,n+halo-elapsed-left.val,false,by omega,by omega⟩
  let crossing : CrossingQuery (2*(n+halo)+1) (n+halo) :=
    ⟨elapsed,q,by dsimp [q,QuietProbe.Observation.lo]; omega,
      by have := left.isLt; dsimp [q,QuietProbe.Observation.lo]; omega,
      by dsimp [q,QuietProbe.Observation.hi]; omega⟩
  exact ⟨crossing,phaseFits,by dsimp [crossing,q,QuietProbe.Observation.hi]; omega⟩

theorem sharedDeadProbe_exact (history : History high n) (halo elapsed : Nat) (phaseFits : elapsed ≤ halo)
    (left : Fin n) : sharedFollows (sharedDeadProbe n halo elapsed phaseFits left) history ↔
      left.val < history.rank.val := by
  rw [sharedFollows_rank]
  change (if false then _ else _) ↔ _
  simp only [Bool.false_eq_true,if_false]
  change (n+halo-(n+halo-elapsed-left.val)-elapsed < history.rank.val) ↔ _
  have := left.isLt
  omega

/-- The prefix slots can be read from the same finite seam as the
    late probes, even though the latter use a larger vertical halo. -/
def sharedPasses (halo : Nat) (lo : Fin (n+1)) (history : History high n) : Prop :=
  ∀ i : Fin n, lo.val ≤ i.val → physical (livePoint n i) high 1 0 (finiteLine (n+halo)) history.rows

theorem sharedPasses_eq (halo : Nat) (lo : Fin (n+1)) (history : History high n) :
    sharedPasses halo lo history ↔ passes lo history := by
  have equivalent (i : Fin n) :
      physical (livePoint n i) high 1 0 (finiteLine (n+halo)) history.rows ↔
        physical (livePoint n i) high 1 0 (finiteLine n) history.rows := by
    have bound : (livePoint n i).hi < 2*n+1 := (livePoint n i).rightFits
    rw [sharedFiniteHistory history _ _ (by omega),sharedFiniteHistory history _ _ bound]
  unfold sharedPasses passes
  exact ⟨fun h i lower => (equivalent i).mp (h i lower),fun h i lower => (equivalent i).mpr (h i lower)⟩

theorem shared_code_size_of {Index : Type} (high : Bool) (n halo classes : Nat)
    (probes : Index → SharedProbe n halo) (thresholdProbe : Fin n → Index)
    (hasThreshold : ∀ i (history : History high n),
      sharedFollows (probes (thresholdProbe i)) history ↔ i.val < history.rank.val) :
    (∃ code : History high n → Fin classes,
      ExactCutCode (sharedPasses halo) (fun i => sharedFollows (probes i)) code) ↔ n+1 ≤ classes := by
  constructor
  · rintro ⟨code,valid⟩
    apply exactCutCode_clique_lower _ _ code (sample high) valid
    have separated (a b : Fin (n+1)) (order : a.val < b.val) :
        CutConflict (sharedPasses halo) (fun i => sharedFollows (probes i)) (sample high a) (sample high b) := by
      let left : Fin n := ⟨b.val-1,by have := b.isLt; omega⟩
      refine ⟨a,thresholdProbe left,?_,?_,?_⟩
      · rw [sharedPasses_eq,passes_rank,sample_rank]
        exact Nat.le_refl _
      · change sharedFollows (probes (thresholdProbe left)) (sample high b)
        rw [hasThreshold,sample_rank]
        dsimp [left]
        omega
      · rintro ⟨history,pass,follow⟩
        rw [sharedPasses_eq,passes_rank] at pass
        have dead := (hasThreshold left history).mp follow
        dsimp [left] at dead
        omega
    intro a b different
    have distinct : a.val ≠ b.val := fun h => different (Fin.ext h)
    by_cases less : a.val < b.val
    · exact .inl (separated a b less)
    · exact .inr (separated b a (by omega))
  · intro room
    let code (history : History high n) : Fin classes := history.rank.castLE room
    refine ⟨code,?_⟩
    intro l r
    constructor
    · rintro ⟨a,b,left,right,agree⟩
      have same : a.rank = b.rank := Fin.ext (congrArg (fun k : Fin classes => k.val) agree)
      refine ⟨a,left,(sharedFollows_rank (probes r) a).mpr ?_⟩
      rw [same]
      exact (sharedFollows_rank (probes r) b).mp right
    · rintro ⟨port,left,right⟩
      exact ⟨port,port,left,right,rfl⟩

/-- All certified late times collectively need only one rank, and the
    available probes at any one time already force its exact size. -/
theorem shared_code_size (high : Bool) (n halo classes : Nat) :
    (∃ code : History high n → Fin classes,
      ExactCutCode (sharedPasses halo) (sharedFollows (halo := halo)) code) ↔ n+1 ≤ classes :=
  shared_code_size_of high n halo classes id (sharedDeadProbe n halo halo (Nat.le_refl _))
    (fun left history => sharedDeadProbe_exact history halo halo (Nat.le_refl _) left)


theorem shared_stage_code_size (high : Bool) (n halo classes elapsed : Nat) (fits : elapsed ≤ halo) :
    (∃ code : History high n → Fin classes,
      ExactCutCode (sharedPasses halo)
        (fun probe : {q : SharedProbe n halo // q.crossing.elapsed = elapsed} => sharedFollows probe.val) code)
      ↔ n+1 ≤ classes :=
  shared_code_size_of high n halo classes Subtype.val (fun lo => ⟨sharedDeadProbe n halo elapsed fits lo,rfl⟩)
    (fun left history => sharedDeadProbe_exact history halo elapsed fits left)

end CVLab.CausalColumnSeam.ExteriorCut.PhysicalRank

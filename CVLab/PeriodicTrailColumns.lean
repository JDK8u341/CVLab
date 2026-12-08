import CVLab.PeriodicTrailDistance
import CVLab.OrderedCycles

namespace CVLab.PeriodicColumns.TrailColumns

open TrailInverse (Branch)
open TrailDistance (Query SameCuts)

/-- A reading on either moving line at an arbitrary column. -/
structure Probe where
  column : Int
  query : Query

def Probe.read (probe : Probe) (row : Row p) : Bool := probe.query.read row probe.column

def Probe.site (probe : Probe) (origin : Int) : Point := probe.query.site origin probe.column

def Fits (probes : List Probe) (row : Row p) : Prop := ∀ q ∈ probes, q.read row = q.query.live

/-- Clockwise distance in one period, with zero for coincident addresses. -/
def clockwise (start stop : Fin (p+1)) : Nat :=
  if start.val ≤ stop.val then stop.val-start.val else p+1+stop.val-start.val

private theorem clockwise_mod (start stop : Fin (p+1)) :
    (clockwise start stop : Int) = ((stop.val : Int)-(start.val : Int)) % ((p+1 : Nat) : Int) := by
  have hf := start.isLt
  have ht := stop.isLt
  unfold clockwise
  by_cases forward : start.val ≤ stop.val
  · rw [if_pos forward,Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · rw [if_neg forward]
    let gap := (stop.val : Int)-(start.val : Int)+((p+1 : Nat) : Int)
    have fits : gap % ((p+1 : Nat) : Int) = gap := Int.emod_eq_of_lt (by dsimp [gap]; omega) (by dsimp [gap]; omega)
    have same : gap % ((p+1 : Nat) : Int) = ((stop.val : Int)-(start.val : Int)) % ((p+1 : Nat) : Int) := by
      simp [gap,Int.add_emod]
    rw [← same,fits]
    dsimp [gap]
    omega

theorem clockwise_lt_period (start stop : Fin (p+1)) : clockwise start stop < p+1 := by
  have hf := start.isLt
  have ht := stop.isLt
  unfold clockwise
  split <;> omega

theorem leftDistance_clockwise (x : Int) (i : Fin (p+1)) :
    leftDistance x i = (clockwise i (residue p x) : Int) := by
  rw [clockwise_mod,residue_value,Int.emod_sub_emod,leftDistance]

theorem rightDistance_clockwise (x : Int) (i : Fin (p+1)) :
    rightDistance x i = (clockwise (residue p x) i : Int) := by
  rw [clockwise_mod,residue_value,Int.sub_emod_emod,rightDistance]

/-- Endpoints of both signed distance tests before reducing the coordinate segments. -/
private def distanceCuts (P z : Nat) (c : Nat) : List Nat :=
  [z+1-c,P+z+1-c,z+c,z+c-P]

def Probe.cutpoints (p : Nat) (probe : Probe) : List Nat :=
  let z := (residue p probe.column).val
  z :: (z+1) :: probe.query.boundaries.flatMap (distanceCuts (p+1) z)

def layoutCuts (p : Nat) (probes : List Probe) : List Nat := 0 :: probes.flatMap (Probe.cutpoints p)

private theorem Probe.cutpoints_length (p : Nat) (probe : Probe) : (probe.cutpoints p).length = 14 := by
  simp [Probe.cutpoints,Query.boundaries,distanceCuts]

theorem layoutCuts_length (p : Nat) (probes : List Probe) : (layoutCuts p probes).length = 14*probes.length+1 := by
  induction probes with
  | nil => rfl
  | cons q rest ih =>
    simp only [layoutCuts,List.length_cons,List.flatMap_cons,List.length_append,Probe.cutpoints_length] at ih ⊢
    omega

private def representative (cuts : List Nat) (i : Fin (p+1)) : Fin (p+1) :=
  ⟨FrontInverse.maxBelow i.val cuts,Nat.lt_of_le_of_lt (FrontInverse.maxBelow_spec ..).1 i.isLt⟩

private theorem representative_comparison (cuts : List Nat) (i : Fin (p+1)) {c : Nat} (hit : c ∈ cuts) :
    c ≤ (representative cuts i).val ↔ c ≤ i.val := by
  obtain ⟨below,_,largest⟩ := FrontInverse.maxBelow_spec i.val cuts
  exact ⟨fun ordered => Nat.le_trans ordered below,largest c hit⟩

private theorem Probe.cutpoint_in (probes : List Probe) (probe : Probe) (listed : probe ∈ probes) (p : Nat)
    (c : Nat) (found : c ∈ probe.cutpoints p) : c ∈ layoutCuts p probes :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨probe,listed,found⟩)

private theorem representative_center (cuts : List Nat) (i center : Fin (p+1))
    (atCenter : center.val ∈ cuts) (afterCenter : center.val+1 ∈ cuts) :
    representative cuts i = center ↔ i = center := by
  have first := representative_comparison cuts i atCenter
  have second := representative_comparison cuts i afterCenter
  constructor
  · intro eq
    have value := congrArg Fin.val eq
    exact Fin.ext (by omega)
  · intro eq
    have value := congrArg Fin.val eq
    exact Fin.ext (by omega)

private theorem Probe.distances_preserved (probes : List Probe) (probe : Probe) (listed : probe ∈ probes)
    (i : Fin (p+1)) (c : Nat) (threshold : c ∈ probe.query.boundaries) :
    (leftDistance probe.column (representative (layoutCuts p probes) i) < (c : Int) ↔
      leftDistance probe.column i < (c : Int)) ∧
    (rightDistance probe.column (representative (layoutCuts p probes) i) < (c : Int) ↔
      rightDistance probe.column i < (c : Int)) := by
  let z := (residue p probe.column).val
  let j := representative (layoutCuts p probes) i
  have atZ := representative_comparison (layoutCuts p probes) i
    (probe.cutpoint_in probes listed p z (by simp [Probe.cutpoints,z]))
  have afterZ := representative_comparison (layoutCuts p probes) i
    (probe.cutpoint_in probes listed p (z+1) (by simp [Probe.cutpoints,z]))
  have atCut (k : Nat) (hit : k ∈ distanceCuts (p+1) z c) : k ≤ j.val ↔ k ≤ i.val :=
    representative_comparison (layoutCuts p probes) i (probe.cutpoint_in probes listed p k
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,threshold,hit⟩))))
  have normalLeft := atCut (z+1-c) (by simp [distanceCuts])
  have wrappedLeft := atCut (p+1+z+1-c) (by simp [distanceCuts])
  have normalRight := atCut (z+c) (by simp [distanceCuts])
  have wrappedRight := atCut (z+c-(p+1)) (by simp [distanceCuts])
  simp only [leftDistance_clockwise,rightDistance_clockwise,Int.ofNat_lt,clockwise]
  change ((if j.val ≤ z then z-j.val else p+1+z-j.val) < c ↔
      (if i.val ≤ z then z-i.val else p+1+z-i.val) < c) ∧
    ((if z ≤ j.val then j.val-z else p+1+j.val-z) < c ↔
      (if z ≤ i.val then i.val-z else p+1+i.val-z) < c)
  change z ≤ j.val ↔ z ≤ i.val at atZ
  change z+1 ≤ j.val ↔ z+1 ≤ i.val at afterZ
  have fi := i.isLt
  have fj := j.isLt
  have fz := (residue p probe.column).isLt
  constructor <;> split <;> split <;> omega

private def distinct (xs : List (Fin (p+1))) : List (Fin (p+1)) := (Std.TreeSet.ofList xs).toList

private theorem distinct_members (xs : List (Fin (p+1))) (i : Fin (p+1)) : i ∈ distinct xs ↔ i ∈ xs := by
  simp only [distinct,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.contains_iff_mem]

private theorem distinct_nodup (xs : List (Fin (p+1))) : (distinct xs).Nodup :=
  Std.TreeSet.distinct_toList.imp fun unequal eq => unequal (Std.compare_eq_iff_eq.mpr eq)

private theorem distinct_ordered (xs : List (Fin (p+1))) : (distinct xs).Pairwise fun a b => a.val < b.val :=
  Std.TreeSet.ordered_toList.imp fun ordered => by simpa [compare] using ordered

private theorem distinct_length (xs : List (Fin (p+1))) : (distinct xs).length ≤ xs.length :=
  nodup_length_of_subset _ _ (distinct_nodup xs) fun i => (distinct_members xs i).mp

/-- The in-period representatives of an address partition. -/
def candidatesAtCuts (p : Nat) (cuts : List Nat) : List (Fin (p+1)) :=
  distinct (cuts.filterMap fun c => if h : c < p+1 then some ⟨c,h⟩ else none)

theorem candidatesAtCuts_length (p : Nat) (cuts : List Nat) :
    (candidatesAtCuts p cuts).length ≤ cuts.length :=
  Nat.le_trans (distinct_length _) (List.length_filterMap_le _ _)

theorem candidatesAtCuts_ordered (p : Nat) (cuts : List Nat) :
    (candidatesAtCuts p cuts).Pairwise fun a b => a.val < b.val := distinct_ordered _

theorem candidatesAtCuts_subset (p : Nat) {a b : List Nat} (contained : a ⊆ b) :
    candidatesAtCuts p a ⊆ candidatesAtCuts p b := by
  intro i used
  simp only [candidatesAtCuts,distinct_members,List.mem_filterMap] at used ⊢
  obtain ⟨c,listed,eq⟩ := used
  exact ⟨c,contained listed,eq⟩

/-- Only these sorted and distinct addresses are needed by the multi-column observations. -/
def candidates (p : Nat) (probes : List Probe) : List (Fin (p+1)) := candidatesAtCuts p (layoutCuts p probes)

theorem candidates_length (p : Nat) (probes : List Probe) :
    (candidates p probes).length ≤ 14*probes.length+1 := by
  simpa only [candidates,layoutCuts_length] using candidatesAtCuts_length p (layoutCuts p probes)

theorem candidates_ordered (p : Nat) (probes : List Probe) :
    (candidates p probes).Pairwise fun a b => a.val < b.val := by
  exact candidatesAtCuts_ordered ..

private theorem representative_in_candidates (cuts : List Nat) (zero : 0 ∈ cuts) (i : Fin (p+1)) :
    representative cuts i ∈ candidatesAtCuts p cuts := by
  let chosen := representative cuts i
  obtain ⟨_,listed,_⟩ := FrontInverse.maxBelow_spec i.val cuts
  have source : chosen.val ∈ cuts := by
    rcases listed with atZero | present
    · change chosen.val = 0 at atZero
      rwa [atZero]
    · exact present
  apply (distinct_members _ _).mpr
  exact List.mem_filterMap.mpr ⟨chosen.val,source,dif_pos chosen.isLt⟩

/-- Project each explicit dead residue to the representative of its coordinate segment. -/
def compressAtCuts (p : Nat) (cuts : List Nat) (holes : List (Fin (p+1))) : List (Fin (p+1)) :=
  distinct (holes.map (representative cuts))

private theorem compress_members (cuts : List Nat) (holes : List (Fin (p+1))) (j : Fin (p+1)) :
    j ∈ compressAtCuts p cuts holes ↔ ∃ i ∈ holes, representative cuts i = j := by
  simp only [compressAtCuts,distinct_members,List.mem_map]

theorem compressAtCuts_subset (cuts : List Nat) (zero : 0 ∈ cuts) (holes : List (Fin (p+1))) :
    ∀ j ∈ compressAtCuts p cuts holes, j ∈ candidatesAtCuts p cuts := by
  intro j listed
  obtain ⟨i,_,rfl⟩ := (compress_members cuts holes j).mp listed
  exact representative_in_candidates cuts zero i

theorem compressAtCuts_length (cuts : List Nat) (holes : List (Fin (p+1))) :
    (compressAtCuts p cuts holes).length ≤ holes.length := by
  simpa only [compressAtCuts,List.length_map] using distinct_length (holes.map (representative cuts))

theorem compressAtCuts_ordered (cuts : List Nat) (holes : List (Fin (p+1))) :
    (compressAtCuts p cuts holes).Pairwise (fun a b => a.val < b.val) := distinct_ordered _

def compress (p : Nat) (probes : List Probe) (holes : List (Fin (p+1))) : List (Fin (p+1)) :=
  compressAtCuts p (layoutCuts p probes) holes

theorem compress_subset (probes : List Probe) (holes : List (Fin (p+1))) :
    ∀ j ∈ compress p probes holes, j ∈ candidates p probes :=
  compressAtCuts_subset _ List.mem_cons_self holes

theorem compress_length (probes : List Probe) (holes : List (Fin (p+1))) :
    (compress p probes holes).length ≤ holes.length := compressAtCuts_length ..

theorem compress_ordered (probes : List Probe) (holes : List (Fin (p+1))) :
    (compress p probes holes).Pairwise (fun a b => a.val < b.val) := compressAtCuts_ordered ..

theorem dead_ofZeros (holes : List (Fin (p+1))) (i : Fin (p+1)) :
    (SparseRow.ofZeros p holes).alive i = false ↔ i ∈ holes := by
  rw [← Bool.not_eq_true,SparseRow.ofZeros_alive]
  exact Classical.not_not

private theorem compressed_exists (cuts : List Nat) (holes : List (Fin (p+1)))
    (keep : Fin (p+1) → Prop) :
    (∃ j ∈ compressAtCuts p cuts holes, keep j) ↔ ∃ i ∈ holes, keep (representative cuts i) := by
  constructor
  · rintro ⟨j,used,found⟩
    obtain ⟨i,listed,rfl⟩ := (compress_members cuts holes j).mp used
    exact ⟨i,listed,found⟩
  · rintro ⟨i,listed,found⟩
    exact ⟨_,(compress_members cuts holes _).mpr ⟨i,listed,rfl⟩,found⟩

private theorem compressed_center (cuts : List Nat) (center : Fin (p+1))
    (atCenter : center.val ∈ cuts) (afterCenter : center.val+1 ∈ cuts)
    (holes : List (Fin (p+1))) : center ∈ compressAtCuts p cuts holes ↔ center ∈ holes := by
  rw [compress_members]
  constructor
  · rintro ⟨i,used,hit⟩
    cases (representative_center cuts i center atCenter afterCenter).mp hit
    exact used
  · intro used
    exact ⟨_,used,(representative_center cuts center center atCenter afterCenter).mpr rfl⟩

theorem compressAtCuts_alive (cuts : List Nat) (center : Fin (p+1)) (holes : List (Fin (p+1)))
    (atCenter : center.val ∈ cuts) (afterCenter : center.val+1 ∈ cuts) :
    (SparseRow.ofZeros p (compressAtCuts p cuts holes)).alive center = (SparseRow.ofZeros p holes).alive center := by
  apply Bool.eq_iff_iff.mpr
  simp only [SparseRow.ofZeros_alive,compressed_center cuts center atCenter afterCenter holes]

private theorem nearest_lt (holes : List (Fin (p+1))) (measure : Fin (p+1) → Int) (d c : Int)
    (nearest : DeadDistance (SparseRow.ofZeros p holes).alive measure d) :
    d < c ↔ ∃ i ∈ holes, measure i < c := by
  constructor
  · intro below
    obtain ⟨i,dead,atI⟩ := nearest.attained
    exact ⟨i,(dead_ofZeros ..).mp dead,atI ▸ below⟩
  · rintro ⟨i,used,below⟩
    exact Int.lt_of_le_of_lt (nearest.least i ((dead_ofZeros ..).mpr used)) below

private theorem nearest_compression (cuts : List Nat) (holes : List (Fin (p+1))) (thresholds : List Nat)
    (measure : Fin (p+1) → Int) (old new : Nat)
    (before : DeadDistance (SparseRow.ofZeros p holes).alive measure old)
    (after : DeadDistance (SparseRow.ofZeros p (compressAtCuts p cuts holes)).alive measure new)
    (stable : ∀ c ∈ thresholds, ∀ i, measure (representative cuts i) < (c : Int) ↔ measure i < (c : Int)) :
    SameCuts thresholds old new := by
  intro c listed
  have same : (new : Int) < (c : Int) ↔ (old : Int) < (c : Int) := by
    rw [nearest_lt _ _ _ _ after,nearest_lt _ _ _ _ before,compressed_exists]
    exact exists_congr fun i => and_congr_right fun _ => stable c listed i
  omega

/-- A distance reader that factors through finitely many comparisons. -/
structure BranchTest where
  uniform : Bool
  run : Nat → Nat → Bool
  thresholds : List Nat
  stable : ∀ l r a b, SameCuts thresholds l a → SameCuts thresholds r b → run l r = run a b

def BranchTest.eval (test : BranchTest) : Branch p → Bool
  | .uniform => test.uniform
  | .hole => false
  | .run l r _ _ => test.run l.val r.val

def BranchTest.sparse (test : BranchTest) (row : SparseRow p) (x : Int) : Bool :=
  test.eval (Branch.ofSparse row x).val

theorem BranchTest.sparse_eq (test : BranchTest) (row : SparseRow p) (x : Int) (branch : Branch p)
    (matched : branch.Matches row.alive x) : test.sparse row x = test.eval branch := by
  unfold BranchTest.sparse
  rw [Branch.matches_unique row.alive x _ branch (Branch.ofSparse row x).property matched]

private theorem compressAtCuts_stable (cuts : List Nat) (test : BranchTest) (x : Int)
    (atCenter : (residue p x).val ∈ cuts) (afterCenter : (residue p x).val+1 ∈ cuts)
    (comparisons : ∀ c ∈ test.thresholds, ∀ i : Fin (p+1),
      (leftDistance x (representative cuts i) < (c : Int) ↔ leftDistance x i < (c : Int)) ∧
      (rightDistance x (representative cuts i) < (c : Int) ↔ rightDistance x i < (c : Int)))
    (holes : List (Fin (p+1))) :
    test.sparse (SparseRow.ofZeros p (compressAtCuts p cuts holes)) x = test.sparse (SparseRow.ofZeros p holes) x := by
  let row := SparseRow.ofZeros p holes
  let small := SparseRow.ofZeros p (compressAtCuts p cuts holes)
  obtain ⟨new,newFit⟩ := Branch.ofSparse small x
  obtain ⟨old,oldFit⟩ := Branch.ofSparse row x
  have center := compressed_center cuts (residue p x) atCenter afterCenter holes
  have empty (full : ∀ (i : Fin (p+1)), row.alive i = true) : ∀ i, small.alive i = true := by
    intro i
    apply (SparseRow.ofZeros_alive ..).mpr
    intro used
    obtain ⟨j,dead,_⟩ := (compress_members cuts holes i).mp used
    exact ((SparseRow.ofZeros_alive ..).mp (full j)) dead
  change test.sparse small x = test.sparse row x
  rw [test.sparse_eq row x old oldFit]
  cases old with
  | uniform => exact test.sparse_eq small x .uniform (empty oldFit)
  | hole =>
    have here : (Branch.hole : Branch p).Matches small.alive x :=
      (dead_ofZeros ..).mpr (center.mpr ((dead_ofZeros ..).mp oldFit))
    exact test.sparse_eq small x .hole here
  | run l r lp rp =>
    rw [test.sparse_eq small x new newFit]
    cases new with
    | uniform =>
      have dead := (dead_ofZeros ..).mp oldFit.1
      have member := (compress_members cuts holes _).mpr ⟨_,dead,rfl⟩
      exact False.elim (((SparseRow.ofZeros_alive ..).mp (newFit _)) member)
    | hole =>
      have kept := center.mp ((dead_ofZeros ..).mp newFit)
      have live := oldFit.2.2 x (by omega) (by omega)
      exact False.elim (((SparseRow.ofZeros_alive ..).mp live) kept)
    | run l' r' lp' rp' =>
      obtain ⟨aLeft,aRight⟩ := TrailInverse.runDistances row.alive x l r lp rp oldFit
      obtain ⟨bLeft,bRight⟩ := TrailInverse.runDistances small.alive x l' r' lp' rp' newFit
      have left := nearest_compression cuts holes test.thresholds (leftDistance x) l.val l'.val aLeft bLeft
        (fun c inCuts i => (comparisons c inCuts i).1)
      have right := nearest_compression cuts holes test.thresholds (rightDistance x) r.val r'.val aRight bRight
        (fun c inCuts i => (comparisons c inCuts i).2)
      exact (test.stable l.val r.val l'.val r'.val left right).symm

/-- One projected hole set preserves any reader whose distance tests are covered by the layout. -/
theorem compress_test (probes : List Probe) (test : BranchTest) (x : Int) (anchor : Probe) (listed : anchor ∈ probes)
    (atColumn : anchor.column = x) (thresholds : ∀ c ∈ test.thresholds, ∃ q ∈ probes, q.column = x ∧ c ∈ q.query.boundaries)
    (holes : List (Fin (p+1))) :
    test.sparse (SparseRow.ofZeros p (compress p probes holes)) x = test.sparse (SparseRow.ofZeros p holes) x := by
  apply compressAtCuts_stable
  · rw [← atColumn]
    exact anchor.cutpoint_in probes listed p _ (by simp [Probe.cutpoints])
  · rw [← atColumn]
    exact anchor.cutpoint_in probes listed p _ (by simp [Probe.cutpoints])
  · intro c used i
    obtain ⟨q,listed,col,cut⟩ := thresholds c used
    simpa only [col] using q.distances_preserved probes listed i c cut

private def leftCut (period center threshold : Nat) : Nat :=
  if threshold ≤ center+1 then center+1-threshold else period+center+1-threshold

private def rightCut (period center threshold : Nat) : Nat :=
  if center+threshold < period then center+threshold else center+threshold-period

private def circularCuts (period center threshold : Nat) : List Nat :=
  if 0 < threshold ∧ threshold < period then
    [leftCut period center threshold,rightCut period center threshold]
  else []

/-- Anchor a column and add the changing boundary for each directed distance test. -/
def columnCuts (p : Nat) (x : Int) (thresholds : List Nat) : List Nat :=
  let center := (residue p x).val
  center :: (center+1) :: thresholds.flatMap (circularCuts (p+1) center)

theorem columnCuts_length (p : Nat) (x : Int) (thresholds : List Nat) :
    (columnCuts p x thresholds).length ≤ 2+2*thresholds.length := by
  have size (cs : List Nat) : (cs.flatMap (circularCuts (p+1) (residue p x).val)).length ≤ 2*cs.length := by
    induction cs with
    | nil => simp
    | cons c rest ih =>
      have pair : (circularCuts (p+1) (residue p x).val c).length ≤ 2 := by
        unfold circularCuts
        split <;> simp
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have bound := size thresholds
  simp only [columnCuts,List.length_cons]
  omega

theorem columnCuts_subset_layout (probes : List Probe) (p : Nat) (x : Int) (thresholds : List Nat)
    (anchored : ∃ a ∈ probes, a.column = x)
    (covered : ∀ c ∈ thresholds, ∃ q ∈ probes, q.column = x ∧ c ∈ q.query.boundaries) :
    columnCuts p x thresholds ⊆ layoutCuts p probes := by
  intro k used
  obtain ⟨anchor,listed,col⟩ := anchored
  simp only [columnCuts,List.mem_cons,List.mem_flatMap] at used
  rcases used with rfl | rfl | ⟨c,tested,boundary⟩
  · exact anchor.cutpoint_in probes listed p _ (by simp [Probe.cutpoints,col])
  · exact anchor.cutpoint_in probes listed p _ (by simp [Probe.cutpoints,col])
  · obtain ⟨q,present,same,threshold⟩ := covered c tested
    apply q.cutpoint_in probes present p k
    apply List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,threshold,?_⟩))
    simp only [circularCuts] at boundary
    split at boundary
    · rcases List.mem_cons.mp boundary with rfl | right
      · simp only [distanceCuts,same,leftCut]
        split <;> simp
      · have eq := List.mem_singleton.mp right
        subst k
        simp only [distanceCuts,same,rightCut]
        split <;> simp
    · contradiction

private theorem direct_distances_preserved (cuts : List Nat) (x : Int) (thresholds : List Nat)
    (covers : columnCuts p x thresholds ⊆ cuts) (c : Nat) (tested : c ∈ thresholds) (i : Fin (p+1)) :
    (leftDistance x (representative cuts i) < (c : Int) ↔ leftDistance x i < (c : Int)) ∧
    (rightDistance x (representative cuts i) < (c : Int) ↔ rightDistance x i < (c : Int)) := by
  rw [leftDistance_clockwise,leftDistance_clockwise,rightDistance_clockwise,rightDistance_clockwise]
  simp only [Int.ofNat_lt]
  by_cases active : 0 < c ∧ c < p+1
  · let center := residue p x
    let z := center.val
    let j := representative cuts i
    have atZ := representative_comparison cuts i (covers (by simp [columnCuts,z,center] : z ∈ columnCuts p x thresholds))
    have afterZ := representative_comparison cuts i
      (covers (by simp [columnCuts,z,center] : z+1 ∈ columnCuts p x thresholds))
    have atCut (boundary : Nat) (used : boundary ∈ circularCuts (p+1) z c) : boundary ≤ j.val ↔ boundary ≤ i.val :=
      representative_comparison cuts i (covers (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨c,tested,used⟩))))
    have atLeft := atCut (leftCut (p+1) z c) (by simp [circularCuts,active])
    have atRight := atCut (rightCut (p+1) z c) (by simp [circularCuts,active])
    have hi := i.isLt
    have hj := j.isLt
    have hz : z < p+1 := center.isLt
    change ((if j.val ≤ z then z-j.val else p+1+z-j.val) < c ↔
        (if i.val ≤ z then z-i.val else p+1+z-i.val) < c) ∧
      ((if z ≤ j.val then j.val-z else p+1+j.val-z) < c ↔
        (if z ≤ i.val then i.val-z else p+1+i.val-z) < c)
    change z ≤ j.val ↔ z ≤ i.val at atZ
    change z+1 ≤ j.val ↔ z+1 ≤ i.val at afterZ
    constructor
    · unfold leftCut at atLeft
      split at atLeft <;> split <;> split <;> omega
    · unfold rightCut at atRight
      split at atRight <;> split <;> split <;> omega
  · by_cases zero : c = 0
    · simp [zero]
    · have large : p+1 ≤ c := by omega
      exact ⟨iff_of_true (Nat.lt_of_lt_of_le (clockwise_lt_period ..) large)
          (Nat.lt_of_lt_of_le (clockwise_lt_period ..) large),
        iff_of_true (Nat.lt_of_lt_of_le (clockwise_lt_period ..) large)
          (Nat.lt_of_lt_of_le (clockwise_lt_period ..) large)⟩

theorem compressAtCuts_test (cuts : List Nat) (test : BranchTest) (x : Int) (holes : List (Fin (p+1)))
    (covers : columnCuts p x test.thresholds ⊆ cuts) :
    test.sparse (SparseRow.ofZeros p (compressAtCuts p cuts holes)) x = test.sparse (SparseRow.ofZeros p holes) x :=
  compressAtCuts_stable cuts test x (covers (by simp [columnCuts])) (covers (by simp [columnCuts]))
    (direct_distances_preserved cuts x test.thresholds covers) holes

def Probe.test (probe : Probe) : BranchTest :=
  ⟨probe.query.branchRead (.uniform : Branch 0),probe.query.readRun,probe.query.boundaries,probe.query.readRun_congr⟩

theorem Probe.test_eval (probe : Probe) (branch : Branch p) : probe.test.eval branch = probe.query.branchRead branch := by
  cases branch <;> rfl

/-- One projected hole set answers every probe, including probes with shared nearest holes. -/
theorem compress_read (probes : List Probe) (probe : Probe) (listed : probe ∈ probes)
    (holes : List (Fin (p+1))) :
    probe.read (SparseRow.ofZeros p (compress p probes holes)).alive = probe.read (SparseRow.ofZeros p holes).alive := by
  have same := compress_test probes probe.test probe.column probe listed rfl (fun c used => ⟨probe,listed,rfl,used⟩) holes
  simpa only [BranchTest.sparse,probe.test_eval,probe.query.branchRead_exact _ _ _ (Branch.ofSparse _ _).property,Probe.read] using same

theorem compress_fits (probes : List Probe) (holes : List (Fin (p+1))) :
    Fits probes (SparseRow.ofZeros p (compress p probes holes)).alive ↔ Fits probes (SparseRow.ofZeros p holes).alive := by
  unfold Fits
  exact forall_congr' fun q => forall_congr' fun listed => by rw [compress_read probes q listed holes]

/-- Every row has a sorted, candidate-supported representative with the same readings. -/
theorem candidate_sorted_form (p : Nat) (probes : List Probe) (row : Row p) :
    ∃ holes : List (Fin (p+1)), holes.Pairwise (fun a b => a.val < b.val) ∧ (∀ i ∈ holes, i ∈ candidates p probes) ∧
      holes.length ≤ FrontInverse.zeroCount row ∧
      ∀ q ∈ probes, q.read (SparseRow.ofZeros p holes).alive = q.read row := by
  let input := (List.finRange (p+1)).filter fun i => !row i
  have same : (SparseRow.ofZeros p input).alive = row := funext (SparseRow.alive_encode p row)
  refine ⟨compress p probes input,distinct_ordered _,compress_subset probes input,compress_length probes input,?_⟩
  intro q listed
  rw [compress_read probes q listed input,same]

/-- The candidate representative has distinct dead residues. -/
theorem candidate_normal_form (p : Nat) (probes : List Probe) (row : Row p) :
    ∃ holes : List (Fin (p+1)), holes.Nodup ∧ (∀ i ∈ holes, i ∈ candidates p probes) ∧
      holes.length ≤ FrontInverse.zeroCount row ∧
      ∀ q ∈ probes, q.read (SparseRow.ofZeros p holes).alive = q.read row := by
  obtain ⟨holes,ordered,subset,bound,reads⟩ := candidate_sorted_form p probes row
  exact ⟨holes,ordered.imp (fun increasing eq => (Nat.ne_of_lt increasing) (congrArg Fin.val eq)),subset,bound,reads⟩

theorem compress_physical (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (probes : List Probe) (holes : List (Fin (p+1))) (origin : Int) :
    ∀ q ∈ probes,
      evolve rule q.query.age (rowSeed origin (fun z => (SparseRow.ofZeros p (compress p probes holes)).alive (residue p z)))
        (q.site origin) =
      evolve rule q.query.age (rowSeed origin (fun z => (SparseRow.ofZeros p holes).alive (residue p z))) (q.site origin) := by
  intro q listed
  simp only [Probe.site,← q.query.read_physical _ _ _ rule supported]
  exact compress_read probes q listed holes

/-- A half-open clockwise arc between consecutive holes. Equal endpoints span one period. -/
structure Gap (p : Nat) where
  start : Fin (p+1)
  stop : Fin (p+1)

def Gap.width (gap : Gap p) : Nat :=
  if gap.start = gap.stop then p+1 else clockwise gap.start gap.stop

theorem Gap.width_bounds (gap : Gap p) : 0 < gap.width ∧ gap.width ≤ p+1 := by
  have first := gap.start.isLt
  have last := gap.stop.isLt
  have unequal : gap.start ≠ gap.stop → gap.start.val ≠ gap.stop.val := fun h e => h (Fin.ext e)
  unfold width clockwise
  split
  · omega
  · rename_i h
    have := unequal h
    split <;> omega

def Gap.Covers (gap : Gap p) (x : Int) : Prop := clockwise gap.start (residue p x) < gap.width

/-- Both endpoint identities and the open arc are checked against one row. -/
def Gap.Clear (gap : Gap p) (row : Row p) : Prop :=
  row gap.start = false ∧ row gap.stop = false ∧
    ∀ i, 0 < clockwise gap.start i → clockwise gap.start i < gap.width → row i = true

/-- Read inside one gap using the shared endpoint identity and the distance evaluator. -/
def Gap.readWith (gap : Gap p) (run : Nat → Nat → Bool) (column : Int) : Option Bool :=
  let d := clockwise gap.start (residue p column)
  if d < gap.width then
    some (if d = 0 then false else run d (gap.width-d))
  else none

def Gap.readTest (gap : Gap p) (test : BranchTest) (column : Int) : Option Bool := gap.readWith test.run column

/-- The starting hole belongs to this arc and the ending hole to the next. -/
def Gap.read (gap : Gap p) (probe : Probe) : Option Bool := gap.readWith probe.query.readRun probe.column

private theorem residue_full_turn (p : Nat) (x : Int) : residue p (x+(p+1 : Nat)) = residue p x := by
  apply Fin.ext
  apply Int.ofNat.inj
  change ((residue p (x+(p+1 : Nat))).val : Int) = ((residue p x).val : Int)
  simp [residue_value,Int.add_emod]

private theorem clockwise_residue_add (x : Int) (d : Nat) (short : d < p+1) :
    clockwise (residue p x) (residue p (x+d)) = d := by
  apply Int.ofNat.inj
  change (clockwise (residue p x) (residue p (x+d)) : Int) = (d : Int)
  rw [clockwise_mod,residue_value,residue_value,Int.emod_sub_emod,Int.sub_emod_emod,
    show x+(d : Int)-x = d by omega,Int.emod_eq_of_lt (by omega) (by omega)]

theorem Gap.endpoint (gap : Gap p) (x : Int) (start : residue p x = gap.start) :
    residue p (x+gap.width) = gap.stop := by
  unfold Gap.width
  split
  · rename_i same
    rw [residue_full_turn,start,same]
  · have distance := residue_rightDistance x gap.stop
    rw [rightDistance_clockwise,start] at distance
    exact distance

theorem Gap.startpoint (gap : Gap p) (x : Int) (stop : residue p x = gap.stop) :
    residue p (x-gap.width) = gap.start := by
  unfold Gap.width
  split
  · rename_i same
    have turn := residue_full_turn p (x-(p+1 : Nat))
    rw [show x-(p+1 : Nat)+(p+1 : Nat) = x by omega,stop,← same] at turn
    exact turn.symm
  · have distance := residue_leftDistance x gap.start
    rw [leftDistance_clockwise,stop] at distance
    exact distance

/-- Unroll one certified arc using any integer lift of its starting address. -/
theorem Gap.open_live (gap : Gap p) (row : Row p) (clear : gap.Clear row)
    (x z : Int) (start : residue p x = gap.start) (after : x < z) (before : z < x+gap.width) :
    row (residue p z) = true := by
  let step := (z-x).toNat
  have toInt : (step : Int) = z-x := Int.toNat_of_nonneg (by omega)
  have positive : 0 < step := by omega
  have short : step < gap.width := by omega
  have offset := clockwise_residue_add x step (Nat.lt_of_lt_of_le short gap.width_bounds.2)
  rw [start,show x+(step : Int) = z by omega] at offset
  exact clear.2.2 _ (offset.symm ▸ positive) (offset.symm ▸ short)

theorem Gap.readTest_exact (gap : Gap p) (test : BranchTest) (x : Int) (row : Row p) (answer : Bool)
    (clear : gap.Clear row) (covered : gap.Covers x) (read : ∀ branch, branch.Matches row x → test.eval branch = answer) :
    gap.readTest test x = some answer := by
  let d := clockwise gap.start (residue p x)
  let w := gap.width
  have within : d < w := covered
  have limit := gap.width_bounds.2
  change w ≤ p+1 at limit
  have start : residue p (x-(d : Int)) = gap.start := by
    simpa only [leftDistance_clockwise] using residue_leftDistance x gap.start
  change (if d < w then some (if d = 0 then false else test.run d (w-d)) else none) = some answer
  rw [if_pos within]
  by_cases atHole : d = 0
  · rw [if_pos atHole]
    rw [atHole,Int.ofNat_zero,Int.sub_zero] at start
    have matched : (Branch.hole : Branch p).Matches row x := by
      change row (residue p x) = false
      rw [start]
      exact clear.1
    rw [← read _ matched]
    rfl
  · rw [if_neg atHole]
    have leftPos : 0 < d := Nat.pos_of_ne_zero atHole
    have rightPos : 0 < w-d := Nat.sub_pos_of_lt within
    let branch : Branch p := .run ⟨d,by omega⟩ ⟨w-d,by omega⟩ leftPos rightPos
    have finish : residue p (x+((w-d : Nat) : Int)) = gap.stop := by
      have endpoint := gap.endpoint (x-d) start
      rw [show x-(d : Int)+(w : Int) = x+((w-d : Nat) : Int) by omega] at endpoint
      exact endpoint
    have matched : branch.Matches row x := by
      change row (residue p (x-(d : Int))) = false ∧ row (residue p (x+((w-d : Nat) : Int))) = false ∧
        (∀ z : Int, x-(d : Int) < z → z < x+((w-d : Nat) : Int) → row (residue p z) = true)
      refine ⟨start ▸ clear.1,finish ▸ clear.2.1,?_⟩
      intro z lo hi
      exact gap.open_live row clear _ z start lo (by omega)
    rw [← read branch matched]
    rfl

theorem Gap.read_exact (gap : Gap p) (probe : Probe) (row : Row p) (clear : gap.Clear row) (covered : gap.Covers probe.column) :
    gap.read probe = some (probe.read row) :=
  gap.readTest_exact probe.test probe.column row (probe.read row) clear covered fun branch matched =>
    (probe.test_eval branch).trans (probe.query.branchRead_exact branch row probe.column matched)

/-- A gap can be tested on a shared batch without building either the seed or its evolution. -/
def Gap.accepts (gap : Gap p) (probes : List Probe) : Bool :=
  probes.all fun probe => match gap.read probe with
    | none => true
    | some value => value == probe.query.live

theorem Gap.accepts_append (gap : Gap p) (first second : List Probe) :
    gap.accepts (first ++ second) = (gap.accepts first && gap.accepts second) := by
  simp [Gap.accepts,List.all_append]

theorem Gap.accepts_exact (gap : Gap p) (probes : List Probe) (row : Row p) (clear : gap.Clear row) :
    gap.accepts probes = true ↔ ∀ probe ∈ probes, gap.Covers probe.column → probe.read row = probe.query.live := by
  simp only [Gap.accepts,List.all_eq_true]
  apply forall_congr' fun probe => forall_congr' fun _ => ?_
  by_cases covered : gap.Covers probe.column
  · simp [gap.read_exact probe row clear covered,covered]
  · have outside : ¬clockwise gap.start (residue p probe.column) < gap.width := covered
    simp [Gap.read,Gap.readWith,outside,covered]

theorem gap_cover_sound (row : Row p) (gaps : List (Gap p)) (probes : List Probe)
    (localProof : ∀ gap ∈ gaps, gap.Clear row ∧ gap.accepts probes = true)
    (covered : ∀ q ∈ probes, ∃ gap ∈ gaps, gap.Covers q.column) : Fits probes row := by
  intro q listed
  obtain ⟨gap,used,covered⟩ := covered q listed
  obtain ⟨clear,approved⟩ := localProof gap used
  exact (gap.accepts_exact probes row clear).mp approved q listed covered

private theorem clockwise_zero (a b : Fin (p+1)) : clockwise a b = 0 ↔ a = b := by
  have first := a.isLt
  have last := b.isLt
  unfold clockwise
  constructor
  · intro zero
    apply Fin.ext
    split at zero <;> omega
  · rintro rfl
    simp

private theorem Gap.linear_scope (gap : Gap p) (ordered : gap.start.val < gap.stop.val) (i : Fin (p+1)) :
    clockwise gap.start i < gap.width ↔ gap.start.val ≤ i.val ∧ i.val < gap.stop.val := by
  have neq : gap.start ≠ gap.stop := fun eq => (Nat.ne_of_lt ordered) (congrArg Fin.val eq)
  have start := gap.start.isLt
  have stop := gap.stop.isLt
  have point := i.isLt
  simp only [Gap.width,if_neg neq,clockwise,if_pos (Nat.le_of_lt ordered)]
  split <;> omega

private theorem Gap.wrap_scope (gap : Gap p) (ordered : gap.stop.val ≤ gap.start.val) (i : Fin (p+1)) :
    clockwise gap.start i < gap.width ↔ gap.start.val ≤ i.val ∨ i.val < gap.stop.val := by
  have start := gap.start.isLt
  have stop := gap.stop.isLt
  have point := i.isLt
  by_cases same : gap.start = gap.stop
  · have atSame := congrArg Fin.val same
    rw [Gap.width,if_pos same]
    unfold clockwise
    split <;> omega
  · have neq : gap.start.val ≠ gap.stop.val := fun eq => same (Fin.ext eq)
    have backward : ¬gap.start.val ≤ gap.stop.val := by omega
    simp only [Gap.width,if_neg same,clockwise,if_neg backward]
    split <;> omega

private def internalGaps (head : Fin (p+1)) : List (Fin (p+1)) → List (Gap p)
  | [] => []
  | next::rest => ⟨head,next⟩ :: internalGaps next rest

/-- Connect consecutive members of an increasing hole list and close the last gap around the period. -/
def ringGaps : List (Fin (p+1)) → List (Gap p)
  | [] => []
  | head::rest => ⟨rest.getLastD head,head⟩ :: internalGaps head rest

theorem closingEdges_mem_ringGaps (head a b : Fin (p+1)) (rest : List (Fin (p+1)))
    (used : (a,b) ∈ OrderedCycles.WithState.closingEdges head head rest) :
    (Gap.mk a b) ∈ ringGaps (head::rest) := by
  have member (start : Fin (p+1)) (tail : List (Fin (p+1)))
      (found : (a,b) ∈ OrderedCycles.WithState.closingEdges head start tail) :
      (Gap.mk a b) ∈ ⟨tail.getLastD start,head⟩ :: internalGaps start tail := by
    induction tail generalizing start with
    | nil =>
      simp only [OrderedCycles.WithState.closingEdges,List.mem_singleton,Prod.mk.injEq] at found
      obtain ⟨rfl,rfl⟩ := found
      exact List.mem_cons_self
    | cons next tail ih =>
      rcases List.mem_cons.mp found with here | later
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj here
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp (ih next later) with closing | forward
        · rw [List.getLastD_cons]
          exact List.mem_cons.mpr (.inl closing)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ forward)
  exact member head rest used

private theorem internalGaps_adjacent (head : Fin (p+1)) (rest : List (Fin (p+1))) (gap : Gap p)
    (found : gap ∈ internalGaps head rest) :
    ∃ before after, head::rest = before ++ gap.start :: gap.stop :: after := by
  induction rest generalizing head with
  | nil => simp [internalGaps] at found
  | cons next rest ih =>
    rcases List.mem_cons.mp found with rfl | tail
    · exact ⟨[],rest,rfl⟩
    · obtain ⟨before,after,shape⟩ := ih next tail
      exact ⟨head::before,after,congrArg (List.cons head) shape⟩

private theorem ends_bound (head : Fin (p+1)) (rest : List (Fin (p+1)))
    (ordered : (head::rest).Pairwise (fun a b => a.val < b.val)) :
    ∀ i ∈ head::rest, head.val ≤ i.val ∧ i.val ≤ (rest.getLastD head).val := by
  induction rest generalizing head with
  | nil => simp
  | cons next rest ih =>
    intro i found
    rw [List.getLastD_cons]
    rcases List.mem_cons.mp found with rfl | tail
    · exact ⟨Nat.le_refl _,Nat.le_of_lt (List.rel_of_pairwise_cons ordered List.getLastD_mem_cons)⟩
    · exact ⟨Nat.le_of_lt (List.rel_of_pairwise_cons ordered tail),
        (ih next (List.pairwise_cons.mp ordered).2 i tail).2⟩

private theorem internalGaps_covers (head : Fin (p+1)) (rest : List (Fin (p+1))) (i : Fin (p+1))
    (ordered : (head::rest).Pairwise (fun a b => a.val < b.val))
    (first : head.val ≤ i.val) (last : i.val < (rest.getLastD head).val) :
    ∃ gap ∈ internalGaps head rest, clockwise gap.start i < gap.width := by
  induction rest generalizing head with
  | nil => exact False.elim (Nat.not_lt_of_ge first last)
  | cons next rest ih =>
    by_cases before : i.val < next.val
    · let gap : Gap p := ⟨head,next⟩
      have increasing := List.rel_of_pairwise_cons ordered (List.mem_cons_self : next ∈ next::rest)
      exact ⟨gap,List.mem_cons_self,(gap.linear_scope increasing i).mpr ⟨first,before⟩⟩
    · rw [List.getLastD_cons] at last
      obtain ⟨gap,listed,inside⟩ := ih next (List.pairwise_cons.mp ordered).2 (Nat.le_of_not_gt before) last
      exact ⟨gap,List.mem_cons_of_mem _ listed,inside⟩

private theorem internalGaps_bounds (head : Fin (p+1)) (rest : List (Fin (p+1))) (i : Fin (p+1))
    (ordered : (head::rest).Pairwise (fun a b => a.val < b.val)) (gap : Gap p)
    (listed : gap ∈ internalGaps head rest) (covered : clockwise gap.start i < gap.width) :
    head.val ≤ i.val ∧ i.val < (rest.getLastD head).val := by
  obtain ⟨pre,post,shape⟩ := internalGaps_adjacent head rest gap listed
  have starts : gap.start ∈ head::rest := by rw [shape]; simp
  have stops : gap.stop ∈ head::rest := by rw [shape]; simp
  have increasing : gap.start.val < gap.stop.val := by
    rw [shape] at ordered
    exact List.rel_of_pairwise_cons (List.pairwise_append.mp ordered).2.1 List.mem_cons_self
  obtain ⟨low,high⟩ := (gap.linear_scope increasing i).mp covered
  exact ⟨Nat.le_trans (ends_bound head rest ordered _ starts).1 low,
    Nat.lt_of_lt_of_le high (ends_bound head rest ordered _ stops).2⟩

private theorem internalGaps_unique (head : Fin (p+1)) (rest : List (Fin (p+1))) (i : Fin (p+1))
    (ordered : (head::rest).Pairwise (fun a b => a.val < b.val)) (a b : Gap p)
    (activeA : a ∈ internalGaps head rest) (activeB : b ∈ internalGaps head rest)
    (coveredA : clockwise a.start i < a.width) (coveredB : clockwise b.start i < b.width) : a = b := by
  induction rest generalizing head with
  | nil => simp [internalGaps] at activeA
  | cons next rest ih =>
    have tailOrder := (List.pairwise_cons.mp ordered).2
    have increasing := List.rel_of_pairwise_cons ordered (List.mem_cons_self : next ∈ next::rest)
    rcases List.mem_cons.mp activeA with rfl | inTailA <;> rcases List.mem_cons.mp activeB with rfl | inTailB
    · rfl
    · have first := ((Gap.mk head next).linear_scope increasing i).mp coveredA
      have second := internalGaps_bounds next rest i tailOrder b inTailB coveredB
      change head.val ≤ i.val ∧ i.val < next.val at first
      omega
    · have first := internalGaps_bounds next rest i tailOrder a inTailA coveredA
      have second := ((Gap.mk head next).linear_scope increasing i).mp coveredB
      change head.val ≤ i.val ∧ i.val < next.val at second
      omega
    · exact ih next tailOrder inTailA inTailB

theorem ringGaps_covers (holes : List (Fin (p+1))) (ordered : holes.Pairwise (fun a b => a.val < b.val))
    (nonempty : holes ≠ []) (x : Int) : ∃ gap ∈ ringGaps holes, gap.Covers x := by
  cases holes with
  | nil => contradiction
  | cons head rest =>
    let i := residue p x
    let last := rest.getLastD head
    by_cases outer : last.val ≤ i.val ∨ i.val < head.val
    · let gap : Gap p := ⟨last,head⟩
      have back := (ends_bound head rest ordered last List.getLastD_mem_cons).1
      exact ⟨gap,List.mem_cons_self,(gap.wrap_scope back i).mpr outer⟩
    · obtain ⟨gap,listed,hit⟩ := internalGaps_covers head rest i ordered (by omega) (by omega)
      exact ⟨gap,List.mem_cons_of_mem _ listed,hit⟩

theorem ringGaps_cover_unique (holes : List (Fin (p+1))) (ordered : holes.Pairwise (fun a b => a.val < b.val))
    (a b : Gap p) (x : Int) (inA : a ∈ ringGaps holes) (inB : b ∈ ringGaps holes)
    (coveredA : a.Covers x) (coveredB : b.Covers x) : a = b := by
  cases holes with
  | nil => simp [ringGaps] at inA
  | cons head rest =>
    let last := rest.getLastD head
    let wrap : Gap p := ⟨last,head⟩
    let i := residue p x
    have back := (ends_bound head rest ordered last List.getLastD_mem_cons).1
    have outer (hit : wrap.Covers x) : last.val ≤ i.val ∨ i.val < head.val := (wrap.wrap_scope back i).mp hit
    rcases List.mem_cons.mp inA with rfl | inTailA <;> rcases List.mem_cons.mp inB with rfl | inTailB
    · rfl
    · have first := outer coveredA
      have second := internalGaps_bounds head rest i ordered b inTailB coveredB
      change head.val ≤ i.val ∧ i.val < last.val at second
      omega
    · have first := internalGaps_bounds head rest i ordered a inTailA coveredA
      have second := outer coveredB
      change head.val ≤ i.val ∧ i.val < last.val at first
      omega
    · exact internalGaps_unique head rest i ordered a b inTailA inTailB coveredA coveredB

theorem ringGaps_clear (holes : List (Fin (p+1))) (ordered : holes.Pairwise (fun a b => a.val < b.val)) :
    ∀ gap ∈ ringGaps holes, gap.Clear (SparseRow.ofZeros p holes).alive := by
  cases holes with
  | nil => simp [ringGaps]
  | cons head rest =>
    intro gap found
    rcases List.mem_cons.mp found with rfl | internal
    · let last := rest.getLastD head
      let wrap : Gap p := ⟨last,head⟩
      have back := (ends_bound head rest ordered last List.getLastD_mem_cons).1
      refine ⟨(dead_ofZeros ..).mpr List.getLastD_mem_cons,(dead_ofZeros ..).mpr List.mem_cons_self,?_⟩
      intro i positive covered
      apply (SparseRow.ofZeros_alive ..).mpr
      intro used
      have bounds := ends_bound head rest ordered i used
      have inside := (wrap.wrap_scope back i).mp covered
      change last.val ≤ i.val ∨ i.val < head.val at inside
      have different : last ≠ i := fun eq => (Nat.ne_of_gt positive) ((clockwise_zero last i).mpr eq)
      exact different (Fin.ext (by omega))
    · obtain ⟨before,after,shape⟩ := internalGaps_adjacent head rest gap internal
      rw [shape] at ordered ⊢
      obtain ⟨_,restOrder,previous⟩ := List.pairwise_append.mp ordered
      have firstOrder := (List.pairwise_cons.mp restOrder).1
      have lastOrder := (List.pairwise_cons.mp (List.pairwise_cons.mp restOrder).2).1
      have increasing := firstOrder gap.stop List.mem_cons_self
      refine ⟨(dead_ofZeros ..).mpr (by simp),(dead_ofZeros ..).mpr (by simp),?_⟩
      intro i positive covered
      apply (SparseRow.ofZeros_alive ..).mpr
      have clear := (gap.linear_scope increasing i).mp covered
      have different : gap.start ≠ i := fun eq => (Nat.ne_of_gt positive) ((clockwise_zero gap.start i).mpr eq)
      intro used
      simp only [List.mem_append,List.mem_cons] at used
      rcases used with early | rfl | rfl | late
      · exact Nat.not_lt_of_ge clear.1 (previous i early gap.start List.mem_cons_self)
      · exact different rfl
      · exact Nat.lt_irrefl _ clear.2
      · exact Nat.not_lt_of_ge (Nat.le_of_lt (lastOrder i late)) clear.2

/-- A complete local certificate check on a nonempty sorted list of proposed dead residues. -/
theorem ringGaps_exact (holes : List (Fin (p+1))) (ordered : holes.Pairwise (fun a b => a.val < b.val))
    (nonempty : holes ≠ []) (probes : List Probe) :
    (ringGaps holes).all (fun gap => gap.accepts probes) = true ↔ Fits probes (SparseRow.ofZeros p holes).alive := by
  rw [List.all_eq_true]
  constructor
  · intro approved
    exact gap_cover_sound _ _ _ (fun gap found => ⟨ringGaps_clear holes ordered gap found,approved gap found⟩)
      (fun q _ => ringGaps_covers holes ordered nonempty q.column)
  · intro fit gap found
    exact (gap.accepts_exact probes _ (ringGaps_clear holes ordered gap found)).mpr (fun q used _ => fit q used)

private theorem walk_internal (edge : Fin (p+1) → Fin (p+1) → Bool) (start finish : Fin (p+1))
    (rest : List (Fin (p+1))) :
    OrderedCycles.Walk edge finish start rest ↔ edge (rest.getLastD start) finish = true ∧
      (internalGaps start rest).all (fun gap => edge gap.start gap.stop) = true := by
  induction rest generalizing start with
  | nil => simp [OrderedCycles.Walk,List.getLastD_nil,internalGaps]
  | cons next rest ih =>
    rw [OrderedCycles.Walk,ih next,List.getLastD_cons,internalGaps,List.all_cons,Bool.and_eq_true]
    simp only [and_comm,and_assoc,and_left_comm]

theorem ringGaps_cycle (edge : Fin (p+1) → Fin (p+1) → Bool) (holes : List (Fin (p+1))) (nonempty : holes ≠ []) :
    OrderedCycles.Cycle edge holes ↔ (ringGaps holes).all (fun gap => edge gap.start gap.stop) = true := by
  cases holes with
  | nil => contradiction
  | cons head rest =>
    simp only [OrderedCycles.Cycle,ringGaps,List.all_cons,Bool.and_eq_true]
    exact walk_internal edge head head rest

/-- Verify a whole sparse witness by its shared endpoint addresses and local gap reads. -/
def check (p : Nat) (probes : List Probe) (holes : List (Fin (p+1))) : Bool :=
  match distinct holes with
  | [] => probes.all fun probe => probe.query.branchRead (.uniform : Branch p) == probe.query.live
  | sorted => (ringGaps sorted).all fun gap => gap.accepts probes

theorem check_exact (p : Nat) (probes : List Probe) (holes : List (Fin (p+1))) :
    check p probes holes = true ↔ Fits probes (SparseRow.ofZeros p holes).alive := by
  have same : (SparseRow.ofZeros p (distinct holes)).alive = (SparseRow.ofZeros p holes).alive := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [SparseRow.ofZeros_alive,SparseRow.ofZeros_alive,distinct_members]
  have sorted := distinct_ordered holes
  rw [← same]
  unfold check
  generalize distinct holes = ordered at sorted ⊢
  cases ordered with
  | nil =>
    have full : ∀ i, (SparseRow.ofZeros p []).alive i = true := fun i => (SparseRow.ofZeros_alive ..).mpr (by simp)
    simp only [List.all_eq_true,beq_iff_eq,Fits,Probe.read]
    exact forall_congr' fun probe => forall_congr' fun _ => by
      rw [probe.query.branchRead_exact .uniform (SparseRow.ofZeros p []).alive probe.column full]
  | cons h rest => exact ringGaps_exact _ sorted (by simp) probes

theorem candidate_witness_iff (p : Nat) (probes : List Probe) :
    (∃ row : Row p, Fits probes row) ↔
      ∃ holes, holes.Nodup ∧ (∀ i ∈ holes, i ∈ candidates p probes) ∧ check p probes holes = true := by
  constructor
  · rintro ⟨row,fit⟩
    obtain ⟨holes,unique,inside,_,agrees⟩ := candidate_normal_form p probes row
    exact ⟨holes,unique,inside,(check_exact p probes holes).mpr fun q listed => (agrees q listed).trans (fit q listed)⟩
  · rintro ⟨holes,_,_,accepted⟩
    exact ⟨_,(check_exact p probes holes).mp accepted⟩

end CVLab.PeriodicColumns.TrailColumns

import CVLab.PeriodicTrailPhases

namespace CVLab.PeriodicColumns.TrailDistance

open TrailInverse (Branch)

def runRead (left right : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    match n%4 with
    | 0 => decide ((n+1 < left ∧ n+1 < right) ∨ (0 < n ∧ left = n ∧ right = n))
    | 1 => decide ((left = n+1 ∧ n+1 < right) ∨ (right = n+1 ∧ n+1 < left))
    | 2 => decide (n < left ∧ n < right)
    | _ => decide ((left = n ∧ n+1 < right) ∨ (right = n ∧ n+1 < left) ∨ (left = n+1 ∧ right = n+1))

theorem runRead_exact (left right : Nat) (lp : 0 < left) (rp : 0 < right) (age : Nat) (x : Int) :
    runRead left right age = readTrailDistances left right age x := by
  cases age with
  | zero => simp [runRead,readTrailDistances,readRun]
  | succ n =>
    let k := n/4
    have expand : n = 4*k+n%4 := by dsimp [k]; omega
    have phase : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
    rcases phase with h | h | h | h
    · have base : n = 4*k := by omega
      have age : n+1 = 4*k+1 := by omega
      simp only [runRead,h]
      rw [age,TrailPhases.readDistances_one left right k x lp rp]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    · have age : n+1 = 4*k+2 := by omega
      simp only [runRead,h,age,TrailPhases.readDistances_two left right k x lp rp]
    · have age : n+1 = 4*k+3 := by omega
      have radius : n = 4*k+2 := by omega
      simp only [runRead,h]
      rw [age,TrailPhases.readDistances_three left right k x lp rp,radius]
    · have age : n+1 = 4*k+4 := by omega
      have radius : n = 4*k+3 := by omega
      simp only [runRead,h]
      rw [age,TrailPhases.readDistances_four left right k x lp rp,radius]

/-- All readings in a request share the same horizontal coordinate. -/
structure Query where
  age : Nat
  trail : Bool
  live : Bool
  upper : Bool := false

def Query.read (q : Query) (row : Row p) (x : Int) : Bool :=
  if q.trail then trailingRow row (fun _ => false) q.age x else leadingRow row q.age x

def Query.site (q : Query) (origin x : Int) : Point :=
  let reading : FrontInverse.Reading := ⟨x,q.age,q.live,q.upper⟩
  if q.trail then TrailInverse.trailSite origin reading else reading.site origin

def Query.readRun (q : Query) (left right : Nat) : Bool :=
  if q.trail then runRead left right q.age else decide (q.age < left ∧ q.age < right)

def Query.branchRead (q : Query) : Branch p → Bool
  | .uniform => if q.trail then q.age%2 == 1 else true
  | .hole => false
  | .run left right _ _ => q.readRun left.val right.val

theorem Query.branchRead_exact (q : Query) (branch : Branch p) (row : Row p) (x : Int)
    (matched : branch.Matches row x) : q.branchRead branch = q.read row x := by
  cases side : q.trail with
  | false =>
    cases branch with
    | uniform => simp [branchRead,read,side,TrailPhases.leadingFull row matched]
    | hole => simp [branchRead,read,side,TrailPhases.leadingHole row x _ matched]
    | run l r lp rp => simp [branchRead,read,readRun,side,TrailPhases.leadingRun row x l r lp rp matched]
  | true =>
    let reading : FrontInverse.Reading := ⟨x,q.age,q.live,q.upper⟩
    have exactAt := branch.read_exact reading row matched
    change branch.read reading = trailingRow row (fun _ => false) q.age x at exactAt
    rw [read,if_pos side,← exactAt]
    cases branch with
    | uniform => simp [branchRead,Branch.read,reading,side]
    | hole => rfl
    | run l r lp rp => simpa [branchRead,Branch.read,reading,readRun,side] using runRead_exact l.val r.val lp rp q.age x

theorem Query.read_physical (q : Query) (row : Row p) (x origin : Int) (rule : Rule)
    (supported : rule = life ∨ rule = highLife) :
    q.read row x = evolve rule q.age (rowSeed origin (fun z => row (residue p z))) (q.site origin x) := by
  cases trail : q.trail <;> cases side : q.upper
  · simpa [Query.read,Query.site,FrontInverse.Reading.site,trail,side] using leadingRow_exact rule supported row origin q.age x
  · simpa [Query.read,Query.site,FrontInverse.Reading.site,trail,side] using leadingRow_above_exact rule supported row origin q.age x
  · simpa [Query.read,Query.site,TrailInverse.trailSite,trail,side] using trailingRow_seed rule supported row origin q.age x
  · simpa [Query.read,Query.site,TrailInverse.trailSite,trail,side] using trailingRow_seed_above rule supported row origin q.age x

/-- Read several absolute seed ages at one column, sharing the indexed endpoint lookup. -/
def replayInitial (program : FrontProgram p) (x : Int) (qs : List Query) : List Bool :=
  let branch := (Branch.ofSparse program.row x).val
  qs.map fun q => q.branchRead branch

theorem replayInitial_append (program : FrontProgram p) (x : Int) (first second : List Query) :
    replayInitial program x (first ++ second) = replayInitial program x first ++ replayInitial program x second := by
  simp [replayInitial,List.map_append]

theorem replayInitial_exact (program : FrontProgram p) (x : Int) (qs : List Query)
    (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    replayInitial program x qs = qs.map fun q => evolve rule q.age program.initial (q.site program.origin x) := by
  unfold replayInitial
  apply List.map_congr_left
  intro q _
  rw [q.branchRead_exact _ _ _ (Branch.ofSparse program.row x).property,
    q.read_physical program.row.alive x program.origin rule supported,FrontProgram.initial]

def Query.boundaries (q : Query) : List Nat := [q.age-1,q.age,q.age+1]

def SameCuts (cuts : List Nat) (old new : Nat) : Prop := ∀ c ∈ cuts, (c ≤ old ↔ c ≤ new)

theorem Query.readRun_congr (q : Query) (a b c d : Nat)
    (left : SameCuts q.boundaries a c) (right : SameCuts q.boundaries b d) : q.readRun a b = q.readRun c d := by
  have la := left (q.age-1) (by simp [boundaries])
  have lb := left q.age (by simp [boundaries])
  have lc := left (q.age+1) (by simp [boundaries])
  have ra := right (q.age-1) (by simp [boundaries])
  have rb := right q.age (by simp [boundaries])
  have rc := right (q.age+1) (by simp [boundaries])
  by_cases isTrail : q.trail = true
  · simp only [readRun,isTrail,if_true]
    cases age : q.age with
    | zero => rfl
    | succ n =>
      have phase : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
      rcases phase with h | h | h | h <;> simp only [runRead,h] <;>
        apply Bool.eq_iff_iff.mpr <;> simp only [decide_eq_true_eq] <;> omega
  · simp only [readRun,if_neg isTrail]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

theorem Query.readRun_swap (q : Query) (left right : Nat) : q.readRun left right = q.readRun right left := by
  unfold readRun
  split
  · cases q.age with
    | zero => rfl
    | succ n =>
      have phase : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
      rcases phase with h | h | h | h <;> simp only [runRead,h] <;>
        apply Bool.eq_iff_iff.mpr <;> simp only [decide_eq_true_eq] <;> omega
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

inductive DistanceTest where
  | constant (value : Bool)
  | below (cut : Nat)
  | atLeast (cut : Nat)

def DistanceTest.read (test : DistanceTest) (distance : Nat) : Bool :=
  match test with
  | .constant value => value
  | .below cut => decide (distance < cut)
  | .atLeast cut => decide (cut ≤ distance)

/-- Fix the smaller distance. The reading in the larger distance is a constant or a single cut. -/
def Query.distanceTest (q : Query) (small : Nat) : DistanceTest :=
  if q.trail then
    match q.age with
    | 0 => .constant false
    | n+1 =>
      match n%4 with
      | 0 => if n+1 < small then .constant true
        else if 0 < n ∧ small = n then .below (n+1)
        else .constant false
      | 1 => if small = n+1 then .atLeast (n+2) else .constant false
      | 2 => .constant (decide (n < small))
      | _ => if small = n then .atLeast (n+2)
        else if small = n+1 then .below (n+2)
        else .constant false
  else .constant (decide (q.age < small))

theorem Query.distanceTest_exact (q : Query) (small large : Nat) (ordered : small ≤ large) :
    (q.distanceTest small).read large = q.readRun small large := by
  unfold distanceTest readRun
  split
  · cases q.age with
    | zero => rfl
    | succ n =>
      have phase : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
      rcases phase with h | h | h | h <;> simp only [runRead,h] <;>
        repeat' split
      all_goals
        apply Bool.eq_iff_iff.mpr
        simp [DistanceTest.read] <;> omega
  · apply Bool.eq_iff_iff.mpr
    simp only [DistanceTest.read,decide_eq_true_eq]
    omega

/-- An interval of possible larger distances with an exclusive upper endpoint. -/
structure DistanceInterval where
  lower : Nat
  upper : Nat
  deriving DecidableEq

def DistanceInterval.Contains (interval : DistanceInterval) (distance : Nat) : Prop :=
  interval.lower ≤ distance ∧ distance < interval.upper

def DistanceInterval.intersect (first second : DistanceInterval) : DistanceInterval :=
  ⟨max first.lower second.lower,min first.upper second.upper⟩

theorem DistanceInterval.contains_intersect (first second : DistanceInterval) (d : Nat) :
    (first.intersect second).Contains d ↔ first.Contains d ∧ second.Contains d := by
  simp only [intersect,Contains,Nat.max_le,Nat.lt_min]
  omega

theorem DistanceInterval.intersect_assoc (a b c : DistanceInterval) :
    (a.intersect b).intersect c = a.intersect (b.intersect c) := by
  simp [intersect,Nat.max_assoc,Nat.min_assoc]

private def DistanceInterval.restrict (current : DistanceInterval) (test : DistanceTest) (live : Bool) :
    DistanceInterval :=
  match test with
  | .constant value => if live == value then current else ⟨current.lower,0⟩
  | .below cut => if live then ⟨current.lower,min current.upper cut⟩ else ⟨max current.lower cut,current.upper⟩
  | .atLeast cut => if live then ⟨max current.lower cut,current.upper⟩ else ⟨current.lower,min current.upper cut⟩

private theorem DistanceInterval.contains_restrict (current : DistanceInterval) (test : DistanceTest)
    (live : Bool) (large : Nat) :
    (current.restrict test live).Contains large ↔ current.Contains large ∧ test.read large = live := by
  cases test with
  | constant value => cases value <;> cases live <;> simp [restrict,Contains,DistanceTest.read]
  | below cut => cases live <;> simp [restrict,Contains,DistanceTest.read,Nat.max_le,Nat.lt_min] <;> omega
  | atLeast cut => cases live <;> simp [restrict,Contains,DistanceTest.read,Nat.max_le,Nat.lt_min] <;> omega

private theorem DistanceInterval.restrict_intersect (a b : DistanceInterval) (test : DistanceTest) (live : Bool) :
    (a.intersect b).restrict test live = a.intersect (b.restrict test live) := by
  cases test with
  | constant value => cases value <;> cases live <;> simp [restrict,intersect]
  | below cut => cases live <;> simp [restrict,intersect,Nat.max_assoc,Nat.min_assoc]
  | atLeast cut => cases live <;> simp [restrict,intersect,Nat.max_assoc,Nat.min_assoc]

/-- Intersect the current distance interval with a group of requested readings. -/
def restrictDistances (small : Nat) (current : DistanceInterval) (qs : List Query) : DistanceInterval :=
  qs.foldl (fun range q => range.restrict (q.distanceTest small) q.live) current

theorem restrictDistances_append (small : Nat) (current : DistanceInterval) (first second : List Query) :
    restrictDistances small current (first ++ second) =
      restrictDistances small (restrictDistances small current first) second := by
  simp [restrictDistances,List.foldl_append]

theorem restrictDistances_intersect (small : Nat) (a b : DistanceInterval) (qs : List Query) :
    restrictDistances small (a.intersect b) qs = a.intersect (restrictDistances small b qs) := by
  induction qs generalizing b with
  | nil => rfl
  | cons q rest ih =>
    change restrictDistances small ((a.intersect b).restrict (q.distanceTest small) q.live) rest =
      a.intersect (restrictDistances small (b.restrict (q.distanceTest small) q.live) rest)
    rw [DistanceInterval.restrict_intersect,ih]

/-- Groups cached at the same smaller distance and cap compose by intersecting their endpoints. -/
theorem restrictDistances_merge (small cap : Nat) (first second : List Query) :
    restrictDistances small ⟨0,cap⟩ (first ++ second) =
      (restrictDistances small ⟨0,cap⟩ first).intersect (restrictDistances small ⟨0,cap⟩ second) := by
  let base : DistanceInterval := ⟨0,cap⟩
  have self : base.intersect base = base := by simp [DistanceInterval.intersect]
  have same : (restrictDistances small base first).intersect base = restrictDistances small base first := by
    rw [show ∀ a b : DistanceInterval, a.intersect b = b.intersect a from
      fun a b => by simp [DistanceInterval.intersect,Nat.max_comm,Nat.min_comm],← restrictDistances_intersect,self]
  rw [restrictDistances_append]
  change restrictDistances small (restrictDistances small base first) second = _
  calc
    _ = restrictDistances small ((restrictDistances small base first).intersect base) second :=
      congrArg (fun start => restrictDistances small start second) same.symm
    _ = _ := restrictDistances_intersect small _ base second

theorem restrictDistances_exact (small large : Nat) (ordered : small ≤ large) (current : DistanceInterval)
    (qs : List Query) : (restrictDistances small current qs).Contains large ↔
      current.Contains large ∧ (qs.all fun q => q.readRun small large == q.live) := by
  induction qs generalizing current with
  | nil => simp [restrictDistances]
  | cons q rest ih =>
    change (restrictDistances small (current.restrict (q.distanceTest small) q.live) rest).Contains large ↔ _
    rw [ih,DistanceInterval.contains_restrict,q.distanceTest_exact small large ordered]
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq, and_assoc]

private theorem restrictDistances_subset (small large : Nat) (current : DistanceInterval) (qs : List Query)
    (kept : (restrictDistances small current qs).Contains large) : current.Contains large := by
  induction qs generalizing current with
  | nil => exact kept
  | cons q rest ih =>
    change (restrictDistances small (current.restrict (q.distanceTest small) q.live) rest).Contains large at kept
    exact ((current.contains_restrict _ _ _).mp (ih _ kept)).1

def cuts (qs : List Query) : List Nat := qs.flatMap Query.boundaries

theorem cuts_length (qs : List Query) : (cuts qs).length = 3*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [cuts,List.flatMap_cons,Query.boundaries,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

private theorem project_cuts (source thresholds : List Nat) (d : Nat) (has : ∀ t ∈ thresholds, t ∈ source) :
    SameCuts thresholds d (FrontInverse.maxBelow d source) := by
  obtain ⟨bound,_,maximal⟩ := FrontInverse.maxBelow_spec d source
  intro t present
  exact ⟨maximal t (has t present),fun lower => Nat.le_trans lower bound⟩

private def singleCuts (P : Nat) (qs : List Query) : List Nat :=
  1 :: (cuts qs ++ (cuts qs).map (fun n => P+1-n))

private theorem project_reflected (P : Nat) (qs : List Query) (a : Nat) (inside : a < P) :
    SameCuts (cuts qs) (P-a) (P-FrontInverse.maxBelow a (singleCuts P qs)) := by
  let source := singleCuts P qs
  let projected := FrontInverse.maxBelow a source
  obtain ⟨bound,_,maximal⟩ := FrontInverse.maxBelow_spec a source
  intro t present
  have listed : P+1-t ∈ source := List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem present))
  change t ≤ P-a ↔ t ≤ P-projected
  constructor
  · intro h
    change projected ≤ a at bound
    omega
  · intro h
    by_cases below : t ≤ P-a
    · exact below
    · have reaches := maximal (P+1-t) listed (by omega)
      change P+1-t ≤ projected at reaches
      omega

/-- Rows with the same two distances share all the comparisons in the compiled probes. -/
theorem sameRun (qs : List Query) (left right left' right' : Nat)
    (sameLeft : SameCuts (cuts qs) left left') (sameRight : SameCuts (cuts qs) right right') :
    (qs.all fun q => q.readRun left right == q.live) = (qs.all fun q => q.readRun left' right' == q.live) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro present
  have each (d d' : Nat) (h : SameCuts (cuts qs) d d') : SameCuts q.boundaries d d' := by
    intro t selected
    exact h t (List.mem_flatMap.mpr ⟨q,present,selected⟩)
  rw [q.readRun_congr left right left' right' (each _ _ sameLeft) (each _ _ sameRight)]

private theorem residue_eq_distance (p : Nat) (a b : Int) : residue p a = residue p b ↔
    (b-a)%((p+1 : Nat) : Int) = 0 := by
  constructor
  · intro same
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    rw [← residue_value,← residue_value,same]
  · intro same
    have rem := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr same
    apply Fin.ext
    apply Int.ofNat.inj
    change ((residue p a).val : Int) = ((residue p b).val : Int)
    rw [residue_value,residue_value,rem]

/-- One pair of nearest holes spans at most one period. -/
theorem runSum (row : Row p) (x : Int) (l r : Fin (p+1)) (lp : 0 < l.val) (rp : 0 < r.val)
    (fit : (Branch.run l r lp rp).Matches row x) : l.val+r.val ≤ p+1 := by
  obtain ⟨atLeft,_,within⟩ := fit
  apply Nat.le_of_not_gt
  intro large
  let z := x-(l.val : Int)+(p+1 : Nat)
  have same : residue p (x-(l.val : Int)) = residue p z := by
    apply (residue_eq_distance _ _ _).mpr
    have shift : z-(x-(l.val : Int)) = (p+1 : Nat) := by dsimp [z]; omega
    rw [shift,Int.emod_self]
  have yes := within z (by dsimp [z]; omega) (by dsimp [z]; omega)
  rw [← same,atLeft] at yes
  contradiction

private def makeRun (p l r : Nat) : Option (Branch p) :=
  if fits : 0 < l ∧ 0 < r ∧ l+r ≤ p+1 then
    some (.run ⟨l,by omega⟩ ⟨r,by omega⟩ fits.1 fits.2.1)
  else none

private def agrees (qs : List Query) (branch : Branch p) : Bool :=
  qs.all fun q => q.branchRead branch == q.live

def Fits (qs : List Query) (row : Row p) (x : Int) : Prop := ∀ q ∈ qs, q.read row x = q.live

private theorem agrees_exact (qs : List Query) (branch : Branch p) (row : Row p) (x : Int)
    (matched : branch.Matches row x) : agrees qs branch = true ↔ Fits qs row x := by
  simp only [agrees,Fits,List.all_eq_true,beq_iff_eq]
  exact forall_congr' fun q => forall_congr' fun _ => by rw [q.branchRead_exact branch row x matched]

private def singleBranches (p : Nat) (qs : List Query) : List (Branch p) :=
  (singleCuts (p+1) qs).filterMap fun l => makeRun p l (p+1-l)

private def pairBranches (p : Nat) (qs : List Query) : List (Branch p) :=
  let endpoints := 1 :: cuts qs
  endpoints.flatMap fun l => endpoints.filterMap (makeRun p l)

private def cheapBranches (p : Nat) (qs : List Query) : List (Branch p) :=
  .uniform :: .hole :: singleBranches p qs

private def branches (p : Nat) (qs : List Query) : List (Branch p) :=
  cheapBranches p qs ++ pairBranches p qs

private theorem singleBranches_complete (qs : List Query) (l r : Fin (p+1))
    (lp : 0 < l.val) (rp : 0 < r.val) (sum : l.val+r.val = p+1)
    (valid : agrees qs (.run l r lp rp) = true) :
    ∃ branch ∈ singleBranches p qs, agrees qs branch = true := by
  let source := singleCuts (p+1) qs
  let a := FrontInverse.maxBelow l.val source
  let b := p+1-a
  obtain ⟨bound,member,maximal⟩ := FrontInverse.maxBelow_spec l.val source
  have posA : 0 < a := maximal 1 List.mem_cons_self lp
  have posB : 0 < b := by have lt := l.isLt; dsimp [b]; omega
  have fits : 0 < a ∧ 0 < b ∧ a+b ≤ p+1 := ⟨posA,posB,by dsimp [b]; omega⟩
  let picked : Branch p := .run ⟨a,by omega⟩ ⟨b,by omega⟩ posA posB
  have chosen : makeRun p a b = some picked := by simp [makeRun,fits,picked]
  refine ⟨picked,List.mem_filterMap.mpr ⟨a,member.resolve_left (Nat.ne_of_gt posA),chosen⟩,?_⟩
  have left : SameCuts (cuts qs) l.val a :=
    project_cuts source _ _ (fun t mem => List.mem_cons_of_mem _ (List.mem_append_left _ mem))
  have right : SameCuts (cuts qs) r.val b := by
    have eq : r.val = p+1-l.val := by omega
    rw [eq]
    exact project_reflected (p+1) qs l.val l.isLt
  change (qs.all fun q => q.readRun a b == q.live) = true
  rw [← sameRun qs l.val r.val a b left right]
  exact valid

private theorem branches_complete (p : Nat) (qs : List Query) (row : Row p) (x : Int) (fit : Fits qs row x) :
    ∃ branch ∈ branches p qs, agrees qs branch = true := by
  obtain ⟨branch,matched⟩ := Branch.exists_matches row x
  have valid := (agrees_exact qs branch row x matched).mpr fit
  cases branch with
  | uniform => exact ⟨.uniform,List.mem_cons_self,valid⟩
  | hole => exact ⟨.hole,List.mem_cons_of_mem _ List.mem_cons_self,valid⟩
  | run l r lp rp =>
    let source := 1 :: cuts qs
    let a := FrontInverse.maxBelow l.val source
    let b := FrontInverse.maxBelow r.val source
    have sum := runSum row x l r lp rp matched
    obtain ⟨boundA,memberA,maxA⟩ := FrontInverse.maxBelow_spec l.val source
    obtain ⟨boundB,memberB,maxB⟩ := FrontInverse.maxBelow_spec r.val source
    have posA : 0 < a := maxA 1 List.mem_cons_self lp
    have posB : 0 < b := maxB 1 List.mem_cons_self rp
    have memberA' : a ∈ source := memberA.resolve_left (Nat.ne_of_gt posA)
    have memberB' : b ∈ source := memberB.resolve_left (Nat.ne_of_gt posB)
    have fits : 0 < a ∧ 0 < b ∧ a+b ≤ p+1 := ⟨posA,posB,Nat.le_trans (Nat.add_le_add boundA boundB) sum⟩
    let picked : Branch p := .run ⟨a,by omega⟩ ⟨b,by omega⟩ posA posB
    have chosen : makeRun p a b = some picked := by simp [makeRun,fits,picked]
    refine ⟨picked,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_)),?_⟩
    · exact List.mem_flatMap.mpr ⟨a,memberA',List.mem_filterMap.mpr ⟨b,memberB',chosen⟩⟩
    · change (qs.all fun q => q.readRun a b == q.live) = true
      rw [← sameRun qs l.val r.val a b (project_cuts _ _ _ (fun t mem => List.mem_cons_of_mem _ mem))
        (project_cuts _ _ _ (fun t mem => List.mem_cons_of_mem _ mem))]
      exact valid

private def holes (p : Nat) (x : Int) : Branch p → List (Fin (p+1))
  | .uniform => []
  | .hole => [residue p x]
  | .run l r _ _ => if l.val+r.val = p+1 then [residue p (x-l.val)]
    else [residue p (x-l.val),residue p (x+r.val)]

private def Valid : Branch p → Prop
  | .uniform | .hole => True
  | .run l r _ _ => l.val+r.val ≤ p+1

private def intervalBranch (p : Nat) (qs : List Query) (small : Nat) : Option (Branch p) :=
  let feasible := restrictDistances small ⟨small,p+2-small⟩ qs
  if feasible.lower < feasible.upper then makeRun p small feasible.lower else none

private theorem intervalBranch_sound (p : Nat) (qs : List Query) (small : Nat) {branch : Branch p}
    (found : intervalBranch p qs small = some branch) : Valid branch ∧ agrees qs branch = true := by
  let start : DistanceInterval := ⟨small,p+2-small⟩
  let feasible := restrictDistances small start qs
  change (if feasible.lower < feasible.upper then makeRun p small feasible.lower else none) = some branch at found
  split at found
  · rename_i nonempty
    have member : feasible.Contains feasible.lower := ⟨Nat.le_refl _,nonempty⟩
    have ordered := (restrictDistances_subset small feasible.lower start qs member).1
    have reads := ((restrictDistances_exact small feasible.lower ordered start qs).mp member).2
    unfold makeRun at found
    split at found
    · rename_i fit
      cases Option.some.inj found
      exact ⟨fit.2.2,reads⟩
    · contradiction
  · contradiction

private theorem intervalBranch_complete (p : Nat) (qs : List Query) (small large : Nat)
    (pos : 0 < small) (ordered : small ≤ large) (sum : small+large ≤ p+1)
    (reads : (qs.all fun q => q.readRun small large == q.live) = true) :
    ∃ branch, intervalBranch p qs small = some branch := by
  let start : DistanceInterval := ⟨small,p+2-small⟩
  let feasible := restrictDistances small start qs
  have allowed : start.Contains large := ⟨ordered,by dsimp [start]; omega⟩
  have member : feasible.Contains large := (restrictDistances_exact small large ordered start qs).mpr ⟨allowed,reads⟩
  have nonempty : feasible.lower < feasible.upper := Nat.lt_of_le_of_lt member.1 member.2
  have ⟨ordered',maximum⟩ := restrictDistances_subset small feasible.lower start qs ⟨Nat.le_refl _,nonempty⟩
  change small ≤ feasible.lower at ordered'
  change feasible.lower < p+2-small at maximum
  have fit : 0 < small ∧ 0 < feasible.lower ∧ small+feasible.lower ≤ p+1 := ⟨pos,by omega,by omega⟩
  refine ⟨.run ⟨small,by omega⟩ ⟨feasible.lower,by omega⟩ fit.1 fit.2.1,?_⟩
  change (if feasible.lower < feasible.upper then makeRun p small feasible.lower else none) = _
  simp [nonempty,makeRun,fit]

private def intervalBranches (p : Nat) (qs : List Query) : List (Branch p) :=
  (1 :: cuts qs).filterMap (intervalBranch p qs)

private theorem intervalBranches_run (p : Nat) (qs : List Query) (small large : Nat)
    (pos : 0 < small) (ordered : small ≤ large) (sum : small+large ≤ p+1)
    (reads : (qs.all fun q => q.readRun small large == q.live) = true) :
    ∃ b ∈ intervalBranches p qs, agrees qs b = true := by
  let endpoints := 1 :: cuts qs
  let picked := FrontInverse.maxBelow small endpoints
  obtain ⟨below,listed,maximal⟩ := FrontInverse.maxBelow_spec small endpoints
  have positive : 0 < picked := maximal 1 List.mem_cons_self pos
  have kept := sameRun qs small large picked large
    (project_cuts _ _ _ (fun t present => List.mem_cons_of_mem _ present)) (fun _ _ => Iff.rfl)
  obtain ⟨branch,chosen⟩ := intervalBranch_complete p qs picked large positive (Nat.le_trans below ordered)
    (by omega) (kept ▸ reads)
  exact ⟨branch,List.mem_filterMap.mpr ⟨picked,listed.resolve_left (Nat.ne_of_gt positive),chosen⟩,
    (intervalBranch_sound p qs picked chosen).2⟩

private theorem intervalBranches_complete (p : Nat) (qs : List Query) (row : Row p) (x : Int)
    (fit : Fits qs row x) : ∃ b ∈ cheapBranches p qs ++ intervalBranches p qs, agrees qs b = true := by
  obtain ⟨branch,matched⟩ := Branch.exists_matches row x
  have valid := (agrees_exact qs branch row x matched).mpr fit
  cases branch with
  | uniform => exact ⟨.uniform,List.mem_cons_self,valid⟩
  | hole => exact ⟨.hole,List.mem_cons_of_mem _ List.mem_cons_self,valid⟩
  | run l r lp rp =>
    have sum := runSum row x l r lp rp matched
    have ordered : l.val ≤ r.val ∨ r.val ≤ l.val := Nat.le_total _ _
    have existsOne : ∃ b ∈ intervalBranches p qs, agrees qs b = true := by
      rcases ordered with increasing | decreasing
      · exact intervalBranches_run p qs l.val r.val lp increasing sum valid
      · have backward : (qs.all fun q => q.readRun r.val l.val == q.live) = true := by
          have same : (fun q : Query => q.readRun r.val l.val == q.live) =
              (fun q : Query => q.readRun l.val r.val == q.live) := by
            funext q
            rw [q.readRun_swap r.val l.val]
          rw [same]
          exact valid
        exact intervalBranches_run p qs r.val l.val rp decreasing (by omega) backward
    obtain ⟨b,present,yes⟩ := existsOne
    exact ⟨b,List.mem_append_right _ present,yes⟩

private theorem endpoints_eq (x : Int) (l r : Fin (p+1)) (lp : 0 < l.val) (rp : 0 < r.val)
    (fit : l.val+r.val ≤ p+1) :
    residue p (x-(l.val : Int)) = residue p (x+(r.val : Int)) ↔ l.val+r.val = p+1 := by
  rw [residue_eq_distance]
  have gap : x+(r.val : Int)-(x-(l.val : Int)) = (l.val+r.val : Nat) := by omega
  rw [gap]
  by_cases wide : l.val+r.val = p+1
  · simp [wide,Int.emod_self]
  · have rem : ((l.val+r.val : Nat) : Int) % (p+1 : Nat) = (l.val+r.val : Nat) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [rem]
    exact iff_of_false (by omega) wide

private theorem holes_matches (x : Int) (branch : Branch p) (fit : Valid branch) :
    branch.Matches (SparseRow.ofZeros p (holes p x branch)).alive x := by
  have live (i : Fin (p+1)) := SparseRow.ofZeros_alive p (holes p x branch) i
  have dead (i : Fin (p+1)) (found : i ∈ holes p x branch) :
      (SparseRow.ofZeros p (holes p x branch)).alive i = false :=
    Bool.eq_false_iff.mpr fun yes => ((live i).mp yes) found
  cases branch with
  | uniform => intro i; exact (live i).mpr (by simp [holes])
  | hole => exact dead _ (by simp [holes])
  | run l r lp rp =>
    let a := x-(l.val : Int)
    let b := x+(r.val : Int)
    change l.val+r.val ≤ p+1 at fit
    have separated : residue p a = residue p b ↔ l.val+r.val = p+1 := endpoints_eq x l r lp rp fit
    have belongs (i : Fin (p+1)) : i ∈ holes p x (.run l r lp rp) ↔ i = residue p a ∨ i = residue p b := by
      by_cases wide : l.val+r.val = p+1
      · have equal := separated.mpr wide
        simp only [holes,if_pos wide,List.mem_singleton]
        change i = residue p a ↔ i = residue p a ∨ i = residue p b
        rw [← equal,or_self]
      · simp [holes,wide,a,b]
    refine ⟨dead _ ((belongs _).mpr (.inl rfl)),dead _ ((belongs _).mpr (.inr rfl)),?_⟩
    intro z nearLeft nearRight
    apply (live _).mpr
    intro used
    rcases (belongs _).mp used with left | right
    · have rem := (residue_eq_distance p a z).mp left.symm
      rw [Int.emod_eq_of_lt (by dsimp [a]; omega) (by dsimp [a,b] at *; omega)] at rem
      dsimp [a] at rem
      omega
    · have rem := (residue_eq_distance p z b).mp right
      rw [Int.emod_eq_of_lt (by dsimp [b]; omega) (by dsimp [a,b] at *; omega)] at rem
      dsimp [b] at rem
      omega

private theorem makeRun_valid (p l r : Nat) (branch : Branch p) (found : makeRun p l r = some branch) : Valid branch := by
  unfold makeRun at found
  split at found
  · rename_i fits
    cases Option.some.inj found
    exact fits.2.2
  · contradiction

private theorem branches_valid (p : Nat) (qs : List Query) (branch : Branch p) (found : branch ∈ branches p qs) :
    Valid branch := by
  simp only [branches,cheapBranches,List.mem_cons,List.mem_append] at found
  rcases found with (rfl | rfl | single) | pair
  · trivial
  · trivial
  · obtain ⟨l,_,hit⟩ := List.mem_filterMap.mp single
    exact makeRun_valid _ l _ branch hit
  · obtain ⟨l,_,each⟩ := List.mem_flatMap.mp pair
    obtain ⟨r,_,hit⟩ := List.mem_filterMap.mp each
    exact makeRun_valid _ l r branch hit

private def chooseCheap (p : Nat) (qs : List Query) : Option (Branch p) :=
  bif agrees qs (.uniform : Branch p) then some .uniform
  else bif agrees qs (.hole : Branch p) then some .hole
  else (singleCuts (p+1) qs).findSome? fun l => (makeRun p l (p+1-l)).filter (agrees qs)

private def choose (p : Nat) (qs : List Query) : Option (Branch p) :=
  match chooseCheap p qs with
  | some branch => some branch
  | none =>
    let endpoints := 1 :: cuts qs
    endpoints.findSome? fun l => endpoints.findSome? fun r => (makeRun p l r).filter (agrees qs)

private def chooseInterval (p : Nat) (qs : List Query) : Option (Branch p) :=
  match chooseCheap p qs with
  | some branch => some branch
  | none => (1 :: cuts qs).findSome? (intervalBranch p qs)

private theorem find_filterMap (xs : List α) (toBranch : α → Option β) (keep : β → Bool) :
    (xs.filterMap toBranch).find? keep = xs.findSome? fun a => (toBranch a).filter keep := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hit : toBranch x with
    | none => simp [List.filterMap_cons,hit,List.findSome?_cons,ih]
    | some b => cases flag : keep b <;>
        simp [List.filterMap_cons,hit,List.findSome?_cons,List.find?_cons,Option.filter_some,flag,ih]

private theorem chooseCheap_exact (p : Nat) (qs : List Query) :
    chooseCheap p qs = (cheapBranches p qs).find? (agrees qs) := by
  simp only [chooseCheap,cheapBranches,singleBranches,List.find?_cons,find_filterMap]
  cases agrees qs (.uniform : Branch p) <;> cases agrees qs (.hole : Branch p) <;> rfl

private theorem choose_exact (p : Nat) (qs : List Query) : choose p qs = (branches p qs).find? (agrees qs) := by
  simp only [choose,chooseCheap_exact,branches,pairBranches,List.find?_append,List.find?_flatMap,find_filterMap]
  cases (cheapBranches p qs).find? (agrees qs) <;> rfl

private theorem intervalFilter (p : Nat) (qs : List Query) (small : Nat) :
    (intervalBranch p qs small).filter (agrees qs) = intervalBranch p qs small := by
  cases hit : intervalBranch p qs small with
  | none => rfl
  | some b => simp [Option.filter_some,(intervalBranch_sound p qs small hit).2]

private theorem chooseInterval_exact (p : Nat) (qs : List Query) :
    chooseInterval p qs = (cheapBranches p qs ++ intervalBranches p qs).find? (agrees qs) := by
  simp only [chooseInterval,chooseCheap_exact,intervalBranches,List.find?_append,find_filterMap,intervalFilter]
  cases (cheapBranches p qs).find? (agrees qs) <;> rfl

private theorem holes_le_two (x : Int) (branch : Branch p) : (holes p x branch).length ≤ 2 := by
  cases branch with
  | uniform => simp [holes]
  | hole => simp [holes]
  | run l r lp rp => by_cases he : l.val+r.val = p+1 <;> simp [holes,he]

private theorem singleBranches_one (x : Int) (qs : List Query) {branch : Branch p}
    (present : branch ∈ singleBranches p qs) : (holes p x branch).length = 1 := by
  obtain ⟨l,_,hit⟩ := List.mem_filterMap.mp present
  unfold makeRun at hit
  split at hit
  · rename_i valid
    cases Option.some.inj hit
    have equal : l+(p+1-l) = p+1 := by omega
    simp [holes,equal]
  · contradiction

private theorem holes_lower (row : Row p) (x : Int) (branch : Branch p) (matched : branch.Matches row x) :
    (holes p x branch).length ≤ FrontInverse.zeroCount row := by
  have contains (i : Fin (p+1)) (dead : row i = false) :
      i ∈ (List.finRange (p+1)).filter (fun i => !row i) := by
    exact List.mem_filter.mpr ⟨mem_finRange i,by simp [dead]⟩
  cases branch with
  | uniform => simp [holes]
  | hole =>
    apply nodup_length_of_subset _ _ (by simp [holes])
    intro i listed
    simp only [holes,List.mem_singleton] at listed
    exact contains i (listed ▸ matched)
  | run l r lp rp =>
    have bound := runSum row x l r lp rp matched
    obtain ⟨left,right,_⟩ := matched
    by_cases same : l.val+r.val = p+1
    · apply nodup_length_of_subset _ _ (by simp [holes,same])
      intro i listed
      simp only [holes,if_pos same,List.mem_singleton] at listed
      exact contains i (listed ▸ left)
    · have distinct : residue p (x-(l.val : Int)) ≠ residue p (x+(r.val : Int)) :=
        fun equal => same ((endpoints_eq x l r lp rp bound).mp equal)
      apply nodup_length_of_subset _ _ (by simp [holes,same,distinct])
      intro i listed
      simp only [holes,if_neg same,List.mem_cons,List.not_mem_nil,or_false] at listed
      rcases listed with rfl | rfl
      · exact contains _ left
      · exact contains _ right

private theorem zeroCount_le_holes (p : Nat) (points : List (Fin (p+1))) :
    FrontInverse.zeroCount (SparseRow.ofZeros p points).alive ≤ points.length := by
  apply nodup_length_of_subset _ _ ((finRange_distinct _).filter _)
  intro i listed
  have dead := (List.mem_filter.mp listed).2
  apply Classical.byContradiction
  intro absent
  simp [(SparseRow.ofZeros_alive _ _ _).mpr absent] at dead

private theorem preferred_le_one (x : Int) (qs : List Query) {picked : Branch p} {fallback : List (Branch p)}
    (found : (cheapBranches p qs ++ fallback).find? (agrees qs) = some picked)
    (eligible : agrees qs (.hole : Branch p) = true ∨ ∃ b ∈ singleBranches p qs, agrees qs b = true) :
    (holes p x picked).length ≤ 1 := by
  let cheap := cheapBranches p qs
  have witness : ∃ b ∈ cheap, agrees qs b = true := by
    rcases eligible with center | ⟨b,present,hit⟩
    · exact ⟨.hole,by simp [cheap,cheapBranches],center⟩
    · exact ⟨b,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ present),hit⟩
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr witness)
  change (cheap ++ fallback).find? (agrees qs) = some picked at found
  rw [List.find?_append,hit] at found
  have eq : b = picked := Option.some.inj found
  subst picked
  have present := List.mem_of_find?_eq_some hit
  simp only [cheap,cheapBranches,List.mem_cons] at present
  rcases present with rfl | rfl | present
  · simp [holes]
  · simp [holes]
  · simp [singleBranches_one x qs present]

private theorem preferred_optimal (x : Int) (qs : List Query) {picked : Branch p} {fallback : List (Branch p)}
    (found : (cheapBranches p qs ++ fallback).find? (agrees qs) = some picked) (row : Row p) (fit : Fits qs row x) :
    (holes p x picked).length ≤ FrontInverse.zeroCount row := by
  obtain ⟨branch,matched⟩ := Branch.exists_matches row x
  have lower := holes_lower row x branch matched
  have valid := (agrees_exact qs branch row x matched).mpr fit
  cases branch with
  | uniform =>
    change (Branch.uniform :: Branch.hole :: (singleBranches p qs ++ fallback)).find? (agrees qs) = _ at found
    rw [List.find?_cons_of_pos valid] at found
    cases Option.some.inj found
    simp [holes]
  | hole =>
    exact Nat.le_trans (preferred_le_one x qs found (.inl valid)) lower
  | run l r lp rp =>
    by_cases same : l.val+r.val = p+1
    · have short := preferred_le_one x qs found (.inr (singleBranches_complete qs l r lp rp same valid))
      exact Nat.le_trans short (by simpa [holes,same] using lower)
    · exact Nat.le_trans (holes_le_two x picked) (by simpa [holes,same] using lower)

/-- Jointly solve front and trail readings at one column using endpoint representatives. -/
def compile (p : Nat) (origin x : Int) (qs : List Query) : Option (FrontProgram p) :=
  (choose p qs).map fun branch => ⟨SparseRow.ofZeros p (holes p x branch),origin,0⟩

theorem compile_sound {origin x : Int} {qs : List Query} {program : FrontProgram p}
    (found : compile p origin x qs = some program) :
    program.origin = origin ∧ program.time = 0 ∧ Fits qs program.row.alive x := by
  rw [compile,choose_exact] at found
  obtain ⟨branch,picked,rfl⟩ := Option.map_eq_some'.mp found
  have occurs := List.mem_of_find?_eq_some picked
  have fit := holes_matches x branch (branches_valid p qs branch occurs)
  exact ⟨rfl,rfl,(agrees_exact qs branch _ x fit).mp (List.find?_some (p := agrees qs) picked)⟩

theorem compile_complete (p : Nat) (origin x : Int) (qs : List Query) :
    (compile p origin x qs).isSome = true ↔ ∃ row : Row p, Fits qs row x := by
  constructor
  · intro someProgram
    obtain ⟨program,found⟩ := Option.isSome_iff_exists.mp someProgram
    exact ⟨_,(compile_sound found).2.2⟩
  · rintro ⟨row,fit⟩
    have witness := branches_complete p qs row x fit
    simp only [compile,choose_exact,Option.isSome_map']
    exact List.find?_isSome.mpr witness

/-- The compiled seed uses the fewest dead residues among fitting rows of the prescribed period. -/
theorem compile_optimal {origin x : Int} {qs : List Query} {program : FrontProgram p}
    (found : compile p origin x qs = some program) (row : Row p) (fit : Fits qs row x) :
    FrontInverse.zeroCount program.row.alive ≤ FrontInverse.zeroCount row := by
  rw [compile,choose_exact] at found
  obtain ⟨branch,picked,rfl⟩ := Option.map_eq_some'.mp found
  exact Nat.le_trans (zeroCount_le_holes p _) (preferred_optimal x qs picked row fit)

theorem compile_at_most_two {origin x : Int} {qs : List Query} {program : FrontProgram p}
    (found : compile p origin x qs = some program) : FrontInverse.zeroCount program.row.alive ≤ 2 := by
  obtain ⟨branch,_,rfl⟩ := Option.map_eq_some'.mp found
  exact Nat.le_trans (zeroCount_le_holes p _) (holes_le_two x branch)

theorem compile_physical (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {origin x : Int} {qs : List Query} {program : FrontProgram p} (found : compile p origin x qs = some program) :
    ∀ q ∈ qs, evolve rule q.age program.initial (q.site origin x) = q.live := by
  obtain ⟨start,_,fit⟩ := compile_sound found
  intro q present
  rw [FrontProgram.initial,start,← q.read_physical program.row.alive x origin rule supported]
  exact fit q present

theorem compile_replay (high : Bool) {origin x : Int} {qs : List Query} {program : FrontProgram p}
    (found : compile p origin x qs = some program) :
    ∀ q ∈ qs, (program.advance q.age).read high (q.site origin x) = q.live := by
  intro q present
  have support : planarRule high = life ∨ planarRule high = highLife := by cases high <;> simp [planarRule]
  rw [FrontProgram.read_exact]
  simpa [FrontProgram.advance,(compile_sound found).2.1,FrontProgram.initial] using
    compile_physical (planarRule high) support found q present

theorem compile_replayInitial {origin x : Int} {qs : List Query} {program : FrontProgram p}
    (found : compile p origin x qs = some program) : replayInitial program x qs = qs.map Query.live := by
  rw [replayInitial_exact program x qs life (.inl rfl)]
  apply List.map_congr_left
  intro q present
  rw [(compile_sound found).1]
  exact compile_physical life (.inl rfl) found q present

/-- Try one interval intersection per candidate smaller distance when two holes are needed. -/
def compileInterval (p : Nat) (origin x : Int) (qs : List Query) : Option (FrontProgram p) :=
  (chooseInterval p qs).map fun branch => ⟨SparseRow.ofZeros p (holes p x branch),origin,0⟩

theorem compileInterval_sound {origin x : Int} {qs : List Query} {program : FrontProgram p}
    (found : compileInterval p origin x qs = some program) :
    program.origin = origin ∧ program.time = 0 ∧ Fits qs program.row.alive x := by
  rw [compileInterval,chooseInterval_exact] at found
  obtain ⟨branch,picked,rfl⟩ := Option.map_eq_some'.mp found
  have occurs := List.mem_of_find?_eq_some picked
  have valid : Valid branch := by
    rcases List.mem_append.mp occurs with cheap | fromInterval
    · exact branches_valid p qs branch (List.mem_append_left _ cheap)
    · obtain ⟨small,_,hit⟩ := List.mem_filterMap.mp fromInterval
      exact (intervalBranch_sound p qs small hit).1
  have fit := holes_matches x branch valid
  exact ⟨rfl,rfl,(agrees_exact qs branch _ x fit).mp (List.find?_some picked)⟩

theorem compileInterval_complete (p : Nat) (origin x : Int) (qs : List Query) :
    (compileInterval p origin x qs).isSome = true ↔ ∃ row : Row p, Fits qs row x := by
  constructor
  · intro success
    obtain ⟨program,found⟩ := Option.isSome_iff_exists.mp success
    exact ⟨_,(compileInterval_sound found).2.2⟩
  · rintro ⟨row,fit⟩
    simp only [compileInterval,chooseInterval_exact,Option.isSome_map']
    exact List.find?_isSome.mpr (intervalBranches_complete p qs row x fit)

theorem compileInterval_optimal {origin x : Int} {qs : List Query} {program : FrontProgram p}
    (found : compileInterval p origin x qs = some program) (row : Row p) (fit : Fits qs row x) :
    FrontInverse.zeroCount program.row.alive ≤ FrontInverse.zeroCount row := by
  rw [compileInterval,chooseInterval_exact] at found
  obtain ⟨branch,picked,rfl⟩ := Option.map_eq_some'.mp found
  exact Nat.le_trans (zeroCount_le_holes p _) (preferred_optimal x qs picked row fit)

theorem compileInterval_same_minimum (p : Nat) (origin x : Int) (qs : List Query) :
    (compileInterval p origin x qs).map (fun program => FrontInverse.zeroCount program.row.alive) =
      (compile p origin x qs).map (fun program => FrontInverse.zeroCount program.row.alive) := by
  cases old : compile p origin x qs with
  | none =>
    cases new : compileInterval p origin x qs with
    | none => rfl
    | some q =>
      have existsOld := (compile_complete p origin x qs).mpr ⟨_,(compileInterval_sound new).2.2⟩
      simp [old] at existsOld
  | some program =>
    have fit := (compile_sound old).2.2
    have existsNew := (compileInterval_complete p origin x qs).mpr ⟨_,fit⟩
    obtain ⟨q,new⟩ := Option.isSome_iff_exists.mp existsNew
    rw [new]
    exact congrArg some (Nat.le_antisymm (compileInterval_optimal new _ fit)
      (compile_optimal old _ (compileInterval_sound new).2.2))

theorem compileInterval_at_most_two {origin x : Int} {qs : List Query} {program : FrontProgram p}
    (found : compileInterval p origin x qs = some program) : FrontInverse.zeroCount program.row.alive ≤ 2 := by
  obtain ⟨branch,_,rfl⟩ := Option.map_eq_some'.mp found
  exact Nat.le_trans (zeroCount_le_holes p _) (holes_le_two x branch)

theorem compileInterval_replayInitial {origin x : Int} {qs : List Query} {program : FrontProgram p}
    (found : compileInterval p origin x qs = some program) : replayInitial program x qs = qs.map Query.live := by
  unfold replayInitial
  apply List.map_congr_left
  intro q present
  rw [q.branchRead_exact _ _ _ (Branch.ofSparse program.row x).property]
  exact (compileInterval_sound found).2.2 q present

theorem compileInterval_physical (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {origin x : Int} {qs : List Query} {program : FrontProgram p}
    (found : compileInterval p origin x qs = some program) :
    ∀ q ∈ qs, evolve rule q.age program.initial (q.site origin x) = q.live := by
  obtain ⟨start,_,fit⟩ := compileInterval_sound found
  intro q present
  rw [FrontProgram.initial,start,← q.read_physical program.row.alive x origin rule supported]
  exact fit q present

end CVLab.PeriodicColumns.TrailDistance

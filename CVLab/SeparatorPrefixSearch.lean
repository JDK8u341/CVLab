import CVLab.SeparatorTree
import Std.Data.TreeMap.Lemmas
import Std.Data.TreeSet.Lemmas

namespace CVLab.SeparatorTree

open Std

private def leavesInto (tail : List (LocalClause Point)) : SeparatorTree Point → List (LocalClause Point)
  | .leaf q => q :: tail
  | .join lo hi => leavesInto (leavesInto tail hi) lo

def localClauses (tree : SeparatorTree Point) : List (LocalClause Point) :=
  leavesInto [] tree

theorem localClauses_join (left right : SeparatorTree Point) :
    (left.join right).localClauses = left.localClauses ++ right.localClauses := by
  have append (tree : SeparatorTree Point) (rest more : List (LocalClause Point)) :
      leavesInto (rest ++ more) tree = leavesInto rest tree ++ more := by
    induction tree generalizing rest with
    | leaf clause => rfl
    | join lo hi ihLo ihHi => simp only [leavesInto,ihHi,ihLo]
  exact append left [] right.localClauses

private theorem accepts_leaves (tree : SeparatorTree Point) (tail : List (LocalClause Point)) (row : Config) :
    (∀ q ∈ leavesInto tail tree, q.accepts row = true) ↔
      tree.accepts row = true ∧ ∀ q ∈ tail, q.accepts row = true := by
  induction tree generalizing tail with
  | leaf q => simp [leavesInto,accepts]
  | join lo hi ihLo ihHi =>
    simp only [leavesInto,ihLo,ihHi,accepts,Bool.and_eq_true]
    exact and_assoc.symm

private def lastWrites : List Point → Nat → TreeMap Point Nat
  | [], _ => ∅
  | point::rest, start =>
    let tail := lastWrites rest (start+1)
    tail.insert point (max (start+1) (tail[point]?.getD 0))

private theorem lastWrites_ge (schedule : List Point) (start i : Nat) (point : Point)
    (atSite : schedule[i]? = some point) :
    start+i+1 ≤ ((lastWrites schedule start)[point]?).getD 0 := by
  induction schedule generalizing start i with
  | nil => simp at atSite
  | cons selected rest ih =>
    rw [lastWrites,TreeMap.getElem?_insert]
    cases i with
    | zero =>
      have same : selected = point := by simpa using atSite
      subst selected
      simpa using Nat.le_max_left (start+1) ((lastWrites rest (start+1))[point]?.getD 0)
    | succ i =>
      have later := ih (start+1) i (by simpa using atSite)
      have ordered : start+(i+1)+1 ≤ (lastWrites rest (start+1))[point]?.getD 0 := by omega
      by_cases same : selected = point
      · subst selected
        simp only [compare_self,if_true,Option.getD_some]
        exact Nat.le_trans ordered (Nat.le_max_right ..)
      · have different : compare selected point ≠ .eq := fun eq => same (compare_eq_iff_eq.mp eq)
        simpa only [different,if_neg] using ordered

private theorem lastWrites_le (schedule : List Point) (start depth : Nat) (point : Point)
    (before : ∀ i, schedule[i]? = some point → start+i+1 ≤ depth) :
    ((lastWrites schedule start)[point]?).getD 0 ≤ depth := by
  induction schedule generalizing start with
  | nil => simp [lastWrites]
  | cons selected rest ih =>
    have tail := ih (start+1) fun i hit => by
      have bound := before (i+1) (by simpa using hit)
      omega
    rw [lastWrites,TreeMap.getElem?_insert]
    by_cases same : selected = point
    · subst selected
      have head := before 0 rfl
      simp only [compare_self,if_true,Option.getD_some]
      exact Nat.max_le.mpr ⟨by simpa using head,tail⟩
    · have different : compare selected point ≠ .eq := fun eq => same (compare_eq_iff_eq.mp eq)
      simpa only [different,if_neg] using tail

private def readyAt (last : TreeMap Point Nat) (q : LocalClause Point) : Nat :=
  q.sites.foldl (fun time p => max time ((last[p]?).getD 0)) 0

private theorem readyAt_ge (last : TreeMap Point Nat) (q : LocalClause Point) {p : Point} (found : p ∈ q.sites) :
    ((last[p]?).getD 0) ≤ readyAt last q := by
  unfold readyAt
  have bounds (sites : List Point) (init : Nat) :
      init ≤ sites.foldl (fun time p => max time ((last[p]?).getD 0)) init ∧
      ∀ p ∈ sites, ((last[p]?).getD 0) ≤ sites.foldl (fun time p => max time ((last[p]?).getD 0)) init := by
    induction sites generalizing init with
    | nil => simp
    | cons first rest ih =>
      let next := max init ((last[first]?).getD 0)
      obtain ⟨keeps,needs⟩ := ih next
      refine ⟨Nat.le_trans (Nat.le_max_left ..) keeps,?_⟩
      intro site listed
      rcases List.mem_cons.mp listed with rfl | later
      · exact Nat.le_trans (Nat.le_max_right ..) keeps
      · exact needs site later
  exact (bounds q.sites 0).2 p found

private theorem readyAt_le (last : TreeMap Point Nat) (q : LocalClause Point) (depth : Nat)
    (before : ∀ p ∈ q.sites, ((last[p]?).getD 0) ≤ depth) : readyAt last q ≤ depth := by
  have bound (sites : List Point) (init : Nat) (init_le : init ≤ depth)
      (all : ∀ p ∈ sites, ((last[p]?).getD 0) ≤ depth) :
      sites.foldl (fun time p => max time ((last[p]?).getD 0)) init ≤ depth := by
    induction sites generalizing init with
    | nil => exact init_le
    | cons first rest ih =>
      apply ih _ (Nat.max_le.mpr ⟨init_le,all first List.mem_cons_self⟩)
      exact fun p listed => all p (List.mem_cons_of_mem _ listed)
  exact bound q.sites 0 (Nat.zero_le _) before

private theorem ready_iff (schedule : List Point) (q : LocalClause Point) (depth : Nat) :
    readyAt (lastWrites schedule 0) q ≤ depth ↔ ∀ p ∈ q.sites, p ∉ schedule.drop depth := by
  constructor
  · intro bound p used later
    obtain ⟨i,atSite⟩ := List.mem_iff_getElem?.mp later
    rw [List.getElem?_drop] at atSite
    have finish := lastWrites_ge schedule 0 _ p atSite
    have need := readyAt_ge (lastWrites schedule 0) q used
    omega
  · intro ready
    apply readyAt_le
    intro p used
    apply lastWrites_le
    intro i hit
    apply Decidable.byContradiction
    intro tooLate
    have exact : depth+(i-depth) = i := by omega
    have present : (schedule.drop depth)[i-depth]? = some p := by rw [List.getElem?_drop,exact,hit]
    exact ready p used (List.mem_of_getElem? present)

private abbrev Buckets := TreeMap Nat (List (LocalClause Point))

private def atDepth (buckets : Buckets) (depth : Nat) : List (LocalClause Point) :=
  (buckets[depth]?).getD []

private def extendBucket (buckets : Buckets) (depth : Nat) (qs : List (LocalClause Point)) : Buckets :=
  buckets.insert depth (atDepth buckets depth ++ qs)

private theorem atDepth_extendBucket (buckets : Buckets) (selected depth : Nat) (qs : List (LocalClause Point)) :
    atDepth (extendBucket buckets selected qs) depth =
      atDepth buckets depth ++ (if selected = depth then qs else []) := by
  simp only [extendBucket,atDepth,TreeMap.getElem?_insert,compare_eq_iff_eq]
  split <;> simp_all

private def mergeBuckets (left right : Buckets) : Buckets :=
  right.foldl extendBucket left

private theorem atDepth_mergeBuckets (left right : Buckets) (depth : Nat) :
    atDepth (mergeBuckets left right) depth = atDepth left depth ++ atDepth right depth := by
  have flatten (entries : List (Nat × List (LocalClause Point))) (base : Buckets) :
      atDepth (entries.foldl (fun acc entry => extendBucket acc entry.1 entry.2) base) depth =
        atDepth base depth ++ entries.flatMap (fun entry => if entry.1 = depth then entry.2 else []) := by
    induction entries generalizing base with
    | nil => simp
    | cons head tail ih =>
      rw [List.foldl_cons,ih,atDepth_extendBucket,List.flatMap_cons,List.append_assoc]
  have select (entries : List (Nat × List (LocalClause Point)))
      (distinct : entries.Pairwise (fun a b => a.1 ≠ b.1)) :
      entries.flatMap (fun entry => if entry.1 = depth then entry.2 else []) =
        ((entries.find? fun entry => entry.1 == depth).map Prod.snd).getD [] := by
    induction entries with
    | nil => rfl
    | cons head tail ih =>
      obtain ⟨separate,tailDistinct⟩ := List.pairwise_cons.mp distinct
      by_cases same : head.1 = depth
      · have empty : tail.flatMap (fun entry => if entry.1 = depth then entry.2 else []) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro clause member
          obtain ⟨entry,listed,used⟩ := List.mem_flatMap.mp member
          have away : entry.1 ≠ depth := fun eq => separate _ listed (same.trans eq.symm)
          simp [away] at used
        simp [same,empty]
      · have no : (head.1 == depth) = false := Bool.eq_false_iff.mpr fun eq => same (beq_iff_eq.mp eq)
        simpa [same,no] using ih tailDistinct
  have distinct : right.toList.Pairwise (fun a b => a.1 ≠ b.1) :=
    (TreeMap.distinct_keys_toList (t := right)).imp (fun apart eq => apart (compare_eq_iff_eq.mpr eq))
  rw [mergeBuckets,TreeMap.foldl_eq_foldl_toList,flatten,select _ distinct]
  apply congrArg (atDepth left depth ++ ·)
  unfold atDepth
  have predicate : (fun (entry : Nat × List (LocalClause Point)) => (entry.1 == depth)) =
      (fun entry => compare entry.1 depth == .eq) := by
    funext entry
    apply Bool.eq_iff_iff.mpr
    simp [compare_eq_iff_eq]
  rw [predicate]
  cases hit : right[depth]? with
  | none =>
    have absent : depth ∉ right := by
      simp [TreeMap.mem_iff_isSome_getElem?,hit]
    rw [TreeMap.find?_toList_eq_none_iff_not_mem.mpr absent]
    rfl
  | some qs =>
    have same := TreeMap.find?_toList_eq_some_iff_getKey?_eq_some_and_getElem?_eq_some
      (t := right) (k := depth) (k' := depth) (v := qs)
    have found := same.mpr ⟨TreeMap.getKey?_eq_some (by simp [TreeMap.mem_iff_isSome_getElem?,hit]),hit⟩
    rw [found]
    rfl

private def bucket (last : TreeMap Point Nat) (q : LocalClause Point) (buckets : Buckets) : Buckets :=
  let depth := readyAt last q
  buckets.insert depth (q :: atDepth buckets depth)

private theorem atDepth_bucketed (last : TreeMap Point Nat) (qs : List (LocalClause Point))
    (base : Buckets) (depth : Nat) :
    atDepth (qs.foldr (bucket last) base) depth =
      qs.filter (fun q => decide (readyAt last q = depth)) ++ atDepth base depth := by
  induction qs with
  | nil => rfl
  | cons head tail ih =>
    rw [List.foldr_cons]
    simp only [bucket,atDepth,TreeMap.getElem?_insert,compare_eq_iff_eq]
    by_cases scheduled : readyAt last head = depth
    · rw [if_pos scheduled,Option.getD_some,scheduled]
      simpa [scheduled] using congrArg (head :: ·) ih
    · rw [if_neg scheduled]
      simpa [scheduled] using ih

private theorem inBucket (last : TreeMap Point Nat) (bucketed : List (LocalClause Point))
    (depth : Nat) (q : LocalClause Point) :
    q ∈ atDepth (bucketed.foldr (bucket last) ∅) depth ↔ q ∈ bucketed ∧ readyAt last q = depth := by
  rw [atDepth_bucketed]
  simp [atDepth]

/-- An ordered Boolean search with guards that are already determined at
the indicated depth. Each guard is an original local constraint. -/
structure PrefixPlan (tree : SeparatorTree Point) where
  private mk ::
  schedule : List Point
  private buckets : Buckets
  private safe : ∀ depth q, q ∈ atDepth buckets depth →
    q ∈ tree.localClauses ∧ ∀ p ∈ q.sites, p ∉ schedule.drop depth
  private covered : ∀ q ∈ tree.localClauses, ∃ depth ≤ schedule.length, q ∈ atDepth buckets depth

def PrefixPlan.guardsAt (plan : PrefixPlan tree) (depth : Nat) : List (LocalClause Point) :=
  atDepth plan.buckets depth

/-- Compose plans for a common schedule. The constraint buckets are
combined without recomputing their dependency or readiness information. -/
def PrefixPlan.join (left : PrefixPlan lo) (right : PrefixPlan hi) (schedule : left.schedule = right.schedule) :
    PrefixPlan (.join lo hi) :=
  ⟨left.schedule,mergeBuckets left.buckets right.buckets,by
    intro depth clause present
    rw [atDepth_mergeBuckets,List.mem_append] at present
    rw [localClauses_join,List.mem_append]
    rcases present with inLeft | inRight
    · obtain ⟨listed,stable⟩ := left.safe depth clause inLeft
      exact ⟨.inl listed,stable⟩
    · obtain ⟨listed,stable⟩ := right.safe depth clause inRight
      exact ⟨.inr listed,schedule.symm ▸ stable⟩,by
    intro clause present
    rw [localClauses_join,List.mem_append] at present
    rcases present with inLeft | inRight
    · obtain ⟨depth,bound,listed⟩ := left.covered clause inLeft
      exact ⟨depth,bound,by rw [atDepth_mergeBuckets,List.mem_append]; exact .inl listed⟩
    · obtain ⟨depth,bound,listed⟩ := right.covered clause inRight
      exact ⟨depth,schedule.symm ▸ bound,by rw [atDepth_mergeBuckets,List.mem_append]; exact .inr listed⟩⟩

theorem PrefixPlan.guardsAt_join (left : PrefixPlan lo) (right : PrefixPlan hi)
    (schedule : left.schedule = right.schedule) (depth : Nat) :
    (left.join right schedule).guardsAt depth = left.guardsAt depth ++ right.guardsAt depth :=
  atDepth_mergeBuckets _ _ _

/-- Schedule a leaf after the last write to any address it reads. A leaf
whose entire support is fixed can be used before the first choice. -/
def PrefixPlan.compile (tree : SeparatorTree Point) (schedule : List Point) : PrefixPlan tree :=
  let last := lastWrites schedule 0
  ⟨schedule,tree.localClauses.foldr (bucket last) ∅,by
    intro depth q selected
    obtain ⟨listed,ready⟩ := (inBucket _ _ _ _).mp selected
    exact ⟨listed,(ready_iff schedule q depth).mp (Nat.le_of_eq ready)⟩,by
    intro q listed
    have beforeEnd := (ready_iff schedule q schedule.length).mpr (by simp)
    exact ⟨readyAt last q,beforeEnd,(inBucket _ _ _ _).mpr ⟨listed,rfl⟩⟩⟩

/-- Compiling after composition gives the same ordered checks at each
depth as joining the two compiled plans. -/
theorem PrefixPlan.guardsAt_compile_join (left right : SeparatorTree Point) (schedule : List Point) (depth : Nat) :
    (compile (.join left right) schedule).guardsAt depth =
      ((compile left schedule).join (compile right schedule) rfl).guardsAt depth := by
  rw [guardsAt_join]
  simp only [guardsAt,compile,atDepth_bucketed,localClauses_join,List.filter_append]
  simp [atDepth]

/-- A bucket contains exactly the leaves for which this is the first
depth with no remaining writes to their declared support. -/
theorem PrefixPlan.compile_ready (tree : SeparatorTree Point) (schedule : List Point) (q : LocalClause Point)
    (depth : Nat) :
    q ∈ (compile tree schedule).guardsAt depth ↔
      q ∈ tree.localClauses ∧
        (∀ p ∈ q.sites, p ∉ schedule.drop depth) ∧
        ∀ earlier < depth, ∃ p ∈ q.sites, p ∈ schedule.drop earlier := by
  rw [guardsAt,compile,inBucket]
  constructor
  · rintro ⟨listed,timed⟩
    refine ⟨listed,(ready_iff schedule q depth).mp (Nat.le_of_eq timed),?_⟩
    intro earlier below
    classical
    apply Classical.byContradiction
    intro never
    have absent (p : Point) (used : p ∈ q.sites) : p ∉ schedule.drop earlier :=
      fun inTail => never ⟨p,used,inTail⟩
    have bound := (ready_iff schedule q earlier).mpr absent
    omega
  · rintro ⟨listed,now,earlier⟩
    refine ⟨listed,Nat.le_antisymm ((ready_iff schedule q depth).mpr now) ?_⟩
    apply Decidable.byContradiction
    intro notBefore
    have tooSoon := Nat.lt_of_not_ge notBefore
    obtain ⟨p,used,still⟩ := earlier _ tooSoon
    exact ((ready_iff schedule q _).mp (Nat.le_refl _) p used) still


private def write (row : Config) (point : Point) (value : Bool) : Config :=
  fun p => if p = point then value else row p

/-- Reference false-first search, for the specified order of writes. It
visits assignments as needed without constructing a list of all candidates. -/
def firstSolution (tree : SeparatorTree Point) : List Point → Config → Option Config
  | [], row => if tree.accepts row then some row else none
  | point::rest, row =>
    (firstSolution tree rest (write row point false)).orElse fun _ =>
      firstSolution tree rest (write row point true)

private theorem firstSolution_sound (tree : SeparatorTree Point) (todo : List Point) (row grid : Config)
    (hit : firstSolution tree todo row = some grid) :
    tree.accepts grid = true ∧ ∀ p ∉ todo, grid p = row p := by
  induction todo generalizing row with
  | nil =>
    by_cases good : tree.accepts row = true <;> simp [firstSolution,good] at hit
    subst grid
    exact ⟨good,fun _ _ => rfl⟩
  | cons point rest ih =>
    rw [firstSolution] at hit
    have outside (value : Bool) (found : firstSolution tree rest (write row point value) = some grid) :
        tree.accepts grid = true ∧ ∀ p ∉ point::rest, grid p = row p := by
      obtain ⟨ok,agrees⟩ := ih _ found
      refine ⟨ok,fun p missing => ?_⟩
      have absentRest : p ∉ rest := fun present => missing (List.mem_cons_of_mem _ present)
      have absentHere : p ≠ point := fun eq => missing (eq ▸ List.mem_cons_self)
      exact (agrees p absentRest).trans (if_neg absentHere)
    cases low : firstSolution tree rest (write row point false) with
    | none => exact outside true (by simpa [low,Option.orElse] using hit)
    | some selected => exact outside false (low.trans (by simpa [low,Option.orElse] using hit))

private theorem firstSolution_complete (tree : SeparatorTree Point) (todo : List Point) (row target : Config)
    (good : tree.accepts target = true) (outside : ∀ p ∈ tree.scope, p ∉ todo → row p = target p) :
    (firstSolution tree todo row).isSome = true := by
  induction todo generalizing row with
  | nil =>
    have accept := (tree.localCongr row target fun p used => outside p used List.not_mem_nil).trans good
    simp [firstSolution,accept]
  | cons point rest ih =>
    have keeps (p : Point) (used : p ∈ tree.scope) (absent : p ∉ rest) :
        write row point (target point) p = target p := by
      by_cases same : p = point
      · simp [write,same]
      · exact (if_neg same).trans (outside p used (fun listed => (List.mem_cons.mp listed).elim same absent))
    have accepted := ih _ keeps
    rw [firstSolution]
    cases low : firstSolution tree rest (write row point false) with
    | some selected => rfl
    | none =>
      cases bit : target point with
      | false => simp [bit,low] at accepted
      | true => simpa [bit,Option.orElse] using accepted

structure PrefixWork where
  /-- Calls to local constraints, including the final bucket. -/
  guardChecks : Nat := 0
  /-- Rejections before assigning the final write. -/
  rejectedPrefixes : Nat := 0
  /-- Complete assignments reached, including rejected final buckets. -/
  leafChecks : Nat := 0
  deriving Repr

private def PrefixWork.plus (a b : PrefixWork) : PrefixWork :=
  ⟨a.guardChecks+b.guardChecks,a.rejectedPrefixes+b.rejectedPrefixes,a.leafChecks+b.leafChecks⟩

private def check (row : Config) : List (LocalClause Point) → Bool × Nat
  | [] => (true,0)
  | q::rest =>
    if q.accepts row then
      let result := check row rest
      (result.1,result.2+1)
    else (false,1)

private theorem check_exact (row : Config) (qs : List (LocalClause Point)) :
    (check row qs).1 = true ↔ ∀ q ∈ qs, q.accepts row = true := by
  induction qs with
  | nil => simp [check]
  | cons q rest ih =>
    by_cases good : q.accepts row = true <;> simp [check,good,ih]

private def run (buckets : Buckets) :
    List Point → Nat → Config → Option Config × PrefixWork
  | [], depth, row =>
    let guard := check row (atDepth buckets depth)
    (if guard.1 then some row else none,{guardChecks := guard.2,leafChecks := 1})
  | point::rest, depth, row =>
    let guard := check row (atDepth buckets depth)
    if guard.1 then
      let low := run buckets rest (depth+1) (write row point false)
      let lowWork := low.2.plus {guardChecks := guard.2}
      match low.1 with
      | some grid => (some grid,lowWork)
      | none =>
        let high := run buckets rest (depth+1) (write row point true)
        (high.1,lowWork.plus high.2)
    else (none,{guardChecks := guard.2,rejectedPrefixes := 1})

-- The proof of these earlier checks is erased. Runtime only needs the
-- current assignment and the bucket for the current depth.
private def Passed (plan : PrefixPlan tree) (depth : Nat) (row : Config) : Prop :=
  ∀ earlier < depth, ∀ q ∈ plan.guardsAt earlier, q.accepts row = true

private theorem Passed.advance (plan : PrefixPlan tree) (depth : Nat) (row : Config)
    (past : Passed plan depth row) (current : ∀ q ∈ plan.guardsAt depth, q.accepts row = true)
    (point : Point) (pending : point ∈ plan.schedule.drop depth) (value : Bool) :
    Passed plan (depth+1) (write row point value) := by
  intro earlier beforeNext q listed
  have before : earlier ≤ depth := by omega
  have passed : q.accepts row = true := by
    rcases Nat.eq_or_lt_of_le before with same | strict
    · subst earlier
      exact current q listed
    · exact past earlier strict q listed
  apply (q.localCongr _ _ ?_).trans passed
  intro site used
  have pendingEarlier : point ∈ plan.schedule.drop earlier := by
    have extend : earlier + (depth-earlier) = depth := by omega
    rw [← extend,← List.drop_drop] at pending
    exact List.mem_of_mem_drop pending
  have different : site ≠ point := by
    intro same
    exact (plan.safe earlier q listed).2 site used (same.symm ▸ pendingEarlier)
  exact if_neg different

private theorem accepts_terminal (plan : PrefixPlan tree) (depth : Nat) (row : Config)
    (past : Passed plan depth row) (done : plan.schedule.length ≤ depth) :
    (check row (plan.guardsAt depth)).1 = true ↔ tree.accepts row = true := by
  rw [check_exact]
  constructor
  · intro current
    apply ((accepts_leaves tree [] row).mp ?_).1
    intro q listed
    obtain ⟨atStep,within,scheduled⟩ := plan.covered q listed
    rcases Nat.eq_or_lt_of_le (Nat.le_trans within done) with same | earlier
    · subst atStep
      exact current q scheduled
    · exact past atStep earlier q scheduled
  · intro good q listed
    exact ((accepts_leaves tree [] row).mpr ⟨good,by simp⟩) q (plan.safe depth q listed).1

private theorem reject_prefix (plan : PrefixPlan tree) (todo : List Point) (depth : Nat) (row : Config)
    (tail : todo = plan.schedule.drop depth) (failed : (check row (plan.guardsAt depth)).1 ≠ true) :
    firstSolution tree todo row = none := by
  cases result : firstSolution tree todo row with
  | none => rfl
  | some grid =>
    obtain ⟨good,outside⟩ := firstSolution_sound tree _ row grid result
    apply (failed ((check_exact ..).mpr ?_)).elim
    intro q listed
    obtain ⟨original,stable⟩ := plan.safe depth q listed
    have accepted := ((accepts_leaves tree [] grid).mpr ⟨good,by simp⟩) q original
    exact (q.localCongr row grid fun site used => (outside site (tail.symm ▸ stable site used)).symm).trans accepted

private theorem run_first (plan : PrefixPlan tree) (todo : List Point) (depth : Nat) (row : Config)
    (tail : todo = plan.schedule.drop depth) (past : Passed plan depth row) :
    (run plan.buckets todo depth row).1 = firstSolution tree todo row := by
  induction todo generalizing depth row with
  | nil =>
    have left := congrArg List.length tail
    simp only [List.length_nil,List.length_drop] at left
    have terminal := accepts_terminal plan depth row past (by omega)
    change (if (check row (plan.guardsAt depth)).1 = true then some row else none) =
      (if tree.accepts row = true then some row else none)
    by_cases good : tree.accepts row = true
    · simp only [if_pos good,if_pos (terminal.mpr good)]
    · simp only [if_neg good,if_neg (fun yes => good (terminal.mp yes))]
  | cons point rest ih =>
    have next : rest = plan.schedule.drop (depth+1) := by
      rw [← List.drop_drop,← tail]
      rfl
    rw [run]
    let guard := check row (plan.guardsAt depth)
    change ((if guard.1 = true then _ else _) : Option Config × PrefixWork).1 = _
    by_cases passed : guard.1 = true
    · rw [if_pos passed,firstSolution]
      have current := (check_exact ..).mp passed
      have future (bit : Bool) := past.advance plan depth row current point (tail ▸ List.mem_cons_self) bit
      have low := ih (depth+1) (write row point false) next (future false)
      have high := ih (depth+1) (write row point true) next (future true)
      cases atLow : (run plan.buckets rest (depth+1) (write row point false)).1 with
      | none => simp [← low,atLow,high,Option.orElse]
      | some grid => simp [← low,atLow,Option.orElse]
    · rw [if_neg passed,reject_prefix plan _ depth row tail passed]

/-- Search using only guards whose required addresses will never be
overwritten on the remainder of that branch. -/
def PrefixPlan.search (plan : PrefixPlan tree) (row : Config) : Option Config × PrefixWork :=
  run plan.buckets plan.schedule 0 row

private theorem run_congr (left right : Buckets) (same : ∀ depth, atDepth left depth = atDepth right depth)
    (todo : List Point) (depth : Nat) (row : Config) :
    run left todo depth row = run right todo depth row := by
  induction todo generalizing depth row with
  | nil => simp only [run,same]
  | cons point rest ih => simp only [run,same,ih]

theorem PrefixPlan.search_congr (left : PrefixPlan lo) (right : PrefixPlan hi)
    (schedule : left.schedule = right.schedule) (guards : ∀ depth, left.guardsAt depth = right.guardsAt depth)
    (row : Config) : left.search row = right.search row := by
  unfold search
  rw [schedule]
  exact run_congr _ _ guards _ _ _

theorem PrefixPlan.search_compile_join (left right : SeparatorTree Point) (schedule : List Point) (row : Config) :
    (compile (.join left right) schedule).search row =
      ((compile left schedule).join (compile right schedule) rfl).search row :=
  search_congr (compile (.join left right) schedule)
    ((compile left schedule).join (compile right schedule) rfl) rfl (guardsAt_compile_join left right schedule) row

/-- Rebracketing joins on one shared schedule preserves both the result
and the order-sensitive counters. -/
theorem PrefixPlan.search_join_assoc (left : PrefixPlan a) (middle : PrefixPlan b) (right : PrefixPlan c)
    (leftMiddle : left.schedule = middle.schedule) (middleRight : middle.schedule = right.schedule) (row : Config) :
    ((left.join middle leftMiddle).join right (leftMiddle.trans middleRight)).search row =
      (left.join (middle.join right middleRight) leftMiddle).search row := by
  refine search_congr ((left.join middle leftMiddle).join right (leftMiddle.trans middleRight))
    (left.join (middle.join right middleRight) leftMiddle) rfl ?_ row
  intro depth
  simp only [guardsAt_join,List.append_assoc]

theorem PrefixPlan.search_first (plan : PrefixPlan tree) (row : Config) :
    (plan.search row).1 = firstSolution tree plan.schedule row :=
  run_first plan plan.schedule 0 row List.drop_zero.symm (fun _ before => (Nat.not_lt_zero _ before).elim)

theorem PrefixPlan.leafChecks_le (plan : PrefixPlan tree) (row : Config) :
    (plan.search row).2.leafChecks ≤ 2 ^ plan.schedule.length := by
  have bound (todo : List Point) (depth : Nat) (base : Config) :
      (run plan.buckets todo depth base).2.leafChecks ≤ 2 ^ todo.length := by
    induction todo generalizing depth base with
    | nil => simp [run]
    | cons point rest ih =>
      rw [run]
      split
      · have low := ih (depth+1) (write base point false)
        have high := ih (depth+1) (write base point true)
        dsimp only
        split <;> simp only [PrefixWork.plus,List.length_cons,Nat.pow_succ] <;> omega
      · simp
  exact bound plan.schedule 0 row

theorem PrefixPlan.search_sound (plan : PrefixPlan tree) (row grid : Config) (hit : (plan.search row).1 = some grid) :
    tree.accepts grid = true ∧ ∀ p ∉ plan.schedule, grid p = row p :=
  firstSolution_sound tree _ row grid ((plan.search_first row).symm ▸ hit)

theorem PrefixPlan.search_complete (plan : PrefixPlan tree) (row target : Config)
    (good : tree.accepts target = true) (outside : ∀ p ∈ tree.scope, p ∉ plan.schedule → row p = target p) :
    (plan.search row).1.isSome = true := by
  rw [plan.search_first]
  exact firstSolution_complete tree _ row target good outside

private def freeWrites (tree : SeparatorTree Point) (boundary : List Point) : List Point :=
  let pinned := TreeSet.ofList boundary
  tree.scope.filter fun point => !pinned.contains point

private theorem mem_freeWrites (tree : SeparatorTree Point) (boundary : List Point) (point : Point) :
    point ∈ freeWrites tree boundary ↔ point ∈ tree.scope ∧ point ∉ boundary := by
  simp only [freeWrites,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,
    TreeSet.contains_ofList,List.contains_iff_mem]

/-- Use the tree's existing scope order, retaining each external address as
a fixed value and allowing writes only to free addresses. -/
def PrefixPlan.withBoundary (tree : SeparatorTree Point) (boundary : List Point) : PrefixPlan tree :=
  compile tree (freeWrites tree boundary)

theorem PrefixPlan.withBoundary_sound (tree : SeparatorTree Point) (boundary : List Point)
    (pins grid : Config)
    (found : ((withBoundary tree boundary).search (pasteRegion boundary pins (fun _ => false))).1 = some grid) :
    tree.accepts grid = true ∧ ∀ p ∈ boundary, grid p = pins p := by
  obtain ⟨good,preserved⟩ := (withBoundary tree boundary).search_sound _ _ found
  refine ⟨good,fun p included => ?_⟩
  have absent : p ∉ (withBoundary tree boundary).schedule :=
    fun stored => ((mem_freeWrites tree boundary p).mp stored).2 included
  exact (preserved p absent).trans (pasteRegion_left _ _ _ _ included)

theorem PrefixPlan.withBoundary_exact (tree : SeparatorTree Point) (boundary : List Point) (pins : Config) :
    ((withBoundary tree boundary).search (pasteRegion boundary pins (fun _ => false))).1.isSome = true ↔
      tree.realizes boundary pins := by
  constructor
  · cases found : ((withBoundary tree boundary).search (pasteRegion boundary pins (fun _ => false))).1 with
    | none => simp
    | some seed => exact fun _ => ⟨seed,withBoundary_sound tree boundary pins seed found⟩
  · rintro ⟨seed,good,fixed⟩
    apply (withBoundary tree boundary).search_complete _ seed good
    intro p used known
    have pinned : p ∈ boundary := Decidable.byContradiction fun absent =>
      known ((mem_freeWrites tree boundary p).mpr ⟨used,absent⟩)
    exact (pasteRegion_left _ _ _ _ pinned).trans (fixed p pinned).symm

end CVLab.SeparatorTree

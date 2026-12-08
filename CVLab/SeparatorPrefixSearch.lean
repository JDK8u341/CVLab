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

theorem mem_scope_localClauses (tree : SeparatorTree Point) (p : Point) :
    p ∈ tree.scope ↔ ∃ guard ∈ tree.localClauses, p ∈ guard.sites := by
  induction tree with
  | leaf guard =>
    change p ∈ guard.sites ↔ ∃ q ∈ [guard], p ∈ q.sites
    simp
  | join left right ihLeft ihRight =>
    simp only [mem_join_scope,ihLeft,ihRight,localClauses_join,List.mem_append]
    constructor
    · rintro (⟨guard,found,uses⟩ | ⟨guard,found,uses⟩)
      · exact ⟨guard,.inl found,uses⟩
      · exact ⟨guard,.inr found,uses⟩
    · rintro ⟨guard,found|found,uses⟩
      · exact .inl ⟨guard,found,uses⟩
      · exact .inr ⟨guard,found,uses⟩

private theorem accepts_leaves (tree : SeparatorTree Point) (tail : List (LocalClause Point)) (row : Config) :
    (∀ q ∈ leavesInto tail tree, q.accepts row = true) ↔
      tree.accepts row = true ∧ ∀ q ∈ tail, q.accepts row = true := by
  induction tree generalizing tail with
  | leaf q => simp [leavesInto,accepts]
  | join lo hi ihLo ihHi =>
    simp only [leavesInto,ihLo,ihHi,accepts,Bool.and_eq_true]
    exact and_assoc.symm

theorem accepts_localClauses (tree : SeparatorTree Point) (row : Config) :
    tree.accepts row = true ↔ ∀ q ∈ tree.localClauses, q.accepts row = true := by
  simpa [localClauses] using (accepts_leaves tree [] row).symm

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

private def readySites (last : TreeMap Point Nat) (sites : List Point) : Nat :=
  sites.foldl (fun time p => max time ((last[p]?).getD 0)) 0

private abbrev readyAt (last : TreeMap Point Nat) (q : LocalClause Point) : Nat :=
  readySites last q.sites

private theorem readyAt_ge (last : TreeMap Point Nat) (q : LocalClause Point) {p : Point} (found : p ∈ q.sites) :
    ((last[p]?).getD 0) ≤ readyAt last q := by
  unfold readyAt readySites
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

private def atDepth (buckets : TreeMap Nat (List α)) (depth : Nat) : List α :=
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

private def bucketBy (rank : α → Nat) (entry : α) (buckets : TreeMap Nat (List α)) :
    TreeMap Nat (List α) :=
  let depth := rank entry
  buckets.insert depth (entry :: atDepth buckets depth)

private theorem atDepth_bucketBy (rank : α → Nat) (entries : List α)
    (base : TreeMap Nat (List α)) (depth : Nat) :
    atDepth (entries.foldr (bucketBy rank) base) depth =
      entries.filter (fun entry => decide (rank entry = depth)) ++ atDepth base depth := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    rw [List.foldr_cons]
    simp only [bucketBy,atDepth,TreeMap.getElem?_insert,compare_eq_iff_eq]
    by_cases scheduled : rank head = depth
    · rw [if_pos scheduled,Option.getD_some,scheduled]
      simpa [scheduled] using congrArg (head :: ·) ih
    · rw [if_neg scheduled]
      simpa [scheduled] using ih

private abbrev bucket (last : TreeMap Point Nat) := bucketBy (readyAt last)

private theorem atDepth_bucketed (last : TreeMap Point Nat) (qs : List (LocalClause Point))
    (base : Buckets) (depth : Nat) :
    atDepth (qs.foldr (bucket last) base) depth =
      qs.filter (fun q => decide (readyAt last q = depth)) ++ atDepth base depth :=
  atDepth_bucketBy _ _ _ _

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

/-- A new tree with the same ordered clauses can reuse the schedule and
guard buckets verbatim. -/
@[inline] def PrefixPlan.retarget (plan : PrefixPlan lo) (same : lo.localClauses = hi.localClauses) :
    PrefixPlan hi :=
  ⟨plan.schedule,plan.buckets,by
    intro depth q found
    obtain ⟨listed,safe⟩ := plan.safe depth q found
    exact ⟨same ▸ listed,safe⟩,by
    intro q listed
    exact plan.covered q (same.symm ▸ listed)⟩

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

/-- The depth selected by the compiler for a guard. -/
def guardDepth (schedule : List Point) (q : LocalClause Point) : Nat :=
  readyAt (lastWrites schedule 0) q

theorem PrefixPlan.guardsAt_compile (tree : SeparatorTree Point) (schedule : List Point) (depth : Nat) :
    (compile tree schedule).guardsAt depth =
      tree.localClauses.filter (fun q => decide (guardDepth schedule q = depth)) := by
  simp only [guardsAt,compile,atDepth_bucketed,guardDepth]
  simp [atDepth]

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

theorem firstSolution_congr (a b : SeparatorTree Point) (same : ∀ seed, a.accepts seed = b.accepts seed)
    (todo : List Point) (row : Config) : firstSolution a todo row = firstSolution b todo row := by
  induction todo generalizing row with
  | nil => simp [firstSolution,same]
  | cons point rest ih => simp only [firstSolution,ih]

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
  cacheHits : Nat := 0
  deriving Repr

private def PrefixWork.plus (a b : PrefixWork) : PrefixWork :=
  ⟨a.guardChecks+b.guardChecks,a.rejectedPrefixes+b.rejectedPrefixes,a.leafChecks+b.leafChecks,a.cacheHits+b.cacheHits⟩

private def checkGuards (row : Config) : List (LocalClause Point) → Bool × Nat
  | [] => (true,0)
  | q::rest =>
    if q.accepts row then
      let result := checkGuards row rest
      (result.1,result.2+1)
    else (false,1)

private theorem check_exact (row : Config) (qs : List (LocalClause Point)) :
    (checkGuards row qs).1 = true ↔ ∀ q ∈ qs, q.accepts row = true := by
  induction qs with
  | nil => simp [checkGuards]
  | cons q rest ih =>
    by_cases good : q.accepts row = true <;> simp [checkGuards,good,ih]

private abbrev CheckAt (σ : Type) := Nat → Config → σ → Bool × PrefixWork × σ

/-- Thread guard state through the same false-first search, including checks
performed on a failed branch. -/
private def runWith (probe : CheckAt σ) (enabled : Point → Bool) :
    List Point → Nat → Config → σ → Option Config × PrefixWork × σ
  | [], depth, row, old =>
    let (pass,work,next) := probe depth row old
    (if pass then some row else none,{work with leafChecks := 1},next)
  | point::rest, depth, row, old =>
    let (pass,work,next) := probe depth row old
    if pass then
      if enabled point then
        let (low,lowWork,afterLow) := runWith probe enabled rest (depth+1) (write row point false) next
        match low with
        | some grid => (some grid,lowWork.plus work,afterLow)
        | none =>
          let (high,highWork,afterHigh) := runWith probe enabled rest (depth+1) (write row point true) afterLow
          (high,(lowWork.plus work).plus highWork,afterHigh)
      else
        let (answer,workAfter,final) := runWith probe enabled rest (depth+1) row next
        (answer,workAfter.plus work,final)
    else (none,{work with rejectedPrefixes := 1},next)

private def plainCheck (buckets : Buckets) : CheckAt Unit := fun depth row _ =>
  let guard := checkGuards row (atDepth buckets depth)
  (guard.1,{guardChecks := guard.2},())

private def run (buckets : Buckets) (todo : List Point) (depth : Nat) (row : Config) :
    Option Config × PrefixWork :=
  let result := runWith (plainCheck buckets) (fun _ => true) todo depth row ()
  (result.1,result.2.1)

private theorem run_nil (buckets : Buckets) (depth : Nat) (row : Config) :
    run buckets [] depth row =
      let guard := checkGuards row (atDepth buckets depth)
      (if guard.1 then some row else none,{guardChecks := guard.2,leafChecks := 1}) := rfl

private theorem run_cons (buckets : Buckets) (point : Point) (rest : List Point) (depth : Nat) (row : Config) :
    run buckets (point::rest) depth row =
      let guard := checkGuards row (atDepth buckets depth)
      if guard.1 then
        let low := run buckets rest (depth+1) (write row point false)
        let lowWork := low.2.plus {guardChecks := guard.2}
        match low.1 with
        | some grid => (some grid,lowWork)
        | none =>
          let high := run buckets rest (depth+1) (write row point true)
          (high.1,lowWork.plus high.2)
      else (none,{guardChecks := guard.2,rejectedPrefixes := 1}) := by
  unfold run
  simp only [runWith,if_true]
  simp only [plainCheck]
  split
  · cases (runWith (plainCheck buckets) (fun _ => true) rest (depth + 1) (write row point false) ()) with
    | mk answer state =>
      cases state with
      | mk work extra =>
        cases extra
        cases answer <;> rfl
  · rfl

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
    (checkGuards row (plan.guardsAt depth)).1 = true ↔ tree.accepts row = true := by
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

private theorem reject_prefix_of_subset (plan : PrefixPlan tree) (todo : List Point) (depth : Nat) (row : Config)
    (tail : ∀ point ∈ todo, point ∈ plan.schedule.drop depth)
    (failed : (checkGuards row (plan.guardsAt depth)).1 ≠ true) :
    firstSolution tree todo row = none := by
  cases result : firstSolution tree todo row with
  | none => rfl
  | some grid =>
    obtain ⟨good,outside⟩ := firstSolution_sound tree _ row grid result
    apply (failed ((check_exact ..).mpr ?_)).elim
    intro q listed
    obtain ⟨original,stable⟩ := plan.safe depth q listed
    have accepted := ((accepts_leaves tree [] grid).mpr ⟨good,by simp⟩) q original
    exact (q.localCongr row grid fun site used =>
      (outside site (fun found => stable site used (tail site found))).symm).trans accepted

private theorem reject_prefix (plan : PrefixPlan tree) (todo : List Point) (depth : Nat) (row : Config)
    (tail : todo = plan.schedule.drop depth) (failed : (checkGuards row (plan.guardsAt depth)).1 ≠ true) :
    firstSolution tree todo row = none :=
  reject_prefix_of_subset plan todo depth row (fun _ found => tail ▸ found) failed

private theorem run_first (plan : PrefixPlan tree) (todo : List Point) (depth : Nat) (row : Config)
    (tail : todo = plan.schedule.drop depth) (past : Passed plan depth row) :
    (run plan.buckets todo depth row).1 = firstSolution tree todo row := by
  induction todo generalizing depth row with
  | nil =>
    have left := congrArg List.length tail
    simp only [List.length_nil,List.length_drop] at left
    have terminal := accepts_terminal plan depth row past (by omega)
    change (if (checkGuards row (plan.guardsAt depth)).1 = true then some row else none) =
      (if tree.accepts row = true then some row else none)
    by_cases good : tree.accepts row = true
    · simp only [if_pos good,if_pos (terminal.mpr good)]
    · simp only [if_neg good,if_neg (fun yes => good (terminal.mp yes))]
  | cons point rest ih =>
    have next : rest = plan.schedule.drop (depth+1) := by
      rw [← List.drop_drop,← tail]
      rfl
    rw [run_cons]
    let guard := checkGuards row (plan.guardsAt depth)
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
  | nil => simp only [run_nil,same]
  | cons point rest ih => simp only [run_cons,same,ih]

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
    | nil => simp [run_nil]
    | cons point rest ih =>
      rw [run_cons]
      dsimp only
      split
      · have low := ih (depth+1) (write base point false)
        have high := ih (depth+1) (write base point true)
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

private abbrev GuardKey := Nat × Nat × Nat

private def guardKey (depth slot : Nat) (clause : LocalClause Point) (row : Config) : GuardKey :=
  (depth,slot,(encodeSites clause.sites row).val)

private theorem accepts_of_same_key (d j : Nat) (q : LocalClause Point) (a b : Config)
    (same : guardKey d j q a = guardKey d j q b) : q.accepts a = q.accepts b := by
  have bits : encodeSites q.sites a = encodeSites q.sites b :=
    Fin.ext (congrArg (fun key : GuardKey => key.2.2) same)
  apply q.localCongr
  intro site present
  rw [← decodeSites_encode_at q.sites a present,bits,decodeSites_encode_at q.sites b present]

/-- A persistent memo scoped to one compiled plan. Cache addresses include
both the guard occurrence and the actual values on its declared support. -/
structure PrefixMemo (plan : PrefixPlan tree) where
  private mk ::
  private rows : TreeMap GuardKey Bool
  private valid : ∀ depth slot q, (plan.guardsAt depth)[slot]? = some q →
    ∀ row value, rows[guardKey depth slot q row]? = some value → q.accepts row = value

def PrefixPlan.memo (plan : PrefixPlan tree) : PrefixMemo plan :=
  ⟨∅,by simp⟩

def PrefixMemo.entries (memo : PrefixMemo plan) : Nat := memo.rows.size

/-- Reuse the ordered map without visiting its entries. Both plans must
attach the same ordered clauses to each depth. -/
def PrefixMemo.retarget {source : PrefixPlan lo} {target : PrefixPlan hi} (memo : PrefixMemo source)
    (same : ∀ depth, source.guardsAt depth = target.guardsAt depth) : PrefixMemo target :=
  ⟨memo.rows,fun d j q found => memo.valid d j q ((same d).symm ▸ found)⟩

theorem PrefixMemo.retarget_entries {source : PrefixPlan lo} {target : PrefixPlan hi}
    (memo : PrefixMemo source) (same : ∀ depth, source.guardsAt depth = target.guardsAt depth) :
    (memo.retarget same).entries = memo.entries :=
  rfl

/-- A partial map between guard occurrences. An entry certifies that
the destination uses the same clause, including its ordered support. -/
structure GuardMoves (source : PrefixPlan lo) (target : PrefixPlan hi) where
  private mk ::
  private targets : TreeMap (Nat × Nat) (Nat × Nat)
  private exactAt : ∀ (src dst : Nat × Nat), targets[src]? = some dst →
    (source.guardsAt src.1)[src.2]? = (target.guardsAt dst.1)[dst.2]?

def GuardMoves.empty (source : PrefixPlan lo) (target : PrefixPlan hi) : GuardMoves source target :=
  ⟨∅,by simp⟩

def GuardMoves.link {source : PrefixPlan lo} {target : PrefixPlan hi} (moves : GuardMoves source target)
    (src dst : Nat × Nat)
    (same : (source.guardsAt src.1)[src.2]? = (target.guardsAt dst.1)[dst.2]?) : GuardMoves source target :=
  ⟨moves.targets.insert src dst,by
    intro old new found
    rw [TreeMap.getElem?_insert] at found
    split at found
    · rename_i eq
      cases compare_eq_iff_eq.mp eq
      cases Option.some.inj found
      exact same
    · exact moves.exactAt old new found⟩

def GuardMoves.destination {source : PrefixPlan lo} {target : PrefixPlan hi} (moves : GuardMoves source target)
    (src : Nat × Nat) : Option (Nat × Nat) :=
  moves.targets[src]?

/-- Name each ordered guard occurrence by a key with a fixed interpretation. -/
structure GuardIndex (plan : PrefixPlan tree) (denote : κ → LocalClause Point) where
  private mk ::
  private buckets : TreeMap Nat (List κ)
  private exactAt : ∀ depth, (atDepth buckets depth).map denote = plan.guardsAt depth

/-- Compute the key buckets in one pass using the same ready depths as
the compiler. Repeated keys keep their separate source slots. -/
def PrefixPlan.guardIndex (plan : PrefixPlan tree) (keys : List κ) (denote : κ → LocalClause Point)
    (ordered : ∀ depth, plan.guardsAt depth =
      (keys.map denote).filter (fun q => decide (guardDepth plan.schedule q = depth))) :
    GuardIndex plan denote :=
  let last := lastWrites plan.schedule 0
  ⟨keys.foldr (bucketBy (fun key => readyAt last (denote key))) ∅,by
    intro depth
    rw [atDepth_bucketBy,ordered,List.filter_map]
    simp [atDepth,guardDepth,last,Function.comp_def]⟩

def GuardIndex.keyAt {plan : PrefixPlan tree} {denote : κ → LocalClause Point}
    (index : GuardIndex plan denote) (pos : Nat × Nat) : Option κ :=
  (atDepth index.buckets pos.1)[pos.2]?

theorem GuardIndex.keyAt_sound {plan : PrefixPlan tree} {denote : κ → LocalClause Point}
    (index : GuardIndex plan denote) {pos : Nat × Nat} {key : κ} (found : index.keyAt pos = some key) :
    (plan.guardsAt pos.1)[pos.2]? = some (denote key) := by
  rw [← index.exactAt pos.1,List.getElem?_map]
  change (index.keyAt pos).map denote = _
  rw [found]
  rfl

/-- The named guard occurrences in depth order, retaining the order within each bucket. -/
def GuardIndex.occurrences {plan : PrefixPlan tree} {denote : κ → LocalClause Point}
    (index : GuardIndex plan denote) : List ((Nat × Nat) × κ) :=
  index.buckets.toList.flatMap fun (depth,keys) =>
    keys.zipIdx.map fun (key,slot) => ((depth,slot),key)

theorem GuardIndex.mem_occurrences {plan : PrefixPlan tree} {denote : κ → LocalClause Point}
    (index : GuardIndex plan denote) (pos : Nat × Nat) (key : κ) :
    (pos,key) ∈ index.occurrences ↔ index.keyAt pos = some key := by
  rcases pos with ⟨depth,slot⟩
  constructor
  · intro listed
    obtain ⟨⟨d,keys⟩,inMap,within⟩ := List.mem_flatMap.mp listed
    obtain ⟨⟨k,j⟩,atSlot,entry⟩ := List.mem_map.mp within
    simp only [Prod.mk.injEq] at entry
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := entry
    have bucket := TreeMap.mem_toList_iff_getElem?_eq_some.mp inMap
    simpa [GuardIndex.keyAt,atDepth,bucket] using List.mk_mem_zipIdx_iff_getElem?.mp atSlot
  · intro found
    cases bucket : index.buckets[depth]? with
    | none => simp [GuardIndex.keyAt,atDepth,bucket] at found
    | some keys =>
      have atSlot : keys[slot]? = some key := by simpa [GuardIndex.keyAt,atDepth,bucket] using found
      exact List.mem_flatMap.mpr ⟨(depth,keys),TreeMap.mem_toList_iff_getElem?_eq_some.mpr bucket,
        List.mem_map.mpr ⟨(key,slot),List.mk_mem_zipIdx_iff_getElem?.mpr atSlot,rfl⟩⟩

private theorem mapLookup_origin [Ord κ] [TransOrd κ] [LawfulEqOrd κ] {es : List (κ × β)}
    {key : κ} {value : β} (found : (TreeMap.ofList es compare)[key]? = some value) : (key,value) ∈ es := by
  have origin (es : List (κ × β)) (base : TreeMap κ β) (hit : (base.insertMany es)[key]? = some value) :
      base[key]? = some value ∨ (key,value) ∈ es := by
    induction es generalizing base with
    | nil => exact .inl hit
    | cons head rest ih =>
      rcases head with ⟨k,v⟩
      rw [TreeMap.insertMany_cons] at hit
      rcases ih _ hit with old | later
      · rw [TreeMap.getElem?_insert] at old
        split at old
        · rename_i same
          exact .inr (List.mem_cons.mpr (.inl
            (Prod.ext (compare_eq_iff_eq.mp same).symm (Option.some.inj old).symm)))
        · exact .inl old
      · exact .inr (List.mem_cons_of_mem _ later)
  change ((∅ : TreeMap κ β).insertMany es)[key]? = some value at found
  rcases origin es ∅ found with no | listed
  · simp at no
  · exact listed

private def GuardIndex.lastPositions [Ord κ] {plan : PrefixPlan tree} {denote : κ → LocalClause Point}
    (index : GuardIndex plan denote) : TreeMap κ (Nat × Nat) :=
  TreeMap.ofList (index.occurrences.map Prod.swap) compare

/-- The last occurrence of a key in increasing order of depth and slot. -/
def GuardIndex.position [Ord κ] {plan : PrefixPlan tree} {denote : κ → LocalClause Point}
    (index : GuardIndex plan denote) (key : κ) : Option (Nat × Nat) :=
  index.lastPositions[key]?

theorem GuardIndex.position_last [Ord κ] [TransOrd κ] {plan : PrefixPlan tree}
    {denote : κ → LocalClause Point} (index : GuardIndex plan denote) (key : κ) :
    index.position key =
      (index.occurrences.reverse.find? fun entry => compare entry.2 key == .eq).map Prod.fst := by
  have lookup (entries : List ((Nat × Nat) × κ)) (base : TreeMap κ (Nat × Nat)) :
      (base.insertMany (entries.map Prod.swap))[key]? =
        ((entries.reverse.find? fun entry => compare entry.2 key == .eq).map Prod.fst).or
          base[key]? := by
    induction entries generalizing base with
    | nil => rfl
    | cons head tail ih =>
      rcases head with ⟨pos,name⟩
      rw [List.map_cons,TreeMap.insertMany_cons,ih,List.reverse_cons,List.find?_append]
      cases found : tail.reverse.find? (fun entry => compare entry.2 key == .eq) with
      | some _ => rfl
      | none =>
        rw [TreeMap.getElem?_insert]
        by_cases same : compare name key = .eq <;> simp [found,same]
  change ((∅ : TreeMap κ (Nat × Nat)).insertMany (index.occurrences.map Prod.swap))[key]? = _
  rw [lookup]
  simp

theorem GuardIndex.position_keyAt [Ord κ] [TransOrd κ] [LawfulEqOrd κ]
    {plan : PrefixPlan tree} {denote : κ → LocalClause Point} (index : GuardIndex plan denote)
    {key : κ} {pos : Nat × Nat} (hit : index.position key = some pos) :
    index.keyAt pos = some key := by
  obtain ⟨⟨src,name⟩,listed,pair⟩ := List.mem_map.mp (mapLookup_origin hit)
  obtain ⟨sameKey,samePos⟩ := Prod.mk.inj pair
  change name = key at sameKey
  change src = pos at samePos
  subst name
  subst src
  exact (index.mem_occurrences pos key).mp listed

theorem GuardIndex.position_exists [Ord κ] [TransOrd κ] [LawfulEqOrd κ] [BEq κ] [LawfulBEq κ]
    {plan : PrefixPlan tree} {denote : κ → LocalClause Point} (index : GuardIndex plan denote) (key : κ) :
    (index.position key).isSome = true ↔ ∃ pos, index.keyAt pos = some key := by
  constructor
  · intro found
    obtain ⟨pos,hit⟩ := Option.isSome_iff_exists.mp found
    exact ⟨pos,index.position_keyAt hit⟩
  · rintro ⟨pos,hit⟩
    rw [GuardIndex.position,← TreeMap.mem_iff_isSome_getElem?,GuardIndex.lastPositions,TreeMap.mem_ofList,
      List.contains_iff_mem]
    exact List.mem_map.mpr ⟨(key,pos),List.mem_map.mpr ⟨(pos,key),(index.mem_occurrences ..).mpr hit,rfl⟩,rfl⟩

private def GuardIndex.links [Ord κ] {source : PrefixPlan lo} {target : PrefixPlan hi}
    {denote : κ → LocalClause Point} (fromIndex : GuardIndex source denote) (toIndex : GuardIndex target denote) :
    List ((Nat × Nat) × (Nat × Nat)) :=
  let destinations := toIndex.lastPositions
  fromIndex.occurrences.filterMap fun (pos,key) => destinations[key]?.map fun dst => (pos,dst)

private theorem GuardIndex.mem_links [Ord κ] {source : PrefixPlan lo} {target : PrefixPlan hi}
    {denote : κ → LocalClause Point} (fromIndex : GuardIndex source denote) (toIndex : GuardIndex target denote)
    (src dst : Nat × Nat) :
    (src,dst) ∈ fromIndex.links toIndex ↔ ((fromIndex.keyAt src).bind toIndex.position) = some dst := by
  constructor
  · intro listed
    obtain ⟨⟨pos,key⟩,occurs,lookup⟩ := List.mem_filterMap.mp listed
    change (toIndex.position key).map (fun dest => (pos,dest)) = some (src,dst) at lookup
    cases found : toIndex.position key with
    | none => simp [found] at lookup
    | some dest =>
      rw [found] at lookup
      have pair : (pos,dest) = (src,dst) := Option.some.inj lookup
      cases pair
      rw [(fromIndex.mem_occurrences ..).mp occurs]
      exact found
  · intro linked
    cases sourceKey : fromIndex.keyAt src with
    | none => simp [sourceKey] at linked
    | some key =>
      have toKey : toIndex.position key = some dst := by simpa [sourceKey] using linked
      exact List.mem_filterMap.mpr ⟨(src,key),(fromIndex.mem_occurrences ..).mpr sourceKey,by
        change (toIndex.position key).map (fun dest => (src,dest)) = some (src,dst)
        rw [toKey]
        rfl⟩

/-- Match source occurrences to the last target occurrence of the same
key. The shared interpretation certifies every generated link. -/
@[nospecialize] def GuardIndex.movesTo [Ord κ] [TransOrd κ] [LawfulEqOrd κ]
    {source : PrefixPlan lo} {target : PrefixPlan hi}
    {denote : κ → LocalClause Point} (fromIndex : GuardIndex source denote) (toIndex : GuardIndex target denote) :
    GuardMoves source target :=
  ⟨TreeMap.ofList (fromIndex.links toIndex) compare,by
    intro src dst hit
    have linked := (fromIndex.mem_links toIndex src dst).mp (mapLookup_origin hit)
    cases sourceKey : fromIndex.keyAt src with
    | none => simp [sourceKey] at linked
    | some key =>
      have toKey : toIndex.position key = some dst := by simpa [sourceKey] using linked
      exact (fromIndex.keyAt_sound sourceKey).trans (toIndex.keyAt_sound (toIndex.position_keyAt toKey)).symm⟩

theorem GuardIndex.movesTo_destination [Ord κ] [TransOrd κ] [LawfulEqOrd κ]
    {source : PrefixPlan lo} {target : PrefixPlan hi} {denote : κ → LocalClause Point}
    (fromIndex : GuardIndex source denote) (toIndex : GuardIndex target denote) (src : Nat × Nat) :
    (fromIndex.movesTo toIndex).destination src = (fromIndex.keyAt src).bind toIndex.position := by
  apply Option.ext
  intro dst
  change (TreeMap.ofList (fromIndex.links toIndex) compare)[src]? = some dst ↔ _
  constructor
  · intro found
    exact (fromIndex.mem_links toIndex src dst).mp (mapLookup_origin found)
  · intro expected
    have listed := (fromIndex.mem_links toIndex src dst).mpr expected
    have present : src ∈ TreeMap.ofList (fromIndex.links toIndex) compare := by
      rw [TreeMap.mem_ofList,List.contains_iff_mem]
      exact List.mem_map.mpr ⟨(src,dst),listed,rfl⟩
    obtain ⟨other,hit⟩ := Option.isSome_iff_exists.mp (TreeMap.mem_iff_isSome_getElem?.mp present)
    have equal := Option.some.inj (((fromIndex.mem_links toIndex src other).mp (mapLookup_origin hit)).symm.trans expected)
    exact hit.trans (congrArg some equal)

private abbrev GuardRows := TreeMap GuardKey Bool

private def moveRow {source : PrefixPlan lo} {target : PrefixPlan hi} (moves : GuardMoves source target)
    (kept : GuardRows) (key : GuardKey) (value : Bool) : GuardRows :=
  match moves.targets[(key.1,key.2.1)]? with
  | none => kept
  | some dst => kept.insert (dst.1,dst.2,key.2.2) value

private theorem moveRows_origin {source : PrefixPlan lo} {target : PrefixPlan hi}
    (moves : GuardMoves source target) (todo : List (GuardKey × Bool)) (kept : GuardRows)
    (depth slot bits : Nat) (value : Bool)
    (hit : (todo.foldl (fun acc entry => moveRow moves acc entry.1 entry.2) kept)[(depth,slot,bits)]? =
      some value) :
    kept[(depth,slot,bits)]? = some value ∨
      ∃ srcDepth srcSlot, ((srcDepth,srcSlot,bits),value) ∈ todo ∧
        moves.targets[(srcDepth,srcSlot)]? = some (depth,slot) := by
  induction todo generalizing kept with
  | nil => exact .inl hit
  | cons entry rest ih =>
    rcases ih _ hit with previous | ⟨srcDepth,srcSlot,present,moved⟩
    · obtain ⟨⟨srcDepth,srcSlot,srcBits⟩,answer⟩ := entry
      simp only [moveRow,Prod.fst,Prod.snd] at previous
      split at previous
      · exact .inl previous
      · rename_i dst moved
        rw [TreeMap.getElem?_insert] at previous
        split at previous
        · rename_i equal
          have parts := Prod.mk.inj (compare_eq_iff_eq.mp equal)
          have more := Prod.mk.inj parts.2
          have dstEq : dst = (depth,slot) := Prod.ext parts.1 more.1
          exact .inr ⟨srcDepth,srcSlot,List.mem_cons.mpr (.inl
            (show ((srcDepth,srcSlot,bits),value) = ((srcDepth,srcSlot,srcBits),answer) by
              rw [more.2,Option.some.inj previous])),
            dstEq ▸ moved⟩
        · exact .inl previous
    · exact .inr ⟨srcDepth,srcSlot,List.mem_cons_of_mem _ present,moved⟩

/-- Move saved rows to certified target positions. Unmapped rows are
discarded. Several old positions may map to one target position. -/
def PrefixMemo.reindex {source : PrefixPlan lo} {target : PrefixPlan hi} (memo : PrefixMemo source)
    (moves : GuardMoves source target) : PrefixMemo target :=
  ⟨memo.rows.foldl (moveRow moves) ∅,by
    intro depth slot q atTarget row value found
    rw [TreeMap.foldl_eq_foldl_toList] at found
    rcases moveRows_origin moves memo.rows.toList ∅ depth slot (encodeSites q.sites row).val value found with
      empty | ⟨srcDepth,srcSlot,listed,moved⟩
    · simp at empty
    · exact memo.valid srcDepth srcSlot q
        ((moves.exactAt _ _ moved).trans atTarget) row value
        (TreeMap.mem_toList_iff_getElem?_eq_some.mp listed)⟩

theorem PrefixMemo.reindex_entries {source : PrefixPlan lo} {target : PrefixPlan hi} (memo : PrefixMemo source)
    (moves : GuardMoves source target) : (memo.reindex moves).entries ≤ memo.entries := by
  have bound (todo : List (GuardKey × Bool)) (acc : GuardRows) :
      (todo.foldl (fun kept entry => moveRow moves kept entry.1 entry.2) acc).size ≤
        acc.size + todo.length := by
    induction todo generalizing acc with
    | nil => simp
    | cons entry rest ih =>
      have before : (moveRow moves acc entry.1 entry.2).size ≤ acc.size + 1 := by
        unfold moveRow
        split
        · omega
        · exact TreeMap.size_insert_le
      have after := ih (moveRow moves acc entry.1 entry.2)
      simp only [List.foldl_cons,List.length_cons]
      omega
  simpa [entries,reindex,TreeMap.foldl_eq_foldl_toList] using
    bound memo.rows.toList (∅ : GuardRows)

/-- Look up a guard value without exploring any candidate configurations. -/
def PrefixMemo.cached {plan : PrefixPlan tree} (memo : PrefixMemo plan) (position : Nat × Nat) (row : Config) :
    Option Bool :=
  (plan.guardsAt position.1)[position.2]?.bind fun q => memo.rows[guardKey position.1 position.2 q row]?

private theorem moveRows_contains {source : PrefixPlan lo} {target : PrefixPlan hi}
    (moves : GuardMoves source target) (todo : List (GuardKey × Bool)) (kept : GuardRows)
    (key : GuardKey)
    (present : key ∈ kept ∨ ∃ old answer dst, (old,answer) ∈ todo ∧
      moves.destination (old.1,old.2.1) = some dst ∧ (dst.1,dst.2,old.2.2) = key) :
    key ∈ todo.foldl (fun acc entry => moveRow moves acc entry.1 entry.2) kept := by
  have keeps (base : GuardRows) (old : GuardKey) (value : Bool) (found : key ∈ base) :
      key ∈ moveRow moves base old value := by
    unfold moveRow
    split
    · exact found
    · exact TreeMap.mem_insert.mpr (.inr found)
  induction todo generalizing kept with
  | nil => simpa using present
  | cons head rest ih =>
    rw [List.foldl_cons]
    apply ih
    rcases present with found | ⟨old,answer,dst,listed,moved,same⟩
    · exact .inl (keeps kept head.1 head.2 found)
    · rcases List.mem_cons.mp listed with rfl | tail
      · left
        rw [moveRow,show moves.targets[(old.1,old.2.1)]? = some dst from moved]
        change key ∈ kept.insert (dst.1,dst.2,old.2.2) answer
        rw [same]
        exact TreeMap.mem_insert_self
      · exact .inr ⟨old,answer,dst,tail,moved,same⟩

/-- Every saved result at a linked occurrence is still accessible at the
destination, even if another linked occurrence uses the same slot. -/
theorem PrefixMemo.reindex_cached {source : PrefixPlan lo} {target : PrefixPlan hi} (memo : PrefixMemo source)
    (moves : GuardMoves source target) (src dst : Nat × Nat) (moved : moves.destination src = some dst)
    (row : Config) (value : Bool) (hit : memo.cached src row = some value) :
    (memo.reindex moves).cached dst row = some value := by
  unfold cached at hit ⊢
  cases atSource : (source.guardsAt src.1)[src.2]? with
  | none => simp [atSource] at hit
  | some q =>
    have into := (moves.exactAt src dst moved).symm.trans atSource
    have oldHit : memo.rows[guardKey src.1 src.2 q row]? = some value := by
      rw [atSource] at hit
      exact hit
    rw [into]
    change (memo.reindex moves).rows[guardKey dst.1 dst.2 q row]? = some value
    have contains : guardKey dst.1 dst.2 q row ∈ (memo.reindex moves).rows := by
      change _ ∈ memo.rows.foldl (moveRow moves) ∅
      rw [TreeMap.foldl_eq_foldl_toList]
      exact moveRows_contains moves _ _ _ (.inr
        ⟨guardKey src.1 src.2 q row,value,dst,TreeMap.mem_toList_iff_getElem?_eq_some.mpr oldHit,moved,rfl⟩)
    obtain ⟨answer,found⟩ := Option.isSome_iff_exists.mp (TreeMap.mem_iff_isSome_getElem?.mp contains)
    exact found.trans (congrArg some
      (((memo.reindex moves).valid _ _ q into row answer found).symm.trans
        (memo.valid _ _ q atSource row value oldHit)))

/-- A previously saved input survives automatic matching whenever its
key occurs in the target, with the same saved Boolean result. -/
theorem PrefixMemo.reindex_matched [Ord κ] [TransOrd κ] [LawfulEqOrd κ]
    {source : PrefixPlan lo} {target : PrefixPlan hi} {denote : κ → LocalClause Point}
    (memo : PrefixMemo source) (fromIndex : GuardIndex source denote) (toIndex : GuardIndex target denote)
    {src dst : Nat × Nat} {key : κ} (sourceKey : fromIndex.keyAt src = some key)
    (targetKey : toIndex.position key = some dst) (row : Config) (value : Bool)
    (hit : memo.cached src row = some value) :
    (memo.reindex (fromIndex.movesTo toIndex)).cached dst row = some value := by
  apply memo.reindex_cached _ src dst _ row value hit
  rw [fromIndex.movesTo_destination toIndex src,sourceKey]
  exact targetKey

private def PrefixMemo.put (memo : PrefixMemo plan) (depth slot : Nat) (q : LocalClause Point)
    (identity : (plan.guardsAt depth)[slot]? = some q) (row : Config) (answer : Bool)
    (correct : q.accepts row = answer) (key : GuardKey) (keyExact : key = guardKey depth slot q row) : PrefixMemo plan :=
  ⟨memo.rows.insert key answer,by
    intro d j clause guard target value read
    rw [TreeMap.getElem?_insert,keyExact] at read
    split at read
    · rename_i same
      have keyEq := compare_eq_iff_eq.mp same
      have sameDepth := congrArg (fun key : GuardKey => key.1) keyEq
      have sameSlot := congrArg (fun key : GuardKey => key.2.1) keyEq
      dsimp only [guardKey] at sameDepth sameSlot
      subst d
      subst j
      have sameClause := Option.some.inj (identity.symm.trans guard)
      subst clause
      exact (accepts_of_same_key depth slot q row target keyEq).symm.trans (correct.trans (Option.some.inj read))
    · exact memo.valid d j clause guard target value read⟩

private def PrefixMemo.probe (memo : PrefixMemo plan) (depth slot : Nat) (q : LocalClause Point)
    (identity : (plan.guardsAt depth)[slot]? = some q) (row : Config) : Bool × Nat × PrefixMemo plan :=
  let key := guardKey depth slot q row
  match memo.rows[key]? with
  | some answer => (answer,1,memo)
  | none =>
    let answer := q.accepts row
    (answer,0,memo.put depth slot q identity row answer rfl key rfl)

private theorem PrefixMemo.probe_charge (memo : PrefixMemo plan) (depth slot : Nat) (q : LocalClause Point)
    (identity : (plan.guardsAt depth)[slot]? = some q) (row : Config) :
    let result := memo.probe depth slot q identity row
    result.2.2.entries + result.2.1 = memo.entries + 1 := by
  unfold probe
  dsimp only
  split
  · rfl
  · rename_i missing
    have absent : memo.rows.contains (guardKey depth slot q row) = false := by
      rw [TreeMap.contains_eq_isSome_getElem?,missing]
      rfl
    simp [entries,put,TreeMap.size_insert,absent]

private theorem PrefixMemo.probe_exact (memo : PrefixMemo plan) (depth slot : Nat) (q : LocalClause Point)
    (identity : (plan.guardsAt depth)[slot]? = some q) (row : Config) :
    (memo.probe depth slot q identity row).1 = q.accepts row := by
  unfold probe
  dsimp only
  split
  · rename_i answer hit
    exact (memo.valid depth slot q identity row answer hit).symm
  · rfl

private def PrefixMemo.check (plan : PrefixPlan tree) (depth : Nat) (row : Config) :
    (todo : List (LocalClause Point)) → (slot : Nat) → todo = (plan.guardsAt depth).drop slot →
    PrefixMemo plan → Bool × PrefixWork × PrefixMemo plan
  | [], _, _, memo => (true,{},memo)
  | q::qs, slot, suffix, memo =>
    have identity : (plan.guardsAt depth)[slot]? = some q := by
      have found : (q::qs)[0]? = some q := rfl
      rw [suffix,List.getElem?_drop,Nat.add_zero] at found
      exact found
    have later : qs = (plan.guardsAt depth).drop (slot+1) := by
      rw [← List.drop_drop,← suffix]
      rfl
    let (answer,hit,next) := memo.probe depth slot q identity row
    if answer then
      let (passed,work,final) := check plan depth row qs (slot+1) later next
      (passed,{work with guardChecks := work.guardChecks+1,cacheHits := work.cacheHits+hit},final)
    else (false,{guardChecks := 1,cacheHits := hit},next)

private theorem PrefixMemo.check_spec (plan : PrefixPlan tree) (depth : Nat) (row : Config)
    (todo : List (LocalClause Point)) (slot : Nat) (suffix : todo = (plan.guardsAt depth).drop slot)
    (memo : PrefixMemo plan) :
    let result := PrefixMemo.check plan depth row todo slot suffix memo
    result.1 = (checkGuards row todo).1 ∧ result.2.1.guardChecks = (checkGuards row todo).2 ∧
      result.2.1.rejectedPrefixes = 0 ∧ result.2.1.leafChecks = 0 ∧
      result.2.2.entries + result.2.1.cacheHits = memo.entries + result.2.1.guardChecks := by
  induction todo generalizing slot memo with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons q qs ih =>
    have assigned : (plan.guardsAt depth)[slot]? = some q := by
      have found : (q::qs)[0]? = some q := rfl
      rw [suffix,List.getElem?_drop,Nat.add_zero] at found
      exact found
    let hit := memo.probe depth slot q assigned row
    have charged : hit.2.2.entries + hit.2.1 = memo.entries + 1 := memo.probe_charge ..
    have later : qs = (plan.guardsAt depth).drop (slot+1) := by
      rw [← List.drop_drop,← suffix]
      rfl
    let next := PrefixMemo.check plan depth row qs (slot+1) later hit.2.2
    obtain ⟨ok,count,rejects,leaves,cost⟩ := ih (slot+1) later hit.2.2
    simp only [PrefixMemo.check,PrefixMemo.probe_exact]
    by_cases good : q.accepts row = true
    · rw [if_pos good]
      change next.1 = (checkGuards row (q::qs)).1 ∧
        next.2.1.guardChecks+1 = (checkGuards row (q::qs)).2 ∧
        next.2.1.rejectedPrefixes = 0 ∧ next.2.1.leafChecks = 0 ∧
        next.2.2.entries + (next.2.1.cacheHits+hit.2.1) = memo.entries + (next.2.1.guardChecks+1)
      refine ⟨by simpa [checkGuards,good] using ok,?_,rejects,leaves,?_⟩
      · simpa [checkGuards,good] using count
      · change next.2.2.entries + next.2.1.cacheHits = hit.2.2.entries + next.2.1.guardChecks at cost
        omega
    · rw [if_neg good]
      exact ⟨by simp [checkGuards,good],by simp [checkGuards,good],rfl,rfl,charged⟩

private def PrefixMemo.checkAt (plan : PrefixPlan tree) : CheckAt (PrefixMemo plan) :=
  fun d row memo => PrefixMemo.check plan d row (plan.guardsAt d) 0 List.drop_zero.symm memo

def PrefixWork.trace (work : PrefixWork) : Nat × Nat × Nat :=
  (work.guardChecks,work.rejectedPrefixes,work.leafChecks)

private theorem runWith_exact (probe : CheckAt σ) (buckets : Buckets)
    (same : ∀ depth row state, let found := probe depth row state
      found.1 = (checkGuards row (atDepth buckets depth)).1 ∧
      found.2.1.guardChecks = (checkGuards row (atDepth buckets depth)).2 ∧
      found.2.1.rejectedPrefixes = 0 ∧ found.2.1.leafChecks = 0)
    (todo : List Point) (depth : Nat) (row : Config) (state : σ) :
    let cached := runWith probe (fun _ => true) todo depth row state
    let plain := run buckets todo depth row
    cached.1 = plain.1 ∧ cached.2.1.trace = plain.2.trace := by
  induction todo generalizing depth row state with
  | nil =>
    rw [runWith,run_nil]
    obtain ⟨truth,checks,rejected,_⟩ := same depth row state
    simp [truth,checks,rejected,PrefixWork.trace]
  | cons point rest ih =>
    rw [runWith,run_cons]
    obtain ⟨truth,checks,rejected,leaves⟩ := same depth row state
    simp only [truth,if_true]
    split
    · rename_i passed
      let low := runWith probe (fun _ => true) rest (depth+1) (write row point false) (probe depth row state).2.2
      let refLow := run buckets rest (depth+1) (write row point false)
      have lowEq : low.1 = refLow.1 ∧ low.2.1.trace = refLow.2.trace := ih ..
      have lowCounts := lowEq.2
      simp only [PrefixWork.trace,Prod.mk.injEq] at lowCounts
      rw [← lowEq.1]
      cases answer : low.1 with
      | some grid =>
        dsimp only [low,refLow] at lowCounts
        simp [answer,PrefixWork.plus,PrefixWork.trace,checks,rejected,leaves,
          lowCounts.1,lowCounts.2.1,lowCounts.2.2]
      | none =>
        let high := runWith probe (fun _ => true) rest (depth+1) (write row point true) low.2.2
        let refHigh := run buckets rest (depth+1) (write row point true)
        have highEq : high.1 = refHigh.1 ∧ high.2.1.trace = refHigh.2.trace := ih ..
        have highCounts := highEq.2
        simp only [PrefixWork.trace,Prod.mk.injEq] at highCounts
        dsimp only [low,refLow] at lowCounts
        dsimp only [low,high,refHigh] at highCounts
        simp only [answer]
        change high.1 = refHigh.1 ∧ _
        refine ⟨highEq.1,?_⟩
        simp [PrefixWork.plus,PrefixWork.trace,checks,rejected,leaves,
          lowCounts.1,lowCounts.2.1,lowCounts.2.2,highCounts.1,highCounts.2.1,highCounts.2.2]
    · simp [PrefixWork.trace,checks,leaves]

private theorem runWith_mask_first (plan : PrefixPlan tree) (probe : CheckAt σ) (enabled : Point → Bool)
    (same : ∀ depth row state, (probe depth row state).1 = (checkGuards row (plan.guardsAt depth)).1)
    (todo : List Point) (depth : Nat) (row : Config) (state : σ)
    (tail : todo = plan.schedule.drop depth) (past : Passed plan depth row) :
    (runWith probe enabled todo depth row state).1 = firstSolution tree (todo.filter enabled) row := by
  induction todo generalizing depth row state with
  | nil =>
    have left := congrArg List.length tail
    simp only [List.length_nil,List.length_drop] at left
    have terminal := accepts_terminal plan depth row past (by omega)
    simp only [runWith,List.filter_nil,firstSolution,same]
    by_cases good : tree.accepts row = true
    · simp [good,terminal.mpr good]
    · have failed : (checkGuards row (plan.guardsAt depth)).1 = false :=
        Bool.eq_false_iff.mpr (fun accepted => good (terminal.mp accepted))
      simp [good,failed]
  | cons point rest ih =>
    have next : rest = plan.schedule.drop (depth+1) := by
      rw [← List.drop_drop,← tail]
      rfl
    rw [runWith]
    simp only [same]
    by_cases passed : (checkGuards row (plan.guardsAt depth)).1 = true
    · rw [if_pos passed]
      have current := (check_exact ..).mp passed
      by_cases active : enabled point = true
      · rw [if_pos active,List.filter_cons,if_pos active,firstSolution]
        have future (bit : Bool) := past.advance plan depth row current point (tail ▸ List.mem_cons_self) bit
        let nextState := (probe depth row state).2.2
        let low := runWith probe enabled rest (depth+1) (write row point false) nextState
        have lowEq : runWith probe enabled rest (depth+1) (write row point false)
            (probe depth row state).2.2 = low := rfl
        have lowAnswer := ih (depth+1) (write row point false) nextState next (future false)
        change low.1 = _ at lowAnswer
        rw [← lowAnswer]
        cases hit : low.1 with
        | some grid => simp [lowEq,hit,Option.orElse]
        | none =>
          simp only [lowEq,hit,Option.orElse]
          exact ih (depth+1) (write row point true) low.2.2 next (future true)
      · rw [if_neg active,List.filter_cons,if_neg active]
        have later : Passed plan (depth+1) row := by
          intro before early guard listed
          rcases Nat.eq_or_lt_of_le (show before ≤ depth by omega) with atDepth | earlier
          · exact current guard (atDepth ▸ listed)
          · exact past before earlier guard listed
        exact ih (depth+1) row (probe depth row state).2.2 next later
    · rw [if_neg passed,reject_prefix_of_subset plan _ depth row (fun point listed =>
        tail ▸ (List.mem_filter.mp listed).1) passed]

/-- Query the ordered plan and retain all local checks performed, including
failed checks and checks from branches that were later abandoned. -/
def PrefixMemo.query {plan : PrefixPlan tree} (memo : PrefixMemo plan) (row : Config) :
    Option Config × PrefixMemo plan × PrefixWork :=
  let (answer,work,next) := runWith (PrefixMemo.checkAt plan) (fun _ => true) plan.schedule 0 row memo
  (answer,next,work)

theorem PrefixMemo.query_exact {plan : PrefixPlan tree} (memo : PrefixMemo plan) (row : Config) :
    (memo.query row).1 = (plan.search row).1 ∧
      (memo.query row).2.2.trace = (plan.search row).2.trace := by
  apply runWith_exact
  intro depth config state
  obtain ⟨answer,work,rejected,leaves,_⟩ :=
    PrefixMemo.check_spec plan depth config (plan.guardsAt depth) 0 List.drop_zero.symm state
  exact ⟨answer,work,rejected,leaves⟩

private theorem runWith_charge (probe : CheckAt σ) (enabled : Point → Bool) (size : σ → Nat)
    (charge : ∀ depth row state, let result := probe depth row state
      size result.2.2 + result.2.1.cacheHits = size state + result.2.1.guardChecks)
    (todo : List Point) (depth : Nat) (row : Config) (state : σ) :
    let result := runWith probe enabled todo depth row state
    size result.2.2 + result.2.1.cacheHits = size state + result.2.1.guardChecks := by
  induction todo generalizing depth row state with
  | nil => exact charge depth row state
  | cons point rest ih =>
    let current := probe depth row state
    have first : size current.2.2 + current.2.1.cacheHits = size state + current.2.1.guardChecks := charge ..
    simp only [runWith]
    split
    · split
      · let low := runWith probe enabled rest (depth+1) (write row point false) current.2.2
        have lowCharge : size low.2.2 + low.2.1.cacheHits = size current.2.2 + low.2.1.guardChecks := ih ..
        split
        · change size low.2.2 + (low.2.1.cacheHits+current.2.1.cacheHits) =
            size state + (low.2.1.guardChecks+current.2.1.guardChecks)
          omega
        · let high := runWith probe enabled rest (depth+1) (write row point true) low.2.2
          have highCharge : size high.2.2 + high.2.1.cacheHits = size low.2.2 + high.2.1.guardChecks := ih ..
          change size high.2.2 + (low.2.1.cacheHits+current.2.1.cacheHits+high.2.1.cacheHits) =
            size state + (low.2.1.guardChecks+current.2.1.guardChecks+high.2.1.guardChecks)
          omega
      · let next := runWith probe enabled rest (depth+1) row current.2.2
        have after : size next.2.2 + next.2.1.cacheHits = size current.2.2 + next.2.1.guardChecks := ih ..
        change size next.2.2 + (next.2.1.cacheHits+current.2.1.cacheHits) =
          size state + (next.2.1.guardChecks+current.2.1.guardChecks)
        omega
    · exact first

/-- A search layout depends on ordered guard identities and their supports.
Each layout can be shared by different interpretations of these guards. -/
structure GuardLayout (schedule : List Point) (keys : List κ) (support : κ → List Point) where
  private mk ::
  private buckets : TreeMap Nat (List κ)
  private exactAt : ∀ depth, atDepth buckets depth =
    keys.filter (fun key => decide (readySites (lastWrites schedule 0) (support key) = depth))

def GuardLayout.prepare (schedule : List Point) (keys : List κ) (support : κ → List Point) :
    GuardLayout schedule keys support :=
  let last := lastWrites schedule 0
  ⟨keys.foldr (bucketBy (fun key => readySites last (support key))) ∅,by
    intro depth
    rw [atDepth_bucketBy]
    simp [atDepth,last]⟩

/-- Keep all runtime data when translating the support invariant. -/
@[inline] def GuardLayout.retarget {before after : κ → List Point} (layout : GuardLayout schedule keys before)
    (same : ∀ key, before key = after key) : GuardLayout schedule keys after :=
  ⟨layout.buckets,by intro depth; rw [← funext same,layout.exactAt]⟩

private abbrev GuardProbe (κ σ : Type) := κ → Config → σ → Bool × Bool × σ

private def checkNamed (probe : GuardProbe κ σ) (row : Config) : List κ → σ → Bool × PrefixWork × σ
  | [], state => (true,{},state)
  | key::rest, state =>
    let (passed,hit,next) := probe key row state
    let hits := if hit then 1 else 0
    if passed then
      let (result,work,final) := checkNamed probe row rest next
      (result,{work with guardChecks := work.guardChecks+1, cacheHits := work.cacheHits+hits},final)
    else (false,{guardChecks := 1,cacheHits := hits},next)

private theorem checkNamed_exact (probe : GuardProbe κ σ) (denote : κ → LocalClause Point)
    (exactProbe : ∀ key row state, (probe key row state).1 = (denote key).accepts row)
    (row : Config) (keys : List κ) (state : σ) :
    let found := checkNamed probe row keys state
    let direct := checkGuards row (keys.map denote)
    found.1 = direct.1 ∧ found.2.1.guardChecks = direct.2 ∧
      found.2.1.rejectedPrefixes = 0 ∧ found.2.1.leafChecks = 0 := by
  induction keys generalizing state with
  | nil => simp [checkNamed,checkGuards]
  | cons key rest ih =>
    obtain ⟨answer,checks,rejected,leaves⟩ := ih (probe key row state).2.2
    simp only [checkNamed,List.map_cons,checkGuards,← exactProbe key row state]
    split <;> simp [answer,checks,rejected,leaves]

private theorem checkNamed_charge (probe : GuardProbe κ σ) (size : σ → Nat)
    (charge : ∀ key row state, let result := probe key row state
      size result.2.2 = size state + (if result.2.1 then 0 else 1))
    (row : Config) (keys : List κ) (state : σ) :
    let found := checkNamed probe row keys state
    size found.2.2 + found.2.1.cacheHits = size state + found.2.1.guardChecks := by
  induction keys generalizing state with
  | nil => simp [checkNamed]
  | cons key rest ih =>
    let current := probe key row state
    let next := checkNamed probe row rest current.2.2
    have paid : size current.2.2 = size state + (if current.2.1 then 0 else 1) := charge key row state
    have later : size next.2.2 + next.2.1.cacheHits = size current.2.2 + next.2.1.guardChecks := ih current.2.2
    simp only [checkNamed]
    split
    · change size next.2.2 + (next.2.1.cacheHits + if current.2.1 then 1 else 0) =
        size state + (next.2.1.guardChecks+1)
      cases hit : current.2.1 <;> simp [hit] at paid ⊢ <;> omega
    · change size current.2.2 + (if current.2.1 then 1 else 0) = size state + 1
      cases hit : current.2.1 <;> simp [hit] at paid ⊢ <;> omega

private theorem checkNamed_noLeaves (probe : GuardProbe κ σ) (row : Config) (keys : List κ) (state : σ) :
    (checkNamed probe row keys state).2.1.leafChecks = 0 := by
  induction keys generalizing state with
  | nil => rfl
  | cons key rest ih =>
    simp only [checkNamed]
    split
    · exact ih _
    · rfl

@[inline] def GuardLayout.query {schedule : List Point} {keys : List κ} {support : κ → List Point}
    (layout : GuardLayout schedule keys support) (probe : GuardProbe κ σ) (row : Config) (state : σ) :
    Option Config × σ × PrefixWork :=
  let (answer,work,next) := runWith (fun depth config => checkNamed probe config (atDepth layout.buckets depth))
    (fun _ => true) schedule 0 row state
  (answer,next,work)

private theorem GuardLayout.bucket_clauses {schedule : List Point} {keys : List κ} {support : κ → List Point}
    (layout : GuardLayout schedule keys support) (tree : SeparatorTree Point)
    (denote : κ → LocalClause Point) (ordered : tree.localClauses = keys.map denote)
    (sites : ∀ key, support key = (denote key).sites) (depth : Nat) :
    (atDepth layout.buckets depth).map denote = (PrefixPlan.compile tree schedule).guardsAt depth := by
  rw [layout.exactAt,PrefixPlan.guardsAt_compile,ordered,List.filter_map]
  simp only [guardDepth,Function.comp_def,sites]

theorem GuardLayout.query_exact {schedule : List Point} {keys : List κ} {support : κ → List Point}
    (layout : GuardLayout schedule keys support) (probe : GuardProbe κ σ) (tree : SeparatorTree Point)
    (denote : κ → LocalClause Point) (ordered : tree.localClauses = keys.map denote)
    (sites : ∀ key, support key = (denote key).sites)
    (exactProbe : ∀ key row state, (probe key row state).1 = (denote key).accepts row)
    (row : Config) (state : σ) :
    let found := layout.query probe row state
    let direct := (PrefixPlan.compile tree schedule).search row
    found.1 = direct.1 ∧ found.2.2.trace = direct.2.trace := by
  apply runWith_exact
  intro depth config state
  change _ = (checkGuards config ((PrefixPlan.compile tree schedule).guardsAt depth)).1 ∧
    _ = (checkGuards config ((PrefixPlan.compile tree schedule).guardsAt depth)).2 ∧ _
  rw [← layout.bucket_clauses tree denote ordered sites depth]
  exact checkNamed_exact probe denote exactProbe config _ state

/-- Retain the original depth of each guard while disabling individual
writes. Disabled writes advance the depth without branching. -/
@[inline] def GuardLayout.queryMasked {schedule : List Point} {keys : List κ} {support : κ → List Point}
    (layout : GuardLayout schedule keys support) (enabled : Point → Bool) (probe : GuardProbe κ σ)
    (row : Config) (state : σ) : Option Config × σ × PrefixWork :=
  let (answer,work,next) := runWith (fun depth config => checkNamed probe config (atDepth layout.buckets depth))
    enabled schedule 0 row state
  (answer,next,work)

theorem GuardLayout.queryMasked_first {schedule : List Point} {keys : List κ} {support : κ → List Point}
    (layout : GuardLayout schedule keys support) (enabled : Point → Bool)
    (probe : GuardProbe κ σ) (tree : SeparatorTree Point) (denote : κ → LocalClause Point)
    (ordered : tree.localClauses = keys.map denote) (sites : ∀ key, support key = (denote key).sites)
    (exactProbe : ∀ key row state, (probe key row state).1 = (denote key).accepts row)
    (row : Config) (state : σ) :
    (layout.queryMasked enabled probe row state).1 = firstSolution tree (schedule.filter enabled) row := by
  refine runWith_mask_first (PrefixPlan.compile tree schedule) _ enabled ?_ schedule 0 row state
    List.drop_zero.symm (fun _ before => (Nat.not_lt_zero _ before).elim)
  intro depth config state
  rw [← layout.bucket_clauses tree denote ordered sites depth]
  exact (checkNamed_exact probe denote exactProbe config _ state).1

theorem GuardLayout.queryMasked_entries {schedule : List Point} {keys : List κ} {support : κ → List Point}
    (layout : GuardLayout schedule keys support) (enabled : Point → Bool)
    (probe : GuardProbe κ σ) (size : σ → Nat)
    (charge : ∀ key row state, let result := probe key row state
      size result.2.2 = size state + (if result.2.1 then 0 else 1)) (row : Config) (state : σ) :
    let found := layout.queryMasked enabled probe row state
    size found.2.1 + found.2.2.cacheHits = size state + found.2.2.guardChecks :=
  runWith_charge _ enabled size (fun depth config state => checkNamed_charge probe size charge config
    (atDepth layout.buckets depth) state) schedule 0 row state

private theorem runWith_terminal_failure (probe : CheckAt σ) (enabled : Point → Bool)
    (zero : ∀ d row state, (probe d row state).2.1.leafChecks = 0)
    (todo : List Point) (depth : Nat) (row : Config) (state : σ)
    (early : ∀ d, depth ≤ d → d < depth + todo.length → ∀ row state, (probe d row state).1 = true)
    (late : ∀ row state, (probe (depth + todo.length) row state).1 = false) :
    let result := runWith probe enabled todo depth row state
    result.1 = none ∧ result.2.1.leafChecks = 2 ^ (todo.filter enabled).length := by
  induction todo generalizing depth row state with
  | nil => simp [runWith,show (probe depth row state).1 = false by simpa using late row state]
  | cons point rest ih =>
    have pass := early depth (Nat.le_refl _) (by simp) row state
    have nextEarly d (lo : depth+1 ≤ d) (hi : d < depth+1 + rest.length) :=
      early d (by omega) (by simpa [List.length_cons,Nat.add_right_comm] using hi)
    have nextLate : ∀ row state, (probe (depth+1 + rest.length) row state).1 = false := by
      simpa [List.length_cons,Nat.add_right_comm] using late
    simp only [runWith,pass,if_true]
    by_cases active : enabled point = true
    · rw [if_pos active]
      let low := runWith probe enabled rest (depth+1) (write row point false) (probe depth row state).2.2
      obtain ⟨emptyLow,countLow⟩ := ih (depth+1) (write row point false) (probe depth row state).2.2 nextEarly nextLate
      obtain ⟨emptyHigh,countHigh⟩ := ih (depth+1) (write row point true) low.2.2 nextEarly nextLate
      change low.1 = none at emptyLow
      change low.2.1.leafChecks = _ at countLow
      have lowEq : runWith probe enabled rest (depth+1) (write row point false) (probe depth row state).2.2 = low := rfl
      simp [lowEq,emptyLow,emptyHigh,PrefixWork.plus,countLow,countHigh,zero,active,Nat.pow_succ,Nat.mul_two]
    · rw [if_neg active]
      obtain ⟨empty,count⟩ := ih (depth+1) row (probe depth row state).2.2 nextEarly nextLate
      simp [empty,count,PrefixWork.plus,zero,active]

/-- If postponing all failing checks leaves every earlier bucket passing,
the masked search reaches every assignment to its enabled writes. -/
theorem GuardLayout.queryMasked_terminal_failure {schedule : List Point} {keys : List κ} {support : κ → List Point}
    (layout : GuardLayout schedule keys support) (enabled : Point → Bool)
    (probe : GuardProbe κ σ) (row : Config) (state : σ)
    (early : ∀ depth < schedule.length, ∀ row state,
      (checkNamed probe row (atDepth layout.buckets depth) state).1 = true)
    (late : ∀ row state, (checkNamed probe row (atDepth layout.buckets schedule.length) state).1 = false) :
    let result := layout.queryMasked enabled probe row state
    result.1 = none ∧ result.2.2.leafChecks = 2 ^ (schedule.filter enabled).length :=
  runWith_terminal_failure _ enabled (fun depth row state => checkNamed_noLeaves probe row _ state) schedule 0 row state
    (by simpa only [Nat.zero_add] using fun depth (_ : 0 ≤ depth) => early depth)
    (by simpa only [Nat.zero_add] using late)

/-- Precomputed original write positions. Positions do not change when
some of the writes are deactivated. -/
structure WriteRanks (schedule : List Point) where
  private mk ::
  private positions : TreeMap Point Nat
  private exactRanks : positions = lastWrites schedule 0

def WriteRanks.prepare (schedule : List Point) : WriteRanks schedule :=
  ⟨lastWrites schedule 0,rfl⟩

@[inline] def WriteRanks.ready (geometry : WriteRanks schedule) (support : List Point) : Nat :=
  readySites geometry.positions support

theorem WriteRanks.ready_exact (geometry : WriteRanks schedule) (q : LocalClause Point) :
    geometry.ready q.sites = guardDepth schedule q := by
  rw [ready,geometry.exactRanks]
  rfl

private theorem lastWrites_position (schedule : List Point) (start : Nat) (distinct : schedule.Nodup)
    (point : Point) (rank : Nat) :
    (lastWrites schedule start)[point]? = some rank ↔
      ∃ index, schedule[index]? = some point ∧ rank = start+index+1 := by
  induction schedule generalizing start rank with
  | nil => simp [lastWrites]
  | cons head rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    simp only [lastWrites,TreeMap.getElem?_insert,compare_eq_iff_eq]
    by_cases atHead : head = point
    · subst head
      have absent : (lastWrites rest (start+1))[point]? = none := by
        cases hit : (lastWrites rest (start+1))[point]? with
        | none => rfl
        | some depth =>
          obtain ⟨i,found,_⟩ := (ih (start+1) tail depth).mp hit
          exact (fresh (List.mem_of_getElem? found)).elim
      rw [if_pos rfl,absent]
      simp only [Option.getD_none,Nat.max_zero,Option.some.injEq]
      constructor
      · intro same
        exact ⟨0,rfl,by omega⟩
      · rintro ⟨i,found,exactRank⟩
        cases i with
        | zero => omega
        | succ i => exact (fresh (List.mem_of_getElem? found)).elim
    · rw [if_neg atHead,ih (start+1) tail rank]
      constructor
      · rintro ⟨i,found,exactRank⟩
        exact ⟨i+1,found,by omega⟩
      · rintro ⟨i,found,exactRank⟩
        cases i with
        | zero => exact (atHead (Option.some.inj found)).elim
        | succ i => exact ⟨i,found,by omega⟩

private def WriteRanks.address (geometry : WriteRanks schedule) (point : Point) : Option Nat :=
  geometry.positions[point]?

private theorem WriteRanks.address_exact (geometry : WriteRanks schedule) (distinct : schedule.Nodup)
    (point : Point) (rank : Nat) :
    geometry.address point = some rank ↔ ∃ i, schedule[i]? = some point ∧ rank = i+1 := by
  rw [address,geometry.exactRanks,lastWrites_position _ 0 distinct]
  simp

private abbrev RankedBuckets (n : Nat) := TreeMap Nat (TreeSet (Fin n))

private def rankedAt (buckets : RankedBuckets n) (depth : Nat) : TreeSet (Fin n) :=
  buckets[depth]?.getD ∅

private def insertRank (buckets : RankedBuckets n) (depth : Nat) (id : Fin n) : RankedBuckets n :=
  buckets.insert depth ((rankedAt buckets depth).insert id)

private def eraseRank (buckets : RankedBuckets n) (depth : Nat) (id : Fin n) : RankedBuckets n :=
  buckets.insert depth ((rankedAt buckets depth).erase id)

private theorem mem_insertRank (buckets : RankedBuckets n) (destination depth : Nat) (id guard : Fin n) :
    guard ∈ rankedAt (insertRank buckets destination id) depth ↔
      (destination = depth ∧ guard = id) ∨ guard ∈ rankedAt buckets depth := by
  by_cases same : destination = depth
  · subst destination
    simp only [insertRank,rankedAt,TreeMap.getElem?_insert_self,Option.getD_some,TreeSet.mem_insert,
      compare_eq_iff_eq, true_and]
    exact or_congr (eq_comm) Iff.rfl
  · simp [insertRank,rankedAt,TreeMap.getElem?_insert,compare_eq_iff_eq,same]

private theorem mem_eraseRank (buckets : RankedBuckets n) (origin depth : Nat) (id guard : Fin n) :
    guard ∈ rankedAt (eraseRank buckets origin id) depth ↔
      ¬(origin = depth ∧ guard = id) ∧ guard ∈ rankedAt buckets depth := by
  by_cases same : origin = depth
  · subst origin
    simp only [eraseRank,rankedAt,TreeMap.getElem?_insert_self,Option.getD_some,TreeSet.mem_erase,
      compare_eq_iff_eq, true_and]
    rw [ne_eq,compare_eq_iff_eq,eq_comm]
  · simp [eraseRank,rankedAt,TreeMap.getElem?_insert,compare_eq_iff_eq,same]

private def moveRank (old new : Fin n → Nat) (id : Fin n) (buckets : RankedBuckets n) : RankedBuckets n :=
  let origin := old id
  let destination := new id
  if origin = destination then buckets else insertRank (eraseRank buckets origin id) destination id

private theorem moveRank_fold (old new : Fin n → Nat) (ids : List (Fin n)) (buckets : RankedBuckets n)
    (exactAt : ∀ depth id, id ∈ rankedAt buckets depth ↔ old id = depth) (depth : Nat) (guard : Fin n) :
    guard ∈ rankedAt (ids.foldr (moveRank old new) buckets) depth ↔
      (if guard ∈ ids then new guard else old guard) = depth := by
  induction ids with
  | nil => simpa using exactAt depth guard
  | cons id rest ih =>
    rw [List.foldr_cons,moveRank]
    by_cases same : old id = new id
    · rw [if_pos same,ih]
      by_cases eq : guard = id
      · subst guard
        simp [same]
      · simp [eq]
    · rw [if_neg same,mem_insertRank,mem_eraseRank,ih]
      by_cases eq : guard = id
      · subst guard
        simp only [List.mem_cons_self,if_true,true_and]
        by_cases dest : new id = depth
        · simp [dest]
        · by_cases src : old id = depth <;> by_cases inside : id ∈ rest <;> simp [dest,src,inside]
      · simp [eq]

/-- A persistent guard table in original write coordinates. Each bucket
is ordered by catalog index, including guards that migrate into it. -/
structure RankedGuards (rank : Fin n → Nat) where
  private mk ::
  private buckets : RankedBuckets n
  private exactAt : ∀ depth id, id ∈ rankedAt buckets depth ↔ rank id = depth

private theorem all_finRange (id : Fin n) : id ∈ List.finRange n := by
  apply List.mem_iff_getElem?.mpr
  refine ⟨id.val,?_⟩
  rw [List.getElem?_eq_getElem (by simp),List.getElem_finRange]
  exact congrArg some (Fin.ext rfl)

def RankedGuards.prepare (rank : Fin n → Nat) : RankedGuards rank :=
  ⟨(List.finRange n).foldr (fun id tab => insertRank tab (rank id) id) ∅,by
    intro depth guard
    have build (ids : List (Fin n)) :
        guard ∈ rankedAt (ids.foldr (fun id tab => insertRank tab (rank id) id) ∅) depth ↔
          guard ∈ ids ∧ rank guard = depth := by
      induction ids with
      | nil => simp [rankedAt]
      | cons id rest ih =>
        rw [List.foldr_cons,mem_insertRank,ih]
        by_cases same : guard = id
        · subst guard
          simp
        · simp [same]
    simpa [all_finRange] using build (List.finRange n)⟩

@[inline] def RankedGuards.reindex {old new : Fin n → Nat} (layout : RankedGuards old) (ids : List (Fin n))
    (outside : ∀ id ∉ ids, old id = new id) : RankedGuards new :=
  ⟨ids.foldr (moveRank old new) layout.buckets,by
    intro depth id
    rw [moveRank_fold old new ids _ layout.exactAt]
    by_cases found : id ∈ ids
    · simp [found]
    · simp [found,outside id found]⟩

def RankedGuards.bucket {rank : Fin n → Nat} (layout : RankedGuards rank) (depth : Nat) : List (Fin n) :=
  (rankedAt layout.buckets depth).toList

private theorem sorted_ext [DecidableEq α] {strict : α → α → Prop}
    (asymm : ∀ {a b}, strict a b → ¬strict b a) (a b : List α) (left : a.Pairwise strict)
    (right : b.Pairwise strict) (members : ∀ i, i ∈ a ↔ i ∈ b) : a = b := by
  induction a generalizing b with
  | nil =>
    symm
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hits
    exact List.not_mem_nil ((members i).mpr hits)
  | cons i first ih =>
    cases b with
    | nil => exact (List.not_mem_nil ((members i).mp List.mem_cons_self)).elim
    | cons j rest =>
      obtain ⟨near,sortedFirst⟩ := List.pairwise_cons.mp left
      obtain ⟨far,sortedRest⟩ := List.pairwise_cons.mp right
      have same : i = j := by
        apply Decidable.byContradiction
        intro unequal
        have inFirst := (List.mem_cons.mp ((members j).mpr List.mem_cons_self)).resolve_left (Ne.symm unequal)
        have inRest := (List.mem_cons.mp ((members i).mp List.mem_cons_self)).resolve_left unequal
        exact asymm (near _ inFirst) (far _ inRest)
      subst j
      apply congrArg (i :: ·)
      apply ih rest sortedFirst sortedRest
      intro k
      by_cases same : k = i
      · subst k
        exact ⟨fun h => (asymm (near _ h) (near _ h)).elim,fun h => (asymm (far _ h) (far _ h)).elim⟩
      · simpa [same] using members k

theorem RankedGuards.bucket_exact {rank : Fin n → Nat} (layout : RankedGuards rank) (depth : Nat) :
    layout.bucket depth = (List.finRange n).filter (fun id => decide (rank id = depth)) := by
  let target := (List.finRange n).filter (fun id => decide (rank id = depth))
  have sorted : (List.finRange n).Pairwise (fun a b : Fin n => a < b) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj earlier
    rw [List.getElem_finRange,List.getElem_finRange]
    exact earlier
  have ordered : (layout.bucket depth).Pairwise (fun a b : Fin n => a < b) := by
    unfold bucket
    apply (TreeSet.ordered_toList (t := rankedAt layout.buckets depth)).imp
    intro a b earlier
    change compare a.val b.val = .lt at earlier
    exact Nat.compare_eq_lt.mp earlier
  have members (i : Fin n) : i ∈ layout.bucket depth ↔ i ∈ target := by
    simp [bucket,target,layout.exactAt,all_finRange]
  exact sorted_ext Fin.lt_asymm _ _ ordered (sorted.filter _) members

private def activeCuts (enabled : Point → Bool) : List Point → Nat → List Nat
  | [], _ => []
  | point::rest, depth =>
    let later := activeCuts enabled rest (depth+1)
    if enabled point then (depth+1)::later else later

private theorem activeCuts_length (enabled : Point → Bool) (schedule : List Point) (start : Nat) :
    (activeCuts enabled schedule start).length = (schedule.filter enabled).length := by
  induction schedule generalizing start with
  | nil => rfl
  | cons point rest ih =>
    by_cases selected : enabled point = true <;> simp [activeCuts,List.filter_cons,selected,ih]

private theorem activeCuts_origin (enabled : Point → Bool) (schedule : List Point)
    {start j depth : Nat} (hit : (activeCuts enabled schedule start)[j]? = some depth) :
    ∃ i, depth = start+i+1 ∧
      ((schedule.take i).filter enabled).length = j ∧
      ((schedule.take (i+1)).filter enabled).length = j+1 := by
  induction schedule generalizing start j with
  | nil => simp [activeCuts] at hit
  | cons point rest ih =>
    by_cases selected : enabled point = true
    · rw [activeCuts,if_pos selected] at hit
      cases j with
      | zero =>
        have same : depth = start+1 := (Option.some.inj hit).symm
        exact ⟨0,by simpa using same,rfl,by simp [selected]⟩
      | succ j =>
        obtain ⟨i,whereAt,before,after⟩ := ih (start := start+1) (j := j) hit
        exact ⟨i+1,by omega,by simp [selected,before],by simp [selected,after]⟩
    · rw [activeCuts,if_neg selected] at hit
      obtain ⟨i,whereAt,before,after⟩ := ih (start := start+1) hit
      exact ⟨i+1,by omega,by simp [selected,before],by simp [selected,after]⟩

private def activeRows (enabled : Point → Bool) : List Point → Nat → List (Nat × Point)
  | [], _ => []
  | point::rest, depth =>
    let later := activeRows enabled rest (depth+1)
    if enabled point then (depth+1,point)::later else later

private theorem activeRows_points (enabled : Point → Bool) (schedule : List Point) (start : Nat) :
    (activeRows enabled schedule start).map Prod.snd = schedule.filter enabled := by
  induction schedule generalizing start with
  | nil => rfl
  | cons head rest ih =>
    by_cases selected : enabled head = true <;> simp [activeRows,List.filter_cons,selected,ih]

private theorem activeRows_cuts (enabled : Point → Bool) (schedule : List Point) (start : Nat) :
    (activeRows enabled schedule start).map Prod.fst = activeCuts enabled schedule start := by
  induction schedule generalizing start with
  | nil => rfl
  | cons head rest ih =>
    by_cases selected : enabled head = true <;> simp [activeRows,activeCuts,selected,ih]

private theorem mem_activeRows (enabled : Point → Bool) (schedule : List Point) (start rank : Nat) (point : Point) :
    (rank,point) ∈ activeRows enabled schedule start ↔
      (∃ i, schedule[i]? = some point ∧ rank = start+i+1) ∧ enabled point = true := by
  induction schedule generalizing start with
  | nil => simp [activeRows]
  | cons head rest ih =>
    rw [activeRows]
    constructor
    · intro found
      by_cases selected : enabled head = true
      · rw [if_pos selected] at found
        rcases List.mem_cons.mp found with same | tail
        · cases same
          exact ⟨⟨0,rfl,by omega⟩,selected⟩
        · obtain ⟨⟨i,hit,whereAt⟩,kept⟩ := (ih _).mp tail
          exact ⟨⟨i+1,hit,by omega⟩,kept⟩
      · rw [if_neg selected] at found
        obtain ⟨⟨i,hit,whereAt⟩,kept⟩ := (ih _).mp found
        exact ⟨⟨i+1,hit,by omega⟩,kept⟩
    · rintro ⟨⟨i,hit,whereAt⟩,kept⟩
      cases i with
      | zero =>
        cases Option.some.inj hit
        have here : rank = start+1 := by omega
        simp [kept,here]
      | succ i =>
        have later := (ih (start+1)).mpr ⟨⟨i,hit,by omega⟩,kept⟩
        by_cases selected : enabled head = true
        · exact if_pos selected ▸ List.mem_cons_of_mem _ later
        · exact if_neg selected ▸ later

private theorem activeRows_sorted (enabled : Point → Bool) (schedule : List Point) (start : Nat) :
    (activeRows enabled schedule start).Pairwise (fun a b => a.1 < b.1) := by
  induction schedule generalizing start with
  | nil => simp [activeRows]
  | cons point rest ih =>
    unfold activeRows
    split
    · apply List.pairwise_cons.mpr
      refine ⟨?_,ih _⟩
      rintro ⟨rank,cell⟩ found
      obtain ⟨⟨i,_,whereAt⟩,_⟩ := (mem_activeRows enabled rest (start+1) rank cell).mp found
      simp only [Prod.fst]
      omega
    · exact ih _

/-- Live writes indexed by their stable ranks, with immutable snapshots
sharing the untouched branches of the ordered tree. -/
structure ActiveWrites (geometry : WriteRanks schedule) (enabled : Point → Bool) where
  private mk ::
  private table : TreeMap Nat Point
  private exactAt : ∀ rank point, table[rank]? = some point ↔
    geometry.address point = some rank ∧ enabled point = true

@[inline] def ActiveWrites.prepare (geometry : WriteRanks schedule) (enabled : Point → Bool)
    (distinct : schedule.Nodup) : ActiveWrites geometry enabled :=
  let rows := activeRows enabled schedule 0
  ⟨TreeMap.ofList rows compare,by
    intro rank point
    have agrees : (rank,point) ∈ rows ↔ geometry.address point = some rank ∧ enabled point = true := by
      simp only [rows,mem_activeRows,geometry.address_exact distinct,Nat.zero_add]
    constructor
    · intro found
      exact agrees.mp (mapLookup_origin found)
    · intro found
      apply TreeMap.getElem?_ofList_of_mem (by exact compare_self)
      · exact (activeRows_sorted enabled schedule 0).imp (fun lt eq =>
          Nat.ne_of_lt lt (compare_eq_iff_eq.mp eq))
      · exact agrees.mpr found⟩

private def ActiveWrites.rows {geometry : WriteRanks schedule} {enabled : Point → Bool}
    (index : ActiveWrites geometry enabled) : List (Nat × Point) := index.table.toList

private theorem ActiveWrites.rows_eq {geometry : WriteRanks schedule} {enabled : Point → Bool}
    (index : ActiveWrites geometry enabled) (distinct : schedule.Nodup) :
    index.rows = activeRows enabled schedule 0 := by
  have ordered : index.rows.Pairwise (fun a b => a.1 < b.1) := by
    apply (TreeMap.ordered_keys_toList (t := index.table)).imp
    intro a b lt
    exact Nat.compare_eq_lt.mp lt
  apply sorted_ext (fun lt => Nat.lt_asymm lt) _ _ ordered (activeRows_sorted enabled schedule 0)
  rintro ⟨rank,point⟩
  simp only [rows,TreeMap.mem_toList_iff_getElem?_eq_some,index.exactAt,mem_activeRows,
    geometry.address_exact distinct,Nat.zero_add]

private theorem WriteRanks.address_unique {schedule : List Point} (geometry : WriteRanks schedule)
    (distinct : schedule.Nodup) (point other : Point) (rank : Nat)
    (a : geometry.address point = some rank) (b : geometry.address other = some rank) : point = other := by
  obtain ⟨i,atI,rfl⟩ := (geometry.address_exact distinct point rank).mp a
  obtain ⟨j,atJ,same⟩ := (geometry.address_exact distinct other (i+1)).mp b
  have equal : j = i := by omega
  exact Option.some.inj (atI.symm.trans (equal ▸ atJ))

private def ActiveWrites.put {geometry : WriteRanks schedule} {enabled : Point → Bool}
    (index : ActiveWrites geometry enabled) (rank : Nat) (point : Point) (next : Bool) : TreeMap Nat Point :=
  if next then index.table.insert rank point else index.table.erase rank

@[inline] def ActiveWrites.set {geometry : WriteRanks schedule} {before : Point → Bool}
    (index : ActiveWrites geometry before) (after : Point → Bool) (point : Point)
    (distinct : schedule.Nodup) (same : ∀ other ≠ point, after other = before other) : ActiveWrites geometry after :=
  if unchanged : after point = before point then
    ⟨index.table,by
      intro rank q
      rw [index.exactAt]
      by_cases here : q = point
      · rw [here,unchanged]
      · rw [same q here]⟩
  else
    match address : geometry.address point with
    | none =>
      ⟨index.table,by
        intro rank q
        rw [index.exactAt]
        by_cases here : q = point
        · simp [here,address]
        · rw [same q here]⟩
    | some rank =>
      ⟨index.put rank point (after point),by
        intro position q
        have past (away : position ≠ rank) :
            (geometry.address q = some position ∧ before q = true) ↔
              (geometry.address q = some position ∧ after q = true) := by
          by_cases here : q = point
          · subst q
            simp [address,Ne.symm away]
          · rw [same q here]
        unfold put
        by_cases atRank : position = rank
        · subst position
          have unique : geometry.address q = some rank ↔ q = point :=
            ⟨fun hit => geometry.address_unique distinct q point rank hit address,fun eq => eq.symm ▸ address⟩
          by_cases yes : after point = true
          · rw [if_pos yes,TreeMap.getElem?_insert_self,unique]
            constructor
            · intro found
              cases Option.some.inj found
              exact ⟨rfl,yes⟩
            · rintro ⟨rfl,_⟩
              rfl
          · rw [if_neg yes,TreeMap.getElem?_erase_self,unique]
            constructor
            · intro found
              cases found
            · rintro ⟨rfl,hit⟩
              exact (yes hit).elim
        · have cmp : compare rank position ≠ .eq := fun hit => atRank (compare_eq_iff_eq.mp hit).symm
          by_cases yes : after point = true
          · rw [if_pos yes,TreeMap.getElem?_insert,if_neg cmp,index.exactAt]
            exact past atRank
          · rw [if_neg yes,TreeMap.getElem?_erase,if_neg cmp,index.exactAt]
            exact past atRank⟩

def ActiveWrites.size {geometry : WriteRanks schedule} {enabled : Point → Bool}
    (index : ActiveWrites geometry enabled) : Nat :=
  index.table.size

open Std.DTreeMap.Internal in
private def selectWrite (i : Nat) : Impl Nat (fun _ => Point) → Option (Nat × Point)
  | .leaf => none
  | .inner _ rank point left right =>
    if i < left.size then selectWrite i left
    else if i = left.size then some (rank,point)
    else selectWrite (i-left.size-1) right

open Std.DTreeMap.Internal in
private theorem selectWrite_exact (tree : Impl Nat (fun _ => Point)) (balanced : tree.Balanced) (i : Nat) :
    selectWrite i tree = (Impl.Const.toList tree)[i]? := by
  induction tree generalizing i with
  | leaf => rfl
  | inner size rank point left right ihLeft ihRight =>
    simp only [selectWrite,Impl.Const.toList_eq_toListModel_map,Impl.toListModel_inner,List.map_append,List.map_cons]
    have leftLength : (left.toListModel.map (fun e => (e.1,e.2))).length = left.size := by
      rw [List.length_map,Impl.size_eq_length _ balanced.left]
    by_cases before : i < left.size
    · rw [if_pos before,List.getElem?_append_left (by simpa only [leftLength] using before),ihLeft balanced.left]
      exact Impl.Const.toList_eq_toListModel_map ▸ rfl
    · rw [if_neg before,List.getElem?_append_right (by rw [leftLength]; omega),leftLength]
      by_cases atRoot : i = left.size
      · simp [atRoot]
      · rw [if_neg atRoot,ihRight balanced.right,Impl.Const.toList_eq_toListModel_map]
        have succ : i-left.size = (i-left.size-1)+1 := by omega
        rw [succ]
        rfl

/-- Look up the zero-based ordinal of a live write by descending into
one subtree at each comparison. -/
def ActiveWrites.pick {geometry : WriteRanks schedule} {enabled : Point → Bool}
    (index : ActiveWrites geometry enabled) (i : Nat) : Option (Nat × Point) :=
  selectWrite i index.table.inner.inner

private theorem ActiveWrites.pick_exact {geometry : WriteRanks schedule} {enabled : Point → Bool}
    (index : ActiveWrites geometry enabled) (i : Nat) : index.pick i = index.rows[i]? :=
  selectWrite_exact _ index.table.inner.wf.balanced i

private theorem ActiveWrites.size_eq {geometry : WriteRanks schedule} {enabled : Point → Bool}
    (index : ActiveWrites geometry enabled) : index.size = index.rows.length :=
  TreeMap.length_toList.symm

-- The original check rank is carried by the recursion. The next write is
-- selected only if the current bucket passes.
private def runSelected (probe : CheckAt σ) (pick : Nat → Option (Nat × Point)) :
    Nat → Nat → Nat → Config → σ → Option Config × PrefixWork × σ
  | 0, _, rank, row, state =>
    let (passed,work,next) := probe rank row state
    (if passed then some row else none,{work with leafChecks := 1},next)
  | fuel+1, depth, rank, row, state =>
    let (passed,work,next) := probe rank row state
    if passed then
      match pick depth with
      | none => (none,{work with rejectedPrefixes := 1},next)
      | some (later,point) =>
        let (low,lowWork,afterLow) := runSelected probe pick fuel (depth+1) later (write row point false) next
        match low with
        | some grid => (some grid,lowWork.plus work,afterLow)
        | none =>
          let (high,highWork,afterHigh) := runSelected probe pick fuel (depth+1) later (write row point true) afterLow
          (high,(lowWork.plus work).plus highWork,afterHigh)
    else (none,{work with rejectedPrefixes := 1},next)

private theorem runSelected_eq (probe : CheckAt σ) (pick : Nat → Option (Nat × Point))
    (rows : List (Nat × Point)) (exactPick : ∀ i, pick i = rows[i]?) (outside : Nat)
    (remaining : List (Nat × Point)) (depth rank : Nat) (row : Config) (state : σ)
    (tail : remaining = rows.drop depth) (atRank : rank = ((0 :: rows.map Prod.fst)[depth]?).getD outside) :
    runSelected probe pick remaining.length depth rank row state =
      runWith (fun i => probe (((0 :: rows.map Prod.fst)[i]?).getD outside)) (fun _ => true)
        (remaining.map Prod.snd) depth row state := by
  induction remaining generalizing depth rank row state with
  | nil => simp only [List.length_nil,List.map_nil,runSelected,runWith,← atRank]
  | cons first rest ih =>
    rcases first with ⟨newRank,point⟩
    have hit : rows[depth]? = some (newRank,point) := by
      have first : ((newRank,point)::rest)[0]? = some (newRank,point) := rfl
      rwa [tail,List.getElem?_drop,Nat.add_zero] at first
    have later : rest = rows.drop (depth+1) := by
      rw [← List.drop_drop,← tail]
      rfl
    have nextRank : newRank = ((0 :: rows.map Prod.fst)[depth+1]?).getD outside := by
      rw [List.getElem?_cons_succ,List.getElem?_map,hit]
      rfl
    have deeper (row' : Config) (state' : σ) :=
      ih (depth+1) newRank row' state' later nextRank
    simp only [List.length_cons,List.map_cons,runSelected,runWith,← atRank,exactPick,hit,if_true,deeper]

private theorem drop_active (enabled : Point → Bool) (schedule : List Point) (depth : Nat) :
    (schedule.filter enabled).drop (((schedule.take depth).filter enabled).length) =
      (schedule.drop depth).filter enabled := by
  have whole := congrArg (List.filter enabled) (List.take_append_drop depth schedule)
  rw [List.filter_append] at whole
  exact whole ▸ List.drop_left

private theorem ready_filter_le (enabled : Point → Bool) (schedule : List Point)
    (q : LocalClause Point) (included : ∀ p ∈ q.sites, enabled p = true) (depth : Nat) :
    guardDepth schedule q ≤ depth ↔
      guardDepth (schedule.filter enabled) q ≤ ((schedule.take depth).filter enabled).length := by
  rw [guardDepth,guardDepth,ready_iff,ready_iff,drop_active]
  simp only [List.mem_filter]
  exact ⟨fun stable point used found => stable point used found.1,
    fun stable point used found => stable point used ⟨found,included point used⟩⟩

private def rankProjection (schedule : List Point) (enabled : Point → Bool) : Array Nat :=
  (0 :: activeCuts enabled schedule 0).toArray

private theorem ready_filter_eq (enabled : Point → Bool) (schedule : List Point)
    (q : LocalClause Point) (included : ∀ p ∈ q.sites, enabled p = true) (depth : Nat) :
    guardDepth schedule q = ((rankProjection schedule enabled)[depth]?).getD (schedule.length+1) ↔
      guardDepth (schedule.filter enabled) q = depth := by
  cases depth with
  | zero =>
    simp only [rankProjection,List.getElem?_toArray,List.getElem?_cons_zero,Option.getD_some]
    simpa only [Nat.le_zero,List.take_zero,List.filter_nil,List.length_nil] using
      ready_filter_le enabled schedule q included 0
  | succ d =>
    simp only [rankProjection,List.getElem?_toArray,List.getElem?_cons_succ]
    cases hit : (activeCuts enabled schedule 0)[d]? with
    | none =>
      have tooHigh : (schedule.filter enabled).length ≤ d := by
        simpa only [activeCuts_length] using List.getElem?_eq_none_iff.mp hit
      have within (steps : List Point) : guardDepth steps q ≤ steps.length := by
        exact (ready_iff steps q steps.length).mpr (by simp)
      have stable := within schedule
      have compact := within (schedule.filter enabled)
      simp only [Option.getD_none]
      omega
    | some atDepth =>
      obtain ⟨i,whereAt,before,after⟩ := activeCuts_origin enabled schedule hit
      have prev := ready_filter_le enabled schedule q included i
      have next := ready_filter_le enabled schedule q included (i+1)
      rw [before] at prev
      rw [after] at next
      simp only [Option.getD_some]
      omega

/-- Compile only the projection to a dense write sequence. Guard buckets
remain indexed by their stable positions and disabled slots are omitted. -/
@[inline] def RankedGuards.query {n : Nat} {rank : Fin n → Nat} (layout : RankedGuards rank)
    (schedule : List Point) (enabled : Point → Bool) (probe : GuardProbe (Fin n) σ) (row : Config) (state : σ) :
    Option Config × σ × PrefixWork :=
  let projection := rankProjection schedule enabled
  let outside := schedule.length+1
  let (answer,work,next) := runWith (fun depth config => checkNamed probe config
    (layout.bucket (projection[depth]?.getD outside))) (fun _ => true) (schedule.filter enabled) 0 row state
  (answer,next,work)

theorem RankedGuards.query_exact {n : Nat} {rank : Fin n → Nat} (layout : RankedGuards rank)
    (schedule : List Point) (enabled : Point → Bool) (probe : GuardProbe (Fin n) σ)
    (tree : SeparatorTree Point) (denote : Fin n → LocalClause Point)
    (ordered : tree.localClauses = (List.finRange n).map denote)
    (ranks : ∀ i, rank i = guardDepth schedule (denote i))
    (included : ∀ i, ∀ point ∈ (denote i).sites, enabled point = true)
    (sound : ∀ i row state, (probe i row state).1 = (denote i).accepts row) (row : Config) (state : σ) :
    let found := layout.query schedule enabled probe row state
    let direct := (PrefixPlan.compile tree (schedule.filter enabled)).search row
    found.1 = direct.1 ∧ found.2.2.trace = direct.2.trace := by
  apply runWith_exact
  intro depth config prior
  let original := ((rankProjection schedule enabled)[depth]?).getD (schedule.length+1)
  let plan := PrefixPlan.compile tree (schedule.filter enabled)
  have guards : (layout.bucket original).map denote = plan.guardsAt depth := by
    rw [RankedGuards.bucket_exact,PrefixPlan.guardsAt_compile,ordered,List.filter_map]
    apply congrArg (List.map denote)
    apply List.filter_congr
    intro i _
    simp only [Function.comp_def,ranks,original]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using ready_filter_eq enabled schedule (denote i) (included i) depth
  change _ = (checkGuards config (plan.guardsAt depth)).1 ∧
    _ = (checkGuards config (plan.guardsAt depth)).2 ∧ _
  rw [← guards]
  exact checkNamed_exact probe denote sound config _ prior

theorem RankedGuards.query_entries {n : Nat} {rank : Fin n → Nat} (layout : RankedGuards rank)
    (schedule : List Point) (enabled : Point → Bool) (probe : GuardProbe (Fin n) σ) (size : σ → Nat)
    (charge : ∀ key row state, let result := probe key row state
      size result.2.2 = size state + (if result.2.1 then 0 else 1)) (row : Config) (state : σ) :
    let found := layout.query schedule enabled probe row state
    size found.2.1 + found.2.2.cacheHits = size state + found.2.2.guardChecks :=
  runWith_charge _ (fun _ => true) size (fun _ config prior => checkNamed_charge probe size charge config _ prior)
    (schedule.filter enabled) 0 row state

/-- Search through a persistent active-write index. A rejected prefix
never constructs or inspects the remaining write sequence. -/
@[inline] def RankedGuards.queryLive {n : Nat} {rank : Fin n → Nat} {schedule : List Point}
    {geometry : WriteRanks schedule} {enabled : Point → Bool} (layout : RankedGuards rank)
    (active : ActiveWrites geometry enabled) (probe : GuardProbe (Fin n) σ) (row : Config) (state : σ) :
    Option Config × σ × PrefixWork :=
  let (answer,work,next) := runSelected (fun depth config => checkNamed probe config (layout.bucket depth))
    active.pick active.size 0 0 row state
  (answer,next,work)

theorem RankedGuards.queryLive_eq {n : Nat} {rank : Fin n → Nat} {schedule : List Point}
    {geometry : WriteRanks schedule} {enabled : Point → Bool} (layout : RankedGuards rank)
    (active : ActiveWrites geometry enabled) (distinct : schedule.Nodup)
    (probe : GuardProbe (Fin n) σ) (row : Config) (state : σ) :
    layout.queryLive active probe row state = layout.query schedule enabled probe row state := by
  unfold queryLive query
  dsimp only
  rw [active.size_eq]
  rw [runSelected_eq _ active.pick active.rows active.pick_exact (schedule.length+1) active.rows
    0 0 row state List.drop_zero.symm rfl]
  simp only [active.rows_eq distinct,activeRows_points,activeRows_cuts,rankProjection,List.getElem?_toArray]

theorem GuardLayout.query_entries {schedule : List Point} {keys : List κ} {support : κ → List Point}
    (layout : GuardLayout schedule keys support) (probe : GuardProbe κ σ) (size : σ → Nat)
    (charge : ∀ key row state, let result := probe key row state
      size result.2.2 = size state + (if result.2.1 then 0 else 1)) (row : Config) (state : σ) :
    let found := layout.query probe row state
    size found.2.1 + found.2.2.cacheHits = size state + found.2.2.guardChecks :=
  runWith_charge _ (fun _ => true) size (fun depth config state => checkNamed_charge probe size charge config
    (atDepth layout.buckets depth) state) schedule 0 row state

/-- On a cache miss exactly one guard key is added. A hit leaves the size
unchanged, including hits encountered during a failed search. -/
theorem PrefixMemo.query_entries {plan : PrefixPlan tree} (memo : PrefixMemo plan) (row : Config) :
    let result := memo.query row
    result.2.1.entries + result.2.2.cacheHits = memo.entries + result.2.2.guardChecks :=
  runWith_charge (checkAt plan) (fun _ => true) entries
    (fun depth config state => (check_spec plan depth config _ 0 List.drop_zero.symm state).2.2.2.2)
    plan.schedule 0 row memo

def freeWrites (tree : SeparatorTree Point) (boundary : List Point) : List Point :=
  let pinned := TreeSet.ofList boundary
  tree.scope.filter fun point => !pinned.contains point

theorem freeWrites_filter (before after : SeparatorTree Point) (outer inner : List Point)
    (enabled : Point → Bool) (scope : before.scope.filter enabled = after.scope)
    (boundary : ∀ p, p ∈ inner ↔ p ∈ outer ∧ enabled p = true) :
    (before.freeWrites outer).filter enabled = after.freeWrites inner := by
  simp only [freeWrites,← scope,List.filter_filter]
  apply List.filter_congr
  intro point _
  have found : (TreeSet.ofList inner).contains point = ((TreeSet.ofList outer).contains point && enabled point) := by
    apply Bool.eq_iff_iff.mpr
    simp only [TreeSet.contains_ofList,List.contains_iff_mem,Bool.and_eq_true,boundary]
  rw [found]
  generalize (TreeSet.ofList outer).contains point = selected
  generalize enabled point = allowed
  cases selected <;> cases allowed <;> rfl

private theorem mem_freeWrites (tree : SeparatorTree Point) (boundary : List Point) (point : Point) :
    point ∈ freeWrites tree boundary ↔ point ∈ tree.scope ∧ point ∉ boundary := by
  simp only [freeWrites,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,
    TreeSet.contains_ofList,List.contains_iff_mem]

/-- Use the tree's existing scope order, retaining each external address as
a fixed value and allowing writes only to free addresses. -/
def PrefixPlan.withBoundary (tree : SeparatorTree Point) (boundary : List Point) : PrefixPlan tree :=
  compile tree (freeWrites tree boundary)

theorem PrefixPlan.retarget_withBoundary {lo hi : SeparatorTree Point} (boundary : List Point)
    (clauses : lo.localClauses = hi.localClauses) (scope : lo.scope = hi.scope) :
    (withBoundary lo boundary).retarget clauses = withBoundary hi boundary := by
  unfold withBoundary compile retarget freeWrites
  simp only [clauses,scope]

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

import CVLab.SeparatorWires
import CVLab.SeparatorWitnessTable
import CVLab.SeparatorGeometry
import CVLab.SiteKeyView
import Std.Data.TreeMap.Lemmas

namespace CVLab.SeparatorTree

open Std

private def freeSites (sites boundary : List Point) : List Point :=
  sites.filter fun point => !boundary.contains point

private theorem mem_freeSites {sites boundary : List Point} {point : Point} :
    point ∈ freeSites sites boundary ↔ point ∈ sites ∧ point ∉ boundary := by simp [freeSites]

/-- A witness retains the two shared children selected at each join. -/
inductive Witness where
  | leaf (seed : Config)
  | merge (scope : WitnessScope) (left right : Witness)

def Witness.join (leftScope : List Point) (left right : Witness) : Witness :=
  .merge (.plain leftScope) left right

@[nospecialize] def Witness.read : Witness → Config
  | .leaf seed => seed
  | .merge scope left right => fun point =>
    if point ∈ scope.sites then left.read point else right.read point

theorem Witness.read_merge (scope : WitnessScope) (left right : Witness) :
    (Witness.merge scope left right).read = pasteRegion scope.sites left.read right.read := by
  funext point
  by_cases inside : point ∈ scope.sites <;> simp [read,pasteRegion,inside]

theorem Witness.read_join (sites : List Point) (left right : Witness) :
    (Witness.join sites left right).read = pasteRegion sites left.read right.read :=
  read_merge (.plain sites) left right

/-- Counts joins traversed by a point read. A leaf can have its own local
read cost, and a join can scan more than one address. -/
@[nospecialize] def Witness.readDepth : Witness → Point → Nat
  | .leaf _, _ => 0
  | .merge scope left right, point =>
    1 + if point ∈ scope.sites then left.readDepth point else right.readDepth point

def Witness.height : Witness → Nat
  | .leaf _ => 0
  | .merge _ left right => 1 + max left.height right.height

theorem Witness.readDepth_le (witness : Witness) (point : Point) : witness.readDepth point ≤ witness.height := by
  induction witness with
  | leaf _ => exact Nat.le_refl _
  | merge scope left right hl hr =>
    rw [readDepth,height]
    split
    · exact Nat.add_le_add_left (Nat.le_trans hl (Nat.le_max_left ..)) _
    · exact Nat.add_le_add_left (Nat.le_trans hr (Nat.le_max_right ..)) _

/-- An indexed witness stores the finite address overrides and a leaf
reader for all other addresses. -/
structure Witness.PointIndex where
  private mk ::
  private overrides : TreeMap Point Bool
  private fallback : Config

def Witness.PointIndex.read (index : Witness.PointIndex) (point : Point) : Bool :=
  match index.overrides[point]? with
  | some value => value
  | none => index.fallback point

def Witness.PointIndex.entries (index : Witness.PointIndex) : Nat := index.overrides.size

def Witness.PointIndex.hasOverride (index : Witness.PointIndex) (point : Point) : Bool :=
  index.overrides[point]?.isSome

private theorem Witness.overlay_get (fixed : List (Point × Bool)) (prior : TreeMap Point Bool) (point : Point) :
    (fixed.foldr (fun entry map => map.insert entry.1 entry.2) prior)[point]? =
      ((fixed.find? (fun entry => entry.1 == point)).map Prod.snd).or prior[point]? := by
  induction fixed with
  | nil => rfl
  | cons entry rest ih =>
    rw [List.foldr_cons,TreeMap.getElem?_insert]
    by_cases same : entry.1 = point
    · have cmp : compare entry.1 point = .eq := compare_eq_iff_eq.mpr same
      simp [List.find?_cons,same,cmp]
    · have cmp : compare entry.1 point ≠ .eq := fun equal => same (compare_eq_iff_eq.mp equal)
      simp [List.find?_cons,same,cmp,ih]

/-- Add higher-priority fixed values. The first occurrence of an address
in the list wins, and the original fallback is retained. -/
def Witness.PointIndex.overlay (index : Witness.PointIndex) (fixed : List (Point × Bool)) : Witness.PointIndex :=
  ⟨fixed.foldr (fun entry map => map.insert entry.1 entry.2) index.overrides,index.fallback⟩

theorem Witness.PointIndex.overlay_read (index : Witness.PointIndex) (fixed : List (Point × Bool)) (point : Point) :
    (index.overlay fixed).read point =
      match (fixed.find? (fun entry => entry.1 == point)).map Prod.snd with
      | some value => value
      | none => index.read point := by
  unfold overlay read
  dsimp only
  rw [overlay_get]
  cases (fixed.find? (fun entry => entry.1 == point)).map Prod.snd <;> rfl

theorem Witness.PointIndex.overlay_entries_le (index : Witness.PointIndex) (fixed : List (Point × Bool)) :
    (index.overlay fixed).entries ≤ index.entries + fixed.length := by
  unfold overlay entries
  dsimp only
  induction fixed with
  | nil => exact Nat.le_refl _
  | cons entry rest ih =>
    rw [List.foldr_cons]
    have added := TreeMap.size_insert_le
      (t := rest.foldr (fun entry map => map.insert entry.1 entry.2) index.overrides)
      (k := entry.1) (v := entry.2)
    simp only [List.length_cons]
    omega

private def Witness.install (sites : List Point) (value : Config) (prior : TreeMap Point Bool) : TreeMap Point Bool :=
  sites.foldl (fun map point => map.insert point (value point)) prior

private theorem Witness.install_get (sites : List Point) (value : Config) (prior : TreeMap Point Bool) (point : Point) :
    (install sites value prior)[point]? = if point ∈ sites then some (value point) else prior[point]? := by
  induction sites generalizing prior with
  | nil => rfl
  | cons site tail ih =>
    rw [install,List.foldl_cons,← install,ih]
    by_cases later : point ∈ tail
    · simp [later]
    · by_cases same : site = point
      · subst site
        simp [TreeMap.getElem?_insert_self]
      · have cmp : compare site point ≠ .eq := fun equal => same (compare_eq_iff_eq.mp equal)
        have reverse : point ≠ site := Ne.symm same
        simp [later,reverse,TreeMap.getElem?_insert,cmp]

private theorem Witness.install_size (sites : List Point) (value : Config) (prior : TreeMap Point Bool) :
    (install sites value prior).size ≤ prior.size + sites.length := by
  induction sites generalizing prior with
  | nil => exact Nat.le_refl _
  | cons site tail ih =>
    rw [install,List.foldl_cons,← install]
    have count := ih (prior.insert site (value site))
    have added := TreeMap.size_insert_le (t := prior) (k := site) (v := value site)
    simp only [List.length_cons]
    omega

/-- Compile the original left-priority joins into an ordered point
index. A miss invokes the rightmost leaf reader. -/
@[nospecialize] def Witness.index : Witness → Witness.PointIndex
  | .leaf seed => ⟨∅,seed⟩
  | .merge scope left right =>
    let lhs := left.index
    let rhs := right.index
    ⟨install scope.sites lhs.read rhs.overrides,rhs.fallback⟩

theorem Witness.index_read (witness : Witness) : witness.index.read = witness.read := by
  induction witness with
  | leaf seed =>
    funext point
    simp only [index,PointIndex.read,TreeMap.getElem?_emptyc,read]
  | merge scope left right hl hr =>
    funext point
    simp only [index,PointIndex.read,install_get,read]
    by_cases inside : point ∈ scope.sites
    · simpa only [if_pos inside] using congrFun hl point
    · simpa only [if_neg inside,PointIndex.read] using congrFun hr point

/-- Sum of left-scope list lengths. Each occurrence submits one index
insertion and reads its value from the prepared left index. -/
def Witness.indexWrites : Witness → Nat
  | .leaf _ => 0
  | .merge scope left right => left.indexWrites + right.indexWrites + scope.sites.length

theorem Witness.index_entries_le (witness : Witness) : witness.index.entries ≤ witness.indexWrites := by
  induction witness with
  | leaf _ => exact Nat.le_refl _
  | merge scope left right _ ih =>
    have writes := install_size scope.sites left.index.read right.index.overrides
    change right.index.overrides.size ≤ right.indexWrites at ih
    change (install scope.sites left.index.read right.index.overrides).size ≤ _
    rw [indexWrites]
    omega

def Witness.overrideSites : Witness → List Point
  | .leaf _ => []
  | .merge scope _ right => regionUnion scope.sites right.overrideSites

theorem Witness.index_hasOverride (witness : Witness) (point : Point) :
    witness.index.hasOverride point = true ↔ point ∈ witness.overrideSites := by
  induction witness with
  | leaf _ => simp [index,PointIndex.hasOverride,TreeMap.getElem?_emptyc,overrideSites]
  | merge scope left right _ ih =>
    simp only [index,PointIndex.hasOverride,install_get,overrideSites,mem_regionUnion]
    by_cases inside : point ∈ scope.sites
    · simp [inside]
    · simpa only [if_neg inside,false_or,inside] using ih

private def prefixTail : List Point → List Point → Nat → Option (List Point) × Nat
  | [], longer, checked => (some longer,checked)
  | a::as, b::bs, checked => if a = b then prefixTail as bs (checked+1) else (none,checked+1)
  | _::_, [], checked => (none,checked)

private theorem prefixTail_split (first whole rest : List Point) (checked : Nat)
    (found : (prefixTail first whole checked).1 = some rest) :
    whole = first ++ rest := by
  induction first generalizing whole checked with
  | nil => exact Option.some.inj found
  | cons site tail ih =>
    cases whole with
    | nil => cases found
    | cons other more =>
      simp only [prefixTail] at found
      split at found
      · rename_i eq
        rw [eq,List.cons_append,ih more _ found]
      · cases found

private theorem prefixTail_checks (first whole : List Point) (checked : Nat) :
    (prefixTail first whole checked).2 ≤ checked + whole.length := by
  induction first generalizing whole checked with
  | nil => exact Nat.le_add_right _ _
  | cons a as ih =>
    cases whole with
    | nil => exact Nat.le_refl _
    | cons b bs =>
      simp only [prefixTail,List.length_cons]
      split
      · have bound := ih bs (checked+1)
        omega
      · dsimp only
        omega

private structure PrefixCheck (before sites : List Point) where
  suffix : Option (List Point)
  comparisons : Nat
  preparedChecks : Nat
  preparedHits : Nat
  exact : ∀ rest, suffix = some rest → sites = before ++ rest
  comparisons_le : comparisons ≤ sites.length

private def PrefixCheck.scan (before sites : List Point) : PrefixCheck before sites :=
  let result := prefixTail before sites 0
  ⟨result.1,result.2,0,0,fun suffix hit => prefixTail_split before sites suffix 0 hit,
    by simpa only [Nat.zero_add] using prefixTail_checks before sites 0⟩

private def WitnessScope.checkPrefix (scope : WitnessScope) (before : List Point) : PrefixCheck before scope.sites :=
  if empty : before = [] then
    ⟨some scope.sites,0,0,0,fun _ hit => by simpa only [empty,List.nil_append] using Option.some.inj hit,Nat.zero_le _⟩
  else
    match scope with
    | .plain sites => PrefixCheck.scan before sites
    | .grown expected suffix sites exact =>
      letI := withPtrEqDecEq before expected (fun _ => inferInstance)
      if same : before = expected then
        ⟨some suffix,0,1,1,fun _ hit => (exact.trans (congrArg (· ++ suffix) same.symm)).trans
          (congrArg (before ++ ·) (Option.some.inj hit)),Nat.zero_le _⟩
      else
        { PrefixCheck.scan before sites with preparedChecks := 1 }

/-- A prepared point index with the number of calls to map insertion.
An optional address list records the whole domain when it is already
available from a join or leaf. -/
structure Witness.IndexBuild where
  private mk ::
  index : Witness.PointIndex
  writes : Nat
  prefixChecks : Nat
  preparedChecks : Nat
  preparedHits : Nat
  private layout : Option (List Point)
  private layout_exact : ∀ list, layout = some list →
    ∀ point, index.overrides[point]?.isSome = true ↔ point ∈ list

private def Witness.IndexBuild.rebuild (left right : Witness.IndexBuild) (sites : List Point) : Witness.IndexBuild :=
  let result : Witness.PointIndex := ⟨install sites left.index.read right.index.overrides,right.index.fallback⟩
  ⟨result,left.writes+right.writes+sites.length,left.prefixChecks+right.prefixChecks,
    left.preparedChecks+right.preparedChecks,left.preparedHits+right.preparedHits,
    if right.index.overrides.isEmpty then some sites else none,by
    intro list listed point
    split at listed
    · rename_i empty
      cases listed
      change (install sites left.index.read right.index.overrides)[point]?.isSome = true ↔ point ∈ sites
      rw [install_get,TreeMap.getElem?_of_isEmpty empty]
      by_cases inside : point ∈ sites <;> simp [inside]
    · cases listed⟩

private def Witness.IndexBuild.extend (left right : Witness.IndexBuild) (sites before suffix : List Point)
    (layout : left.layout = some before) (whole : sites = before ++ suffix) : Witness.IndexBuild :=
  let result : Witness.PointIndex := ⟨install suffix left.index.read left.index.overrides,right.index.fallback⟩
  ⟨result,left.writes+right.writes+suffix.length,left.prefixChecks+right.prefixChecks,
    left.preparedChecks+right.preparedChecks,left.preparedHits+right.preparedHits,some sites,by
    intro list listed point
    cases listed
    change (install suffix left.index.read left.index.overrides)[point]?.isSome = true ↔ point ∈ sites
    rw [install_get,whole,List.mem_append]
    by_cases inside : point ∈ suffix
    · simp [inside]
    · simp [inside,left.layout_exact before layout point]⟩

private theorem Witness.IndexBuild.rebuild_read (left right : Witness.IndexBuild) (sites : List Point) :
    (left.rebuild right sites).index.read = pasteRegion sites left.index.read right.index.read := by
  funext point
  simp only [rebuild,PointIndex.read,install_get,pasteRegion]
  by_cases inside : point ∈ sites <;> simp [inside]

private theorem Witness.IndexBuild.extend_read (left right : Witness.IndexBuild) (sites before suffix : List Point)
    (layout : left.layout = some before) (whole : sites = before ++ suffix)
    (empty : right.index.overrides.isEmpty = true) :
    (left.extend right sites before suffix layout whole).index.read = pasteRegion sites left.index.read right.index.read := by
  funext point
  simp only [extend,PointIndex.read,install_get,pasteRegion,whole,List.mem_append,TreeMap.getElem?_of_isEmpty empty]
  by_cases appended : point ∈ suffix
  · simp [appended]
  · cases hit : left.index.overrides[point]? with
    | none =>
      have absent : point ∉ before := by
        intro included
        have yes := (left.layout_exact before layout point).mpr included
        simp [hit] at yes
      simp [appended,absent,hit]
    | some bit =>
      have present : point ∈ before := (left.layout_exact before layout point).mp (by simp [hit])
      simp [appended,present,hit]

private def Witness.IndexBuild.combine (left right : Witness.IndexBuild) (scope : WitnessScope) : Witness.IndexBuild :=
  let sites := scope.sites
  if right.index.overrides.isEmpty then
    match layout : left.layout with
    | some before =>
      let checked := scope.checkPrefix before
      let result := match split : checked.suffix with
        | some suffix => left.extend right sites before suffix layout (checked.exact suffix split)
        | none => left.rebuild right sites
      { result with prefixChecks := result.prefixChecks + checked.comparisons
                    preparedChecks := result.preparedChecks + checked.preparedChecks
                    preparedHits := result.preparedHits + checked.preparedHits }
    | none => left.rebuild right sites
  else left.rebuild right sites

private theorem Witness.IndexBuild.combine_read (left right : Witness.IndexBuild) (scope : WitnessScope) :
    (left.combine right scope).index.read = pasteRegion scope.sites left.index.read right.index.read := by
  unfold combine
  dsimp only
  split
  · rename_i empty
    split
    · dsimp only
      split
      · exact extend_read _ _ _ _ _ _ _ empty
      · exact rebuild_read _ _ _
    · exact rebuild_read _ _ _
  · exact rebuild_read _ _ _

/-- Use the left map directly when it accounts for a prefix and there
are no right overrides. Other joins use the general overlay. -/
@[nospecialize] def Witness.indexShared : Witness → Witness.IndexBuild
  | .leaf seed => ⟨⟨∅,seed⟩,0,0,0,0,some [],by simp [TreeMap.getElem?_emptyc]⟩
  | .merge scope left right => left.indexShared.combine right.indexShared scope

theorem Witness.indexShared_read (witness : Witness) : witness.indexShared.index.read = witness.read := by
  induction witness with
  | leaf _ =>
    funext point
    simp only [indexShared,PointIndex.read,TreeMap.getElem?_emptyc,read]
  | merge scope left right hl hr =>
    simp only [indexShared,IndexBuild.combine_read,hl,hr,read_merge]

private theorem Witness.IndexBuild.combine_cost (left right : Witness.IndexBuild) (scope : WitnessScope)
    (hl : left.index.entries ≤ left.writes) (hr : right.index.entries ≤ right.writes) :
    (left.combine right scope).index.entries ≤ (left.combine right scope).writes ∧
      (left.combine right scope).writes ≤ left.writes + right.writes + scope.sites.length := by
  have rebuild : (left.rebuild right scope.sites).index.entries ≤ right.index.entries + scope.sites.length :=
    install_size scope.sites left.index.read right.index.overrides
  unfold combine
  dsimp only
  split
  · split
    · dsimp only
      split
      · rename_i before _ suffix located
        have whole := (scope.checkPrefix before).exact suffix located
        have len : scope.sites.length = before.length + suffix.length := by rw [whole,List.length_append]
        have reused := install_size suffix left.index.read left.index.overrides
        change (install suffix left.index.read left.index.overrides).size ≤ left.index.entries + suffix.length at reused
        simp only [extend,PointIndex.entries]
        omega
      · simp only [IndexBuild.rebuild] at rebuild ⊢
        omega
    · simp only [IndexBuild.rebuild] at rebuild ⊢
      omega
  · simp only [IndexBuild.rebuild] at rebuild ⊢
    omega

theorem Witness.indexShared_cost (witness : Witness) :
    witness.indexShared.index.entries ≤ witness.indexShared.writes ∧
      witness.indexShared.writes ≤ witness.indexWrites := by
  induction witness with
  | leaf _ => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | merge scope left right hl hr =>
    simp only [indexShared,indexWrites]
    obtain ⟨cap,writes⟩ := IndexBuild.combine_cost left.indexShared right.indexShared scope hl.1 hr.1
    have leftBound := hl.2
    have rightBound := hr.2
    exact ⟨cap,by omega⟩

theorem Witness.indexShared_prefixChecks_le (witness : Witness) :
    witness.indexShared.prefixChecks ≤ witness.indexWrites := by
  induction witness with
  | leaf _ => exact Nat.le_refl _
  | merge scope left right hl hr =>
    rw [indexWrites]
    unfold indexShared IndexBuild.combine
    dsimp only
    split
    · split
      · rename_i before _
        have bound := (scope.checkPrefix before).comparisons_le
        dsimp only
        split <;> simp only [IndexBuild.extend,IndexBuild.rebuild]
        all_goals omega
      · simp only [IndexBuild.rebuild]
        omega
    · simp only [IndexBuild.rebuild]
      omega

private def ValidAnswer (tree : SeparatorTree Point) (boundary : List Point) (pin : Config) :
    Option Witness → Prop
  | none => ¬ tree.realizes boundary pin
  | some seed => tree.accepts seed.read = true ∧ ∀ point ∈ boundary, seed.read point = pin point

structure CacheWork where
  hits : Nat := 0
  misses : Nat := 0
  attempts : Nat := 0
  deriving Repr

private def CacheWork.plus (a b : CacheWork) : CacheWork :=
  ⟨a.hits+b.hits,a.misses+b.misses,a.attempts+b.attempts⟩

private structure Trial (σ : Type) where
  answer : Option Witness
  next : σ
  work : CacheWork

private def update (base : Config) (site : Point) (value : Bool) : Config :=
  fun point => if point = site then value else base point

/-- Visit assignments depth first, keeping the latest child snapshots even
when a candidate fails. No list of potential assignments is constructed. -/
private def visitAssignments (write : κ → Bool → ρ → ρ) (test : ρ → σ → Trial σ) :
    List κ → ρ → σ → Trial σ
  | [], base, state =>
    let result := test base state
    { result with work := {result.work with attempts := result.work.attempts+1} }
  | site::rest, base, state =>
    let first := visitAssignments write test rest (write site false base) state
    if first.answer.isSome then first else
      let second := visitAssignments write test rest (write site true base) first.next
      { second with work := first.work.plus second.work }

private abbrev search (test : Config → σ → Trial σ) : List Point → Config → σ → Trial σ :=
  visitAssignments (fun site value base => update base site value) test

private theorem visitAssignments_map (write : κ → Bool → ρ → ρ) (use : κ' → Bool → γ → γ)
    (test : ρ → σ → Trial σ) (observe : γ → σ → Trial σ) (label : κ' → κ) (represent : ρ → γ)
    (steps : ∀ step value prior, use step value (represent prior) = represent (write (label step) value prior))
    (trials : ∀ row current, observe (represent row) current = test row current)
    (sites : List κ') (base : ρ) (state : σ) :
    visitAssignments use observe sites (represent base) state =
      visitAssignments write test (sites.map label) base state := by
  induction sites generalizing base state with
  | nil => simp only [List.map_nil,visitAssignments,trials]
  | cons first rest ih => simp only [List.map_cons,visitAssignments,steps,ih]

/-- Visit the same branches without retaining the incoming row through each
recursive call. A failed branch restores its entry row. A successful
branch ends the search and needs no restoration. -/
private def rewindAssignments (write : κ → Bool → ρ → ρ) (mark : κ → ρ → δ)
    (restore : κ → δ → ρ → ρ) (test : ρ → σ → Trial σ) :
    List κ → ρ → σ → ρ × Trial σ
  | [], base, state =>
    let result := test base state
    (base,{result with work := {result.work with attempts := result.work.attempts+1}})
  | site::rest, base, state =>
    let prior := mark site base
    let first := rewindAssignments write mark restore test rest (write site false base) state
    if first.2.answer.isSome then first else
      let second := rewindAssignments write mark restore test rest (write site true first.1) first.2.next
      let result := {second.2 with work := first.2.work.plus second.2.work}
      (if second.2.answer.isSome then second.1 else restore site prior second.1,result)

private theorem rewindAssignments_correct (write : κ → Bool → ρ → ρ) (mark : κ → ρ → δ)
    (restore : κ → δ → ρ → ρ) (test : ρ → σ → Trial σ) (good : ρ → Prop)
    (keeps : ∀ site value base, good base → good (write site value base))
    (overwrites : ∀ site base, good base → write site true (write site false base) = write site true base)
    (restores : ∀ site base, good base → restore site (mark site base) (write site true base) = base)
    (sites : List κ) (base : ρ) (state : σ) (valid : good base) :
    (rewindAssignments write mark restore test sites base state).2 = visitAssignments write test sites base state ∧
      ((rewindAssignments write mark restore test sites base state).2.answer.isSome = false →
        (rewindAssignments write mark restore test sites base state).1 = base) := by
  induction sites generalizing base state with
  | nil => simp [rewindAssignments,visitAssignments]
  | cons site rest ih =>
    let low := rewindAssignments write mark restore test rest (write site false base) state
    have lowCorrect := ih (write site false base) state (keeps site false base valid)
    change low.2 = visitAssignments write test rest (write site false base) state ∧
      (low.2.answer.isSome = false → low.1 = write site false base) at lowCorrect
    rw [rewindAssignments,visitAssignments,← lowCorrect.1]
    change (if low.2.answer.isSome = true then low else _).2 = (if low.2.answer.isSome = true then low.2 else _) ∧
      ((if low.2.answer.isSome = true then low else _).2.answer.isSome = false →
        (if low.2.answer.isSome = true then low else _).1 = base)
    cases accepted : low.2.answer.isSome with
    | true => simp [accepted]
    | false =>
      rw [if_neg (by simp [accepted]),if_neg (by simp [accepted])]
      have highBase : write site true low.1 = write site true base := by
        rw [lowCorrect.2 accepted,overwrites site base valid]
      let high := rewindAssignments write mark restore test rest (write site true base) low.2.next
      have highCorrect := ih (write site true base) low.2.next (keeps site true base valid)
      change high.2 = visitAssignments write test rest (write site true base) low.2.next ∧
        (high.2.answer.isSome = false → high.1 = write site true base) at highCorrect
      rw [highBase,← highCorrect.1]
      constructor
      · rfl
      · change high.2.answer.isSome = false → (if high.2.answer.isSome = true then high.1 else restore site (mark site base) high.1) = base
        intro failed
        rw [if_neg (by simp [failed]),highCorrect.2 failed,restores site base valid]

private theorem search_sound {property : Witness → Prop} (test : Config → σ → Trial σ) (sites : List Point) (base : Config) (state : σ)
    (valid : ∀ pin cache seed, (test pin cache).answer = some seed → property seed)
    {seed : Witness} (found : (search test sites base state).answer = some seed) : property seed := by
  induction sites generalizing base state with
  | nil => exact valid base state seed found
  | cons site rest ih =>
    rw [search,visitAssignments] at found
    split at found
    · exact ih _ _ found
    · exact ih _ _ found

private theorem search_complete (test : Config → σ → Trial σ) (sites scope : List Point) (target base : Config)
    (state : σ) (outside : ∀ point ∈ scope, point ∉ sites → base point = target point)
    (valid : ∀ row cache, (∀ point ∈ scope, row point = target point) → (test row cache).answer.isSome = true) :
    (search test sites base state).answer.isSome = true := by
  induction sites generalizing base state with
  | nil => exact valid base state (fun point listed => outside point listed List.not_mem_nil)
  | cons site rest ih =>
    have keeps : ∀ point ∈ scope, point ∉ rest → update base site (target site) point = target point := by
      intro point listed later
      by_cases same : point = site
      · simp [update,same]
      · exact (if_neg same).trans (outside point listed (by simp [same,later]))
    rw [search,visitAssignments]
    split
    · assumption
    · rename_i missing
      cases bit : target site with
      | false => exact (missing (by simpa only [bit] using ih _ state keeps)).elim
      | true => simpa only [bit] using ih _ _ keeps

private def CodeAnswer (tree : SeparatorTree Point) (boundary : List Point) (code : SiteBits boundary) :=
  { answer : Option Witness // ValidAnswer tree boundary (decodeSites boundary code) answer }

/-- Local keys distinguish an unvisited query, a cached failure, and an
admitted query with its witness. All stored answers carry erased proofs. -/
private structure Entries (tree : SeparatorTree Point) (boundary : List Point) where
  rows : TreeMap Nat (Option Witness)
  valid : ∀ code : SiteBits boundary, ∀ answer, rows[code.val]? = some answer →
    ValidAnswer tree boundary (decodeSites boundary code) answer
  bounded : ∀ key answer, rows[key]? = some answer → key < 2^boundary.length

private def Entries.empty (tree : SeparatorTree Point) (boundary : List Point) : Entries tree boundary :=
  ⟨∅,by simp,by simp⟩

private def Entries.save (old : Entries tree boundary) (code : SiteBits boundary)
    (answer : CodeAnswer tree boundary code) : Entries tree boundary where
  rows := old.rows.insert code.val answer.val
  valid other result found := by
    by_cases same : code.val = other.val
    · have equal : code = other := Fin.ext same
      subst other
      rw [TreeMap.getElem?_insert_self] at found
      exact Option.some.inj found ▸ answer.property
    · rw [TreeMap.getElem?_insert,if_neg (by simpa only [compare_eq_iff_eq] using same)] at found
      exact old.valid other result found
  bounded key result found := by
    by_cases same : code.val = key
    · exact same ▸ code.isLt
    · rw [TreeMap.getElem?_insert,if_neg (by simpa only [compare_eq_iff_eq] using same)] at found
      exact old.bounded key result found

private theorem Entries.size_le (entries : Entries tree boundary) : entries.rows.size ≤ 2^boundary.length := by
  have unique : entries.rows.keys.Nodup :=
    (TreeMap.distinct_keys (t := entries.rows)).imp (fun apart eq => apart (compare_eq_iff_eq.mpr eq))
  have included (i : Nat) (listed : i ∈ entries.rows.keys) : i ∈ List.range (2^boundary.length) := by
    have hit := TreeMap.mem_iff_isSome_getElem?.mp (TreeMap.mem_keys.mp listed)
    cases found : entries.rows[i]? with
    | none => simp [found] at hit
    | some answer => exact List.mem_range.mpr (entries.bounded i answer found)
  simpa only [TreeMap.length_keys,List.length_range] using nodup_length_of_subset _ _ unique included

private abbrev EntryMap := TreeMap Nat (Option Witness)

/-- Remove failed revalidations by persistent erasure, retaining the
original map and sharing branches that are untouched. -/
private def prune (keep : Option Witness → Bool) (rows : EntryMap) : EntryMap :=
  rows.foldl (fun map key answer => if keep answer then map else map.erase key) rows

private theorem pruneFold_read (keep : Option Witness → Bool) (items : List (Nat × Option Witness))
    (rows : EntryMap) (key : Nat) :
    (items.foldl (fun map entry => if keep entry.2 then map else map.erase entry.1) rows)[key]? =
      if items.any (fun entry => entry.1 == key && !keep entry.2) then none else rows[key]? := by
  induction items generalizing rows with
  | nil => rfl
  | cons item rest ih =>
    rw [List.foldl_cons,ih,List.any_cons]
    let later := rest.any fun entry => entry.1 == key && !keep entry.2
    change (if later then none else (if keep item.2 then rows else rows.erase item.1)[key]?) =
      if (item.1 == key && !keep item.2) || later then none else rows[key]?
    cases kept : keep item.2
    · by_cases same : item.1 = key
      · subst key
        simp [kept,TreeMap.getElem?_erase_self]
      · have different : compare item.1 key ≠ .eq := fun eq => same (compare_eq_iff_eq.mp eq)
        simp [kept,beq_eq_false_iff_ne.mpr same,TreeMap.getElem?_erase,different]
    · simp [kept]

private theorem prune_read (keep : Option Witness → Bool) (rows : EntryMap) (key : Nat) :
    (prune keep rows)[key]? = rows[key]?.filter keep := by
  unfold prune
  rw [TreeMap.foldl_eq_foldl_toList,pruneFold_read]
  have drops : (rows.toList.any fun entry => entry.1 == key && !keep entry.2) = true ↔
      ∃ answer, rows[key]? = some answer ∧ keep answer = false := by
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true']
    constructor
    · rintro ⟨⟨i,answer⟩,listed,same,removed⟩
      dsimp only at same removed
      subst i
      exact ⟨answer,TreeMap.mem_toList_iff_getElem?_eq_some.mp listed,removed⟩
    · rintro ⟨answer,listed,removed⟩
      exact ⟨(key,answer),TreeMap.mem_toList_iff_getElem?_eq_some.mpr listed,rfl,removed⟩
  cases hit : rows[key]? with
  | none => split <;> rfl
  | some answer =>
    cases h : keep answer
    · rw [if_pos (drops.mpr ⟨answer,hit,h⟩)]
      simp [Option.filter_some,h]
    · have kept : ¬ ((rows.toList.any fun entry => entry.1 == key && !keep entry.2) = true) := by
        rintro drop
        obtain ⟨other,found,fails⟩ := drops.mp drop
        have same := Option.some.inj (hit.symm.trans found)
        simp [← same,h] at fails
      rw [if_neg kept]
      simp [Option.filter_some,h]

private def Entries.sameBoundary (source : Entries old before) (same : before = after) : Entries old after :=
  same ▸ source

private theorem Entries.sameBoundary_rows (source : Entries old before) (same : before = after) :
    (source.sameBoundary same).rows = source.rows := by cases same; rfl

private def Entries.relabel (source : Entries old boundary)
    (preserves : ∀ pin answer, ValidAnswer old boundary pin answer → ValidAnswer new boundary pin answer) :
    Entries new boundary :=
  ⟨source.rows,fun code answer hit => preserves (decodeSites boundary code) answer (source.valid code answer hit),source.bounded⟩

private def Entries.select (source : Entries old boundary) (keep : Option Witness → Bool)
    (preserves : ∀ pin answer, keep answer = true → ValidAnswer old boundary pin answer → ValidAnswer new boundary pin answer) :
    Entries new boundary where
  rows := prune keep source.rows
  valid code answer found := by
    rw [prune_read] at found
    obtain ⟨hit,kept⟩ := Option.filter_eq_some.mp found
    exact preserves (decodeSites boundary code) answer kept (source.valid code answer (Option.mem_def.mp hit))
  bounded key answer found := by
    rw [prune_read] at found
    exact source.bounded key answer (Option.mem_def.mp (Option.filter_eq_some.mp found).1)

private structure Answered (tree : SeparatorTree Point) (boundary : List Point)
    (code : SiteBits boundary) (σ : Type) where
  answer : CodeAnswer tree boundary code
  next : σ
  work : CacheWork

private def memoize (code : SiteBits boundary) (old : Entries tree boundary) (state : σ)
    (evaluate : Unit → Answered tree boundary code σ) : Answered tree boundary code (Entries tree boundary × σ) :=
  match known : old.rows[code.val]? with
  | some answer => ⟨⟨answer,old.valid code answer known⟩,(old,state),{hits := 1}⟩
  | none =>
    let fresh := evaluate ()
    ⟨fresh.answer,(old.save code fresh.answer,fresh.next),{fresh.work with misses := fresh.work.misses+1}⟩

private theorem memoize_saved (code : SiteBits boundary) (old : Entries tree boundary) (state : σ)
    (evaluate : Unit → Answered tree boundary code σ) :
    (memoize code old state evaluate).next.1.rows[code.val]? = some (memoize code old state evaluate).answer.val := by
  unfold memoize
  split
  · assumption
  · exact TreeMap.getElem?_insert_self

private theorem memoize_hits (code : SiteBits boundary) (old : Entries tree boundary) (state : σ)
    (evaluate : Unit → Answered tree boundary code σ) (answer : Option Witness) (known : old.rows[code.val]? = some answer) :
    (memoize code old state evaluate).answer.val = answer ∧ (memoize code old state evaluate).work = {hits := 1} := by
  unfold memoize
  split <;> simp_all

private theorem memoize_keeps (code : SiteBits boundary) (old : Entries tree boundary) (state : σ)
    (evaluate : Unit → Answered tree boundary code σ) (key : Nat) (answer : Option Witness)
    (known : old.rows[key]? = some answer) : (memoize code old state evaluate).next.1.rows[key]? = some answer := by
  unfold memoize
  split
  · exact known
  · rename_i missing
    have different : code.val ≠ key := fun same => by rw [same,known] at missing; cases missing
    change (old.rows.insert code.val (evaluate ()).answer.val)[key]? = some answer
    rw [TreeMap.getElem?_insert,if_neg (by simpa only [compare_eq_iff_eq] using different)]
    exact known

/-- The boundary identifies the input variables by their addresses. -/
def SameSites (first second : List Point) : Prop :=
  ∀ point, point ∈ first ↔ point ∈ second

private theorem SameSites.child (same : SameSites before after) (child sibling : List Point) :
    SameSites (childBoundary before child sibling) (childBoundary after child sibling) := by
  intro point
  simp only [mem_childBoundary,same point]

private theorem realizes_sameSites (tree : SeparatorTree Point) (same : SameSites before after) (pin : Config) :
    tree.realizes before pin ↔ tree.realizes after pin := by
  constructor <;> rintro ⟨seed,good,agrees⟩
  · exact ⟨seed,good,fun point listed => agrees point ((same point).mpr listed)⟩
  · exact ⟨seed,good,fun point listed => agrees point ((same point).mp listed)⟩

private theorem ValidAnswer.sameSites (tree : SeparatorTree Point) (same : SameSites before after)
    (pin : Config) (answer : Option Witness) (valid : ValidAnswer tree before pin answer) :
    ValidAnswer tree after pin answer := by
  cases answer with
  | none => exact fun found => valid ((realizes_sameSites tree same pin).mpr found)
  | some seed => exact ⟨valid.1,fun point listed => valid.2 point ((same point).mpr listed)⟩

private structure NodePlan (tree : SeparatorTree Point) (boundary : List Point) where
  State : Type
  keys : List Point
  keys_match : SameSites keys boundary
  evaluate : (code : SiteBits keys) → State → Answered tree keys code State
  geometry : WitnessScope
  geometry_eq : geometry.sites = tree.scope

/-- Each child plan describes how to resume the current state stored in
the parent snapshot. -/
private inductive ChildPlans : (tree : SeparatorTree Point) → List Point → Type → Type 1
  | leaf : ChildPlans (.leaf clause) boundary Unit
  | join {left right : SeparatorTree Point} {boundary : List Point}
      (lo : NodePlan left (childBoundary boundary left.scope right.scope))
      (hi : NodePlan right (childBoundary boundary right.scope left.scope))
      (loChildren : ChildPlans left lo.keys lo.State)
      (hiChildren : ChildPlans right hi.keys hi.State) :
      ChildPlans (.join left right) boundary ((Entries left lo.keys × lo.State) × (Entries right hi.keys × hi.State))

/-- A persistent typed snapshot of one prepared tree. Data stored at one
node can only be used for that node's clause semantics and boundary. -/
structure Demand (tree : SeparatorTree Point) (boundary : List Point) where
  private mk ::
  private State : Type
  private state : State
  private keys : List Point
  private keys_eq : keys = boundary
  private entries : Entries tree keys
  private evaluate : (code : SiteBits keys) → State → Answered tree keys code State
  private children : ChildPlans tree boundary State
  private geometry : WitnessScope
  private geometry_eq : geometry.sites = tree.scope

/-- A child snapshot with its original key encoding and the addresses
required at its current position. -/
structure InterfaceSnapshot (tree : SeparatorTree Point) (boundary : List Point) where
  private mk ::
  private layout : List Point
  private inner : Demand tree layout
  private addresses : SameSites layout boundary

def Demand.interface (cache : Demand tree boundary) : InterfaceSnapshot tree boundary :=
  ⟨boundary,cache,fun _ => Iff.rfl⟩

/-- Relabel by address. The inner solver and its stored keys stay in place. -/
@[macro_inline] def InterfaceSnapshot.retarget (cache : InterfaceSnapshot tree before) (same : SameSites before after) :
    InterfaceSnapshot tree after :=
  ⟨cache.layout,cache.inner,fun point => (cache.addresses point).trans (same point)⟩

@[macro_inline] private def InterfaceSnapshot.plan (cache : InterfaceSnapshot tree boundary) : NodePlan tree boundary :=
  let inner := cache.inner
  ⟨inner.State,inner.keys,inner.keys_eq.symm ▸ cache.addresses,inner.evaluate,inner.geometry,inner.geometry_eq⟩

@[macro_inline] private def NodePlan.snapshot (plan : NodePlan tree boundary) (children : ChildPlans tree plan.keys plan.State)
    (saved : Entries tree plan.keys × plan.State) : InterfaceSnapshot tree boundary :=
  ⟨plan.keys,⟨plan.State,saved.2,plan.keys,rfl,saved.1,plan.evaluate,children,plan.geometry,plan.geometry_eq⟩,
    plan.keys_match⟩

@[macro_inline] private def ChildPlans.snapshots (children : ChildPlans (.join left right) boundary σ) :
    σ → InterfaceSnapshot left (childBoundary boundary left.scope right.scope) ×
      InterfaceSnapshot right (childBoundary boundary right.scope left.scope) :=
  match children with
  | .join lo hi loChildren hiChildren =>
    fun saved => (lo.snapshot loChildren saved.1,hi.snapshot hiChildren saved.2)

/-- Read both immediate child snapshots from the current state. -/
@[macro_inline] def Demand.branches (cache : Demand (.join left right) boundary) :
    InterfaceSnapshot left (childBoundary boundary left.scope right.scope) ×
      InterfaceSnapshot right (childBoundary boundary right.scope left.scope) :=
  cache.children.snapshots cache.state

@[macro_inline] def InterfaceSnapshot.branches (cache : InterfaceSnapshot (.join left right) boundary) :
    InterfaceSnapshot left (childBoundary boundary left.scope right.scope) ×
      InterfaceSnapshot right (childBoundary boundary right.scope left.scope) :=
  let branches := cache.inner.branches
  (branches.1.retarget (cache.addresses.child left.scope right.scope),
    branches.2.retarget (cache.addresses.child right.scope left.scope))

theorem Demand.interface_branches (cache : Demand (.join left right) boundary) :
    cache.interface.branches = cache.branches := rfl

@[macro_inline] private def Demand.queryEncodedWitness (cache : Demand tree boundary) (code : SiteBits cache.keys) :
    Option Witness × Demand tree boundary × CacheWork :=
  let result := memoize code cache.entries cache.state (fun _ => cache.evaluate code cache.state)
  (result.answer.val,{cache with state := result.next.2,entries := result.next.1},result.work)

def Demand.queryWitness (cache : Demand tree boundary) (pin : Config) : Option Witness × Demand tree boundary × CacheWork :=
  cache.queryEncodedWitness (encodeSites cache.keys pin)

def Demand.query (cache : Demand tree boundary) (pin : Config) : Option Config × Demand tree boundary × CacheWork :=
  let result := cache.queryWitness pin
  (result.1.map Witness.read,result.2)

@[macro_inline] private def Demand.viewCode (cache : Demand tree boundary) (view : SiteKeyView)
    (same : view.sites = boundary) (pin : Config) : SiteBits cache.keys :=
  (same.trans cache.keys_eq.symm) ▸ view.encode pin

/-- Query the existing cache using a shared array slice with the original ordered slots. -/
def Demand.queryView (cache : Demand tree boundary) (view : SiteKeyView)
    (same : view.sites = boundary) (pin : Config) : Option Config × Demand tree boundary × CacheWork :=
  let result := cache.queryEncodedWitness (cache.viewCode view same pin)
  (result.1.map Witness.read,result.2)

theorem Demand.queryView_eq (cache : Demand tree boundary) (view : SiteKeyView)
    (same : view.sites = boundary) (pin : Config) :
    cache.queryView view same pin = cache.query pin := by
  simp only [queryView, viewCode, view.encode_cast pin (same.trans cache.keys_eq.symm), query, queryWitness]

/-- Query the original cache directly from the persistent ordered interface. -/
def Demand.queryOrder (cache : Demand tree boundary) (order : BoundaryOrder boundary) (pin : Config) :
    Option Config × Demand tree boundary × CacheWork :=
  let code : SiteBits cache.keys := cache.keys_eq.symm ▸ order.encode pin
  let result := cache.queryEncodedWitness code
  (result.1.map Witness.read,result.2)

theorem Demand.queryOrder_eq (cache : Demand tree boundary) (order : BoundaryOrder boundary)
    (pin : Config) : cache.queryOrder order pin = cache.query pin := by
  have transport {source target : List Point} (same : source = target) :
      (show SiteBits target from same ▸ encodeSites source pin) = encodeSites target pin := by
    cases same
    rfl
  simp only [queryOrder,order.encode_eq,transport,query,queryWitness]

def Demand.cachedWitness (cache : Demand tree boundary) (pin : Config) : Option (Option Witness) :=
  cache.entries.rows[(encodeSites cache.keys pin).val]?

def Demand.cached (cache : Demand tree boundary) (pin : Config) : Option (Option Config) :=
  (cache.cachedWitness pin).map (Option.map Witness.read)

theorem Demand.cachedWitness_cast (cache : Demand tree boundary) (treeEq : tree = newTree)
    (boundaryEq : boundary = newBoundary) (pin : Config) :
    (show Demand newTree newBoundary from treeEq ▸ boundaryEq ▸ cache).cachedWitness pin = cache.cachedWitness pin := by
  cases treeEq
  cases boundaryEq
  rfl

theorem Demand.cachedWitness_treeCast (cache : Demand tree boundary) (treeEq : tree = newTree) (pin : Config) :
    (show Demand newTree boundary from treeEq ▸ cache).cachedWitness pin = cache.cachedWitness pin :=
  cachedWitness_cast cache treeEq rfl pin

theorem Demand.cached_cast (cache : Demand tree boundary) (treeEq : tree = newTree)
    (boundaryEq : boundary = newBoundary) (pin : Config) :
    (show Demand newTree newBoundary from treeEq ▸ boundaryEq ▸ cache).cached pin = cache.cached pin := by
  cases treeEq
  cases boundaryEq
  rfl

theorem Demand.cached_treeCast (cache : Demand tree boundary) (treeEq : tree = newTree) (pin : Config) :
    (show Demand newTree boundary from treeEq ▸ cache).cached pin = cache.cached pin :=
  cached_cast cache treeEq rfl pin

theorem Demand.queryWitness_hit (cache : Demand tree boundary) (pin : Config) {answer : Option Witness}
    (known : cache.cachedWitness pin = some answer) :
    (cache.queryWitness pin).1 = answer ∧ (cache.queryWitness pin).2.2 = {hits := 1} :=
  memoize_hits _ _ _ _ _ known

theorem Demand.query_hit (cache : Demand tree boundary) (pin : Config) {answer : Option Config}
    (known : cache.cached pin = some answer) : (cache.query pin).1 = answer ∧ (cache.query pin).2.2 = {hits := 1} := by
  obtain ⟨raw,hit,value⟩ := Option.map_eq_some'.mp known
  obtain ⟨eq,work⟩ := cache.queryWitness_hit pin hit
  exact ⟨(congrArg (Option.map Witness.read) eq).trans value,work⟩

theorem Demand.cachedWitness_congr (cache : Demand tree boundary) {a b : Config}
    (same : ∀ point ∈ boundary, a point = b point) : cache.cachedWitness a = cache.cachedWitness b := by
  have agree : ∀ point ∈ cache.keys, a point = b point := cache.keys_eq.symm ▸ same
  unfold cachedWitness
  rw [encodeSites_congr cache.keys agree]

theorem Demand.cached_congr (cache : Demand tree boundary) {a b : Config}
    (same : ∀ point ∈ boundary, a point = b point) : cache.cached a = cache.cached b :=
  congrArg (Option.map (Option.map Witness.read)) (cache.cachedWitness_congr same)

theorem Demand.query_keeps (cache : Demand tree boundary) (next pin : Config) {answer : Option Config}
    (known : cache.cached pin = some answer) : (cache.query next).2.1.cached pin = some answer := by
  obtain ⟨raw,hit,value⟩ := Option.map_eq_some'.mp known
  have kept : (cache.queryWitness next).2.1.cachedWitness pin = some raw :=
    memoize_keeps _ _ _ _ _ _ hit
  change ((cache.queryWitness next).2.1.cachedWitness pin).map (Option.map Witness.read) = some answer
  rw [kept]
  exact congrArg some value

def Demand.localEntries (cache : Demand tree boundary) : Nat := cache.entries.rows.size

theorem Demand.localEntries_cast (cache : Demand tree boundary) (treeEq : tree = newTree)
    (boundaryEq : boundary = newBoundary) :
    (show Demand newTree newBoundary from treeEq ▸ boundaryEq ▸ cache).localEntries = cache.localEntries := by
  cases treeEq
  cases boundaryEq
  rfl

theorem Demand.localEntries_boundaryCast (cache : Demand tree boundary) (eq : boundary = newBoundary) :
    (show Demand tree newBoundary from eq ▸ cache).localEntries = cache.localEntries :=
  cache.localEntries_cast rfl eq

theorem Demand.localEntries_le (cache : Demand tree boundary) : cache.localEntries ≤ 2^boundary.length := by
  have bound : cache.localEntries ≤ 2^cache.keys.length := cache.entries.size_le
  simpa only [cache.keys_eq] using bound

theorem Demand.query_rehit (cache : Demand tree boundary) {a b : Config}
    (same : ∀ point ∈ boundary, a point = b point) :
    let first := cache.query a
    let again := first.2.1.query b
    again.1 = first.1 ∧ again.2.2 = {hits := 1} := by
  have agree : ∀ point ∈ cache.keys, a point = b point := cache.keys_eq.symm ▸ same
  unfold Demand.query Demand.queryWitness Demand.queryEncodedWitness
  dsimp only
  rw [← encodeSites_congr cache.keys agree]
  obtain ⟨eq,work⟩ := memoize_hits _ _ _ _ _ (memoize_saved (encodeSites cache.keys a) _ _ _)
  exact ⟨congrArg (Option.map Witness.read) eq,work⟩

private def agreeKeys (source : Demand old before) (target : Demand new after) (same : before = after) :
    source.keys = target.keys := source.keys_eq.trans (same.trans target.keys_eq.symm)

/-- Compare the stored keys rather than reconstructing the two interfaces. -/
def Demand.decideBoundary (source : Demand old before) (target : Demand new after) : Decidable (before = after) :=
  if same : source.keys = target.keys then
    isTrue (source.keys_eq.symm.trans (same.trans target.keys_eq))
  else isFalse (fun eq => same (agreeKeys source target eq))

/-- Keep all root entries across an equivalent rewrite with the same ordered
boundary. A subsequent miss uses the target's own descendants and evaluator. -/
def Demand.reuseEquivalent (source : Demand old before) (target : Demand new after) (same : before = after)
    (semantics : ∀ seed, old.accepts seed = new.accepts seed) : Demand new after :=
  let prior := source.entries.sameBoundary (agreeKeys source target same)
  { target with entries := prior.relabel (by
      intro pin answer valid
      cases answer with
      | none =>
        intro ⟨seed,good,pins⟩
        exact valid ⟨seed,(semantics seed).trans good,pins⟩
      | some seed => exact ⟨(semantics seed.read).symm.trans valid.1,valid.2⟩) }

theorem Demand.reuseEquivalent_cachedWitness (source : Demand old before) (target : Demand new after) (same : before = after)
    (semantics : ∀ seed, old.accepts seed = new.accepts seed) (pin : Config) :
    (source.reuseEquivalent target same semantics).cachedWitness pin = source.cachedWitness pin := by
  have eq := agreeKeys source target same
  change (source.entries.sameBoundary eq).rows[(encodeSites target.keys pin).val]? = _
  rw [Entries.sameBoundary_rows,← eq]
  rfl

theorem Demand.reuseEquivalent_cached (source : Demand old before) (target : Demand new after) (same : before = after)
    (semantics : ∀ seed, old.accepts seed = new.accepts seed) (pin : Config) :
    (source.reuseEquivalent target same semantics).cached pin = source.cached pin :=
  congrArg (Option.map (Option.map Witness.read)) (reuseEquivalent_cachedWitness source target same semantics pin)

private def passes (test : Config → Bool) : Option Config → Bool
  | none => true
  | some seed => test seed

/-- Conjoining a new test keeps old failures, and keeps only the old
witnesses that pass the added test. They can remain in the original map. -/
def Demand.reuseStrengthened (source : Demand old before) (target : Demand new after) (same : before = after)
    (test : Config → Bool) (semantics : ∀ seed, new.accepts seed = (old.accepts seed && test seed)) : Demand new after :=
  let prior := source.entries.sameBoundary (agreeKeys source target same)
  { target with entries := prior.select (fun answer => passes test (answer.map Witness.read)) (by
      intro pin answer kept valid
      cases answer with
      | none =>
        intro ⟨seed,good,pins⟩
        rw [semantics,Bool.and_eq_true] at good
        exact valid ⟨seed,good.1,pins⟩
      | some seed =>
        refine ⟨?_,valid.2⟩
        rw [semantics,Bool.and_eq_true]
        exact ⟨valid.1,kept⟩) }

theorem Demand.reuseStrengthened_cached (source : Demand old before) (target : Demand new after) (same : before = after)
    (test : Config → Bool) (semantics : ∀ seed, new.accepts seed = (old.accepts seed && test seed)) (pin : Config) :
    (source.reuseStrengthened target same test semantics).cached pin = (source.cached pin).filter (passes test) := by
  have eq := agreeKeys source target same
  change (((prune (fun answer => passes test (answer.map Witness.read))
    (source.entries.sameBoundary eq).rows)[(encodeSites target.keys pin).val]?).map
    (Option.map Witness.read)) = _
  rw [prune_read,Entries.sameBoundary_rows,← eq]
  unfold cached cachedWitness
  cases hit : source.entries.rows[(encodeSites source.keys pin).val]? with
  | none => rfl
  | some answer =>
    change (if passes test (answer.map Witness.read) then some answer else none).map (Option.map Witness.read) =
      if passes test (answer.map Witness.read) then some (answer.map Witness.read) else none
    split <;> rfl

theorem Demand.reuseStrengthened_failure (source : Demand old before) (target : Demand new after) (same : before = after)
    (test : Config → Bool) (semantics : ∀ seed, new.accepts seed = (old.accepts seed && test seed)) (pin : Config)
    (failed : source.cached pin = some none) : (source.reuseStrengthened target same test semantics).cached pin = some none := by
  rw [reuseStrengthened_cached,failed]
  rfl

theorem Demand.reuseStrengthened_witness (source : Demand old before) (target : Demand new after) (same : before = after)
    (test : Config → Bool) (semantics : ∀ seed, new.accepts seed = (old.accepts seed && test seed)) (pin seed : Config)
    (found : source.cached pin = some (some seed)) : (source.reuseStrengthened target same test semantics).cached pin =
      if test seed then some (some seed) else none := by
  rw [reuseStrengthened_cached,found]
  rfl

private theorem adjustAnswer {tree : SeparatorTree Point} {boundary : List Point} {a b : Config}
    (same : ∀ point ∈ boundary, a point = b point) (answer : Option Witness) :
    ValidAnswer tree boundary a answer → ValidAnswer tree boundary b answer := by
  cases answer with
  | none =>
    intro absent ⟨seed,good,fixed⟩
    exact absent ⟨seed,good,fun point listed => (fixed point listed).trans (same point listed).symm⟩
  | some seed => exact fun ⟨good,fixed⟩ => ⟨good,fun point listed => (fixed point listed).trans (same point listed)⟩

private theorem Demand.query_valid (cache : Demand tree boundary) (pin : Config) :
    ValidAnswer tree boundary pin (cache.queryWitness pin).1 := by
  let code := encodeSites cache.keys pin
  have valid := (memoize code cache.entries cache.state (fun _ => cache.evaluate code cache.state)).answer.property
  have good := adjustAnswer (fun point listed => decodeSites_encode_at cache.keys pin listed) _ valid
  exact Eq.mp (congrArg (fun sites => ValidAnswer tree sites pin (cache.queryWitness pin).1) cache.keys_eq) good

theorem Demand.queryWitness_sound (cache : Demand tree boundary) (pin : Config) {witness : Witness}
    (found : (cache.queryWitness pin).1 = some witness) :
    tree.accepts witness.read = true ∧ ∀ point ∈ boundary, witness.read point = pin point := by
  have checked := cache.query_valid pin
  rwa [found] at checked

theorem Demand.query_sound (cache : Demand tree boundary) (pin : Config) {seed : Config}
    (found : (cache.query pin).1 = some seed) :
    tree.accepts seed = true ∧ ∀ point ∈ boundary, seed point = pin point := by
  obtain ⟨witness,hit,read⟩ := Option.map_eq_some'.mp found
  exact read ▸ cache.queryWitness_sound pin hit

theorem Demand.query_exact (cache : Demand tree boundary) (pin : Config) :
    (cache.query pin).1.isSome = true ↔ tree.realizes boundary pin := by
  change ((cache.queryWitness pin).1.map Witness.read).isSome = true ↔ _
  rw [Option.isSome_map']
  have checked := cache.query_valid pin
  cases found : (cache.queryWitness pin).1 with
  | none => simp only [found,ValidAnswer] at checked; simp [checked]
  | some seed =>
    simp only [found,ValidAnswer] at checked
    exact ⟨fun _ => ⟨seed.read,checked⟩,fun _ => rfl⟩

def InterfaceSnapshot.cached (cache : InterfaceSnapshot tree boundary) (pin : Config) : Option (Option Config) :=
  cache.inner.cached pin

def InterfaceSnapshot.query (cache : InterfaceSnapshot tree boundary) (pin : Config) :
    Option Config × InterfaceSnapshot tree boundary × CacheWork :=
  let (answer,next,work) := cache.inner.query pin
  (answer,{cache with inner := next},work)

def InterfaceSnapshot.localEntries (cache : InterfaceSnapshot tree boundary) : Nat :=
  cache.inner.localEntries

theorem InterfaceSnapshot.retarget_cached (cache : InterfaceSnapshot tree before) (same : SameSites before after)
    (pin : Config) : (cache.retarget same).cached pin = cache.cached pin := rfl

theorem InterfaceSnapshot.retarget_localEntries (cache : InterfaceSnapshot tree before) (same : SameSites before after) :
    (cache.retarget same).localEntries = cache.localEntries := rfl

theorem InterfaceSnapshot.retarget_trans (cache : InterfaceSnapshot tree before)
    (first : SameSites before middle) (second : SameSites middle after) :
    (cache.retarget first).retarget second = cache.retarget (fun point => (first point).trans (second point)) := rfl

theorem InterfaceSnapshot.query_hit (cache : InterfaceSnapshot tree boundary) (pin : Config) {answer : Option Config}
    (known : cache.cached pin = some answer) : (cache.query pin).1 = answer ∧ (cache.query pin).2.2 = {hits := 1} :=
  cache.inner.query_hit pin known

theorem InterfaceSnapshot.query_sound (cache : InterfaceSnapshot tree boundary) (pin : Config) {seed : Config}
    (found : (cache.query pin).1 = some seed) :
    tree.accepts seed = true ∧ ∀ point ∈ boundary, seed point = pin point :=
  have accepted := cache.inner.query_sound pin found
  ⟨accepted.1,fun point listed => accepted.2 point ((cache.addresses point).mpr listed)⟩

theorem InterfaceSnapshot.query_exact (cache : InterfaceSnapshot tree boundary) (pin : Config) :
    (cache.query pin).1.isSome = true ↔ tree.realizes boundary pin :=
  (cache.inner.query_exact pin).trans (realizes_sameSites tree cache.addresses pin)

theorem InterfaceSnapshot.retarget_branches (cache : InterfaceSnapshot (.join left right) before)
    (same : SameSites before after) :
    (cache.retarget same).branches =
      (cache.branches.1.retarget (same.child left.scope right.scope),
        cache.branches.2.retarget (same.child right.scope left.scope)) := rfl

@[macro_inline] private def boundaryPaste (order : Option (BoundaryOrder boundary)) (code : SiteBits boundary) :
    Config → Config :=
  match order with
  | none => pasteRegion boundary (decodeSites boundary code)
  | some indexed => indexed.paste code

private theorem boundaryPaste_eq (order : Option (BoundaryOrder boundary)) (code : SiteBits boundary) :
    boundaryPaste order code = pasteRegion boundary (decodeSites boundary code) := by
  cases order with
  | none => rfl
  | some indexed => exact indexed.paste_eq code

private def leafTrial (clause : LocalClause Point) (fill : Config → Config) (row : Config) (_ : Unit) : Trial Unit :=
  let seed := fill row
  ⟨if clause.accepts seed then some (.leaf seed) else none,(),{}⟩

private def emptySeed : Config := fun _ => false

private def leafCore (clause : LocalClause Point) (boundary unknowns : List Point)
    (correct : unknowns = freeSites clause.sites boundary) (order : Option (BoundaryOrder boundary))
    (code : SiteBits boundary) :
    Answered (.leaf clause) boundary code Unit :=
  let pin := decodeSites boundary code
  let tested := search (leafTrial clause (boundaryPaste order code)) unknowns emptySeed ()
  ⟨⟨tested.answer,by
    simp only [tested,boundaryPaste_eq]
    let reference := search (leafTrial clause (pasteRegion boundary pin)) unknowns emptySeed ()
    change ValidAnswer (.leaf clause) boundary pin reference.answer
    cases found : reference.answer with
    | none =>
      intro ⟨seed,good,fixed⟩
      have accepted := search_complete (leafTrial clause (pasteRegion boundary pin)) unknowns unknowns seed emptySeed ()
        (fun _ included absent => (absent included).elim) (by
          intro row _ same
          have works : clause.accepts (pasteRegion boundary pin row) = true := (clause.localCongr _ _ (by
            intro point listed
            by_cases known : point ∈ boundary
            · exact (pasteRegion_left _ _ _ _ known).trans (fixed point known).symm
            · exact (if_neg known).trans (same point (correct.symm ▸ mem_freeSites.mpr ⟨listed,known⟩)))).trans good
          simp [leafTrial,works])
      change reference.answer.isSome = true at accepted
      simp [found] at accepted
    | some seed =>
      apply search_sound (leafTrial clause (pasteRegion boundary pin)) unknowns emptySeed () _ found
      intro row _ candidate hit
      change (if clause.accepts (pasteRegion boundary pin row) then some (Witness.leaf (pasteRegion boundary pin row)) else none) = some candidate at hit
      split at hit
      · rename_i good
        cases hit
        exact ⟨good,pasteRegion_left _ _ _⟩
      · cases hit⟩,(),tested.work⟩

private structure PortSolver (tree : SeparatorTree Point) (boundary : List Point) (σ : Type) where
  keys : List Point
  byKey : SiteBits keys → σ → Trial σ
  correct : ∀ pin state, ValidAnswer tree boundary pin (byKey (encodeSites keys pin) state).answer

@[macro_inline] private def PortSolver.pull (port : PortSolver tree boundary σ) (pin : Config) : σ → Trial σ :=
  port.byKey (encodeSites port.keys pin)

private theorem PortSolver.pull_correct (port : PortSolver tree boundary σ) (pin : Config) (state : σ) :
    ValidAnswer tree boundary pin (port.pull pin state).answer :=
  port.correct pin state

private def NodePlan.port (cache : NodePlan tree boundary) : PortSolver tree boundary (Entries tree cache.keys × cache.State) where
  keys := cache.keys
  byKey code saved :=
    let result := memoize code saved.1 saved.2 (fun _ => cache.evaluate code saved.2)
    ⟨result.answer.val,result.next,result.work⟩
  correct pin saved := by
    let code := encodeSites cache.keys pin
    let result := memoize code saved.1 saved.2 (fun _ => cache.evaluate code saved.2)
    change ValidAnswer tree boundary pin result.answer.val
    have good := adjustAnswer (fun point listed => decodeSites_encode_at cache.keys pin listed) _ result.answer.property
    exact ValidAnswer.sameSites tree cache.keys_match pin _ good

private abbrev Demand.port (cache : Demand tree boundary) : PortSolver tree boundary (Entries tree cache.keys × cache.State) :=
  cache.interface.plan.port

private def joinResponses (geometry : WitnessScope) (lo : σ → Trial σ) (hi : τ → Trial τ) (prior : σ × τ) :
    Trial (σ × τ) :=
  let a := lo prior.1
  match a.answer with
  | none => ⟨none,(a.next,prior.2),a.work⟩
  | some seedA =>
    let b := hi prior.2
    ⟨b.answer.map (Witness.merge geometry seedA),(a.next,b.next),a.work.plus b.work⟩

private def joinTrialVia (geometry : WitnessScope) (lo : PortSolver left loBoundary σ)
    (hi : PortSolver right hiBoundary τ) (fill : Config → Config) (row : Config) (prior : σ × τ) : Trial (σ × τ) :=
  let ports := fill row
  joinResponses geometry (fun state => lo.pull ports state) (fun state => hi.pull ports state) prior

private abbrev joinTrial (geometry : WitnessScope) (boundary : List Point) (lo : PortSolver left loBoundary σ)
    (hi : PortSolver right hiBoundary τ) (pin : Config) : Config → σ × τ → Trial (σ × τ) :=
  joinTrialVia geometry lo hi (pasteRegion boundary pin)

private theorem joinTrial_sound (left right : SeparatorTree Point) (geometry : WitnessScope) (boundary : List Point)
    (leftAt : geometry.sites = left.scope)
    (lo : PortSolver left loBoundary σ) (hi : PortSolver right hiBoundary τ)
    (loEq : loBoundary = childBoundary boundary left.scope right.scope)
    (hiEq : hiBoundary = childBoundary boundary right.scope left.scope)
    (within : ∀ point ∈ boundary, point ∈ (join left right).scope) (pin row : Config) (state : σ × τ)
    {seed : Witness} (found : (joinTrial geometry boundary lo hi pin row state).answer = some seed) :
    ValidAnswer (.join left right) boundary pin (some seed) := by
  let ports := pasteRegion boundary pin row
  have checkedA := lo.pull_correct ports state.1
  have checkedB := hi.pull_correct ports state.2
  unfold joinTrial joinTrialVia joinResponses at found
  dsimp only at found
  rw [show pasteRegion boundary pin row = ports from rfl] at found
  cases atA : (lo.pull ports state.1).answer with
  | none => simp [atA] at found
  | some a =>
    cases atB : (hi.pull ports state.2).answer with
    | none => simp [atA,atB] at found
    | some b =>
      have eq : Witness.merge geometry a b = seed := by simpa [atA,atB] using found
      subst seed
      rw [atA] at checkedA
      rw [atB] at checkedB
      obtain ⟨acceptA,pinA⟩ := checkedA
      obtain ⟨acceptB,pinB⟩ := checkedB
      rw [loEq] at pinA
      rw [hiEq] at pinB
      have same : compatibleRegions left.scope right.scope a.read b.read := fun point ha hb =>
        (pinA point (mem_childBoundary.mpr ⟨ha,.inr hb⟩)).trans
          (pinB point (mem_childBoundary.mpr ⟨hb,.inr ha⟩)).symm
      change (join left right).accepts (Witness.merge geometry a b).read = true ∧
        ∀ point ∈ boundary, (Witness.merge geometry a b).read point = pin point
      rw [Witness.read_merge,leftAt]
      refine ⟨pasteRegion_accepts left.localCongr right.localCongr acceptA acceptB same,?_⟩
      intro point fixed
      have value : ports point = pin point := pasteRegion_left _ _ _ _ fixed
      rcases (mem_join_scope ..).mp (within point fixed) with ha | hb
      · exact (pasteRegion_left _ _ _ _ ha).trans ((pinA point (mem_childBoundary.mpr ⟨ha,.inl fixed⟩)).trans value)
      · exact (pasteRegion_right same point hb).trans ((pinB point (mem_childBoundary.mpr ⟨hb,.inl fixed⟩)).trans value)

private theorem joinTrial_complete (left right : SeparatorTree Point) (geometry : WitnessScope) (boundary : List Point)
    (lo : PortSolver left loBoundary σ) (hi : PortSolver right hiBoundary τ)
    (loEq : loBoundary = childBoundary boundary left.scope right.scope)
    (hiEq : hiBoundary = childBoundary boundary right.scope left.scope)
    (pin row seed : Config) (state : σ × τ) (good : (join left right).accepts seed = true)
    (fixed : ∀ point ∈ boundary, seed point = pin point)
    (shared : ∀ point ∈ freeSites (restrict left.scope right.scope) boundary, row point = seed point) :
    (joinTrial geometry boundary lo hi pin row state).answer.isSome = true := by
  let ports := pasteRegion boundary pin row
  have agrees (point : Point) (used : point ∈ boundary ∨ point ∈ left.scope ∧ point ∈ right.scope) :
      seed point = ports point := by
    by_cases known : point ∈ boundary
    · exact (fixed point known).trans (pasteRegion_left _ _ _ _ known).symm
    · have same := shared point (mem_freeSites.mpr ⟨(mem_restrict ..).mpr (used.resolve_left known),known⟩)
      exact same.symm.trans (if_neg known).symm
  have both := Bool.and_eq_true_iff.mp good
  have feasibleA : left.realizes loBoundary ports := by
    rw [loEq]
    refine ⟨seed,both.1,fun point found => agrees point ?_⟩
    obtain ⟨ha,known|hb⟩ := mem_childBoundary.mp found
    · exact .inl known
    · exact .inr ⟨ha,hb⟩
  have feasibleB : right.realizes hiBoundary ports := by
    rw [hiEq]
    refine ⟨seed,both.2,fun point found => agrees point ?_⟩
    obtain ⟨hb,known|ha⟩ := mem_childBoundary.mp found
    · exact .inl known
    · exact .inr ⟨ha,hb⟩
  unfold joinTrial joinTrialVia joinResponses
  dsimp only
  cases atA : (lo.pull ports state.1).answer with
  | none =>
    have no := lo.pull_correct ports state.1
    rw [atA] at no
    exact (no feasibleA).elim
  | some a =>
    cases atB : (hi.pull ports state.2).answer with
    | none =>
      have no := hi.pull_correct ports state.2
      rw [atB] at no
      exact (no feasibleB).elim
    | some b => simp [ports,atA,atB]

private structure JoinSearch (geometry : WitnessScope) (boundary unknowns : List Point) (lo : PortSolver left loBoundary σ)
    (hi : PortSolver right hiBoundary τ) where
  run : SiteBits boundary → σ × τ → Trial (σ × τ)
  agree : ∀ code state, run code state =
    search (joinTrial geometry boundary lo hi (decodeSites boundary code)) unknowns emptySeed state

-- Keep the memoizing thunk intact when the compiler lifts the trial closure.
@[noinline] private def delayedPortBase (keys : List Point) (fixed : Config) : Thunk (SiteBits keys) :=
  Thunk.mk (fun _ => encodeSites keys fixed)

private structure JointPortEdit (parent lo hi : List Point) where
  site : Point
  left : PortEdit parent lo site
  right : PortEdit parent hi site

private def JointPortEdit.assign (step : JointPortEdit parent lo hi) (value : Bool)
    (keys : SiteBits lo × SiteBits hi) : SiteBits lo × SiteBits hi :=
  (step.left.assign keys.1 value,step.right.assign keys.2 value)

private def JointPortEdit.remember (step : JointPortEdit parent lo hi) (keys : SiteBits lo × SiteBits hi) :
    Bool × Bool :=
  (step.left.remember keys.1,step.right.remember keys.2)

private def JointPortEdit.restore (step : JointPortEdit parent lo hi) (saved : Bool × Bool)
    (keys : SiteBits lo × SiteBits hi) : SiteBits lo × SiteBits hi :=
  (step.left.assign keys.1 saved.1,step.right.assign keys.2 saved.2)

private def JoinSearch.prepare (geometry : WitnessScope) (boundary unknowns : List Point)
    (lo : PortSolver left loBoundary σ) (hi : PortSolver right hiBoundary τ)
    (order : Option (BoundaryOrder boundary)) : JoinSearch geometry boundary unknowns lo hi :=
  let ordinary : JoinSearch geometry boundary unknowns lo hi :=
    ⟨fun code state => search (joinTrialVia geometry lo hi (boundaryPaste order code)) unknowns emptySeed state,by
      intro code state
      simp only [boundaryPaste_eq,joinTrial]⟩
  match order with
  | none => ordinary
  | some indexed =>
    if boundary.isEmpty || unknowns.isEmpty then ordinary else
      let loWires := PortWires.compile indexed lo.keys
      let hiWires := PortWires.compile indexed hi.keys
      let loEdits := loWires.edits
      let hiEdits := hiWires.edits
      let steps := unknowns.map fun site => JointPortEdit.mk site (loEdits.at site) (hiEdits.at site)
      let zero : SiteBits lo.keys × SiteBits hi.keys := (⟨0,Nat.two_pow_pos _⟩,⟨0,Nat.two_pow_pos _⟩)
      let run (code : SiteBits boundary) (state : σ × τ) : { result : Trial (σ × τ) //
          result = search (joinTrial geometry boundary lo hi (decodeSites boundary code)) unknowns emptySeed state } :=
        let fixed := indexed.paste code emptySeed
        let loBase := encodeSites lo.keys fixed
        let hiBase := delayedPortBase hi.keys fixed
        let test (openKeys : SiteBits lo.keys × SiteBits hi.keys) := joinResponses geometry
          (fun saved => lo.byKey (mergePortKey loBase openKeys.1) saved)
          (fun saved => hi.byKey (mergePortKey hiBase.get openKeys.2) saved)
        ⟨(rewindAssignments JointPortEdit.assign JointPortEdit.remember JointPortEdit.restore
          test steps zero state).2,by
          let represent (row : Config) := (loWires.complete zero.1 row,hiWires.complete zero.2 row)
          have initial : represent emptySeed = zero := by
            exact Prod.ext (loWires.complete_empty zero.1) (hiWires.complete_empty zero.2)
          have step_ok (edit : JointPortEdit boundary lo.keys hi.keys) (value : Bool) (row : Config) :
              edit.assign value (represent row) = represent (update row edit.site value) := by
            simp only [JointPortEdit.assign,represent,zero,PortWires.complete_zero,PortEdit.assign_eq,update]
          have trial_ok (row : Config) (saved : σ × τ) :
              test (represent row) saved = joinTrial geometry boundary lo hi (decodeSites boundary code) row saved := by
            simp only [test,represent,zero,loBase,hiBase,fixed,indexed.paste_eq,delayedPortBase,Thunk.get,
              joinTrial,joinTrialVia,PortSolver.pull]
            congr 1 <;> funext current <;> congr 1 <;> exact PortWires.merge_open_eq _ _ _
          let coherent (keys : SiteBits lo.keys × SiteBits hi.keys) := ∃ row, keys = represent row
          have preserved (edit : JointPortEdit boundary lo.keys hi.keys) (value : Bool)
              (keys : SiteBits lo.keys × SiteBits hi.keys) : coherent keys → coherent (edit.assign value keys) := by
            rintro ⟨row,rfl⟩
            exact ⟨update row edit.site value,step_ok edit value row⟩
          have overwrites (edit : JointPortEdit boundary lo.keys hi.keys) (keys : SiteBits lo.keys × SiteBits hi.keys)
              (_ : coherent keys) : edit.assign true (edit.assign false keys) = edit.assign true keys := by
            exact Prod.ext (edit.left.assign_overwrite keys.1 false true)
              (edit.right.assign_overwrite keys.2 false true)
          have restores (edit : JointPortEdit boundary lo.keys hi.keys) (keys : SiteBits lo.keys × SiteBits hi.keys) :
              coherent keys → edit.restore (edit.remember keys) (edit.assign true keys) = keys := by
            rintro ⟨row,rfl⟩
            simp only [JointPortEdit.assign,JointPortEdit.remember,JointPortEdit.restore,represent,zero,
              PortWires.complete_zero,PortEdit.restore_encoded]
          have restored := rewindAssignments_correct JointPortEdit.assign JointPortEdit.remember JointPortEdit.restore
            test coherent preserved overwrites restores steps zero state ⟨emptySeed,initial.symm⟩
          rw [restored.1]
          rw [← initial,visitAssignments_map (fun site value row => update row site value)
            JointPortEdit.assign _ test JointPortEdit.site represent step_ok trial_ok]
          have same : steps.map JointPortEdit.site = unknowns := by
            simp only [steps,List.map_map]
            exact congrFun List.map_id_fun unknowns
          rw [same]⟩
      ⟨fun code state => (run code state).val,fun code state => (run code state).property⟩

private def joinCore (left right : SeparatorTree Point) (geometry : WitnessScope) (boundary unknowns : List Point)
    (leftAt : geometry.sites = left.scope) (correct : unknowns = freeSites (restrict left.scope right.scope) boundary)
    (within : ∀ point ∈ boundary, point ∈ (join left right).scope)
    (loBoundary hiBoundary : List Point)
    (lo : PortSolver left loBoundary σ) (hi : PortSolver right hiBoundary τ)
    (loEq : loBoundary = childBoundary boundary left.scope right.scope)
    (hiEq : hiBoundary = childBoundary boundary right.scope left.scope)
    (route : JoinSearch geometry boundary unknowns lo hi) (code : SiteBits boundary) (state : σ × τ) :
    Answered (.join left right) boundary code (σ × τ) :=
  let pin := decodeSites boundary code
  let tested := route.run code state
  ⟨⟨tested.answer,by
    simp only [tested,route.agree]
    let reference := search (joinTrial geometry boundary lo hi pin) unknowns emptySeed state
    change ValidAnswer (.join left right) boundary pin reference.answer
    cases found : reference.answer with
    | none =>
      intro ⟨seed,good,fixed⟩
      have accepted := search_complete (joinTrial geometry boundary lo hi pin) unknowns unknowns seed emptySeed state
        (fun _ present absent => (absent present).elim) (by
          intro row cache agrees
          exact joinTrial_complete left right geometry boundary lo hi loEq hiEq pin row seed cache good fixed
            (fun point listed => agrees point (correct.symm ▸ listed)))
      change reference.answer.isSome = true at accepted
      simp [found] at accepted
    | some seed =>
      apply search_sound (joinTrial geometry boundary lo hi pin) unknowns emptySeed state _ found
      intro row cache candidate hit
      exact joinTrial_sound left right geometry boundary leftAt lo hi loEq hiEq within pin row cache hit⟩,tested.next,tested.work⟩

@[nospecialize] private def Demand.joinKnown (left right : SeparatorTree Point) (boundary : List Point)
    (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join left right).scope)
    (loBoundary hiBoundary : List Point)
    (lo : InterfaceSnapshot left loBoundary) (hi : InterfaceSnapshot right hiBoundary)
    (loEq : loBoundary = childBoundary boundary left.scope right.scope)
    (hiEq : hiBoundary = childBoundary boundary right.scope left.scope)
    (geometry : WitnessScope) (geometryEq : geometry.sites = (SeparatorTree.join left right).scope)
    (unknowns : List Point) (unknownsEq : unknowns = freeSites (restrict left.scope right.scope) boundary)
    (order : Option (BoundaryOrder boundary) := none) : Demand (SeparatorTree.join left right) boundary :=
  let loPlan := lo.plan
  let hiPlan := hi.plan
  let loPort := loPlan.port
  let hiPort := hiPlan.port
  let route := JoinSearch.prepare loPlan.geometry boundary unknowns loPort hiPort order
  let loChildren := Eq.mp (congrArg (fun layout => ChildPlans left layout lo.inner.State) lo.inner.keys_eq.symm)
    lo.inner.children
  let hiChildren := Eq.mp (congrArg (fun layout => ChildPlans right layout hi.inner.State) hi.inner.keys_eq.symm)
    hi.inner.children
  let children : ChildPlans (SeparatorTree.join left right) boundary _ := by
    subst loBoundary
    subst hiBoundary
    exact .join loPlan hiPlan loChildren hiChildren
  ⟨(Entries left loPlan.keys × loPlan.State) × (Entries right hiPlan.keys × hiPlan.State),
    ((lo.inner.entries,lo.inner.state),(hi.inner.entries,hi.inner.state)),boundary,rfl,Entries.empty _ _,fun code saved =>
      joinCore left right loPlan.geometry boundary unknowns loPlan.geometry_eq unknownsEq within
        loBoundary hiBoundary loPort hiPort loEq hiEq route code saved,
    children,geometry,geometryEq⟩

/-- Prepare a new parent using the supplied child snapshots, which may
already contain solved keys. The parent starts with its own empty map. -/
@[nospecialize] def Demand.joinWith (left right : SeparatorTree Point) (boundary : List Point)
    (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join left right).scope)
    (lo : InterfaceSnapshot left (childBoundary boundary left.scope right.scope))
    (hi : InterfaceSnapshot right (childBoundary boundary right.scope left.scope)) :
    Demand (SeparatorTree.join left right) boundary :=
  let loPlan := lo.plan
  let hiPlan := hi.plan
  let geometry := loPlan.geometry.extend hiPlan.geometry
  have geometryEq : geometry.sites = (SeparatorTree.join left right).scope := by
    rw [WitnessScope.extend_sites,loPlan.geometry_eq,hiPlan.geometry_eq]
    simp only [SeparatorTree.scope,regionUnion]
    congr 1
    apply List.filter_congr
    intro point _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',List.contains_iff_mem]
    by_cases listed : point ∈ left.scope <;> simp [listed]
  let unknowns := freeSites (restrict loPlan.geometry.sites hiPlan.geometry.sites) boundary
  have unknownsEq : unknowns = freeSites (restrict left.scope right.scope) boundary := by
    simp only [unknowns,loPlan.geometry_eq,hiPlan.geometry_eq]
  Demand.joinKnown left right boundary within _ _ lo hi rfl rfl geometry geometryEq unknowns unknownsEq

theorem Demand.joinWith_branches (left right : SeparatorTree Point) (boundary : List Point)
    (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join left right).scope)
    (lo : InterfaceSnapshot left (childBoundary boundary left.scope right.scope))
    (hi : InterfaceSnapshot right (childBoundary boundary right.scope left.scope)) :
    (Demand.joinWith left right boundary within lo hi).branches = (lo,hi) := by
  cases lo
  rename_i inner _
  cases inner
  rename_i eq _ _ _ _ _
  cases eq
  cases hi
  rename_i inner _
  cases inner
  rename_i eq _ _ _ _ _
  cases eq
  rfl

@[nospecialize] def Demand.join (left right : SeparatorTree Point) (boundary : List Point)
    (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join left right).scope)
    (lo : Demand left (childBoundary boundary left.scope right.scope))
    (hi : Demand right (childBoundary boundary right.scope left.scope)) :
    Demand (SeparatorTree.join left right) boundary :=
  Demand.joinWith left right boundary within lo.interface hi.interface

theorem Demand.join_branches (left right : SeparatorTree Point) (boundary : List Point)
    (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join left right).scope)
    (lo : Demand left (childBoundary boundary left.scope right.scope))
    (hi : Demand right (childBoundary boundary right.scope left.scope)) :
    (Demand.join left right boundary within lo hi).branches = (lo.interface,hi.interface) :=
  joinWith_branches _ _ _ _ _ _

theorem Demand.join_hit_failure (left right : SeparatorTree Point) (boundary : List Point)
    (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join left right).scope)
    (lo : Demand left (childBoundary boundary left.scope right.scope))
    (hi : Demand right (childBoundary boundary right.scope left.scope)) (pin : Config)
    (fixed : ∀ point ∈ left.scope, point ∈ right.scope → point ∈ boundary)
    (known : lo.cached pin = some none) :
    let result := (Demand.join left right boundary within lo hi).query pin
    result.1 = none ∧ result.2.2 = {hits := 1,misses := 1,attempts := 1} := by
  let code := encodeSites boundary pin
  let trialPin := decodeSites boundary code
  let ports := pasteRegion boundary trialPin emptySeed
  have close : ∀ point ∈ childBoundary boundary left.scope right.scope, ports point = pin point := by
    intro point listed
    obtain ⟨onLeft,external|onRight⟩ := mem_childBoundary.mp listed
    · exact (pasteRegion_left _ _ _ _ external).trans (decodeSites_encode_at boundary pin external)
    · have external := fixed point onLeft onRight
      exact (pasteRegion_left _ _ _ _ external).trans (decodeSites_encode_at boundary pin external)
  have failed : lo.cachedWitness pin = some none := by
    obtain ⟨raw,hit,value⟩ := Option.map_eq_some'.mp known
    cases raw with
    | none => exact hit
    | some _ => cases value
  have fromCache : lo.cachedWitness ports = some none := (lo.cachedWitness_congr close).trans failed
  have hit : (lo.port.pull ports (lo.entries,lo.state)).answer = none ∧
      (lo.port.pull ports (lo.entries,lo.state)).work = {hits := 1} :=
    memoize_hits _ _ _ _ _ fromCache
  have noUnknown : freeSites (restrict left.scope right.scope) boundary = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro point occurs
    obtain ⟨shared,absent⟩ := mem_freeSites.mp occurs
    obtain ⟨onLeft,onRight⟩ := (mem_restrict ..).mp shared
    exact absent (fixed point onLeft onRight)
  let trial := joinTrial lo.geometry boundary lo.port hi.port trialPin emptySeed
    ((lo.entries,lo.state),(hi.entries,hi.state))
  have tried : trial.answer = none ∧ trial.work = {hits := 1} := by
    simp only [trial,joinTrial,joinTrialVia,joinResponses,← show ports = pasteRegion boundary trialPin emptySeed from rfl,hit.1,hit.2,and_self]
  have unknownEmpty : freeSites (restrict lo.geometry.sites hi.geometry.sites) boundary = [] := by
    simpa only [lo.geometry_eq,hi.geometry_eq] using noUnknown
  simp only [Demand.query,Demand.queryWitness,Demand.queryEncodedWitness,Demand.join,Demand.joinWith,Demand.joinKnown,memoize,Entries.empty,TreeMap.getElem?_emptyc,
    joinCore,JoinSearch.agree,InterfaceSnapshot.plan,Demand.interface,unknownEmpty,search,visitAssignments]
  change trial.answer.map Witness.read = none ∧ { {trial.work with attempts := trial.work.attempts+1} with misses := trial.work.misses+1 } =
    {hits := 1,misses := 1,attempts := 1}
  rw [tried.1,tried.2]
  exact ⟨rfl,rfl⟩

private def Demand.leaf (clause : LocalClause Point) (boundary : List Point)
    (geometry : WitnessScope) (geometryEq : geometry.sites = clause.sites)
    (order : Option (BoundaryOrder boundary) := none) : Demand (.leaf clause) boundary :=
  let unknowns := freeSites clause.sites boundary
  ⟨Unit,(),boundary,rfl,Entries.empty _ _,(fun code _ => leafCore clause boundary unknowns rfl order code),
    .leaf,geometry,geometryEq⟩

/-- Prepare empty maps using the reference list operations. Evaluating
one key recursively fills only the child keys reached by the search. -/
@[nospecialize] def demand : (tree : SeparatorTree Point) → (boundary : List Point) →
    (∀ point ∈ boundary, point ∈ tree.scope) → Demand tree boundary
  | .leaf clause, boundary, _ => Demand.leaf clause boundary (WitnessScope.leaf clause.sites) rfl
  | .join left right, boundary, within =>
    let leftScope := left.scope
    let rightScope := right.scope
    let lo := demand left (childBoundary boundary leftScope rightScope) (childBoundary_subset _ _ _)
    let hi := demand right (childBoundary boundary rightScope leftScope) (childBoundary_subset _ _ _)
    Demand.join left right boundary within lo hi

theorem demand_localEntries (tree : SeparatorTree Point) (boundary : List Point)
    (valid : ∀ point ∈ boundary, point ∈ tree.scope) : (tree.demand boundary valid).localEntries = 0 := by
  cases tree <;> rfl

/-- Install an empty cache using the geometry and membership already
prepared at each node. -/
@[nospecialize] private def ScopePlan.demandFromIndex : (plan : ScopePlan tree) → (boundary : List Point) →
    AddressIndex boundary → BoundaryOrder boundary → (∀ point ∈ boundary, point ∈ tree.scope) → Demand tree boundary
  | .leaf clause index, boundary, _, order, _ =>
    let plan := ScopePlan.leaf clause index
    Demand.leaf clause boundary plan.geometry plan.geometry_exact (some order)
  | .join (left := left) (right := right) lo hi index, boundary, incoming, order, within =>
    let indexed := lo.indexedPortsFromOrder hi boundary incoming order within
    let ports := indexed.ordered
    let lower := lo.demandFromIndex ports.lo indexed.loIndex indexed.loOrder (by
      rw [ports.lo_eq]
      exact childBoundary_subset boundary left.scope right.scope)
    let upper := hi.demandFromIndex ports.hi indexed.hiIndex indexed.hiOrder (by
      rw [ports.hi_eq]
      exact childBoundary_subset boundary right.scope left.scope)
    let geometry := (ScopePlan.join lo hi index).geometry
    Demand.joinKnown left right boundary within ports.lo ports.hi lower.interface upper.interface ports.lo_eq ports.hi_eq
      geometry (ScopePlan.join lo hi index).geometry_exact ports.free ports.free_eq (some order)

@[nospecialize] def ScopePlan.demand (plan : ScopePlan tree) (boundary : List Point)
    (within : ∀ point ∈ boundary, point ∈ tree.scope) : Demand tree boundary :=
  plan.demandFromIndex boundary (AddressIndex.ofList boundary) (BoundaryOrder.ofList boundary) within

theorem ScopePlan.demand_localEntries (plan : ScopePlan tree) (boundary : List Point)
    (within : ∀ point ∈ boundary, point ∈ tree.scope) : (plan.demand boundary within).localEntries = 0 := by
  cases plan <;> rfl

private theorem ScopePlan.demand_geometry (plan : ScopePlan tree) (boundary : List Point) (incoming : AddressIndex boundary)
    (order : BoundaryOrder boundary)
    (within : ∀ point ∈ boundary, point ∈ tree.scope) :
    (plan.demandFromIndex boundary incoming order within).geometry = plan.geometry := by
  cases plan <;> rfl

private theorem ScopePlan.prepare_demandFromIndex_eq (tree : SeparatorTree Point) (boundary : List Point)
    (incoming : AddressIndex boundary) (order : BoundaryOrder boundary)
    (within : ∀ point ∈ boundary, point ∈ tree.scope) :
    (ScopePlan.prepare tree).demandFromIndex boundary incoming order within = tree.demand boundary within := by
  induction tree generalizing boundary with
  | leaf _ =>
    simp only [ScopePlan.prepare,ScopePlan.demandFromIndex,SeparatorTree.demand,Demand.leaf,leafCore,boundaryPaste_eq]
    rfl
  | join left right hl hr =>
    have geometryEq := ScopePlan.prepare_join_geometry left right
    have leftGeometry : ∀ boundary within, (left.demand boundary within).geometry = (ScopePlan.prepare left).geometry :=
      fun keys inside => (congrArg Demand.geometry (hl keys (.ofList keys) (.ofList keys) inside)).symm.trans
        (demand_geometry _ _ _ _ _)
    have rightGeometry : ∀ boundary within, (right.demand boundary within).geometry = (ScopePlan.prepare right).geometry :=
      fun keys inside => (congrArg Demand.geometry (hr keys (.ofList keys) (.ofList keys) inside)).symm.trans
        (demand_geometry _ _ _ _ _)
    simp only [← leftGeometry (childBoundary boundary left.scope right.scope) (childBoundary_subset _ _ _),
      ← rightGeometry (childBoundary boundary right.scope left.scope) (childBoundary_subset _ _ _)] at geometryEq
    let plan := ScopePlan.prepare (SeparatorTree.join left right)
    have align (ports : ScopePlan.Ports left right boundary)
        (loIndex : AddressIndex ports.lo) (hiIndex : AddressIndex ports.hi)
        (loOrder : BoundaryOrder ports.lo) (hiOrder : BoundaryOrder ports.hi) :
        let lower := (ScopePlan.prepare left).demandFromIndex ports.lo loIndex loOrder (fun p h =>
          childBoundary_subset boundary left.scope right.scope p (ports.lo_eq ▸ h))
        let upper := (ScopePlan.prepare right).demandFromIndex ports.hi hiIndex hiOrder (fun p h =>
          childBoundary_subset boundary right.scope left.scope p (ports.hi_eq ▸ h))
        Demand.joinKnown left right boundary within ports.lo ports.hi lower.interface upper.interface
          ports.lo_eq ports.hi_eq plan.geometry plan.geometry_exact ports.free ports.free_eq (some order) =
          (SeparatorTree.join left right).demand boundary within := by
      cases ports with
      | mk lo hi free loEq hiEq freeEq =>
        subst lo
        subst hi
        subst free
        simp only [hl,hr,SeparatorTree.demand,Demand.join,Demand.joinWith,InterfaceSnapshot.plan,Demand.interface]
        dsimp only [plan] at *
        have loScope := (left.demand (childBoundary boundary left.scope right.scope) (childBoundary_subset _ _ _)).geometry_eq
        have hiScope := (right.demand (childBoundary boundary right.scope left.scope) (childBoundary_subset _ _ _)).geometry_eq
        simp only [geometryEq,loScope,hiScope,freeSites,Demand.joinKnown,joinCore,JoinSearch.agree]
    let ports := (ScopePlan.prepare left).indexedPortsFromOrder (ScopePlan.prepare right) boundary incoming order within
    exact align ports.ordered ports.loIndex ports.hiIndex ports.loOrder ports.hiOrder

theorem ScopePlan.prepare_demand_eq (tree : SeparatorTree Point) (boundary : List Point)
    (within : ∀ point ∈ boundary, point ∈ tree.scope) :
    (ScopePlan.prepare tree).demand boundary within = tree.demand boundary within :=
  prepare_demandFromIndex_eq tree boundary (.ofList boundary) (.ofList boundary) within

/-- Keep an entire snapshot at the very same ordered interface. A
different interface needs its own preparation, including underneath it. -/
@[nospecialize] def Demand.atBoundary (source : Demand tree before) (after : List Point)
    (within : ∀ point ∈ after, point ∈ tree.scope) : Demand tree after :=
  if same : source.keys = after then (source.keys_eq.symm.trans same) ▸ source
  else tree.demand after within

theorem Demand.atBoundary_eq (source : Demand tree before) (after : List Point)
    (within : ∀ point ∈ after, point ∈ tree.scope) (same : before = after) :
    source.atBoundary after within = same ▸ source := by
  subst after
  simp only [atBoundary,dif_pos source.keys_eq]

theorem Demand.atBoundary_fresh (source : Demand tree before) (after : List Point)
    (within : ∀ point ∈ after, point ∈ tree.scope) (changed : before ≠ after) :
    source.atBoundary after within = tree.demand after within :=
  dif_neg fun same => changed (source.keys_eq.symm.trans same)

/-- Attach a fresh right branch, using the previous left subtree whenever
its ordered child interface agrees with its prior external interface. -/
@[nospecialize] def Demand.attach (source : Demand left before) (right : SeparatorTree Point)
    (boundary : List Point) (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join left right).scope) :
    Demand (SeparatorTree.join left right) boundary :=
  let leftScope := left.scope
  let rightScope := right.scope
  let lo := source.atBoundary (childBoundary boundary leftScope rightScope) (childBoundary_subset _ _ _)
  let hi := right.demand (childBoundary boundary rightScope leftScope) (childBoundary_subset _ _ _)
  Demand.join left right boundary within lo hi

theorem Demand.attach_localEntries (source : Demand left before) (right : SeparatorTree Point)
    (boundary : List Point) (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join left right).scope) :
    (source.attach right boundary within).localEntries = 0 := rfl

theorem Demand.attach_keeps (source : Demand left before) (right : SeparatorTree Point)
    (boundary : List Point) (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join left right).scope)
    (same : before = childBoundary boundary left.scope right.scope) :
    source.attach right boundary within =
      Demand.join left right boundary within (same ▸ source)
        (right.demand (childBoundary boundary right.scope left.scope) (childBoundary_subset _ _ _)) := by
  simp only [attach,atBoundary_eq _ _ _ same]

theorem Demand.attach_rebuilds (source : Demand left before) (right : SeparatorTree Point)
    (boundary : List Point) (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join left right).scope)
    (changed : before ≠ childBoundary boundary left.scope right.scope) :
    source.attach right boundary within = (SeparatorTree.join left right).demand boundary within := by
  simp only [attach,atBoundary_fresh _ _ _ changed,demand]

theorem rotate_boundary_membership {α : Type} [DecidableEq α] (a b c : SeparatorTree α)
    (outer : List α) (point : α) :
    let ab := childBoundary outer (.join a b : SeparatorTree α).scope c.scope
    let bc := childBoundary outer (.join b c : SeparatorTree α).scope a.scope
    (point ∈ childBoundary ab a.scope b.scope ↔ point ∈ childBoundary outer a.scope (.join b c : SeparatorTree α).scope) ∧
    (point ∈ childBoundary ab b.scope a.scope ↔ point ∈ childBoundary bc b.scope c.scope) ∧
    (point ∈ childBoundary outer c.scope (.join a b : SeparatorTree α).scope ↔ point ∈ childBoundary bc c.scope b.scope) := by
  simp only [mem_childBoundary,mem_join_scope]
  by_cases ha : point ∈ a.scope <;> by_cases hb : point ∈ b.scope <;> by_cases hc : point ∈ c.scope <;> simp [ha,hb,hc]

private theorem Demand.reuseEquivalent_branches (source : Demand old before)
    (target : Demand (.join left right) after) (same : before = after)
    (semantics : ∀ seed, old.accepts seed = (SeparatorTree.join left right).accepts seed) :
    (source.reuseEquivalent target same semantics).branches = target.branches := rfl

/-- Rotate a join and retain all three unchanged subtrees. The new inner
join prepares its own map and the root keeps its map. -/
@[nospecialize] def Demand.rotate (a b c : SeparatorTree Point)
    (source : Demand (.join (.join a b) c) boundary)
    (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join a (.join b c)).scope) :
    Demand (.join a (.join b c)) boundary :=
  let old := source.branches
  let earlier := old.1.branches
  let bc := SeparatorTree.join b c
  let inner := childBoundary boundary bc.scope a.scope
  let lo := earlier.1.retarget fun point => (rotate_boundary_membership a b c boundary point).1
  let middle := earlier.2.retarget fun point => (rotate_boundary_membership a b c boundary point).2.1
  let hi := old.2.retarget fun point => (rotate_boundary_membership a b c boundary point).2.2
  let right := Demand.joinWith b c inner (childBoundary_subset _ _ _) middle hi
  let target := Demand.joinWith a bc boundary within lo right.interface
  source.reuseEquivalent target rfl (fun _ => by simp only [accepts,Bool.and_assoc])

theorem Demand.rotate_cached (a b c : SeparatorTree Point) (source : Demand (.join (.join a b) c) boundary)
    (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join a (.join b c)).scope) (pin : Config) :
    (source.rotate a b c within).cached pin = source.cached pin := by
  unfold rotate
  rw [reuseEquivalent_cached]

theorem Demand.rotate_cachedWitness (a b c : SeparatorTree Point) (source : Demand (.join (.join a b) c) boundary)
    (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join a (.join b c)).scope) (pin : Config) :
    (source.rotate a b c within).cachedWitness pin = source.cachedWitness pin := by
  unfold rotate
  rw [reuseEquivalent_cachedWitness]

theorem Demand.rotate_branches (a b c : SeparatorTree Point) (source : Demand (.join (.join a b) c) boundary)
    (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join a (.join b c)).scope) :
    let moved := (source.rotate a b c within).branches
    moved.1 = source.branches.1.branches.1.retarget (fun point => (rotate_boundary_membership a b c boundary point).1) ∧
    moved.2.branches.1 = source.branches.1.branches.2.retarget (fun point => (rotate_boundary_membership a b c boundary point).2.1) ∧
    moved.2.branches.2 = source.branches.2.retarget (fun point => (rotate_boundary_membership a b c boundary point).2.2) := by
  simp only [rotate,reuseEquivalent_branches,joinWith_branches,interface_branches,and_self]

/-- Depth of the leftmost leaf. A root rotation shortens this path by one. -/
def leftDepth : SeparatorTree α → Nat
  | .leaf _ => 0
  | .join left _ => left.leftDepth + 1

/-- Apply up to the given number of root rotations toward the right. -/
def rotatePrefix : Nat → SeparatorTree α → SeparatorTree α
  | 0, tree => tree
  | steps+1, .join (.join a b) c => rotatePrefix steps (.join a (.join b c))
  | _+1, tree => tree

theorem rotatePrefix_scope [DecidableEq α] (steps : Nat) (tree : SeparatorTree α) :
    (tree.rotatePrefix steps).scope = tree.scope := by
  induction steps generalizing tree with
  | zero => rfl
  | succ n ih =>
    cases tree with
    | leaf _ => rfl
    | join left right =>
      cases left with
      | leaf _ => rfl
      | join a b => exact (ih (.join a (.join b right))).trans (scope_assoc a b right).symm

theorem rotatePrefix_leftDepth (steps : Nat) (tree : SeparatorTree α) :
    (tree.rotatePrefix steps).leftDepth = tree.leftDepth - min steps (tree.leftDepth-1) := by
  induction steps generalizing tree with
  | zero => simp [rotatePrefix]
  | succ n ih =>
    cases tree with
    | leaf _ => rfl
    | join left right =>
      cases left with
      | leaf _ => simp [rotatePrefix,leftDepth]
      | join a b =>
        rw [rotatePrefix,ih]
        simp only [leftDepth]
        omega

@[nospecialize] private def Demand.rotatePrefixCore : (steps : Nat) → (tree : SeparatorTree Point) →
    Demand tree boundary → (∀ point ∈ boundary, point ∈ tree.scope) → Demand (tree.rotatePrefix steps) boundary
  | 0, _, source, _ => source
  | n+1, .join (.join a b) c, source, within =>
    have inside : ∀ point ∈ boundary, point ∈ (SeparatorTree.join a (.join b c)).scope :=
      fun point known => scope_assoc a b c ▸ within point known
    Demand.rotatePrefixCore n _ (source.rotate a b c inside) inside
  | _+1, .leaf _, source, _ => source
  | _+1, .join (.leaf _) _, source, _ => source

private theorem Demand.rotatePrefixCore_cachedWitness (steps : Nat) (tree : SeparatorTree Point) (source : Demand tree boundary)
    (within : ∀ point ∈ boundary, point ∈ tree.scope) (pin : Config) :
    (Demand.rotatePrefixCore steps tree source within).cachedWitness pin = source.cachedWitness pin := by
  induction steps generalizing tree with
  | zero => rfl
  | succ n ih =>
    cases tree with
    | leaf _ => rfl
    | join left right =>
      cases left with
      | leaf _ => rfl
      | join a b => simp only [Demand.rotatePrefixCore,ih,rotate_cachedWitness]

/-- Apply root rotations using the boundary already stored with the
source table. The child snapshots keep their original key layouts. -/
@[macro_inline] def Demand.rotatePrefix (steps : Nat) (tree : SeparatorTree Point) (source : Demand tree boundary)
    (within : ∀ point ∈ boundary, point ∈ tree.scope) : Demand (tree.rotatePrefix steps) boundary :=
  let prepared : Demand tree source.keys := source.keys_eq.symm ▸ source
  let moved := Demand.rotatePrefixCore steps tree prepared (source.keys_eq.symm ▸ within)
  source.keys_eq ▸ moved

theorem Demand.rotatePrefix_cachedWitness (steps : Nat) (tree : SeparatorTree Point) (source : Demand tree boundary)
    (within : ∀ point ∈ boundary, point ∈ tree.scope) (pin : Config) :
    (Demand.rotatePrefix steps tree source within).cachedWitness pin = source.cachedWitness pin := by
  unfold rotatePrefix
  dsimp only
  have castBoundary {shape : SeparatorTree Point} {first second : List Point}
      (snapshot : Demand shape first) (eq : first = second) :
      (show Demand shape second from eq ▸ snapshot).cachedWitness pin = snapshot.cachedWitness pin :=
    cachedWitness_cast snapshot rfl eq pin
  rw [castBoundary,rotatePrefixCore_cachedWitness,castBoundary]

theorem Demand.rotatePrefix_cached (steps : Nat) (tree : SeparatorTree Point) (source : Demand tree boundary)
    (within : ∀ point ∈ boundary, point ∈ tree.scope) (pin : Config) :
    (Demand.rotatePrefix steps tree source within).cached pin = source.cached pin :=
  congrArg (Option.map (Option.map Witness.read)) (rotatePrefix_cachedWitness steps tree source within pin)

end CVLab.SeparatorTree

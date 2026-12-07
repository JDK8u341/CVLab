import CVLab.FrontierWitness
import Std.Data.TreeSet.Lemmas

namespace CVLab.SupportComponents

open Std

structure Group (α : Type) where
  items : List α
  support : TreeSet Point

def Uses (sites : α → List Point) (items : List α) (point : Point) : Prop :=
  ∃ item ∈ items, point ∈ sites item

def Separate (a b : Group α) : Prop :=
  ∀ point, a.support.contains point = true → b.support.contains point = true → False

private def Valid (sites : α → List Point) (g : Group α) : Prop :=
  ∀ point, g.support.contains point = true ↔ Uses sites g.items point

private def touches (sites : List Point) (g : Group α) : Bool := sites.any g.support.contains

private theorem touches_exact (sites : List Point) (g : Group α) :
    touches sites g = true ↔ ∃ point ∈ sites, g.support.contains point = true := List.any_eq_true

private def merge (sites : α → List Point) (item : α) (groups : List (Group α)) : Group α :=
  let support := match groups with
    | [] => TreeSet.ofList (sites item)
    | first::rest => (first.support.insertMany (sites item)).insertMany (rest.flatMap fun g => g.support.toList)
  ⟨item::groups.flatMap Group.items,support⟩

private theorem merge_support (sites : α → List Point) (item : α) (groups : List (Group α)) (point : Point) :
    (merge sites item groups).support.contains point = true ↔ point ∈ sites item ∨
      ∃ g ∈ groups, g.support.contains point = true := by
  cases groups with
  | nil => simp [merge,TreeSet.contains_ofList]
  | cons first rest =>
    have memRest : point ∈ rest.flatMap (fun g => g.support.toList) ↔
        ∃ g ∈ rest, g.support.contains point = true := by
      simp [TreeSet.mem_toList,TreeSet.mem_iff_contains]
    simp only [merge,TreeSet.contains_insertMany_list,Bool.or_eq_true,List.contains_iff_mem,
      memRest,List.mem_cons,exists_eq_or_imp]
    exact ⟨fun h => h.elim (fun a => a.elim (fun b => .inr (.inl b)) .inl) (fun b => .inr (.inr b)),
      fun h => h.elim (fun a => .inl (.inr a)) (fun a => a.elim (fun b => .inl (.inl b)) .inr)⟩

private theorem splitUses (sites : α → List Point) (item : α) (groups : List (Group α)) (point : Point) :
    Uses sites (item::groups.flatMap Group.items) point ↔ point ∈ sites item ∨
      ∃ g ∈ groups, Uses sites g.items point := by
  constructor
  · rintro ⟨a,atA,inside⟩
    rcases List.mem_cons.mp atA with rfl | tail
    · exact .inl inside
    · obtain ⟨group,listed,member⟩ := List.mem_flatMap.mp tail
      exact .inr ⟨group,listed,a,member,inside⟩
  · rintro (single | ⟨group,listed,a,member,inside⟩)
    · exact ⟨item,List.mem_cons_self,single⟩
    · exact ⟨a,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨group,listed,member⟩),inside⟩

private theorem merge_valid (sites : α → List Point) (item : α) (groups : List (Group α))
    (valid : ∀ g ∈ groups, Valid sites g) : Valid sites (merge sites item groups) := by
  intro point
  rw [merge_support]
  change _ ↔ Uses sites (item::groups.flatMap Group.items) point
  rw [splitUses]
  constructor <;> intro h
  · exact h.imp id (fun ⟨g,listed,hit⟩ => ⟨g,listed,(valid g listed point).mp hit⟩)
  · exact h.imp id (fun ⟨g,listed,hit⟩ => ⟨g,listed,(valid g listed point).mpr hit⟩)

private def insert (sites : α → List Point) (item : α) (groups : List (Group α)) : List (Group α) :=
  let (linked,independent) := groups.partition (touches (sites item))
  merge sites item linked :: independent

private theorem insert_perm (sites : α → List Point) (item : α) (groups : List (Group α)) :
    ((insert sites item groups).flatMap Group.items).Perm (item::groups.flatMap Group.items) := by
  unfold insert
  rw [List.partition_eq_filter_filter]
  simp only [List.flatMap_cons,merge,List.cons_append]
  apply List.Perm.cons
  rw [← List.flatMap_append]
  exact (List.filter_append_perm (touches (sites item)) groups).flatMap_right Group.items

private theorem insert_valid (sites : α → List Point) (item : α) (groups : List (Group α))
    (valid : ∀ g ∈ groups, Valid sites g) : ∀ g ∈ insert sites item groups, Valid sites g := by
  simp only [insert,List.partition_eq_filter_filter,List.forall_mem_cons]
  exact ⟨merge_valid _ _ _ (fun g h => valid g (List.mem_filter.mp h).1),
    fun g h => valid g (List.mem_filter.mp h).1⟩

private theorem separate_reverse {a b : Group α} (h : Separate a b) : Separate b a :=
  fun point hb ha => h point ha hb

private theorem separate_of_mem {groups : List (Group α)} (apart : groups.Pairwise Separate)
    {a b : Group α} (ha : a ∈ groups) (hb : b ∈ groups) (different : a ≠ b) : Separate a b := by
  induction apart with
  | nil => cases ha
  | cons elsewhere rest ih =>
    rcases List.mem_cons.mp ha with rfl | la <;> rcases List.mem_cons.mp hb with same | lb
    · exact (different same.symm).elim
    · exact elsewhere _ lb
    · exact separate_reverse (same ▸ elsewhere _ la)
    · exact ih la lb

private theorem insert_separate (sites : α → List Point) (item : α) (groups : List (Group α))
    (apart : groups.Pairwise Separate) : (insert sites item groups).Pairwise Separate := by
  rw [insert,List.partition_eq_filter_filter,List.pairwise_cons]
  refine ⟨?_,List.Pairwise.filter _ apart⟩
  intro b listed point left right
  obtain ⟨old,away⟩ := List.mem_filter.mp listed
  have untouched : touches (sites item) b ≠ true := by simpa using away
  rcases (merge_support ..).mp left with single | ⟨a,linked,inside⟩
  · exact untouched ((touches_exact ..).mpr ⟨point,single,right⟩)
  · obtain ⟨prior,touch⟩ := List.mem_filter.mp linked
    have different : a ≠ b := by intro eq; subst a; exact untouched touch
    exact separate_of_mem apart prior old different point inside right

/-- The graph has one vertex per request, with edges for shared addresses.
Adding a request joins all the old groups it touches in one step. -/
def partition (sites : α → List Point) (items : List α) : List (Group α) :=
  items.foldr (insert sites) []

theorem partition_perm (sites : α → List Point) (items : List α) :
    ((partition sites items).flatMap Group.items).Perm items := by
  induction items with
  | nil => rfl
  | cons item tail ih => exact (insert_perm sites item (partition sites tail)).trans (.cons _ ih)

theorem partition_support (sites : α → List Point) (items : List α) {g : Group α}
    (listed : g ∈ partition sites items) (point : Point) : g.support.contains point = true ↔ Uses sites g.items point := by
  induction items generalizing g point with
  | nil => cases listed
  | cons item tail ih => exact insert_valid _ _ _ (fun _ old x => ih old x) g listed point

theorem partition_separate (sites : α → List Point) (items : List α) :
    (partition sites items).Pairwise Separate := by
  induction items with
  | nil => exact .nil
  | cons item tail ih => exact insert_separate sites item (partition sites tail) ih

/-- Every equivalence relation identifying requests with a shared site is
constant on each computed group. Combined with separation, this certifies
that grouping into connected supports makes no unnecessary mergers. -/
theorem partition_minimal (sites : α → List Point) (items : List α) (relation : Setoid α)
    (edge : ∀ a ∈ items, ∀ b ∈ items, ∀ point ∈ sites a, point ∈ sites b → relation.r a b)
    {group : Group α} (listed : group ∈ partition sites items) :
    ∀ a ∈ group.items, ∀ b ∈ group.items, relation.r a b := by
  induction items generalizing group with
  | nil => cases listed
  | cons item tail ih =>
    let old := partition sites tail
    let link : Group α → Bool := touches (sites item)
    have edgeTail : ∀ a ∈ tail, ∀ b ∈ tail, ∀ point ∈ sites a, point ∈ sites b → relation.r a b :=
      fun a ha b hb => edge a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    change group ∈ insert sites item old at listed
    simp only [insert,List.partition_eq_filter_filter,List.mem_cons] at listed
    rcases listed with rfl | unchanged
    · have connects (a : α) (member : a ∈ (merge sites item (old.filter link)).items) : relation.r item a := by
        change a ∈ item :: (old.filter link).flatMap Group.items at member
        rcases List.mem_cons.mp member with same | fromOld
        · exact same ▸ relation.refl item
        · obtain ⟨g,there,hasA⟩ := List.mem_flatMap.mp fromOld
          obtain ⟨original,joined⟩ := List.mem_filter.mp there
          obtain ⟨point,atItem,atGroup⟩ := (touches_exact ..).mp joined
          obtain ⟨neighbor,inGroup,atNeighbor⟩ := (partition_support sites tail original point).mp atGroup
          have inTail : neighbor ∈ tail := (partition_perm sites tail).mem_iff.mp
            (List.mem_flatMap.mpr ⟨g,original,inGroup⟩)
          exact relation.trans (edge item List.mem_cons_self neighbor (List.mem_cons_of_mem _ inTail) point atItem atNeighbor)
            (ih edgeTail original neighbor inGroup a hasA)
      exact fun a hasA b hasB => relation.trans (relation.symm (connects a hasA)) (connects b hasB)
    · exact ih edgeTail (List.mem_filter.mp unchanged).1

private def mergeWitness (group : Group α) (localWitness other : FrontierWitness.Witness) :
    FrontierWitness.Witness :=
  other.insertMany (localWitness.toList.filter group.support.contains)

private theorem read_merge (group : Group α) (localWitness other : FrontierWitness.Witness) (point : Point) :
    FrontierWitness.read (mergeWitness group localWitness other) point =
      (FrontierWitness.read other point || (FrontierWitness.read localWitness point && group.support.contains point)) := by
  simp only [mergeWitness,FrontierWitness.read,TreeSet.contains_insertMany_list]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [List.contains_iff_mem,TreeSet.mem_toList,TreeSet.mem_iff_contains]

private def plusWork (a b : FrontierWitness.SearchWork) : FrontierWitness.SearchWork :=
  ⟨a.checked+b.checked,a.materialized+b.materialized⟩

private def run (make : α → FrontierWitness.KeyedClause Unit) (order : List α → List α)
    (witness : FrontierWitness.Witness) (work : FrontierWitness.SearchWork) :
    List (Group α) → Option FrontierWitness.Witness × FrontierWitness.SearchWork
  | [] => (some witness,work)
  | group::rest =>
    let result := FrontierWitness.solveKeyed () ((order group.items).map make)
    let counts := plusWork work result.work
    match result.witness with
    | none => (none,counts)
    | some localWitness => run make order (mergeWitness group localWitness witness) counts rest

def sites (make : α → FrontierWitness.KeyedClause Unit) (item : α) : List Point :=
  (make item).clause.sites

def Accepts (make : α → FrontierWitness.KeyedClause Unit) (items : List α) (seed : Config) : Prop :=
  ∀ item ∈ items, (make item).clause.accepts seed = true

private theorem local_sound (make : α → FrontierWitness.KeyedClause Unit) (order : List α → List α)
    (perm : ∀ items, (order items).Perm items) (items : List α) {witness : FrontierWitness.Witness}
    (found : (FrontierWitness.solveKeyed () ((order items).map make)).witness = some witness) :
    Accepts make items (FrontierWitness.read witness) := by
  rw [FrontierWitness.solveKeyed_exact] at found
  intro item listed
  exact FrontierWitness.solve_sound _ found _ (List.mem_map_of_mem (List.mem_map_of_mem ((perm items).mem_iff.mpr listed)))

private theorem local_admits (make : α → FrontierWitness.KeyedClause Unit) (order : List α → List α)
    (perm : ∀ items, (order items).Perm items) (items : List α) (seed : Config)
    (good : Accepts make items seed) : (FrontierWitness.solveKeyed () ((order items).map make)).witness.isSome = true := by
  rw [FrontierWitness.solveKeyed_exact,FrontierWitness.solve_exact]
  refine ⟨seed,?_⟩
  intro clause listed
  obtain ⟨request,inOrder,equal⟩ := List.mem_map.mp listed
  obtain ⟨item,inItems,same⟩ := List.mem_map.mp inOrder
  rw [← equal,← same]
  exact good item ((perm items).mem_iff.mp inItems)

private theorem run_admits (make : α → FrontierWitness.KeyedClause Unit) (order : List α → List α)
    (perm : ∀ items, (order items).Perm items) (groups : List (Group α)) (seed : Config)
    (good : Accepts make (groups.flatMap Group.items) seed) (witness : FrontierWitness.Witness)
    (work : FrontierWitness.SearchWork) : (run make order witness work groups).1.isSome = true := by
  induction groups generalizing witness work with
  | nil => rfl
  | cons group rest ih =>
    have this : Accepts make group.items seed := fun a listed =>
      good a (List.mem_append_left _ listed)
    have admitted := local_admits make order perm group.items seed this
    unfold run
    dsimp only
    cases found : (FrontierWitness.solveKeyed () ((order group.items).map make)).witness with
    | none => simp [found] at admitted
    | some w => exact ih (fun a listed => good a (List.mem_append_right _ listed)) _ _

private theorem run_sound (make : α → FrontierWitness.KeyedClause Unit) (order : List α → List α)
    (perm : ∀ items, (order items).Perm items) (groups : List (Group α)) (done : List α)
    (scopes : ∀ group ∈ groups, Valid (sites make) group) (apart : groups.Pairwise Separate)
    (pastApart : ∀ group ∈ groups, ∀ point, Uses (sites make) done point → group.support.contains point = false)
    (witness : FrontierWitness.Witness) (work : FrontierWitness.SearchWork)
    (good : Accepts make done (FrontierWitness.read witness))
    (outside : ∀ point, ¬ Uses (sites make) done point → FrontierWitness.read witness point = false)
    {result : FrontierWitness.Witness} (found : (run make order witness work groups).1 = some result) :
    Accepts make (done++groups.flatMap Group.items) (FrontierWitness.read result) := by
  induction groups generalizing witness work done with
  | nil =>
    have eq : witness = result := Option.some.inj found
    simpa [eq] using good
  | cons group rest ih =>
    unfold run at found
    dsimp only at found
    cases localResult : (FrontierWitness.solveKeyed () ((order group.items).map make)).witness with
    | none => simp [localResult] at found
    | some current =>
      rw [localResult] at found
      have now := local_sound make order perm group.items localResult
      have shape : done++(group::rest).flatMap Group.items = (done++group.items)++rest.flatMap Group.items := by simp [List.append_assoc]
      rw [shape]
      apply ih (done++group.items) (fun x h => scopes x (List.mem_cons_of_mem _ h)) (List.pairwise_cons.mp apart).2 _
        (mergeWitness group current witness) _ _ _ found
      · intro next listed point ⟨item,member,used⟩
        rcases List.mem_append.mp member with earlier | this
        · exact pastApart next (List.mem_cons_of_mem _ listed) point ⟨item,earlier,used⟩
        · have atGroup := (scopes group List.mem_cons_self point).mpr ⟨item,this,used⟩
          exact Bool.eq_false_iff.mpr ((List.pairwise_cons.mp apart).1 next listed point atGroup)
      · intro item listed
        rcases List.mem_append.mp listed with earlier | this
        · rw [(make item).clause.localCongr _ _ (fun point visible => by
            rw [read_merge,pastApart group List.mem_cons_self point ⟨item,earlier,visible⟩,Bool.and_false,Bool.or_false])]
          exact good item earlier
        · rw [(make item).clause.localCongr _ _ (fun point visible => by
            have inside := (scopes group List.mem_cons_self point).mpr ⟨item,this,visible⟩
            have fresh : ¬ Uses (sites make) done point := by
              intro overlap
              rw [pastApart group List.mem_cons_self point overlap] at inside
              cases inside
            rw [read_merge,outside point fresh,inside,Bool.false_or,Bool.and_true])]
          exact now item this
      · intro point absent
        have noPast : ¬ Uses (sites make) done point := fun ⟨item,listed,visible⟩ =>
          absent ⟨item,List.mem_append_left _ listed,visible⟩
        have noCurrent : group.support.contains point = false := by
          apply Bool.eq_false_iff.mpr
          intro hit
          obtain ⟨item,listed,visible⟩ := (scopes group List.mem_cons_self point).mp hit
          exact absent ⟨item,List.mem_append_right _ listed,visible⟩
        rw [read_merge,outside point noPast,noCurrent,Bool.and_false,Bool.false_or]

/-- Independently solve connected supports and assemble one sparse witness. -/
def solve (make : α → FrontierWitness.KeyedClause Unit) (order : List α → List α) (items : List α) :
    Option FrontierWitness.Witness × FrontierWitness.SearchWork :=
  run make order ∅ {} (partition (sites make) items)

theorem solve_sound (make : α → FrontierWitness.KeyedClause Unit) (order : List α → List α)
    (perm : ∀ items, (order items).Perm items) (items : List α) {result : FrontierWitness.Witness}
    (found : (solve make order items).1 = some result) : Accepts make items (FrontierWitness.read result) := by
  have good := run_sound make order perm (partition (sites make) items) []
    (fun _ listed point => partition_support _ _ listed point) (partition_separate _ _)
    (by simp [Uses]) ∅ {} (by simp [Accepts]) (by simp [FrontierWitness.read]) found
  exact fun a listed => good a (List.mem_append_right _ ((partition_perm _ items).mem_iff.mpr listed))

theorem solve_exact (make : α → FrontierWitness.KeyedClause Unit) (order : List α → List α)
    (perm : ∀ items, (order items).Perm items) (items : List α) :
    (solve make order items).1.isSome = true ↔ ∃ seed : Config, Accepts make items seed := by
  constructor
  · intro admitted
    cases found : (solve make order items).1 with
    | none => simp [found] at admitted
    | some witness => exact ⟨_,solve_sound make order perm items found⟩
  · rintro ⟨seed,good⟩
    apply run_admits make order perm _ seed
    exact fun a listed => good a ((partition_perm _ items).mem_iff.mp listed)

end CVLab.SupportComponents

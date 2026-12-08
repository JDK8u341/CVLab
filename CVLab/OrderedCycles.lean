import Std

namespace CVLab.OrderedCycles

/-- Follow an ordered list of additional vertices, then traverse the closing edge. -/
def Walk (edge : α → α → Bool) (finish start : α) : List α → Prop
  | [] => edge start finish = true
  | next::tail => edge start next = true ∧ Walk edge finish next tail

def Cycle (edge : α → α → Bool) : List α → Prop
  | [] => False
  | anchor::tail => Walk edge anchor anchor tail

private structure Route (α : Type u) where
  nodes : List α
  count : Nat
  size : count = nodes.length

private def Route.empty : Route α := ⟨[],0,rfl⟩

private def Route.prepend (node : α) (route : Route α) : Route α :=
  ⟨node::route.nodes,route.count+1,by rw [List.length_cons,route.size]⟩

private def prefer (first second : Option (Route α)) : Option (Route α) :=
  match first,second with
  | none,_ => second
  | some _,none => first
  | some x,some y => if x.count ≤ y.count then first else second

private theorem prefer_origin {first second : Option (Route α)} {answer : Route α}
    (found : prefer first second = some answer) : first = some answer ∨ second = some answer := by
  cases first with
  | none => exact .inr found
  | some a =>
    cases second with
    | none => exact .inl found
    | some b =>
      by_cases shorter : a.count ≤ b.count
      · exact .inl (by simpa only [prefer,if_pos shorter] using found)
      · exact .inr (by simpa only [prefer,if_neg shorter] using found)

private theorem prefer_left (a : Route α) (right : Option (Route α)) :
    ∃ picked, prefer (some a) right = some picked ∧ picked.count ≤ a.count := by
  cases right with
  | none => exact ⟨a,rfl,Nat.le_refl _⟩
  | some b =>
    by_cases shorter : a.count ≤ b.count
    · exact ⟨a,by simp [prefer,shorter],Nat.le_refl _⟩
    · exact ⟨b,by simp [prefer,shorter],by omega⟩

private theorem prefer_right (left : Option (Route α)) (b : Route α) :
    ∃ picked, prefer left (some b) = some picked ∧ picked.count ≤ b.count := by
  cases left with
  | none => exact ⟨b,rfl,Nat.le_refl _⟩
  | some a =>
    by_cases shorter : a.count ≤ b.count
    · exact ⟨a,by simp [prefer,shorter],shorter⟩
    · exact ⟨b,by simp [prefer,shorter],Nat.le_refl _⟩

private structure Best (allowed : List α → Prop) (answer : Option (Route α)) : Prop where
  sound : ∀ r, answer = some r → allowed r.nodes
  compares : ∀ xs, allowed xs → ∃ r, answer = some r ∧ r.count ≤ xs.length

private theorem Best.congr {a b : List α → Prop} {answer : Option (Route α)}
    (best : Best a answer) (same : ∀ xs, a xs ↔ b xs) : Best b answer :=
  ⟨fun r hit => (same r.nodes).mp (best.sound r hit),fun xs fit => best.compares xs ((same xs).mpr fit)⟩

private theorem Best.none (allowed : List α → Prop) (impossible : ∀ xs, ¬allowed xs) : Best allowed none :=
  ⟨by intros; contradiction,fun xs fit => (impossible xs fit).elim⟩

private theorem Best.union {a b : List α → Prop} {left right : Option (Route α)}
    (low : Best a left) (high : Best b right) : Best (fun xs => a xs ∨ b xs) (prefer left right) := by
  refine ⟨?_,?_⟩
  · intro r found
    exact (prefer_origin found).imp (low.sound r) (high.sound r)
  · rintro xs (hit | hit)
    · obtain ⟨first,rfl,bound⟩ := low.compares xs hit
      obtain ⟨r,picked,cost⟩ := prefer_left first right
      exact ⟨r,picked,Nat.le_trans cost bound⟩
    · obtain ⟨second,rfl,bound⟩ := high.compares xs hit
      obtain ⟨r,picked,cost⟩ := prefer_right left second
      exact ⟨r,picked,Nat.le_trans cost bound⟩

private theorem Best.prepend {allowed : List α → Prop} {answer : Option (Route α)}
    (best : Best allowed answer) (node : α) :
    Best (fun ys => ∃ xs, ys = node::xs ∧ allowed xs) (answer.map (Route.prepend node)) := by
  refine ⟨?_,?_⟩
  · intro r hit
    obtain ⟨tail,sub,rfl⟩ := Option.map_eq_some'.mp hit
    exact ⟨tail.nodes,rfl,best.sound tail sub⟩
  · rintro ys ⟨xs,rfl,fit⟩
    obtain ⟨r,picked,bound⟩ := best.compares xs fit
    exact ⟨r.prepend node,by simp [picked],Nat.succ_le_succ bound⟩

private abbrev Table (α : Type u) := List (α × Option (Route α))

private def Admissible (edge : α → α → Bool) (finish start : α) (available path : List α) : Prop :=
  path.Sublist available ∧ Walk edge finish start path

private inductive Ready (edge : α → α → Bool) (finish : α) : List α → Table α → Prop where
  | empty : Ready edge finish [] []
  | cons {next : α} {rest : List α} {ans : Option (Route α)} {tail : Table α} :
    Best (Admissible edge finish next rest) ans → Ready edge finish rest tail →
    Ready edge finish (next::rest) ((next,ans)::tail)

private def extend (edge : α → α → Bool) (start : α) : Table α → Option (Route α)
  | [] => none
  | (next,answer)::rest =>
    let skip := extend edge start rest
    if edge start next then prefer (answer.map (Route.prepend next)) skip else skip

private theorem extend_best (edge : α → α → Bool) (finish start : α) {pool : List α} {table : Table α}
    (ready : Ready edge finish pool table) :
    Best (fun xs => xs ≠ [] ∧ Admissible edge finish start pool xs) (extend edge start table) := by
  induction ready with
  | empty =>
    apply Best.none
    intro xs fit
    exact fit.1 (List.sublist_nil.mp fit.2.1)
  | @cons next rest ans tail best _ ih =>
    have splitCases (xs : List α) :
        (xs ≠ [] ∧ Admissible edge finish start (next::rest) xs) ↔
        ((∃ ys, xs = next::ys ∧ edge start next = true ∧ Admissible edge finish next rest ys) ∨
          (xs ≠ [] ∧ Admissible edge finish start rest xs)) := by
      constructor
      · rintro ⟨nonempty,sub,walk⟩
        rcases List.sublist_cons_iff.mp sub with old | ⟨ys,rfl,kept⟩
        · exact .inr ⟨nonempty,old,walk⟩
        · exact .inl ⟨ys,rfl,walk.1,kept,walk.2⟩
      · rintro (⟨ys,rfl,on,sub,walk⟩ | ⟨nonempty,sub,walk⟩)
        · exact ⟨List.cons_ne_nil _ _,sub.cons₂ _,on,walk⟩
        · exact ⟨nonempty,sub.cons _,walk⟩
    cases edgeTest : edge start next with
    | false =>
      simp only [extend,edgeTest,Bool.false_eq_true,if_false]
      exact ih.congr fun xs => by simp only [splitCases,edgeTest,Bool.false_eq_true,false_and,and_false,
        exists_false,false_or]
    | true =>
      simp only [extend,edgeTest,if_true]
      exact ((best.prepend next).union ih).congr fun xs => by simp [splitCases,edgeTest]

private def bestFrom (edge : α → α → Bool) (finish start : α) (table : Table α) : Option (Route α) :=
  if edge start finish then some Route.empty else extend edge start table

private theorem bestFrom_spec (edge : α → α → Bool) (finish start : α) {pool : List α} {table : Table α}
    (ready : Ready edge finish pool table) :
    Best (Admissible edge finish start pool) (bestFrom edge finish start table) := by
  unfold bestFrom
  split
  · rename_i direct
    refine ⟨?_,fun _ _ => ⟨.empty,rfl,Nat.zero_le _⟩⟩
    intro r found
    cases Option.some.inj found
    exact ⟨List.nil_sublist _,direct⟩
  · rename_i missed
    exact (extend_best edge finish start ready).congr fun xs => by
      cases xs <;> simp [Admissible,Walk,missed]

private def prepare (edge : α → α → Bool) (finish : α) : List α → Table α
  | [] => []
  | next::rest =>
    let tail := prepare edge finish rest
    (next,bestFrom edge finish next tail)::tail

private theorem prepare_ready (edge : α → α → Bool) (finish : α) (pool : List α) :
    Ready edge finish pool (prepare edge finish pool) := by
  induction pool with
  | nil => exact .empty
  | cons next rest ih => exact .cons (bestFrom_spec edge finish next ih) ih

private def solveRoutes (edge : α → α → Bool) : List α → Option (Route α)
  | [] => none
  | anchor::rest =>
    let atAnchor := bestFrom edge anchor anchor (prepare edge anchor rest)
    prefer (atAnchor.map (Route.prepend anchor)) (solveRoutes edge rest)

private theorem solveRoutes_best (edge : α → α → Bool) (pool : List α) :
    Best (fun xs => xs.Sublist pool ∧ Cycle edge xs) (solveRoutes edge pool) := by
  induction pool with
  | nil =>
    apply Best.none
    intro xs fit
    have no := List.sublist_nil.mp fit.1
    simpa [no,Cycle] using fit.2
  | cons anchor rest ih =>
    have here := bestFrom_spec edge anchor anchor (prepare_ready edge anchor rest)
    exact ((here.prepend anchor).union ih).congr fun xs => by
      constructor
      · rintro (⟨ys,rfl,sub,walk⟩ | ⟨sub,walk⟩)
        · exact ⟨sub.cons₂ _,walk⟩
        · exact ⟨sub.cons _,walk⟩
      · rintro ⟨sub,walk⟩
        rcases List.sublist_cons_iff.mp sub with old | ⟨ys,rfl,uses⟩
        · exact .inr ⟨old,walk⟩
        · exact .inl ⟨ys,rfl,uses,walk⟩

/-- Find a shortest nonempty cycle following a subsequence of the supplied vertex order. -/
def solve (edge : α → α → Bool) (pool : List α) : Option (List α) :=
  (solveRoutes edge pool).map Route.nodes

theorem solve_sound (edge : α → α → Bool) (pool path : List α) (found : solve edge pool = some path) :
    path.Sublist pool ∧ Cycle edge path := by
  obtain ⟨route,hit,rfl⟩ := Option.map_eq_some'.mp found
  exact (solveRoutes_best edge pool).sound route hit

theorem solve_le (edge : α → α → Bool) (pool path : List α) (within : path.Sublist pool) (cycle : Cycle edge path) :
    ∃ answer, solve edge pool = some answer ∧ answer.length ≤ path.length := by
  obtain ⟨route,hit,smaller⟩ := (solveRoutes_best edge pool).compares path ⟨within,cycle⟩
  exact ⟨route.nodes,by simp [solve,hit],route.size ▸ smaller⟩

private theorem walk_map (f : α → β) (edge : β → β → Bool) (finish start : α) (path : List α) :
    Walk edge (f finish) (f start) (path.map f) ↔ Walk (fun a b => edge (f a) (f b)) finish start path := by
  induction path generalizing start with
  | nil => rfl
  | cons next rest ih => simp only [List.map_cons,Walk,ih next]

private theorem cycle_map (f : α → β) (edge : β → β → Bool) (path : List α) :
    Cycle edge (path.map f) ↔ Cycle (fun a b => edge (f a) (f b)) path := by
  cases path with
  | nil => rfl
  | cons anchor rest => exact walk_map f edge anchor anchor rest

private def byIndex (pool : Array α) (i : Fin pool.size) : α := pool[i.val]

private theorem positions (pool : Array α) : (List.finRange pool.size).map (byIndex pool) = pool.toList := by
  apply List.ext_getElem
  · simp
  · intro i first second
    simp only [List.getElem_map,List.getElem_finRange,byIndex,Array.getElem_toList]
    rfl

/-- Run the shortest-cycle recurrence with an edge reader on ordinal indices. -/
def solveIndexed (pool : Array α) (edge : Fin pool.size → Fin pool.size → Bool) : Option (List α) :=
  (solve edge (List.finRange pool.size)).map (List.map (byIndex pool))

theorem solveIndexed_congr (pool : Array α) (a b : Fin pool.size → Fin pool.size → Bool)
    (same : ∀ i j, a i j = b i j) : solveIndexed pool a = solveIndexed pool b := by
  have equal : a = b := funext fun i => funext (same i)
  rw [equal]

/-- Materialize a supplied ordinal edge reader before solving. -/
def solveIndexedCached (pool : Array α) (edge : Fin pool.size → Fin pool.size → Bool) : Option (List α) :=
  let table : Vector (Vector Bool pool.size) pool.size :=
    Vector.ofFn fun i => Vector.ofFn (edge i)
  solveIndexed pool fun i j => table[i.val][j.val]

theorem solveIndexedCached_exact (pool : Array α) (edge : Fin pool.size → Fin pool.size → Bool) :
    solveIndexedCached pool edge = solveIndexed pool edge := by
  unfold solveIndexedCached
  exact solveIndexed_congr _ _ _ (by simp)

/-- Cache each edge once, then run the same shortest-cycle recurrence on ordinal indices. -/
def solveCached (edge : α → α → Bool) (pool : Array α) : Option (List α) :=
  solveIndexedCached pool fun i j => edge (byIndex pool i) (byIndex pool j)

theorem solveCached_eq_indexed (edge : α → α → Bool) (pool : Array α) :
    solveCached edge pool = solveIndexed pool (fun i j => edge pool[i.val] pool[j.val]) := by
  exact solveIndexedCached_exact _ _

private theorem solveCached_unfold (edge : α → α → Bool) (pool : Array α) :
    solveCached edge pool =
      (solve (fun i j => edge (byIndex pool i) (byIndex pool j)) (List.finRange pool.size)).map (List.map (byIndex pool)) := by
  rw [solveCached_eq_indexed]
  rfl

theorem solveCached_sound (edge : α → α → Bool) (pool : Array α) (path : List α)
    (found : solveCached edge pool = some path) : path.Sublist pool.toList ∧ Cycle edge path := by
  rw [solveCached_unfold] at found
  obtain ⟨indices,hit,rfl⟩ := Option.map_eq_some'.mp found
  obtain ⟨within,cycle⟩ := solve_sound _ _ _ hit
  exact ⟨by simpa only [positions] using within.map (byIndex pool),(cycle_map (byIndex pool) edge _).mpr cycle⟩

theorem solveCached_le (edge : α → α → Bool) (pool : Array α) (path : List α)
    (within : path.Sublist pool.toList) (cycle : Cycle edge path) :
    ∃ answer, solveCached edge pool = some answer ∧ answer.length ≤ path.length := by
  rw [← positions pool] at within
  obtain ⟨indices,inside,rfl⟩ := List.sublist_map_iff.mp within
  obtain ⟨best,hit,bound⟩ := solve_le _ _ _ inside ((cycle_map (byIndex pool) edge _).mp cycle)
  exact ⟨best.map (byIndex pool),by simp [solveCached_unfold,hit],by simpa only [List.length_map] using bound⟩

end CVLab.OrderedCycles

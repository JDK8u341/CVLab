import CVLab.OrderedRangeFold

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

namespace WithState

/-- The state at the end of the closing edge must match the state at the anchor. -/
def Walk (step : α → α → Fin n → Option (Fin n)) (finish : α) (initial : Fin n)
    (start : α) (incoming : Fin n) : List α → Prop
  | [] => step start finish incoming = some initial
  | next::rest => ∃ state, step start next incoming = some state ∧ Walk step finish initial next state rest

def Cycle (step : α → α → Fin n → Option (Fin n)) : List α → Prop
  | [] => False
  | anchor::rest => ∃ state, Walk step anchor state anchor state rest

/-- The edges in traversal order, including the return to the anchor. -/
def closingEdges (finish start : α) : List α → List (α × α)
  | [] => [(start,finish)]
  | next::rest => (start,next)::closingEdges finish next rest

private def walkTriples (finish previous start : α) : List α → List (α × α × α)
  | [] => [(previous,start,finish)]
  | next::rest => (previous,start,next)::walkTriples finish start next rest

/-- Each vertex carries its predecessor and successor, including across closure. -/
def seamTriples (head : α) (rest : List α) : List (α × α × α) :=
  walkTriples head (rest.getLastD head) head rest

private theorem walkTriples_outgoing (finish previous start : α) (rest : List α) :
    (walkTriples finish previous start rest).map Prod.snd = closingEdges finish start rest := by
  induction rest generalizing previous start with
  | nil => rfl
  | cons next rest ih => simp only [walkTriples,closingEdges,List.map_cons,ih]

theorem seamTriples_outgoing (head : α) (rest : List α) :
    (seamTriples head rest).map Prod.snd = closingEdges head head rest :=
  walkTriples_outgoing _ _ _ _

private theorem closingEdges_last (finish start : α) (rest : List α) :
    (rest.getLastD start,finish) ∈ closingEdges finish start rest := by
  induction rest generalizing start with
  | nil => exact List.mem_cons_self
  | cons next rest ih =>
    rw [List.getLastD_cons]
    exact List.mem_cons_of_mem _ (ih next)

private theorem walkTriples_preceding (finish previous start : α) (rest : List α)
    (a b c : α) (used : (a,b,c) ∈ walkTriples finish previous start rest) :
    (a,b) ∈ (previous,start)::closingEdges finish start rest := by
  induction rest generalizing previous start with
  | nil =>
    have same := List.mem_singleton.mp used
    cases Prod.mk.inj same with
    | intro first last =>
      have center := (Prod.mk.inj last).1
      subst previous
      subst start
      exact List.mem_cons_self
  | cons next rest ih =>
    rcases List.mem_cons.mp used with same | later
    · have equal := Prod.mk.inj same
      rw [equal.1,(Prod.mk.inj equal.2).1]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih start next later)

theorem seamTriples_preceding (head : α) (rest : List α) (a b c : α)
    (used : (a,b,c) ∈ seamTriples head rest) : (a,b) ∈ closingEdges head head rest := by
  rcases List.mem_cons.mp (walkTriples_preceding _ _ _ _ _ _ _ used) with first | later
  · rw [first]
    exact closingEdges_last head head rest
  · exact later

/-- An accepted edge passes its own label to the next seam. -/
def labelledStep (label : α → α → Fin n) (allowed : α → α → Fin n → Fin n → Bool)
    (start stop : α) (incoming : Fin n) : Option (Fin n) :=
  let outgoing := label start stop
  if allowed start stop incoming outgoing then some outgoing else none

private theorem labelledWalk_finish (label : α → α → Fin n) (allowed : α → α → Fin n → Fin n → Bool)
    (finish start : α) (rest : List α) (target incoming : Fin n)
    (walk : Walk (labelledStep label allowed) finish target start incoming rest) :
    target = label (rest.getLastD start) finish := by
  induction rest generalizing start incoming with
  | nil =>
    simp only [Walk,labelledStep] at walk
    split at walk
    · exact (Option.some.inj walk).symm
    · contradiction
  | cons next rest ih =>
    obtain ⟨outgoing,_,later⟩ := walk
    rw [List.getLastD_cons]
    exact ih next outgoing later

private theorem labelledWalk_iff (label : α → α → Fin n) (allowed : α → α → Fin n → Fin n → Bool)
    (finish previous start : α) (rest : List α) :
    Walk (labelledStep label allowed) finish (label (rest.getLastD start) finish) start (label previous start) rest ↔
      ∀ a b c, (a,b,c) ∈ walkTriples finish previous start rest → allowed b c (label a b) (label b c) = true := by
  induction rest generalizing previous start with
  | nil =>
    simp [Walk,labelledStep,walkTriples,Prod.mk.injEq]
    constructor
    · intro good a b c before center after
      subst a
      subst b
      subst c
      exact good
    · intro all
      exact all previous start finish rfl rfl rfl
  | cons next rest ih =>
    rw [List.getLastD_cons]
    simp only [Walk,labelledStep,walkTriples,List.mem_cons,Prod.mk.injEq]
    constructor
    · rintro ⟨state,step,later⟩
      have accepted : allowed start next (label previous start) (label start next) = true := by
        split at step
        · assumption
        · contradiction
      rw [if_pos accepted] at step
      cases Option.some.inj step
      rintro a b c (⟨rfl,rfl,rfl⟩ | found)
      · exact accepted
      · exact (ih start next).mp later a b c found
    · intro all
      have accepted := all previous start next (.inl ⟨rfl,rfl,rfl⟩)
      exact ⟨label start next,if_pos accepted,(ih start next).mpr fun a b c used => all a b c (.inr used)⟩

theorem labelledCycle_iff (label : α → α → Fin n) (allowed : α → α → Fin n → Fin n → Bool)
    (head : α) (rest : List α) :
    Cycle (labelledStep label allowed) (head::rest) ↔
      ∀ a b c, (a,b,c) ∈ seamTriples head rest → allowed b c (label a b) (label b c) = true := by
  constructor
  · rintro ⟨state,walk⟩
    have closed := labelledWalk_finish label allowed head head rest state state walk
    exact (labelledWalk_iff label allowed head (rest.getLastD head) head rest).mp (closed ▸ walk)
  · intro fits
    exact ⟨label (rest.getLastD head) head,(labelledWalk_iff label allowed head _ head rest).mpr fits⟩

theorem walk_finish_state (step : α → α → Fin n → Option (Fin n)) (stateAt : α → Fin n)
    (finish start : α) (initial incoming : Fin n) (rest : List α)
    (dest : ∀ a b, (a,b) ∈ closingEdges finish start rest → ∀ state result,
      step a b state = some result → result = stateAt b)
    (walk : Walk step finish initial start incoming rest) : initial = stateAt finish := by
  induction rest generalizing start incoming with
  | nil => exact dest start finish List.mem_cons_self incoming initial walk
  | cons next rest ih =>
    obtain ⟨state,_,later⟩ := walk
    exact ih next state (fun a b used => dest a b (List.mem_cons_of_mem _ used)) later

theorem walk_stateAt (step : α → α → Fin n → Option (Fin n)) (stateAt : α → Fin n)
    (check : α → α → Bool) (finish start : α) (rest : List α)
    (stepAt : ∀ a b, (a,b) ∈ closingEdges finish start rest →
      step a b (stateAt a) = if check a b then some (stateAt b) else none) :
    Walk step finish (stateAt finish) start (stateAt start) rest ↔ OrderedCycles.Walk check finish start rest := by
  induction rest generalizing start with
  | nil =>
    rw [Walk,OrderedCycles.Walk,stepAt start finish List.mem_cons_self]
    split <;> simp_all
  | cons next rest ih =>
    have later := ih next (fun a b used => stepAt a b (List.mem_cons_of_mem _ used))
    rw [Walk,OrderedCycles.Walk,stepAt start next List.mem_cons_self]
    cases on : check start next
    · simp
    · constructor
      · rintro ⟨state,hit,walk⟩
        have equal : stateAt next = state := Option.some.inj (by simpa using hit)
        exact ⟨rfl,later.mp (equal.symm ▸ walk)⟩
      · rintro ⟨_,walk⟩
        exact ⟨stateAt next,by simp,later.mpr walk⟩

private theorem walk_finish_projection (step : α → α → Fin n → Option (Fin n)) (stateAt : α → Fin n)
    (key : Fin n → σ) (finish start : α) (initial incoming : Fin n) (rest : List α)
    (dest : ∀ a b, (a,b) ∈ closingEdges finish start rest → ∀ s t,
      step a b s = some t → key t = key (stateAt b))
    (walk : Walk step finish initial start incoming rest) : key initial = key (stateAt finish) := by
  induction rest generalizing start incoming with
  | nil => exact dest start finish List.mem_cons_self incoming initial walk
  | cons next rest ih =>
    obtain ⟨state,_,later⟩ := walk
    exact ih next state (fun a b used => dest a b (List.mem_cons_of_mem _ used)) later

private theorem walk_finish_with_projection (step : α → α → Fin n → Option (Fin n)) (stateAt : α → Fin n)
    (key : Fin n → σ) (finish start : α) (initial incoming : Fin n) (rest : List α)
    (dest : ∀ a b, (a,b) ∈ closingEdges finish start rest → ∀ s t,
      step a b s = some t → key s = key (stateAt a) → t = stateAt b)
    (first : key incoming = key (stateAt start))
    (walk : Walk step finish initial start incoming rest) : initial = stateAt finish := by
  induction rest generalizing start incoming with
  | nil => exact dest start finish List.mem_cons_self incoming initial walk first
  | cons next rest ih =>
    obtain ⟨state,hit,later⟩ := walk
    have actual := dest start next List.mem_cons_self incoming state hit first
    exact ih next state (fun a b used => dest a b (List.mem_cons_of_mem _ used)) (congrArg key actual) later

/-- One transition fixes the projected state. A second transition fixes
the entire state. Closure therefore fixes even the first side of a self-loop. -/
theorem cycle_of_projected_state (step : α → α → Fin n → Option (Fin n)) (stateAt : α → Fin n)
    (key : Fin n → σ) (check : α → α → Bool) (head : α) (rest : List α)
    (projected : ∀ a b, (a,b) ∈ closingEdges head head rest → ∀ s t,
      step a b s = some t → key t = key (stateAt b))
    (dest : ∀ a b, (a,b) ∈ closingEdges head head rest → ∀ s t,
      step a b s = some t → key s = key (stateAt a) → t = stateAt b)
    (stepAt : ∀ a b, (a,b) ∈ closingEdges head head rest →
      step a b (stateAt a) = if check a b then some (stateAt b) else none) :
    Cycle step (head::rest) ↔ OrderedCycles.Walk check head head rest := by
  have matched := walk_stateAt step stateAt check head head rest stepAt
  constructor
  · rintro ⟨initial,walk⟩
    have base := walk_finish_projection step stateAt key head head initial initial rest projected walk
    have full := walk_finish_with_projection step stateAt key head head initial initial rest dest base walk
    exact matched.mp (full ▸ walk)
  · exact fun good => ⟨stateAt head,matched.mpr good⟩

private def Admissible (step : α → α → Fin n → Option (Fin n)) (finish : α) (initial : Fin n)
    (start : α) (incoming : Fin n) (available path : List α) : Prop :=
  path.Sublist available ∧ Walk step finish initial start incoming path

private abbrev Table (α : Type u) (n : Nat) := List (α × Vector (Option (Route α)) n)

private inductive Ready (step : α → α → Fin n → Option (Fin n)) (finish : α) (initial : Fin n) :
    List α → Table α n → Prop where
  | empty : Ready step finish initial [] []
  | cons {next : α} {rest : List α} {answers : Vector (Option (Route α)) n} {tail : Table α n} :
    (∀ state : Fin n, Best (Admissible step finish initial next state rest) answers[state.val]) →
    Ready step finish initial rest tail → Ready step finish initial (next::rest) ((next,answers)::tail)

private def extend (step : α → α → Fin n → Option (Fin n)) (start : α) (incoming : Fin n) :
    Table α n → Option (Route α)
  | [] => none
  | (next,answers)::rest =>
    let skip := extend step start incoming rest
    match step start next incoming with
    | none => skip
    | some state => prefer (answers[state.val].map (Route.prepend next)) skip

private theorem extend_best (step : α → α → Fin n → Option (Fin n)) (finish : α) (initial : Fin n)
    (start : α) (incoming : Fin n) {pool : List α} {table : Table α n} (ready : Ready step finish initial pool table) :
    Best (fun xs => xs ≠ [] ∧ Admissible step finish initial start incoming pool xs) (extend step start incoming table) := by
  induction ready with
  | empty => exact Best.none _ fun xs fit => fit.1 (List.sublist_nil.mp fit.2.1)
  | @cons next rest answers tail best _ ih =>
    have splitCases (xs : List α) :
        (xs ≠ [] ∧ Admissible step finish initial start incoming (next::rest) xs) ↔
        ((∃ state ys, xs = next::ys ∧ step start next incoming = some state ∧
          Admissible step finish initial next state rest ys) ∨
          (xs ≠ [] ∧ Admissible step finish initial start incoming rest xs)) := by
      constructor
      · rintro ⟨nonempty,sub,walk⟩
        rcases List.sublist_cons_iff.mp sub with old | ⟨ys,rfl,kept⟩
        · exact .inr ⟨nonempty,old,walk⟩
        · obtain ⟨state,edge,later⟩ := walk
          exact .inl ⟨state,ys,rfl,edge,kept,later⟩
      · rintro (⟨state,ys,rfl,on,sub,walk⟩ | ⟨nonempty,sub,walk⟩)
        · exact ⟨List.cons_ne_nil _ _,sub.cons₂ _,state,on,walk⟩
        · exact ⟨nonempty,sub.cons _,walk⟩
    cases edgeTest : step start next incoming with
    | none =>
      simp only [extend,edgeTest]
      exact ih.congr fun xs => by simp [splitCases,edgeTest]
    | some state =>
      simp only [extend,edgeTest]
      apply (((best state).prepend next).union ih).congr
      intro xs
      rw [splitCases xs]
      apply or_congr_left
      constructor
      · rintro ⟨ys,shape,fit⟩
        exact ⟨state,ys,shape,edgeTest,fit⟩
      · rintro ⟨nextState,ys,shape,edge,fit⟩
        cases Option.some.inj (edgeTest.symm.trans edge)
        exact ⟨ys,shape,fit⟩

private def bestFromWith (step : α → α → Fin n → Option (Fin n)) (closes : α → Fin n → Bool)
    (start : α) (incoming : Fin n) (table : Table α n) : Option (Route α) :=
  if closes start incoming then some Route.empty else extend step start incoming table

private def bestFrom (step : α → α → Fin n → Option (Fin n)) (finish : α) (initial : Fin n)
    (start : α) (incoming : Fin n) (table : Table α n) : Option (Route α) :=
  bestFromWith step (fun a s => decide (step a finish s = some initial)) start incoming table

private theorem bestFrom_spec (step : α → α → Fin n → Option (Fin n)) (finish : α) (initial : Fin n)
    (start : α) (incoming : Fin n) {pool : List α} {table : Table α n} (ready : Ready step finish initial pool table) :
    Best (Admissible step finish initial start incoming pool) (bestFrom step finish initial start incoming table) := by
  simp only [bestFrom,bestFromWith,decide_eq_true_eq]
  split
  · rename_i direct
    refine ⟨?_,fun _ _ => ⟨.empty,rfl,Nat.zero_le _⟩⟩
    intro r found
    cases Option.some.inj found
    exact ⟨List.nil_sublist _,direct⟩
  · rename_i missed
    exact (extend_best step finish initial start incoming ready).congr fun xs => by
      cases xs <;> simp [Admissible,Walk,missed]

private def prepareWith (step : α → α → Fin n → Option (Fin n)) (closes : α → Fin n → Bool) :
    List α → Table α n
  | [] => []
  | next::rest =>
    let tail := prepareWith step closes rest
    (next,Vector.ofFn fun state => bestFromWith step closes next state tail)::tail

private def prepare (step : α → α → Fin n → Option (Fin n)) (finish : α) (initial : Fin n) :
    List α → Table α n := prepareWith step (fun a s => decide (step a finish s = some initial))

private theorem prepare_ready (step : α → α → Fin n → Option (Fin n)) (finish : α) (initial : Fin n)
    (pool : List α) : Ready step finish initial pool (prepare step finish initial pool) := by
  induction pool with
  | nil => exact .empty
  | cons next rest ih =>
    apply Ready.cons _ ih
    intro state
    rw [Vector.getElem_ofFn]
    exact bestFrom_spec step finish initial next state ih

private def fromAnchor (step : α → α → Fin n → Option (Fin n)) (anchor : α) (rest : List α) :
    List (Fin n) → Option (Route α)
  | [] => none
  | state::states =>
    let route := bestFrom step anchor state anchor state (prepare step anchor state rest)
    prefer route (fromAnchor step anchor rest states)

private theorem fromAnchor_best (step : α → α → Fin n → Option (Fin n)) (anchor : α) (rest : List α)
    (states : List (Fin n)) :
    Best (fun path => ∃ state ∈ states, Admissible step anchor state anchor state rest path)
      (fromAnchor step anchor rest states) := by
  induction states with
  | nil => exact Best.none _ (by simp)
  | cons state states ih =>
    exact ((bestFrom_spec step anchor state anchor state (prepare_ready step anchor state rest)).union ih).congr
      fun _ => by simp [List.mem_cons,or_and_right,exists_or]

private def solveRoutes (step : α → α → Fin n → Option (Fin n)) : List α → Option (Route α)
  | [] => none
  | anchor::rest =>
    prefer ((fromAnchor step anchor rest (List.finRange n)).map (Route.prepend anchor)) (solveRoutes step rest)

private theorem solveRoutes_best (step : α → α → Fin n → Option (Fin n)) (pool : List α) :
    Best (fun xs => xs.Sublist pool ∧ Cycle step xs) (solveRoutes step pool) := by
  induction pool with
  | nil =>
    apply Best.none
    intro xs fit
    simpa [List.sublist_nil.mp fit.1,Cycle] using fit.2
  | cons anchor rest ih =>
    exact (((fromAnchor_best step anchor rest (List.finRange n)).prepend anchor).union ih).congr fun xs => by
      constructor
      · rintro (⟨ys,rfl,state,_,sub,walk⟩ | ⟨sub,walk⟩)
        · exact ⟨sub.cons₂ _,state,walk⟩
        · exact ⟨sub.cons _,walk⟩
      · rintro ⟨sub,walk⟩
        rcases List.sublist_cons_iff.mp sub with old | ⟨ys,rfl,uses⟩
        · exact .inr ⟨old,walk⟩
        · obtain ⟨state,closed⟩ := walk
          have listed : state ∈ List.finRange n := by
            have bound : state.val < (List.finRange n).length := by simp
            have hit : (List.finRange n)[state.val] ∈ List.finRange n := List.getElem_mem bound
            simpa only [List.getElem_finRange] using hit
          exact .inl ⟨ys,rfl,state,listed,uses,closed⟩

/-- Find the shortest ordered cycle in a finite-state transition system. -/
def solve (step : α → α → Fin n → Option (Fin n)) (pool : List α) : Option (List α) :=
  (solveRoutes step pool).map Route.nodes

theorem solve_sound (step : α → α → Fin n → Option (Fin n)) (pool path : List α) (found : solve step pool = some path) :
    path.Sublist pool ∧ Cycle step path := by
  obtain ⟨route,hit,rfl⟩ := Option.map_eq_some'.mp found
  exact (solveRoutes_best step pool).sound route hit

theorem solve_le (step : α → α → Fin n → Option (Fin n)) (pool path : List α)
    (within : path.Sublist pool) (cycle : Cycle step path) :
    ∃ answer, solve step pool = some answer ∧ answer.length ≤ path.length := by
  obtain ⟨route,hit,smaller⟩ := (solveRoutes_best step pool).compares path ⟨within,cycle⟩
  exact ⟨route.nodes,by simp [solve,hit],route.size ▸ smaller⟩

end WithState

open OrderedRangeFold (Interval Forest)

private theorem prefer_assoc (a b c : Option (Route α)) : prefer (prefer a b) c = prefer a (prefer b c) := by
  cases a <;> cases b <;> cases c <;> try rfl
  case some.some.none =>
    rename_i x y
    by_cases h : x.count ≤ y.count <;> simp [prefer,h]
  case some.some.some =>
    rename_i x y z
    by_cases ab : x.count ≤ y.count <;> by_cases bc : y.count ≤ z.count <;> by_cases ac : x.count ≤ z.count <;>
      simp only [prefer,ab,bc,ac,if_true,if_false] <;> omega

private theorem prefer_right_none (a : Option (Route α)) : prefer a none = a := by cases a <;> rfl

private abbrev RouteForest (α : Type u) := Forest (Option (Route α))

private def toEntries (key : α → Nat) (table : Table α) : List (Nat × Option (Route α)) :=
  table.map fun (vertex,answer) => (key vertex,answer.map (Route.prepend vertex))

private theorem extend_as_fold (key : α → Nat) (edge : α → α → Bool) (ranges : α → List Interval)
    (start : α) (table : Table α) (forward : ∀ a b, key a < key b → (ranges a).any (·.contains (key b)) = edge a b)
    (higher : ∀ e ∈ table, key start < key e.1) :
    OrderedRangeFold.fold prefer none ((toEntries key table).filter fun e => (ranges start).any (·.contains e.1)) =
      extend edge start table := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨next,answer⟩
    have step := forward start next (higher _ List.mem_cons_self)
    have subsequent := ih (fun e found => higher e (List.mem_cons_of_mem _ found))
    cases hit : edge start next <;> simp [extend,toEntries,List.filter_cons,step,hit,OrderedRangeFold.fold] at subsequent ⊢ <;>
      rw [subsequent]

private def bestFromRanges (edge : α → α → Bool) (ranges : α → List Interval)
    (finish start : α) (forest : RouteForest α) : Option (Route α) :=
  if edge start finish then some Route.empty else OrderedRangeFold.queryMany prefer none forest (ranges start)

private theorem bestFromRanges_exact (key : α → Nat) (edge : α → α → Bool) (ranges : α → List Interval)
    (finish start : α) (forest : RouteForest α) (table : Table α) (ok : forest.Good prefer)
    (aligned : OrderedRangeFold.entries forest = toEntries key table)
    (separated : ∀ a, (ranges a).Pairwise (fun a b => a.hi ≤ b.lo))
    (forward : ∀ a b, key a < key b → (ranges a).any (·.contains (key b)) = edge a b)
    (higher : ∀ e ∈ table, key start < key e.1) :
    bestFromRanges edge ranges finish start forest = bestFrom edge finish start table := by
  unfold bestFromRanges bestFrom
  split
  · rfl
  · rw [OrderedRangeFold.queryMany_exact _ _ _ _ ok (separated start) prefer_assoc (fun _ => rfl) prefer_right_none,aligned]
    exact extend_as_fold key edge ranges start table forward higher

private def prepareRanges (key : α → Nat) (edge : α → α → Bool) (ranges : α → List Interval)
    (finish : α) : List α → RouteForest α
  | [] => []
  | next::rest =>
    let tail := prepareRanges key edge ranges finish rest
    let route := bestFromRanges edge ranges finish next tail
    OrderedRangeFold.push prefer (key next) (route.map (Route.prepend next)) tail

private theorem prepare_vertices (edge : α → α → Bool) (finish : α) (pool : List α) :
    (prepare edge finish pool).map Prod.fst = pool := by
  induction pool with
  | nil => rfl
  | cons next rest ih => simp [prepare,ih]

private theorem all_higher (key : α → Nat) (edge : α → α → Bool) (finish start : α) (rest : List α)
    (ordered : (start::rest).Pairwise (fun a b => key a < key b)) :
    ∀ e ∈ prepare edge finish rest, key start < key e.1 := by
  intro e found
  apply List.rel_of_pairwise_cons ordered
  rw [← prepare_vertices edge finish rest]
  exact List.mem_map.mpr ⟨e,found,rfl⟩

private theorem prepareRanges_exact (key : α → Nat) (edge : α → α → Bool) (ranges : α → List Interval)
    (finish : α) (pool : List α) (ordered : pool.Pairwise (fun a b => key a < key b))
    (separated : ∀ a, (ranges a).Pairwise (fun a b => a.hi ≤ b.lo))
    (forward : ∀ a b, key a < key b → (ranges a).any (·.contains (key b)) = edge a b) :
    let forest := prepareRanges key edge ranges finish pool
    forest.Good prefer ∧ OrderedRangeFold.Ranked forest ∧
      OrderedRangeFold.entries forest = toEntries key (prepare edge finish pool) := by
  induction pool with
  | nil => exact ⟨OrderedRangeFold.Forest.empty_good prefer,.nil,rfl⟩
  | cons next rest ih =>
    obtain ⟨ok,ranked,aligned⟩ := ih (List.pairwise_cons.mp ordered).2
    have higher := all_higher key edge finish next rest ordered
    have choice := bestFromRanges_exact key edge ranges finish next _ _ ok aligned separated forward higher
    simp only [prepareRanges,prepare]
    rw [choice]
    refine ⟨OrderedRangeFold.push_good _ _ _ _ ok ?_,OrderedRangeFold.push_ranked _ _ _ _ ranked,?_⟩
    · intro entry found
      rw [aligned] at found
      obtain ⟨e,used,rfl⟩ := List.mem_map.mp found
      exact higher e used
    · rw [OrderedRangeFold.push_entries,aligned]
      rfl

private def solveRoutesByRanges (key : α → Nat) (edge : α → α → Bool) (ranges : α → List Interval) : List α → Option (Route α)
  | [] => none
  | anchor::rest =>
    let atAnchor := bestFromRanges edge ranges anchor anchor (prepareRanges key edge ranges anchor rest)
    prefer (atAnchor.map (Route.prepend anchor)) (solveRoutesByRanges key edge ranges rest)

/-- Inspect ranges of increasing successors; test the returning edge separately. -/
def solveByRanges (key : α → Nat) (edge : α → α → Bool) (ranges : α → List Interval) (pool : List α) : Option (List α) :=
  (solveRoutesByRanges key edge ranges pool).map Route.nodes

theorem solveByRanges_exact (key : α → Nat) (edge : α → α → Bool) (ranges : α → List Interval)
    (pool : List α) (ordered : pool.Pairwise (fun a b => key a < key b))
    (separated : ∀ a, (ranges a).Pairwise (fun a b => a.hi ≤ b.lo))
    (forward : ∀ a b, key a < key b → (ranges a).any (·.contains (key b)) = edge a b) :
    solveByRanges key edge ranges pool = solve edge pool := by
  have same : solveRoutesByRanges key edge ranges pool = solveRoutes edge pool := by
    induction pool with
    | nil => rfl
    | cons anchor rest ih =>
      have tailOrder := (List.pairwise_cons.mp ordered).2
      obtain ⟨ok,_,aligned⟩ := prepareRanges_exact key edge ranges anchor rest tailOrder separated forward
      have choice := bestFromRanges_exact key edge ranges anchor anchor _ _ ok aligned separated forward
        (all_higher key edge anchor anchor rest ordered)
      simp only [solveRoutesByRanges,solveRoutes,choice,ih tailOrder]
  simp only [solveByRanges,solve,same]

/-- Use prepared edge and interval readers indexed by the position in a supplied array. -/
def solveIndexedByRanges (pool : Array α) (key : α → Nat) (edge : Fin pool.size → Fin pool.size → Bool)
    (ranges : Fin pool.size → List Interval) : Option (List α) :=
  (solveByRanges (fun i => key (byIndex pool i)) edge ranges (List.finRange pool.size)).map (List.map (byIndex pool))

theorem solveIndexedByRanges_exact (pool : Array α) (key : α → Nat) (edge : Fin pool.size → Fin pool.size → Bool)
    (ranges : Fin pool.size → List Interval) (ordered : pool.toList.Pairwise (fun a b => key a < key b))
    (separated : ∀ a, (ranges a).Pairwise (fun a b => a.hi ≤ b.lo))
    (forward : ∀ (i j : Fin pool.size), key pool[i.val] < key pool[j.val] →
      (ranges i).any (·.contains (key pool[j.val])) = edge i j) :
    solveIndexedByRanges pool key edge ranges = solveIndexed pool edge := by
  have ord := List.pairwise_map.mp (positions pool ▸ ordered :
    ((List.finRange pool.size).map (byIndex pool)).Pairwise (fun a b => key a < key b))
  rw [solveIndexedByRanges,solveIndexed,solveByRanges_exact _ _ _ _ ord separated forward]

namespace WithState

open OrderedRangeFold (taggedAt)

private abbrev Forests (α : Type u) (n : Nat) := Vector (RouteForest α) n

private def project (values : Vector (Option (Route α)) n) (state : Fin n) : Option (Route α) := values[state.val]

private def taggedEntries (key : α → Nat) (table : Table α n) : List (Nat × Vector (Option (Route α)) n) :=
  table.map fun (node,answers) => (key node,answers.map (Option.map (Route.prepend node)))

private def queryTagged (forests : Forests α n) (ranges : List (Interval × Fin n)) : Option (Route α) :=
  ranges.foldr (fun (span,state) tail =>
    prefer (OrderedRangeFold.query prefer none span.lo span.hi forests[state.val]) tail) none

private theorem queryTagged_exact (forests : Forests α n) (ranges : List (Interval × Fin n))
    (stream : List (Nat × Vector (Option (Route α)) n)) (ok : ∀ s : Fin n, forests[s.val].Good prefer)
    (aligned : ∀ s : Fin n, OrderedRangeFold.entries forests[s.val] = stream.map fun e => (e.1,project e.2 s))
    (ordered : stream.Pairwise (fun a b => a.1 < b.1)) (separated : ranges.Pairwise (fun a b => a.1.hi ≤ b.1.lo)) :
    queryTagged forests ranges = OrderedRangeFold.fold prefer none
      (stream.filterMap fun e => (taggedAt ranges e.1).map fun label => (e.1,project e.2 label)) := by
  induction ranges with
  | nil =>
    have empty : (stream.filterMap fun _ : Nat × Vector (Option (Route α)) n =>
        (none : Option (Nat × Option (Route α)))) = [] := by induction stream <;> simp_all
    simp [queryTagged,taggedAt,OrderedRangeFold.fold,empty]
  | cons item rest ih =>
    rcases item with ⟨span,state⟩
    have tail := ih (List.pairwise_cons.mp separated).2
    have before (item : Interval × Fin n) (used : item ∈ rest) : span.hi ≤ item.1.lo :=
      List.rel_of_pairwise_cons separated used
    change prefer (OrderedRangeFold.query prefer none span.lo span.hi forests[state.val]) (queryTagged forests rest) = _
    rw [OrderedRangeFold.filterMap_tagged_cons _ _ _ _ _ ordered before,
      OrderedRangeFold.fold_append _ _ prefer_assoc (fun _ => rfl),tail,
      OrderedRangeFold.query_exact _ _ _ _ _ (ok state) prefer_assoc (fun _ => rfl) prefer_right_none,
      aligned state,List.filter_map]
    rfl

private theorem extend_as_tagged (key : α → Nat) (step : α → α → Fin n → Option (Fin n))
    (start : α) (incoming : Fin n) (ranges : List (Interval × Fin n)) (table : Table α n)
    (same : ∀ b, key start < key b → taggedAt ranges (key b) = step start b incoming)
    (higher : ∀ e ∈ table, key start < key e.1) :
    OrderedRangeFold.fold prefer none ((taggedEntries key table).filterMap fun e =>
      (taggedAt ranges e.1).map fun label => (e.1,project e.2 label)) = extend step start incoming table := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨next,answers⟩
    have stepHere := same next (higher _ List.mem_cons_self)
    have later := ih (fun e found => higher e (List.mem_cons_of_mem _ found))
    cases hit : step start next incoming <;>
      simp [extend,taggedEntries,stepHere,hit,OrderedRangeFold.fold,project] at later ⊢ <;> rw [later]

private def bestByRanges (ranges : α → Fin n → List (Interval × Fin n)) (closes : α → Fin n → Bool)
    (start : α) (incoming : Fin n) (forests : Forests α n) : Option (Route α) :=
  if closes start incoming then some Route.empty else queryTagged forests (ranges start incoming)

private theorem bestByRanges_exact (key : α → Nat) (step : α → α → Fin n → Option (Fin n))
    (ranges : α → Fin n → List (Interval × Fin n)) (closes : α → Fin n → Bool) (start : α) (incoming : Fin n)
    (forests : Forests α n) (table : Table α n) (ok : ∀ s : Fin n, forests[s.val].Good prefer)
    (aligned : ∀ s : Fin n, OrderedRangeFold.entries forests[s.val] =
      (taggedEntries key table).map fun e => (e.1,project e.2 s))
    (ordered : (taggedEntries key table).Pairwise (fun a b => a.1 < b.1))
    (higher : ∀ e ∈ table, key start < key e.1)
    (separated : ∀ a s, (ranges a s).Pairwise (fun a b => a.1.hi ≤ b.1.lo))
    (forward : ∀ a b s, key a < key b → taggedAt (ranges a s) (key b) = step a b s) :
    bestByRanges ranges closes start incoming forests = bestFromWith step closes start incoming table := by
  unfold bestByRanges bestFromWith
  split
  · rfl
  · rw [queryTagged_exact _ _ _ ok aligned ordered (separated start incoming)]
    exact extend_as_tagged key step start incoming _ _ (fun b before => forward start b incoming before) higher

private def prepareByRanges (key : α → Nat) (ranges : α → Fin n → List (Interval × Fin n))
    (closes : α → Fin n → Bool) : List α → Forests α n
  | [] => Vector.replicate n []
  | next::rest =>
    let tail := prepareByRanges key ranges closes rest
    Vector.ofFn fun state =>
      let route := bestByRanges ranges closes next state tail
      OrderedRangeFold.push prefer (key next) (route.map (Route.prepend next)) tail[state.val]

private theorem prepare_vertices (step : α → α → Fin n → Option (Fin n)) (closes : α → Fin n → Bool) (pool : List α) :
    (prepareWith step closes pool).map Prod.fst = pool := by
  induction pool with
  | nil => rfl
  | cons next rest ih => simp [prepareWith,ih]

private theorem taggedEntries_keys (key : α → Nat) (step : α → α → Fin n → Option (Fin n))
    (closes : α → Fin n → Bool) (pool : List α) :
    (taggedEntries key (prepareWith step closes pool)).map Prod.fst = pool.map key := by
  calc
    _ = ((prepareWith step closes pool).map Prod.fst).map key := by
      simp only [taggedEntries,List.map_map,Function.comp_def]
    _ = _ := by rw [prepare_vertices]

private theorem prepareByRanges_exact (key : α → Nat) (step : α → α → Fin n → Option (Fin n))
    (ranges : α → Fin n → List (Interval × Fin n)) (closes : α → Fin n → Bool) (pool : List α)
    (ordered : pool.Pairwise (fun a b => key a < key b))
    (separated : ∀ a s, (ranges a s).Pairwise (fun a b => a.1.hi ≤ b.1.lo))
    (forward : ∀ a b s, key a < key b → taggedAt (ranges a s) (key b) = step a b s) :
    let forests := prepareByRanges key ranges closes pool
    ∀ s : Fin n, forests[s.val].Good prefer ∧ OrderedRangeFold.Ranked forests[s.val] ∧
      OrderedRangeFold.entries forests[s.val] =
        (taggedEntries key (prepareWith step closes pool)).map fun e => (e.1,project e.2 s) := by
  induction pool with
  | nil =>
    dsimp only
    intro state
    simp only [prepareByRanges,Vector.getElem_replicate]
    exact ⟨OrderedRangeFold.Forest.empty_good prefer,.nil,rfl⟩
  | cons next rest ih =>
    have tailOrder := (List.pairwise_cons.mp ordered).2
    have exactTail := ih tailOrder
    have higher (e) (used : e ∈ prepareWith step closes rest) : key next < key e.1 := by
      apply List.rel_of_pairwise_cons ordered
      rw [← prepare_vertices step closes rest]
      exact List.mem_map_of_mem used
    have keys : (taggedEntries key (prepareWith step closes rest)).Pairwise (fun a b => a.1 < b.1) := by
      apply List.pairwise_map.mp
      rw [taggedEntries_keys]
      exact List.pairwise_map.mpr tailOrder
    dsimp only
    intro state
    obtain ⟨ok,ranked,aligned⟩ := exactTail state
    have choice := bestByRanges_exact key step ranges closes next state _ _ (fun s => (exactTail s).1)
      (fun s => (exactTail s).2.2) keys higher separated forward
    simp only [prepareByRanges,Vector.getElem_ofFn]
    rw [choice]
    refine ⟨OrderedRangeFold.push_good _ _ _ _ ok ?_,OrderedRangeFold.push_ranked _ _ _ _ ranked,?_⟩
    · intro entry found
      rw [aligned] at found
      obtain ⟨e,used,rfl⟩ := List.mem_map.mp found
      obtain ⟨a,listed,rfl⟩ := List.mem_map.mp used
      exact higher a listed
    · rw [OrderedRangeFold.push_entries,aligned]
      simp [prepareWith,taggedEntries,project]

private def fromAnchorRanges (key : α → Nat) (ranges : α → Fin n → List (Interval × Fin n))
    (start : Fin m → Fin n) (closes : α → α → Fin m → Fin n → Bool)
    (anchor : α) (rest : List α) : List (Fin m) → Option (Route α)
  | [] => none
  | state::states =>
    let close := fun a s => closes a anchor state s
    let route := bestByRanges ranges close anchor (start state) (prepareByRanges key ranges close rest)
    prefer route (fromAnchorRanges key ranges start closes anchor rest states)

private def solveRoutesByRangesWith (key : α → Nat) (ranges : α → Fin n → List (Interval × Fin n))
    (start : Fin m → Fin n) (closes : α → α → Fin m → Fin n → Bool) : List α → Option (Route α)
  | [] => none
  | anchor::rest =>
    prefer ((fromAnchorRanges key ranges start closes anchor rest (List.finRange m)).map (Route.prepend anchor))
      (solveRoutesByRangesWith key ranges start closes rest)

private def expandStates (state : Fin m → Fin n) (table : Table α n) : Table α m :=
  table.map fun (a,answers) => (a,Vector.ofFn fun s => answers[(state s).val])

private theorem extend_project (full : α → α → Fin m → Option (Fin m))
    (step : α → α → Fin n → Option (Fin n)) (state : Fin m → Fin n)
    (agree : ∀ a b s, step a b (state s) = (full a b s).map state)
    (start : α) (incoming : Fin m) (table : Table α n) :
    extend step start (state incoming) table = extend full start incoming (expandStates state table) := by
  induction table with
  | nil => rfl
  | cons e tail ih =>
    rcases e with ⟨a,answers⟩
    have openStep := agree start a incoming
    cases hit : full start a incoming with
    | none =>
      have projected : step start a (state incoming) = none := by simpa only [hit,Option.map_none] using openStep
      simpa only [expandStates,List.map_cons,extend,projected,hit] using ih
    | some next =>
      have projected : step start a (state incoming) = some (state next) := by simpa only [hit,Option.map_some] using openStep
      simp only [expandStates,List.map_cons,extend,projected,hit,Vector.getElem_ofFn]
      exact congrArg (prefer (answers[(state next).val].map (Route.prepend a))) ih

private theorem best_project (full : α → α → Fin m → Option (Fin m))
    (step : α → α → Fin n → Option (Fin n)) (state : Fin m → Fin n)
    (agree : ∀ a b s, step a b (state s) = (full a b s).map state)
    (closes : α → Fin n → Bool) (finish : α) (initial : Fin m)
    (check : ∀ a s, closes a (state s) = decide (full a finish s = some initial))
    (start : α) (incoming : Fin m) (table : Table α n) :
    bestFromWith step closes start (state incoming) table =
      bestFrom full finish initial start incoming (expandStates state table) := by
  simp only [bestFrom,bestFromWith,check,extend_project full step state agree]

private theorem prepare_project (full : α → α → Fin m → Option (Fin m))
    (step : α → α → Fin n → Option (Fin n)) (state : Fin m → Fin n)
    (agree : ∀ a b s, step a b (state s) = (full a b s).map state)
    (closes : α → Fin n → Bool) (finish : α) (initial : Fin m)
    (check : ∀ a s, closes a (state s) = decide (full a finish s = some initial)) (pool : List α) :
    expandStates state (prepareWith step closes pool) = prepare full finish initial pool := by
  induction pool with
  | nil => rfl
  | cons a rest ih =>
    let suffix := prepareWith step closes rest
    change (a, Vector.ofFn (fun s : Fin m =>
      (Vector.ofFn fun t => bestFromWith step closes a t suffix)[(state s).val])) :: expandStates state suffix =
      (a, Vector.ofFn fun s => bestFrom full finish initial a s (prepare full finish initial rest)) ::
        prepare full finish initial rest
    rw [ih]
    simp only [List.cons.injEq,Prod.mk.injEq,true_and,and_true]
    apply Vector.ext
    intro i bound
    simp only [Vector.getElem_ofFn]
    exact (best_project full step state agree closes finish initial check a ⟨i,bound⟩ suffix).trans
      (congrArg (bestFrom full finish initial a ⟨i,bound⟩) ih)

private theorem fromAnchorRanges_project (key : α → Nat) (full : α → α → Fin m → Option (Fin m))
    (step : α → α → Fin n → Option (Fin n)) (ranges : α → Fin n → List (Interval × Fin n))
    (state : Fin m → Fin n) (closes : α → α → Fin m → Fin n → Bool) (anchor : α) (rest : List α) (states : List (Fin m))
    (ordered : (anchor::rest).Pairwise (fun a b => key a < key b))
    (separated : ∀ a s, (ranges a s).Pairwise (fun a b => a.1.hi ≤ b.1.lo))
    (forward : ∀ a b s, key a < key b → taggedAt (ranges a s) (key b) = step a b s)
    (agree : ∀ a b s, step a b (state s) = (full a b s).map state)
    (check : ∀ a b i s, closes a b i (state s) = decide (full a b s = some i)) :
    fromAnchorRanges key ranges state closes anchor rest states = fromAnchor full anchor rest states := by
  induction states with
  | nil => rfl
  | cons initial later ih =>
    let close := fun a s => closes a anchor initial s
    have tailOrder := (List.pairwise_cons.mp ordered).2
    have facts := prepareByRanges_exact key step ranges close rest tailOrder separated forward
    have keys : (taggedEntries key (prepareWith step close rest)).Pairwise (fun a b => a.1 < b.1) := by
      apply List.pairwise_map.mp
      rw [taggedEntries_keys]
      exact List.pairwise_map.mpr tailOrder
    have higher (e) (used : e ∈ prepareWith step close rest) : key anchor < key e.1 := by
      apply List.rel_of_pairwise_cons ordered
      rw [← prepare_vertices step close rest]
      exact List.mem_map_of_mem used
    have choice := bestByRanges_exact key step ranges close anchor (state initial) _ _ (fun s => (facts s).1)
      (fun s => (facts s).2.2) keys higher separated forward
    have terminal : ∀ a s, close a (state s) = decide (full a anchor s = some initial) := fun a s => check a anchor initial s
    have exactRoute := choice.trans
      ((best_project full step state agree close anchor initial terminal anchor initial _).trans
        (congrArg (bestFrom full anchor initial anchor initial) (prepare_project full step state agree close anchor initial terminal rest)))
    change prefer (bestByRanges ranges close anchor (state initial) (prepareByRanges key ranges close rest)) _ = _
    rw [fromAnchor,exactRoute,ih]

/-- Keep the original order of closure labels, using projected states inside the suffix index. -/
def solveByRangesProjected (key : α → Nat) (ranges : α → Fin n → List (Interval × Fin n))
    (state : Fin m → Fin n) (closes : α → α → Fin m → Fin n → Bool) (pool : List α) : Option (List α) :=
  (solveRoutesByRangesWith key ranges state closes pool).map Route.nodes

theorem solveByRangesProjected_exact (key : α → Nat) (full : α → α → Fin m → Option (Fin m))
    (step : α → α → Fin n → Option (Fin n)) (ranges : α → Fin n → List (Interval × Fin n))
    (state : Fin m → Fin n) (closes : α → α → Fin m → Fin n → Bool) (pool : List α)
    (ordered : pool.Pairwise (fun a b => key a < key b))
    (separated : ∀ a s, (ranges a s).Pairwise (fun a b => a.1.hi ≤ b.1.lo))
    (forward : ∀ a b s, key a < key b → taggedAt (ranges a s) (key b) = step a b s)
    (agree : ∀ a b s, step a b (state s) = (full a b s).map state)
    (check : ∀ a b i s, closes a b i (state s) = decide (full a b s = some i)) :
    solveByRangesProjected key ranges state closes pool = solve full pool := by
  have same : solveRoutesByRangesWith key ranges state closes pool = solveRoutes full pool := by
    induction pool with
    | nil => rfl
    | cons anchor rest ih =>
      rw [solveRoutesByRangesWith,solveRoutes,ih (List.pairwise_cons.mp ordered).2,
        fromAnchorRanges_project key full step ranges state closes anchor rest _ ordered separated forward agree check]
  simp only [solveByRangesProjected,solve,same]

/-- Use a suffix index for each destination state, folding ranges in ascending key order. -/
def solveByRanges (key : α → Nat) (step : α → α → Fin n → Option (Fin n))
    (ranges : α → Fin n → List (Interval × Fin n)) (pool : List α) : Option (List α) :=
  solveByRangesProjected key ranges id (fun a b initial incoming => decide (step a b incoming = some initial)) pool

theorem solveByRanges_exact (key : α → Nat) (step : α → α → Fin n → Option (Fin n))
    (ranges : α → Fin n → List (Interval × Fin n)) (pool : List α)
    (ordered : pool.Pairwise (fun a b => key a < key b))
    (separated : ∀ a s, (ranges a s).Pairwise (fun a b => a.1.hi ≤ b.1.lo))
    (forward : ∀ a b s, key a < key b → taggedAt (ranges a s) (key b) = step a b s) :
    solveByRanges key step ranges pool = solve step pool := by
  apply solveByRangesProjected_exact _ step step _ _ _ _ ordered separated forward
  · intro a b s
    simp
  · intro a b i s
    rfl

private def Route.map (f : α → β) (route : Route α) : Route β :=
  ⟨route.nodes.map f,route.count,by simpa using route.size⟩

private theorem prefer_map (f : α → β) (a b : Option (Route α)) :
    prefer (a.map (Route.map f)) (b.map (Route.map f)) = (prefer a b).map (Route.map f) := by
  cases a <;> cases b <;> try rfl
  rename_i x y
  by_cases shorter : x.count ≤ y.count <;> simp [prefer,Route.map,shorter]

private theorem extend_map (f : α → β) (step : β → β → Fin n → Option (Fin n)) (start : α) (incoming : Fin n)
    (table : Table α n) :
    (extend step (f start) incoming (table.map fun (a,answers) => (f a,answers.map (Option.map (Route.map f)))) =
      (extend (fun a b => step (f a) (f b)) start incoming table).map (Route.map f)) := by
  induction table with
  | nil => rfl
  | cons item tail ih =>
    rcases item with ⟨a,answers⟩
    cases hit : step (f start) (f a) incoming with
    | none => simp [extend,hit,ih]
    | some target =>
      simp only [List.map_cons,extend,hit,Vector.getElem_map,ih,← prefer_map,Option.map_map]
      rfl

private theorem bestFrom_map (f : α → β) (step : β → β → Fin n → Option (Fin n))
    (finish start : α) (initial incoming : Fin n) (table : Table α n) :
    bestFrom step (f finish) initial (f start) incoming
      (table.map fun (a,answers) => (f a,answers.map (Option.map (Route.map f)))) =
      (bestFrom (fun a b => step (f a) (f b)) finish initial start incoming table).map (Route.map f) := by
  simp only [bestFrom,bestFromWith,decide_eq_true_eq]
  split
  · rfl
  · exact extend_map f step start incoming table

private theorem prepare_map (f : α → β) (step : β → β → Fin n → Option (Fin n))
    (finish : α) (initial : Fin n) (pool : List α) :
    prepare step (f finish) initial (pool.map f) =
      (prepare (fun a b => step (f a) (f b)) finish initial pool).map
        (fun (a,answers) => (f a,answers.map (Option.map (Route.map f)))) := by
  induction pool with
  | nil => rfl
  | cons next rest ih =>
    simp only [prepare] at ih
    simp only [List.map_cons,prepare,prepareWith,ih,List.cons.injEq,Prod.mk.injEq,true_and,and_true]
    apply Vector.ext
    intro j within
    simp only [Vector.getElem_ofFn,Vector.getElem_map]
    exact bestFrom_map f step finish next initial ⟨j,within⟩ _

private theorem fromAnchor_map (f : α → β) (step : β → β → Fin n → Option (Fin n))
    (anchor : α) (rest : List α) (states : List (Fin n)) :
    fromAnchor step (f anchor) (rest.map f) states =
      (fromAnchor (fun a b => step (f a) (f b)) anchor rest states).map (Route.map f) := by
  induction states with
  | nil => rfl
  | cons state states ih =>
    simp only [fromAnchor,prepare_map,bestFrom_map,ih,prefer_map]

private theorem solveRoutes_map (f : α → β) (step : β → β → Fin n → Option (Fin n)) (pool : List α) :
    solveRoutes step (pool.map f) = (solveRoutes (fun a b => step (f a) (f b)) pool).map (Route.map f) := by
  induction pool with
  | nil => rfl
  | cons next rest ih =>
    simp only [List.map_cons,solveRoutes,fromAnchor_map,ih,← prefer_map,Option.map_map]
    rfl

theorem solve_map (f : α → β) (step : β → β → Fin n → Option (Fin n)) (pool : List α) :
    solve step (pool.map f) = (solve (fun a b => step (f a) (f b)) pool).map (List.map f) := by
  simp only [solve,solveRoutes_map,Option.map_map]
  rfl

theorem solve_congr (a b : α → α → Fin n → Option (Fin n)) (pool : List α) (same : ∀ x y state, a x y state = b x y state) :
    solve a pool = solve b pool := by
  rw [show a = b from funext fun x => funext fun y => funext (same x y)]

end WithState

end CVLab.OrderedCycles

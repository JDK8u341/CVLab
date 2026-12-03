import CVLab.HighLifeSummaryWitness
import Std.Data.TreeMap.Lemmas

namespace CVLab.HighLifeRowBlocks.Clause

/-- After fixing phase and row, a cell is a constant, a signed source
    bit, or one Boolean implication between adjacent source slots. -/
inductive CellRecipe (Source : Type) where
  | literal : Bool → CellRecipe Source
  | bit : Source → Bool → CellRecipe Source
  | implication : Source → Source → CellRecipe Source

namespace CellRecipe

def eval (read : Source → Bool) : CellRecipe Source → Bool
  | .literal b => b
  | .bit key flip => Bool.xor (read key) flip
  | .implication fromKey toKey => !read fromKey || read toKey

def sources : CellRecipe Source → List Source
  | .literal _ => []
  | .bit key _ => [key]
  | .implication fromKey toKey => [fromKey,toKey]

def map (address : Source → Target) : CellRecipe Source → CellRecipe Target
  | .literal b => .literal b
  | .bit key flip => .bit (address key) flip
  | .implication fromKey toKey => .implication (address fromKey) (address toKey)

theorem eval_map (r : CellRecipe Source) (mapKey : Source → Target) (value : Target → Bool) :
    (r.map mapKey).eval value = r.eval (value ∘ mapKey) := by cases r <;> rfl

theorem sources_map (r : CellRecipe Source) (mapKey : Source → Target) :
    (r.map mapKey).sources = r.sources.map mapKey := by cases r <;> rfl

theorem eval_congr (r : CellRecipe Source) (a b : Source → Bool)
    (same : ∀ key ∈ r.sources, a key = b key) : r.eval a = r.eval b := by
  cases r with
  | literal => rfl
  | bit key flip => simp [eval,same key (by simp [sources])]
  | implication src dst =>
    simp [eval,same src (by simp [sources]),same dst (by simp [sources])]

/-- Equal names at both ends make the implication a constant. -/
def simplify (identity : Source → Fin n) : CellRecipe Source → CellRecipe Source
  | .implication src dst =>
    if identity src = identity dst then .literal true else .implication src dst
  | r => r

theorem simplify_exact (r : CellRecipe Source) (identity : Source → Fin n) (value : Fin n → Bool) :
    (r.simplify identity).eval (value ∘ identity) = r.eval (value ∘ identity) := by
  cases r with
  | literal | bit => rfl
  | implication src dst =>
    by_cases eq : identity src = identity dst
    · cases bit : value (identity dst) <;> simp [simplify,eval,eq,bit]
    · simp [simplify,eq]

theorem simplify_map (r : CellRecipe Source) (identity : Source → Fin n) :
    (r.simplify identity).map identity = (r.map identity).simplify id := by
  cases r with
  | literal | bit => rfl
  | implication src dst =>
    by_cases h : identity src = identity dst <;> simp [simplify,map,h]

private theorem xor_flip_distinct (flip : Bool) : (Bool.xor false flip) ≠ (Bool.xor true flip) := by
  cases flip <;> decide

/-- With unconstrained source bits, every name left by simplification
    genuinely affects this output. -/
theorem essential (r : CellRecipe (Fin n)) (key : Fin n) (used : key ∈ (r.simplify id).sources) :
    ∃ a b : Fin n → Bool, (∀ other, other ≠ key → a other = b other) ∧
      (r.simplify id).eval a ≠ (r.simplify id).eval b := by
  cases r with
  | literal => simp [simplify,sources] at used
  | bit i flip =>
    have equal : key = i := by simpa [simplify,sources] using used
    subst i
    refine ⟨fun _ => false,fun other => decide (other = key),fun other away => by simp [away],?_⟩
    simp [simplify,eval,xor_flip_distinct flip]
  | implication src dst =>
    by_cases same : src = dst
    · simp [simplify,sources,same] at used
    · have caseKey : key = src ∨ key = dst := by simpa [simplify,sources,same] using used
      rcases caseKey with rfl | rfl
      · refine ⟨fun _ => false,fun other => decide (other = key),fun other away => by simp [away],?_⟩
        simp [simplify,eval,same,Ne.symm same]
      · refine ⟨fun _ => true,fun other => decide (other ≠ key),fun other away => by simp [away],?_⟩
        simp [simplify,eval,same]

end CellRecipe

private def pixelRecipe (t r : Fin 4) (prev current : Unit → Source) : CellRecipe Source :=
  if r.val = 0 then
    if phaseOdd t then
      if 2 ≤ t.val then .implication (current ()) (prev ()) else .implication (prev ()) (current ())
    else .literal false
  else if r.val = 2 then .literal (phaseOdd t)
  else .bit (current ()) (Bool.xor (decide (2 ≤ t.val)) (decide (r.val = 3)))

private theorem pixelRecipe_exact : ∀ (t r : Fin 4) (prev current : Bool),
    (pixelRecipe t r (fun _ => prev) (fun _ => current)).eval id = (phaseCode t prev current).testBit r.val :=
  by decide +kernel

structure Pixel where
  clock : Int
  point : Point

private def Pixel.row (p : Pixel) : Fin 4 :=
  ⟨(p.point.2%4).toNat,by
    have bound := Int.emod_lt_of_pos p.point.2 (by decide : (0 : Int) < 4)
    omega⟩

def Pixel.recipe (p : Pixel) (wire : Int → Source) : CellRecipe Source :=
  pixelRecipe (phase p.clock) p.row (fun _ => wire (p.point.2/4-1)) (fun _ => wire (p.point.2/4))

theorem Pixel.recipe_read (p : Pixel) (wire : Int → Source) (value : Source → Bool) :
    (p.recipe wire).eval value =
      read (value ∘ wire) p.clock p.point := by
  have mapped (t r : Fin 4) (a b : Source) :
      (pixelRecipe t r (fun _ => a) (fun _ => b)).eval value =
        (pixelRecipe t r (fun _ => value a) (fun _ => value b)).eval id := by
    unfold pixelRecipe
    split <;> (try split) <;> (try split) <;> rfl
  rw [recipe,mapped,pixelRecipe_exact]
  rfl

/-- A trie annotated with the global name at each terminal. The tags are
    read in the same depth-first order as the unannotated batch. -/
inductive Schedule (n : Nat) where
  | empty
  | node : List (Fin n × LocalAddress n) → Schedule n → Schedule n → Schedule n

def Schedule.insert (schedule : Schedule n) (tag : Fin n) (path : Address n) : Schedule n :=
  match schedule with
  | .empty =>
    match path with
    | .leaf key => .node [(tag,.leaf key)] .empty .empty
    | .bag i => .node [(tag,.bag i)] .empty .empty
    | .left rest => .node [] ((Schedule.empty : Schedule n).insert tag rest) .empty
    | .right rest => .node [] .empty ((Schedule.empty : Schedule n).insert tag rest)
  | .node atRoot left right =>
    match path with
    | .leaf key => .node ((tag,.leaf key)::atRoot) left right
    | .bag i => .node ((tag,.bag i)::atRoot) left right
    | .left rest => .node atRoot (left.insert tag rest) right
    | .right rest => .node atRoot left (right.insert tag rest)
termination_by path.depth
decreasing_by all_goals simp [Address.depth]

def Schedule.entries : Schedule n → List (Fin n × Address n)
  | .empty => []
  | .node current left right =>
    current.map (Prod.map id LocalAddress.address) ++
      left.entries.map (Prod.map id Address.left) ++ right.entries.map (Prod.map id Address.right)

theorem Schedule.insert_entries (s : Schedule n) (tag : Fin n) (path : Address n) :
    (s.insert tag path).entries.Perm ((tag,path)::s.entries) := by
  induction path generalizing s with
  | leaf => cases s <;> simp [Schedule.insert,entries,LocalAddress.address,Prod.map]
  | bag => cases s <;> simp [Schedule.insert,entries,LocalAddress.address,Prod.map]
  | left tail ih =>
    cases s with
    | empty =>
      simpa [Schedule.insert,entries,Prod.map] using
        (ih .empty).map (Prod.map id Address.left)
    | node roots first second =>
      simp only [Schedule.insert,entries]
      exact (List.Perm.append_right _ (List.Perm.append_left _ ((ih first).map (Prod.map id Address.left)))).trans
        (by simp only [List.map_cons,Prod.map,id_eq, List.append_assoc]; exact List.perm_middle)
  | right tail ih =>
    cases s with
    | empty =>
      simpa [Schedule.insert,entries,Prod.map] using
        (ih .empty).map (Prod.map id Address.right)
    | node roots first second =>
      simp only [Schedule.insert,entries]
      exact (List.Perm.append_left _ ((ih second).map (Prod.map id Address.right))).trans
        (by simp only [List.map_cons,Prod.map,id_eq]; exact List.perm_middle)

def Schedule.batch : Schedule n → Batch n
  | .empty => .empty
  | .node current left right => .node (current.map Prod.snd) left.batch right.batch

def Schedule.keysInto : Schedule n → List (Fin n) → List (Fin n)
  | .empty, tail => tail
  | .node current left right, tail =>
    current.map Prod.fst ++ left.keysInto (right.keysInto tail)

def Schedule.keys (s : Schedule n) : List (Fin n) := s.keysInto []

theorem Schedule.keysInto_exact (s : Schedule n) (tail : List (Fin n)) :
    s.keysInto tail = s.entries.map Prod.fst ++ tail := by
  induction s generalizing tail with
  | empty => rfl
  | node current left right one two =>
    simp [keysInto,entries,one,two,Prod.map,Function.comp_def,List.append_assoc]

theorem Schedule.keys_exact (s : Schedule n) : s.keys = s.entries.map Prod.fst := by
  simp [keys,keysInto_exact]

theorem Schedule.batch_exact (s : Schedule n) : s.batch.addresses = s.entries.map Prod.snd := by
  induction s with
  | empty => rfl
  | node current left right one two =>
    simp [batch,Batch.addresses,entries,one,two,Prod.map,Function.comp_def]

def Schedule.compile (entries : List (Fin n × Address n)) : Schedule n :=
  entries.foldl (fun s p => s.insert p.1 p.2) .empty

private theorem schedule_fold (xs : List (Fin n × Address n)) (s : Schedule n) :
    ((xs.foldl (fun s p => s.insert p.1 p.2) s).entries).Perm (s.entries ++ xs) := by
  induction xs generalizing s with
  | nil => simp
  | cons p tail ih =>
    obtain ⟨key,path⟩ := p
    rw [List.foldl_cons]
    exact (ih _).trans (((s.insert_entries key path).append_right tail).trans
      (by rw [List.cons_append]; exact List.perm_middle.symm))

theorem Schedule.compile_exact (xs : List (Fin n × Address n)) :
    (Schedule.compile xs).entries.Perm xs :=
  schedule_fold xs .empty

private def namesFrom (requests : List (Fin n × Address n)) : Std.TreeMap (Fin n) (Address n) :=
  requests.foldl (fun table request => table.insert request.1 request.2) ∅

private theorem names_fold (requests : List (Fin n × Address n)) (table : Std.TreeMap (Fin n) (Address n))
    (key : Fin n) :
    ((requests.foldl (fun table p => table.insert p.1 p.2) table)[key]?).isSome = true ↔
      (table[key]?).isSome = true ∨ key ∈ requests.map Prod.fst := by
  induction requests generalizing table with
  | nil => simp
  | cons p tail ih =>
    rw [List.foldl_cons,ih,Std.TreeMap.getElem?_insert]
    by_cases eq : p.1 = key
    · simp [Std.compare_eq_iff_eq,eq]
    · have other : key ≠ p.1 := Ne.symm eq
      simp [Std.compare_eq_iff_eq,eq,other]

private theorem names_present (requests : List (Fin n × Address n)) (key : Fin n)
    (hit : key ∈ requests.map Prod.fst) :
    ∃ address, (key,address) ∈ (namesFrom requests).toList := by
  have present := (names_fold requests ∅ key).mpr (Or.inr hit)
  obtain ⟨address,found⟩ := Option.isSome_iff_exists.mp present
  exact ⟨address,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found⟩

private theorem names_fold_subset (requests : List (Fin n × Address n))
    (table : Std.TreeMap (Fin n) (Address n)) (key : Fin n) (path : Address n)
    (found : (requests.foldl (fun table p => table.insert p.1 p.2) table)[key]? = some path) :
    table[key]? = some path ∨ (key,path) ∈ requests := by
  induction requests generalizing table with
  | nil => exact Or.inl found
  | cons p tail ih =>
    rw [List.foldl_cons] at found
    rcases ih _ found with first | later
    · rw [Std.TreeMap.getElem?_insert] at first
      by_cases eq : p.1 = key
      · have same : p.2 = path := by simpa [Std.compare_eq_iff_eq,eq] using first
        exact Or.inr (List.mem_cons.mpr (Or.inl (Prod.ext eq.symm same.symm)))
      · exact Or.inl (by simpa [Std.compare_eq_iff_eq,eq] using first)
    · exact Or.inr (List.mem_cons_of_mem _ later)

private theorem names_subset (requests : List (Fin n × Address n)) (key : Fin n) (path : Address n)
    (found : (key,path) ∈ (namesFrom requests).toList) : (key,path) ∈ requests := by
  rcases names_fold_subset requests ∅ key path (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp found) with no | yes
  · simp [Std.TreeMap.getElem?_emptyc] at no
  · exact yes

private def sourceRecipe {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (wire : Int → ReadName net expose clauses) (p : Pixel) : CellRecipe (ReadName net expose clauses) :=
  (p.recipe wire).simplify ReadName.key

private def sourcePair {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (name : ReadName net expose clauses) : Fin n × Address n :=
  (name.key,name.address)

private def requestsOf {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (recipes : List (CellRecipe (ReadName net expose clauses))) :
    List (Fin n × Address n) :=
  (recipes.flatMap CellRecipe.sources).map sourcePair

private def scheduleOf {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (recipes : List (CellRecipe (ReadName net expose clauses))) : Schedule n :=
  Schedule.compile (namesFrom (requestsOf recipes)).toList

private theorem schedule_located {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (recipes : List (CellRecipe (ReadName net expose clauses)))
    (key : Fin n) (path : Address n) (found : (key,path) ∈ (scheduleOf recipes).entries) :
    At n net expose clauses path key := by
  have selected := (Schedule.compile_exact (namesFrom (requestsOf recipes)).toList).mem_iff.mp found
  have fromRequests := names_subset (requestsOf recipes) key path selected
  obtain ⟨route,_,same⟩ := List.mem_map.mp fromRequests
  have keyEq : route.key = key := congrArg Prod.fst same
  have pathEq : route.address = path := congrArg Prod.snd same
  rw [← keyEq,← pathEq]
  exact route.valid

/-- An executable plan keeps DFS keys for the witness batch, and recipes in
    the caller's order. The two orders may be unrelated. -/
structure WindowPlan (n : Nat) where
  batch : Batch n
  keys : List (Fin n)
  cells : List (CellRecipe (Fin n))

def WindowPlan.ofRecipes {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (recipes : List (CellRecipe (ReadName net expose clauses))) : WindowPlan n :=
  let schedule := scheduleOf recipes
  ⟨schedule.batch,schedule.keys,recipes.map (fun recipe => recipe.map ReadName.key)⟩

def WindowPlan.compile {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (wire : Int → ReadName net expose clauses) (pixels : List Pixel) : WindowPlan n :=
  ofRecipes (pixels.map (sourceRecipe wire))

theorem WindowPlan.recipes_exact {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (wire : Int → ReadName net expose clauses) (pixels : List Pixel) (value : Fin n → Bool) :
    (WindowPlan.compile wire pixels).cells.map (CellRecipe.eval value) =
      pixels.map (fun p => read (fun i => value (wire i).key) p.clock p.point) := by
  simp only [WindowPlan.compile,WindowPlan.ofRecipes,List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,CellRecipe.eval_map,sourceRecipe,CellRecipe.simplify_exact]
  exact p.recipe_read wire (value ∘ ReadName.key)

def WindowPlan.sample (plan : WindowPlan n) (view : WitnessView n k) (boundary : Fin k → Bool) : List Bool :=
  (view.batch boundary plan.batch).map (fun bit => bit.getD false)

def WindowPlan.replay (plan : WindowPlan n) (bits : List Bool) : List Bool :=
  let cache := Std.TreeMap.ofList (plan.keys.zip bits) compare
  plan.cells.map (fun cell => cell.eval (fun key => (cache[key]?).getD false))

def WindowPlan.read (plan : WindowPlan n) (view : WitnessView n k) (boundary : Fin k → Bool) : List Bool :=
  plan.replay (plan.sample view boundary)

def Session.window {net : NamedNetwork n k} {expose : Fin k → Fin n} (session : Session net.withWitness)
    (wire : Int → ReadName net expose clauses) (pixels : List Pixel) : List Bool :=
  (WindowPlan.compile wire pixels).read net.withWitness session.requested

theorem WindowPlan.ofRecipes_unique {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (recipes : List (CellRecipe (ReadName net expose clauses))) :
    (WindowPlan.ofRecipes recipes).keys.Nodup := by
  let chosen := namesFrom (requestsOf recipes)
  change (Schedule.compile chosen.toList).keys.Nodup
  rw [Schedule.keys_exact]
  apply ((Schedule.compile_exact chosen.toList).map Prod.fst).symm.nodup_iff.mp
  have unique := Std.TreeMap.distinct_keys_toList (t := chosen)
  simp only [List.Nodup,List.pairwise_map,Std.compare_eq_iff_eq] at unique ⊢
  exact unique

theorem WindowPlan.unique_keys {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (wire : Int → ReadName net expose clauses) (pixels : List Pixel) :
    (WindowPlan.compile wire pixels).keys.Nodup := ofRecipes_unique _

theorem WindowPlan.ofRecipes_keys {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (recipes : List (CellRecipe (ReadName net expose clauses))) (key : Fin n) :
    let plan := WindowPlan.ofRecipes recipes
    key ∈ plan.keys ↔ key ∈ plan.cells.flatMap CellRecipe.sources := by
  let requests := requestsOf recipes
  let chosen := namesFrom requests
  have recipeNames : (recipes.map (fun r => r.map ReadName.key)).flatMap CellRecipe.sources =
      requests.map Prod.fst := by
    simp only [requests,requestsOf,List.flatMap_map,List.map_flatMap,List.map_map]
    congr 1
    funext r
    exact CellRecipe.sources_map r ReadName.key
  change key ∈ (Schedule.compile chosen.toList).keys ↔
    key ∈ (recipes.map (fun r => r.map ReadName.key)).flatMap CellRecipe.sources
  rw [recipeNames,Schedule.keys_exact,((Schedule.compile_exact chosen.toList).map Prod.fst).mem_iff]
  constructor
  · intro hit
    obtain ⟨⟨name,route⟩,found,rfl⟩ := List.mem_map.mp hit
    exact List.mem_map_of_mem (names_subset requests name route found)
  · intro hit
    obtain ⟨route,found⟩ := names_present requests key hit
    exact List.mem_map_of_mem found

theorem WindowPlan.key_exact {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (wire : Int → ReadName net expose clauses) (pixels : List Pixel) (key : Fin n) :
    let plan := WindowPlan.compile wire pixels
    key ∈ plan.keys ↔ key ∈ plan.cells.flatMap CellRecipe.sources :=
  WindowPlan.ofRecipes_keys _ key

/-- A fixed observation set determines all outputs for arbitrary source
    valuations precisely when it contains the compiler's distinct names. -/
theorem WindowPlan.fixed_probe_exact {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (wire : Int → ReadName net expose clauses) (pixels : List Pixel) (observed : List (Fin n)) :
    let plan := WindowPlan.compile wire pixels
    (∀ a b : Fin n → Bool, (∀ key ∈ observed, a key = b key) →
      plan.cells.map (CellRecipe.eval a) = plan.cells.map (CellRecipe.eval b)) ↔
        ∀ key ∈ plan.keys, key ∈ observed := by
  let plan := WindowPlan.compile wire pixels
  change (∀ a b : Fin n → Bool, (∀ key ∈ observed, a key = b key) →
    plan.cells.map (CellRecipe.eval a) = plan.cells.map (CellRecipe.eval b)) ↔ _
  constructor
  · intro agrees key needed
    have belongs := (WindowPlan.key_exact wire pixels key).mp needed
    obtain ⟨cell,fromPlan,mentions⟩ := List.mem_flatMap.mp belongs
    have listed : ∃ p ∈ pixels, cell = (sourceRecipe wire p).map ReadName.key := by
      simp only [plan,WindowPlan.compile,WindowPlan.ofRecipes,List.map_map,List.mem_map] at fromPlan
      exact ⟨_,fromPlan.choose_spec.1,fromPlan.choose_spec.2.symm⟩
    obtain ⟨p,_,atPixel⟩ := listed
    have normal : cell = ((p.recipe wire).map ReadName.key).simplify id := by
      rw [atPixel,sourceRecipe,CellRecipe.simplify_map]
    rw [normal] at mentions
    obtain ⟨a,b,same,diff⟩ := CellRecipe.essential _ key mentions
    apply Classical.byContradiction
    intro absent
    have eq := agrees a b (fun j found => same j (fun e => absent (e ▸ found)))
    have onCell := List.map_inj_left.mp eq cell fromPlan
    exact diff (by simpa only [← normal] using onCell)
  · intro included a b known
    apply List.map_congr_left
    intro cell member
    exact cell.eval_congr a b (fun key inCell =>
      known key (included key ((WindowPlan.key_exact wire pixels key).mpr
        (List.mem_flatMap.mpr ⟨cell,member,inCell⟩))))

private theorem WindowPlan.table_exact {net : NamedNetwork n k}
    (s : Schedule n) (v : Fin k → Bool) (full : Fin n → Bool)
    (valid : ∀ key path, (key,path) ∈ s.entries → net.withWitness.query v path = some (full key)) :
    s.keys.zip ((net.withWitness.batch v s.batch).map (fun bit => bit.getD false)) =
      s.keys.map (fun key => (key,full key)) := by
  rw [net.batch_exact,Schedule.batch_exact,Schedule.keys_exact,List.map_map,List.map_map]
  let result : Fin n × Address n → Bool := fun p => (net.withWitness.query v p.2).getD false
  have reads : s.entries.map result = s.entries.map (full ∘ Prod.fst) := by
    apply List.map_congr_left
    rintro ⟨key,path⟩ found
    simp [result,valid key path found]
  change (s.entries.map Prod.fst).zip (s.entries.map result) = _
  rw [reads,List.zip_map',List.map_map]
  rfl

theorem WindowPlan.read_recipes {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (recipes : List (CellRecipe (ReadName net expose clauses))) (boundary : Fin k → Bool)
    (full : Fin n → Bool)
    (readAt : ∀ address key, At n net expose clauses address key →
      net.withWitness.query boundary address = some (full key)) :
    (ofRecipes recipes).read net.withWitness boundary = recipes.map (CellRecipe.eval (full ∘ ReadName.key)) := by
  let requests := requestsOf recipes
  let chosen := namesFrom requests
  let s := scheduleOf recipes
  have valid (key : Fin n) (path : Address n) (found : (key,path) ∈ s.entries) :
      net.withWitness.query boundary path = some (full key) := by
    exact readAt _ _ (schedule_located recipes key path found)
  let table := Std.TreeMap.ofList (s.keys.map (fun key => (key,full key))) compare
  have stores (route : ReadName net expose clauses) (present : route ∈ recipes.flatMap CellRecipe.sources) :
      (table[route.key]?).getD false = full route.key := by
    have hit : route.key ∈ requests.map Prod.fst :=
      List.mem_map.mpr ⟨sourcePair route,List.mem_map_of_mem present,rfl⟩
    obtain ⟨a,chosenAt⟩ := names_present requests route.key hit
    have atRoute := (Schedule.compile_exact chosen.toList).mem_iff.mpr chosenAt
    have atKey : route.key ∈ s.keys := by
      rw [Schedule.keys_exact]
      exact List.mem_map_of_mem atRoute
    have asPair : (route.key,full route.key) ∈ s.keys.map (fun key => (key,full key)) :=
      List.mem_map_of_mem atKey
    have distinct : (s.keys.map (fun key => (key,full key))).Pairwise
        (fun a b => ¬ compare a.1 b.1 = .eq) := by
      have noDup := WindowPlan.ofRecipes_unique recipes
      simpa only [List.pairwise_map,Std.compare_eq_iff_eq] using noDup
    have read := Std.TreeMap.getElem?_ofList_of_mem (by simp : compare route.key route.key = .eq) distinct asPair
    change ((Std.TreeMap.ofList _ compare)[route.key]?).getD false = _
    rw [read]
    rfl
  change (recipes.map (fun r => r.map ReadName.key)).map (fun c => c.eval (fun key =>
    ((Std.TreeMap.ofList
      (s.keys.zip ((net.withWitness.batch boundary s.batch).map (fun bit => bit.getD false))) compare)[key]?).getD false)) = _
  rw [WindowPlan.table_exact s boundary full valid]
  change (recipes.map (fun r => r.map ReadName.key)).map
    (fun c => c.eval (fun key => (table[key]?).getD false)) = _
  simp only [List.map_map]
  apply List.map_congr_left
  intro recipe used
  simp only [Function.comp_apply,CellRecipe.eval_map]
  exact CellRecipe.eval_congr recipe (fun route => (table[route.key]?).getD false)
    (full ∘ ReadName.key) (fun route need => stores route (List.mem_flatMap.mpr ⟨_,used,need⟩))

theorem Session.window_exact {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (session : Session net.withWitness) (wire : Int → ReadName net expose clauses) (pixels : List Pixel)
    (rep : NamedNetwork.Represents n net expose clauses) :
    session.window wire pixels = pixels.map (fun p => session.decode wire p.clock p.point) := by
  obtain ⟨full,_,_,_,readAt⟩ := At.global_least rep session.requested session.valid
  change (WindowPlan.ofRecipes _).read net.withWitness session.requested = _
  rw [WindowPlan.read_recipes _ _ full readAt]
  have scalar (i : Int) : session.read (wire i).address (wire i).valid = full (wire i).key := by
    unfold Session.read
    exact Option.some.inj ((Option.some_get _).trans (readAt _ _ (wire i).valid))
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply]
  unfold sourceRecipe
  rw [CellRecipe.simplify_exact,p.recipe_read]
  exact congrArg (fun word => HighLifeRowBlocks.read word p.clock p.point) (funext fun i => (scalar i).symm)

/-- Keep the sampled source bits, rather than the evaluated pixels, to
    replay the union request with no further witness-tree traversal. -/
theorem WindowPlan.sample_union {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (wire : Int → ReadName net expose clauses) (pixels : List Pixel) (a b : Fin k → Bool)
    (one : net.withWitness.summary.Accepts a) (two : net.withWitness.summary.Accepts b) :
    let plan := WindowPlan.compile wire pixels
    plan.sample net.withWitness (unionValues a b) =
      List.zipWith (· || ·) (plan.sample net.withWitness a) (plan.sample net.withWitness b) := by
  let recipes := pixels.map (sourceRecipe wire)
  let s := scheduleOf recipes
  let ask (v : Fin k → Bool) (p : Fin n × Address n) := (net.withWitness.query v p.2).getD false
  have sample (v : Fin k → Bool) : (WindowPlan.compile wire pixels).sample net.withWitness v =
      s.entries.map (ask v) := by
    change (net.withWitness.batch v s.batch).map (fun x => x.getD false) = _
    rw [NamedNetwork.batch_exact,Schedule.batch_exact,List.map_map,List.map_map]
    rfl
  change (WindowPlan.compile wire pixels).sample net.withWitness (unionValues a b) = _
  simp only [sample,List.zipWith_map,List.zipWith_self]
  apply List.map_congr_left
  rintro ⟨key,path⟩ found
  let located := schedule_located recipes key path found
  have union := located.query_union a b one two
  obtain ⟨x,first,_⟩ := located.query_least a one
  obtain ⟨y,second,_⟩ := located.query_least b two
  simp [ask,union,first,second]

theorem WindowPlan.read_union {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (wire : Int → ReadName net expose clauses) (pixels : List Pixel) (a b : Fin k → Bool)
    (one : net.withWitness.summary.Accepts a) (two : net.withWitness.summary.Accepts b) :
    let plan := WindowPlan.compile wire pixels
    plan.read net.withWitness (unionValues a b) =
      plan.replay (List.zipWith (· || ·) (plan.sample net.withWitness a) (plan.sample net.withWitness b)) := by
  have agree := WindowPlan.sample_union wire pixels a b one two
  exact congrArg (WindowPlan.compile wire pixels).replay agree

theorem WindowPlan.sample_length {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (wire : Int → ReadName net expose clauses) (pixels : List Pixel) (v : Fin k → Bool) :
    let plan := WindowPlan.compile wire pixels
    (plan.sample net.withWitness v).length = plan.keys.length := by
  let schedule := scheduleOf (pixels.map (sourceRecipe wire))
  change ((net.withWitness.batch v schedule.batch).map _).length = schedule.keys.length
  rw [net.batch_exact,schedule.batch_exact,schedule.keys_exact]
  simp

/-- Resolve names to array positions once for plans that will replay many
    sampled boundaries. The original labels are absent from this program. -/
def WindowPlan.prepareReplay (plan : WindowPlan n) : List (CellRecipe Nat) :=
  let positions := Std.TreeMap.ofList plan.keys.zipIdx compare
  plan.cells.map (fun cell => cell.map (fun key => (positions[key]?).getD 0))

def replayIndexed (program : List (CellRecipe Nat)) (bits : List Bool) : List Bool :=
  let values := bits.toArray
  program.map (fun cell => cell.eval (fun i => values[i]?.getD false))

theorem WindowPlan.prepared_replay_exact {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (wire : Int → ReadName net expose clauses) (pixels : List Pixel) (bits : List Bool)
    (count : bits.length = (WindowPlan.compile wire pixels).keys.length) :
    let plan := WindowPlan.compile wire pixels
    replayIndexed plan.prepareReplay bits = plan.replay bits := by
  let plan := WindowPlan.compile wire pixels
  change bits.length = plan.keys.length at count
  have unique : plan.keys.Nodup := WindowPlan.unique_keys wire pixels
  let positions := Std.TreeMap.ofList plan.keys.zipIdx compare
  let memo := Std.TreeMap.ofList (plan.keys.zip bits) compare
  have fstIdx : (plan.keys.zipIdx.map Prod.fst).Nodup := by rwa [List.zipIdx_map_fst]
  have fstZip : ((plan.keys.zip bits).map Prod.fst).Nodup := by
    rw [List.map_fst_zip (by omega : plan.keys.length ≤ bits.length)]
    exact unique
  have orderIdx : plan.keys.zipIdx.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    simpa only [List.Nodup,List.pairwise_map,Std.compare_eq_iff_eq] using fstIdx
  have orderZip : (plan.keys.zip bits).Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    simpa only [List.Nodup,List.pairwise_map,Std.compare_eq_iff_eq] using fstZip
  change (plan.cells.map (fun cell => cell.map (fun key => (positions[key]?).getD 0))).map
      (fun cell => cell.eval (fun i => bits.toArray[i]?.getD false)) =
    plan.cells.map (fun cell => cell.eval (fun key => (memo[key]?).getD false))
  rw [List.map_map]
  apply List.map_congr_left
  intro cell member
  simp only [Function.comp_apply,CellRecipe.eval_map]
  apply CellRecipe.eval_congr
  intro key needs
  have covered := (WindowPlan.key_exact wire pixels key).mpr (List.mem_flatMap.mpr ⟨cell,member,needs⟩)
  obtain ⟨i,inKeys,keyAt⟩ := List.mem_iff_getElem.mp covered
  change i < plan.keys.length at inKeys
  have atIdx : (key,i) ∈ plan.keys.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem inKeys,keyAt])
  have inBits : i < bits.length := by rw [count]; exact inKeys
  have inZip : i < (plan.keys.zip bits).length := by rw [List.length_zip]; omega
  have atBit : (key,bits[i]) ∈ plan.keys.zip bits := by
    refine List.mem_iff_getElem.mpr ⟨i,inZip,?_⟩
    rw [List.getElem_zip,keyAt]
  have idxRead : positions[key]? = some i :=
    Std.TreeMap.getElem?_ofList_of_mem (by simp) orderIdx atIdx
  have bitRead : memo[key]? = some bits[i] :=
    Std.TreeMap.getElem?_ofList_of_mem (by simp) orderZip atBit
  simp [idxRead,bitRead,List.getElem?_eq_getElem inBits]

theorem pixel_union_counterexample :
    let a : Int → Bool := fun _ => false
    let b : Int → Bool := fun _ => true
    (read a 0 (0,3) || read b 0 (0,3)) ≠ read (unionValues a b) 0 (0,3) := by
  decide +kernel

/-- The scalar schedule is generated in row-major order. It is also the
    reference for the compressed rectangle reader. -/
def Pixel.rectangle (clock : Int) (origin : Point) (width height : Nat) : List Pixel :=
  (List.range height).flatMap fun (j : Nat) =>
    (List.range width).map fun (i : Nat) => ⟨clock,(origin.1+(i : Int),origin.2+(j : Int))⟩

private def Pixel.rowStrip (clock : Int) (origin : Point) (height : Nat) : List Pixel :=
  (List.range height).map fun (j : Nat) => ⟨clock,(origin.1,origin.2+(j : Int))⟩

/-- A horizontal strip of a physical row has one bit. The width is kept
    separate from the plan until a caller asks for dense output. -/
structure RectanglePlan (n : Nat) where
  width : Nat
  rowPlan : WindowPlan n

def RectanglePlan.compile {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (wire : Int → ReadName net expose clauses) (clock : Int) (origin : Point)
    (width height : Nat) : RectanglePlan n :=
  ⟨width,WindowPlan.compile wire (if width = 0 then [] else Pixel.rowStrip clock origin height)⟩

def RectanglePlan.readRows (plan : RectanglePlan n) (view : WitnessView n k)
    (boundary : Fin k → Bool) : List Bool := plan.rowPlan.read view boundary

def RectanglePlan.read (plan : RectanglePlan n) (view : WitnessView n k) (boundary : Fin k → Bool) :
    List Bool := (plan.readRows view boundary).flatMap (List.replicate plan.width)

def Session.rectangle {net : NamedNetwork n k} {expose : Fin k → Fin n} (session : Session net.withWitness)
    (wire : Int → ReadName net expose clauses) (clock : Int) (origin : Point)
    (width height : Nat) : List Bool :=
  (RectanglePlan.compile wire clock origin width height).read net.withWitness session.requested

theorem Session.rectangle_exact {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (session : Session net.withWitness) (wire : Int → ReadName net expose clauses)
    (rep : NamedNetwork.Represents n net expose clauses) (clock : Int) (origin : Point) (width height : Nat) :
    session.rectangle wire clock origin width height =
      (Pixel.rectangle clock origin width height).map (fun p => session.decode wire p.clock p.point) := by
  have rows := session.window_exact wire
    (if width = 0 then [] else Pixel.rowStrip clock origin height) rep
  change (session.window wire (if width = 0 then [] else Pixel.rowStrip clock origin height)).flatMap
    (List.replicate width) = _
  rw [rows]
  by_cases empty : width = 0
  · subst width
    simp [Pixel.rectangle]
  · simp only [if_neg empty,Pixel.rowStrip,Pixel.rectangle,List.map_flatMap,List.map_map,List.flatMap_map,
      Function.comp_def]
    congr 1
    funext j
    change List.replicate width (session.decode wire clock (origin.1,origin.2+(j : Int))) =
      (List.range width).map (fun _ => session.decode wire clock (origin.1,origin.2+(j : Int)))
    rw [List.map_const',List.length_range]

end CVLab.HighLifeRowBlocks.Clause

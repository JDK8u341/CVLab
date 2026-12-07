import CVLab.SeparatorTree
import CVLab.FiniteBoard
import Std.Data.TreeSet.Lemmas

namespace CVLab.FrontierWitness

open Std

abbrev Witness := TreeSet Point
abbrev Pool := TreeMap Nat Witness

def read (witness : Witness) : Config := witness.contains

private def overwrite (fresh : List Point) (bits : Config) (old : Witness) : Witness :=
  fresh.foldr (fun p next => if bits p then next.insert p else next.erase p) old

private theorem overwrite_read (fresh : List Point) (bits : Config) (old : Witness) (p : Point) :
    read (overwrite fresh bits old) p = if p ∈ fresh then bits p else read old p := by
  induction fresh with
  | nil => rfl
  | cons q rest ih =>
    by_cases same : q = p
    · subst q
      cases hit : bits p <;> simp [overwrite,read,hit]
    · have different : compare q p ≠ .eq := fun eq => same (compare_eq_iff_eq.mp eq)
      change read (if bits q then (overwrite rest bits old).insert q else (overwrite rest bits old).erase q) p = _
      have eraseKeeps : read ((overwrite rest bits old).erase q) p = read (overwrite rest bits old) p := by
        simp only [read,TreeSet.contains_erase,bne_iff_ne.mpr different,Bool.true_and]
      have insertKeeps : read ((overwrite rest bits old).insert q) p = read (overwrite rest bits old) p := by
        simp only [read,TreeSet.contains_insert,beq_eq_false_iff_ne.mpr different,Bool.false_or]
      cases hit : bits q <;> simp [hit,eraseKeeps,insertKeeps,Ne.symm same,ih]

def freshSites (active : List Point) (clause : LocalClause Point) : List Point :=
  clause.sites.filter fun p => !active.contains p

private theorem mem_fresh (active : List Point) (clause : LocalClause Point) (p : Point) :
    p ∈ freshSites active clause ↔ p ∈ clause.sites ∧ p ∉ active := by
  simp [freshSites]

def Used (clauses : List (LocalClause Point)) (p : Point) : Prop :=
  ∃ clause ∈ clauses, p ∈ clause.sites

@[simp] theorem used_cons (clause : LocalClause Point) (rest : List (LocalClause Point)) (p : Point) :
    Used (clause::rest) p ↔ p ∈ clause.sites ∨ Used rest p := by
  simp [Used]

@[simp] theorem used_append (left right : List (LocalClause Point)) (p : Point) :
    Used (left++right) p ↔ Used left p ∨ Used right p := by
  simp only [Used,List.mem_append]
  constructor
  · rintro ⟨clause,here|there,found⟩
    · exact .inl ⟨clause,here,found⟩
    · exact .inr ⟨clause,there,found⟩
  · rintro (⟨clause,here,found⟩ | ⟨clause,there,found⟩)
    · exact ⟨clause,.inl here,found⟩
    · exact ⟨clause,.inr there,found⟩

def carrySites (active : List Point) (clause : LocalClause Point) (rest : List (LocalClause Point)) : List Point :=
  (regionUnion active clause.sites).filter (rest.flatMap LocalClause.sites).contains

theorem carrySites_exact (active : List Point) (clause : LocalClause Point) (rest : List (LocalClause Point))
    (p : Point) : p ∈ carrySites active clause rest ↔ (p ∈ active ∨ p ∈ clause.sites) ∧ Used rest p := by
  simp only [carrySites,List.mem_filter,List.contains_iff_mem,mem_regionUnion,List.mem_flatMap,Used]

def AtCut (done rest : List (LocalClause Point)) (active : List Point) : Prop :=
  ∀ p, p ∈ active ↔ Used done p ∧ Used rest p

theorem AtCut.step {done rest : List (LocalClause Point)} {active : List Point} {clause : LocalClause Point}
    (prior : AtCut done (clause::rest) active) : AtCut (done++[clause]) rest (carrySites active clause rest) := by
  intro p
  have single : Used [clause] p ↔ p ∈ clause.sites := by simp [Used]
  rw [carrySites_exact,prior p,used_cons,used_append,single]
  constructor
  · rintro ⟨⟨before,_⟩ | now,later⟩
    · exact ⟨.inl before,later⟩
    · exact ⟨.inr now,later⟩
  · rintro ⟨before | now,later⟩
    · exact ⟨.inl ⟨before,.inr later⟩,later⟩
    · exact ⟨.inr now,later⟩

private def key (sites : List Point) (seed : Config) : Nat := (encodeSites sites seed).val

private theorem same_key (sites : List Point) (a b : Config) :
    key sites a = key sites b ↔ ∀ p ∈ sites, a p = b p := by
  constructor
  · intro same p member
    have ranks : encodeSites sites a = encodeSites sites b := Fin.ext same
    rw [← decodeSites_encode_at sites a member,← decodeSites_encode_at sites b member,ranks]
  · exact fun same => congrArg Fin.val (encodeSites_congr sites same)

private def Valid (property : Nat → Witness → Prop) (pool : Pool) : Prop :=
  ∀ number witness, pool[number]? = some witness → property number witness

private theorem insert_valid {property : Nat → Witness → Prop} {pool : Pool} {number : Nat} {witness : Witness}
    (old : Valid property pool) (good : property number witness) : Valid property (pool.insert number witness) := by
  intro j w hit
  by_cases same : number = j
  · subst j
    rw [TreeMap.getElem?_insert_self] at hit
    exact Option.some.inj hit ▸ good
  · rw [TreeMap.getElem?_insert,if_neg (by simpa only [compare_eq_iff_eq] using same)] at hit
    exact old j w hit

private theorem insert_has (pool : Pool) (i j : Nat) (w : Witness) :
    ((pool.insert i w)[j]?).isSome = true ↔ i = j ∨ (pool[j]?).isSome = true := by
  by_cases same : i = j <;> simp [TreeMap.getElem?_insert,compare_eq_iff_eq,same]

private def record (clause : LocalClause Point) (fresh carry : List Point) (prior : Witness)
    (bits : SiteBits fresh) (out : Pool) : Pool :=
  let candidate := overwrite fresh (decodeSites fresh bits) prior
  if clause.accepts (read candidate) then out.insert (key carry (read candidate)) candidate else out

def advance (clause : LocalClause Point) (fresh carry : List Point) (pool : Pool) : Pool :=
  let choices := List.finRange (2^fresh.length)
  pool.toList.foldr (fun entry out => choices.foldr (record clause fresh carry entry.2) out) ∅

private theorem fold_preserves {α : Type} {property : Nat → Witness → Prop}
    (step : α → Pool → Pool) (items : List α) (output : Pool)
    (keeps : ∀ item ∈ items, ∀ state, Valid property state → Valid property (step item state))
    (valid : Valid property output) : Valid property (items.foldr step output) := by
  induction items with
  | nil => exact valid
  | cons item rest ih =>
    exact keeps item List.mem_cons_self _ (ih fun other found => keeps other (List.mem_cons_of_mem _ found))

private theorem fold_has {α : Type} (step : α → Pool → Pool) (items : List α) (output : Pool)
    (number : Nat) (wins : α → Prop)
    (adds : ∀ item ∈ items, ∀ state, ((step item state)[number]?).isSome = true ↔
      wins item ∨ (state[number]?).isSome = true) :
    ((items.foldr step output)[number]?).isSome = true ↔ (∃ item ∈ items, wins item) ∨ (output[number]?).isSome = true := by
  induction items with
  | nil => simp
  | cons item rest ih =>
    rw [List.foldr_cons,adds item List.mem_cons_self,ih (fun other found => adds other (List.mem_cons_of_mem _ found))]
    simp only [List.mem_cons,exists_eq_or_imp,or_assoc]

private theorem record_has (clause : LocalClause Point) (fresh carry : List Point) (prior : Witness)
    (bits : SiteBits fresh) (out : Pool) (number : Nat) :
    ((record clause fresh carry prior bits out)[number]?).isSome = true ↔
      (let candidate := read (overwrite fresh (decodeSites fresh bits) prior)
       clause.accepts candidate = true ∧ key carry candidate = number) ∨ (out[number]?).isSome = true := by
  unfold record
  dsimp only
  split
  · rename_i accepted
    rw [insert_has]
    simp only [accepted,true_and]
  · rename_i rejected
    simp [rejected]

private theorem advance_has (clause : LocalClause Point) (fresh carry : List Point) (pool : Pool) (number : Nat) :
    ((advance clause fresh carry pool)[number]?).isSome = true ↔
      ∃ entry ∈ pool.toList, ∃ bits : SiteBits fresh,
        let candidate := read (overwrite fresh (decodeSites fresh bits) entry.2)
        clause.accepts candidate = true ∧ key carry candidate = number := by
  unfold advance
  rw [fold_has (wins := fun entry => ∃ bits : SiteBits fresh,
    let candidate := read (overwrite fresh (decodeSites fresh bits) entry.2)
    clause.accepts candidate = true ∧ key carry candidate = number)]
  · simp
  · intro entry _ state
    rw [fold_has (wins := fun bits =>
      let candidate := read (overwrite fresh (decodeSites fresh bits) entry.2)
      clause.accepts candidate = true ∧ key carry candidate = number)]
    · simp only [mem_finRange,true_and]
    · exact fun bits _ out => record_has clause fresh carry entry.2 bits out number

private theorem advance_valid (clause : LocalClause Point) (fresh carry : List Point) (pool : Pool)
    (property : Nat → Witness → Prop)
    (accept : ∀ entry ∈ pool.toList, ∀ bits : SiteBits fresh,
      let candidate := overwrite fresh (decodeSites fresh bits) entry.2
      clause.accepts (read candidate) = true → property (key carry (read candidate)) candidate) :
    Valid property (advance clause fresh carry pool) := by
  unfold advance
  apply fold_preserves
  · intro entry listed out prior
    apply fold_preserves
    · intro bits _ state keeps
      unfold record
      dsimp only
      split
      · rename_i yes
        exact insert_valid keeps (accept entry listed bits yes)
      · exact keeps
    · exact prior
  · intro number witness found
    simp at found

private def Consistent (active : List Point) (pool : Pool) : Prop :=
  Valid (fun i witness => i = key active (read witness)) pool

private theorem advance_consistent (clause : LocalClause Point) (fresh carry : List Point) (pool : Pool) :
    Consistent carry (advance clause fresh carry pool) :=
  advance_valid clause fresh carry pool _ (fun _ _ _ _ => rfl)

theorem advance_bound (clause : LocalClause Point) (fresh carry : List Point) (pool : Pool) :
    (advance clause fresh carry pool).size ≤ 2^carry.length := by
  let next := advance clause fresh carry pool
  have consistent : Consistent carry next := advance_consistent clause fresh carry pool
  have distinct : next.keys.Nodup :=
    (TreeMap.distinct_keys (t := next)).imp (fun apart eq => apart (compare_eq_iff_eq.mpr eq))
  have contained (i : Nat) (member : i ∈ next.keys) : i ∈ List.range (2^carry.length) := by
    have known := TreeMap.mem_iff_isSome_getElem?.mp (TreeMap.mem_keys.mp member)
    cases found : next[i]? with
    | none => simp [found] at known
    | some witness =>
      apply List.mem_range.mpr
      rw [consistent i witness found]
      exact (encodeSites carry (read witness)).isLt
  simpa only [TreeMap.length_keys,List.length_range] using
    nodup_length_of_subset next.keys (List.range (2^carry.length)) distinct contained

private def Satisfies (clauses : List (LocalClause Point)) (seed : Config) : Prop :=
  ∀ clause ∈ clauses, clause.accepts seed = true

private theorem advance_keeps (done rest : List (LocalClause Point)) (active : List Point)
    (clause : LocalClause Point) (pool : Pool) (cut : AtCut done (clause::rest) active)
    (valid : Valid (fun _ witness => Satisfies done (read witness)) pool) :
    Valid (fun _ witness => Satisfies (done++[clause]) (read witness))
      (advance clause (freshSites active clause) (carrySites active clause rest) pool) := by
  apply advance_valid
  intro ⟨number,prior⟩ listed bits
  dsimp only
  intro accepted other found
  let fresh := freshSites active clause
  let candidate := overwrite fresh (decodeSites fresh bits) prior
  rcases List.mem_append.mp found with earlier|current
  · have kept : ∀ p ∈ other.sites, read candidate p = read prior p := by
      intro p member
      have no : p ∉ fresh := by
        intro introduced
        obtain ⟨here,unused⟩ := (mem_fresh active clause p).mp introduced
        exact unused ((cut p).mpr ⟨⟨other,earlier,member⟩,(used_cons ..).mpr (.inl here)⟩)
      dsimp only [candidate]
      rw [overwrite_read,if_neg no]
    exact (other.localCongr _ _ kept).trans (valid number prior (TreeMap.mem_toList_iff_getElem?_eq_some.mp listed) other earlier)
  · have eq := List.mem_singleton.mp current
    subst other
    exact accepted

private theorem advance_finds (clause : LocalClause Point) (rest : List (LocalClause Point))
    (active : List Point) (pool : Pool) (target : Config)
    (consistent : Consistent active pool) (prior : (pool[key active target]?).isSome = true)
    (accepted : clause.accepts target = true) :
    ((advance clause (freshSites active clause) (carrySites active clause rest) pool)[key (carrySites active clause rest) target]?).isSome = true := by
  let fresh := freshSites active clause
  let carry := carrySites active clause rest
  cases found : pool[key active target]? with
  | none => simp [found] at prior
  | some witness =>
    have matching := (same_key active target (read witness)).mp (consistent _ _ found)
    let bits := encodeSites fresh target
    let candidate := read (overwrite fresh (decodeSites fresh bits) witness)
    have matchesNext (p : Point) (used : p ∈ active ∨ p ∈ clause.sites) : candidate p = target p := by
      unfold candidate
      rw [overwrite_read]
      by_cases here : p ∈ active
      · have outside : p ∉ fresh := fun h => ((mem_fresh active clause p).mp h).2 here
        rw [if_neg outside]
        exact (matching p here).symm
      · have listed : p ∈ fresh := (mem_fresh active clause p).mpr ⟨used.resolve_left here,here⟩
        rw [if_pos listed]
        exact decodeSites_encode_at _ _ listed
    apply (advance_has clause fresh carry pool (key carry target)).mpr
    refine ⟨(key active target,witness),TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,bits,?_,?_⟩
    · exact (clause.localCongr _ _ (fun p h => matchesNext p (.inr h))).trans accepted
    · exact (same_key carry candidate target).mpr (fun p h => matchesNext p ((carrySites_exact active clause rest p).mp h).1)

private def run (active : List Point) (pool : Pool) : List (LocalClause Point) → Option Witness
  | [] => pool.toList.head?.map Prod.snd
  | clause::rest =>
    let carry := carrySites active clause rest
    run carry (advance clause (freshSites active clause) carry pool) rest

private theorem run_sound {active : List Point} {pool : Pool} (done rest : List (LocalClause Point))
    (cut : AtCut done rest active) (valid : Valid (fun _ witness => Satisfies done (read witness)) pool)
    {witness : Witness} (found : run active pool rest = some witness) :
    Satisfies (done++rest) (read witness) := by
  induction rest generalizing active pool done with
  | nil =>
    rw [List.append_nil]
    unfold run at found
    cases first : pool.toList.head? with
    | none => simp [first] at found
    | some entry =>
      have listed := List.mem_of_mem_head? (show entry ∈ pool.toList.head? by simp [first])
      have same : entry.2 = witness := by simpa [first] using found
      exact same ▸ valid _ _ (TreeMap.mem_toList_iff_getElem?_eq_some.mp listed)
  | cons clause rest ih =>
    rw [show done++clause::rest = (done++[clause])++rest by simp]
    exact ih (done++[clause]) cut.step (advance_keeps done rest active clause pool cut valid) found

private theorem run_complete (active : List Point) (pool : Pool) (clauses : List (LocalClause Point))
    (target : Config) (satisfies : Satisfies clauses target)
    (consistent : Consistent active pool) (prior : (pool[key active target]?).isSome = true) :
    (run active pool clauses).isSome = true := by
  induction clauses generalizing active pool with
  | nil =>
    cases found : pool[key active target]? with
    | none => simp [found] at prior
    | some w =>
      have member := TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
      cases table : pool.toList with
      | nil => simp [table] at member
      | cons entry rest => simp [run,table]
  | cons clause rest ih =>
    apply ih _ _ (fun item listed => satisfies item (List.mem_cons_of_mem _ listed))
    · exact advance_consistent _ _ _ _
    · exact advance_finds clause rest active pool target consistent prior (satisfies clause List.mem_cons_self)

private abbrev Layer := LocalClause Point × TreeSet Point

private def prepare : List (LocalClause Point) → TreeSet Point × List Layer
  | [] => (∅,[])
  | clause::rest =>
    let (uses,tail) := prepare rest
    (uses.insertMany clause.sites,(clause,uses)::tail)

private theorem prepare_uses (clauses : List (LocalClause Point)) (p : Point) :
    (prepare clauses).1.contains p = true ↔ Used clauses p := by
  induction clauses with
  | nil => simp [prepare,Used]
  | cons clause rest ih =>
    change ((prepare rest).1.insertMany clause.sites).contains p = true ↔ Used (clause::rest) p
    simp only [TreeSet.contains_insertMany_list,Bool.or_eq_true,ih,List.contains_iff_mem,used_cons]
    exact or_comm

private def preparedCarry (active : List Point) (layer : Layer) : List Point :=
  (regionUnion active layer.1.sites).filter layer.2.contains

private theorem preparedCarry_exact (active : List Point) (clause : LocalClause Point)
    (rest : List (LocalClause Point)) :
    preparedCarry active (clause,(prepare rest).1) = carrySites active clause rest := by
  unfold preparedCarry carrySites
  congr 1
  funext p
  exact Bool.eq_iff_iff.mpr ((prepare_uses rest p).trans (by simp only [List.contains_iff_mem,List.mem_flatMap,Used]))

private theorem run_empty (active : List Point) (pool : Pool) (clauses : List (LocalClause Point))
    (empty : pool.isEmpty = true) : run active pool clauses = none := by
  have noEntries : pool.toList = [] := List.isEmpty_iff.mp (by simpa only [TreeMap.isEmpty_toList] using empty)
  induction clauses generalizing active pool with
  | nil => simp [run,noEntries]
  | cons clause rest ih =>
    rw [run,show advance clause (freshSites active clause) (carrySites active clause rest) pool = ∅ by simp [advance,noEntries]]
    exact ih _ _ rfl rfl

private def runPrepared (active : List Point) (pool : Pool) : List Layer → Option Witness
  | [] => pool.toList.head?.map Prod.snd
  | layer::rest =>
    if pool.isEmpty then none else
      let carry := preparedCarry active layer
      runPrepared carry (advance layer.1 (freshSites active layer.1) carry pool) rest

private theorem runPrepared_exact (active : List Point) (pool : Pool) (clauses : List (LocalClause Point)) :
    runPrepared active pool (prepare clauses).2 = run active pool clauses := by
  induction clauses generalizing active pool with
  | nil => rfl
  | cons clause rest ih =>
    change runPrepared active pool ((clause,(prepare rest).1)::(prepare rest).2) = _
    rw [runPrepared]
    by_cases empty : pool.isEmpty = true
    · rw [if_pos empty,run_empty _ _ _ empty]
    · rw [if_neg empty,run,preparedCarry_exact,ih]

/-- Compile a sequence of local clauses, using an empty frontier
initially and one persistent witness per reachable frontier key. -/
def solve (clauses : List (LocalClause Point)) : Option Witness :=
  runPrepared [] ((∅ : Pool).insert 0 ∅) (prepare clauses).2

theorem solve_sound (clauses : List (LocalClause Point)) {witness : Witness}
    (found : solve clauses = some witness) : ∀ clause ∈ clauses, clause.accepts (read witness) = true := by
  rw [solve,runPrepared_exact] at found
  exact run_sound [] clauses (fun _ => by simp [Used])
    (fun _ _ _ _ absent => (List.not_mem_nil absent).elim) found

theorem solve_exact (clauses : List (LocalClause Point)) :
    (solve clauses).isSome = true ↔ ∃ seed : Config, ∀ clause ∈ clauses, clause.accepts seed = true := by
  constructor
  · intro found
    cases someWitness : solve clauses with
    | none => simp [someWitness] at found
    | some witness => exact ⟨read witness,solve_sound clauses someWitness⟩
  · rintro ⟨seed,satisfies⟩
    rw [solve,runPrepared_exact]
    apply run_complete [] _ clauses seed satisfies
    · intro i witness found
      by_cases isZero : i = 0
      · exact isZero
      · simp [TreeMap.getElem?_insert,compare_eq_iff_eq,Ne.symm isZero] at found
    · change (((∅ : Pool).insert 0 ∅)[0]?).isSome = true
      simp

/-- Reordering requests can change the search costs and chosen witness while
preserving the existence of a solution. -/
theorem solve_admission_perm {a b : List (LocalClause Point)} (order : a.Perm b) :
    (solve a).isSome = (solve b).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [solve_exact,solve_exact]
  exact ⟨fun ⟨seed,good⟩ => ⟨seed,fun q member => good q (order.mem_iff.mpr member)⟩,
    fun ⟨seed,good⟩ => ⟨seed,fun q member => good q (order.mem_iff.mp member)⟩⟩

/-- A stateful evaluator whose answer agrees with its underlying local
clause for every candidate and every legal cache. -/
structure CachedClause (σ : Type) where
  clause : LocalClause Point
  accept : Config → σ → Bool × σ
  exact : ∀ candidate cache, (accept candidate cache).1 = clause.accepts candidate

private def recordCached {σ : Type} (request : CachedClause σ) (fresh carry : List Point)
    (prior : Witness) (bits : SiteBits fresh) (state : Pool × σ) : Pool × σ :=
  let candidate := overwrite fresh (decodeSites fresh bits) prior
  let (accepted,cache) := request.accept (read candidate) state.2
  let pool := if accepted then state.1.insert (key carry (read candidate)) candidate else state.1
  (pool,cache)

private def advanceCached {σ : Type} (request : CachedClause σ) (fresh carry : List Point)
    (pool : Pool) (cache : σ) : Pool × σ :=
  let choices := List.finRange (2^fresh.length)
  pool.toList.foldr (fun entry out => choices.foldr (recordCached request fresh carry entry.2) out) (∅,cache)

private theorem advanceCached_exact {σ : Type} (request : CachedClause σ) (fresh carry : List Point)
    (pool : Pool) (cache : σ) : (advanceCached request fresh carry pool cache).1 =
      advance request.clause fresh carry pool := by
  symm
  unfold advanceCached advance
  dsimp only
  apply List.foldr_hom (fun state : Pool × σ => state.1) (init := ((∅ : Pool),cache))
  intro entry state
  apply List.foldr_hom (fun state : Pool × σ => state.1) (init := state)
  intro bits next
  simp only [record,recordCached,request.exact]

private def runCached {σ : Type} (active : List Point) (pool : Pool) (cache : σ) :
    List (CachedClause σ) → List Layer → Option Witness × σ
  | request::requests, layer::layers =>
    if pool.isEmpty then (none,cache) else
      let carry := preparedCarry active layer
      let (next,updated) := advanceCached request (freshSites active layer.1) carry pool cache
      runCached carry next updated requests layers
  | _,_ => (pool.toList.head?.map Prod.snd,cache)

private theorem runCached_exact {σ : Type} (active : List Point) (pool : Pool) (cache : σ)
    (requests : List (CachedClause σ)) :
    (runCached active pool cache requests (prepare (requests.map CachedClause.clause)).2).1 =
      runPrepared active pool (prepare (requests.map CachedClause.clause)).2 := by
  induction requests generalizing active pool cache with
  | nil => rfl
  | cons q rest ih =>
    let layer : Layer := (q.clause,(prepare (rest.map CachedClause.clause)).1)
    let layers := (prepare (rest.map CachedClause.clause)).2
    change (runCached active pool cache (q::rest) (layer::layers)).1 = runPrepared active pool (layer::layers)
    rw [runCached,runPrepared]
    by_cases empty : pool.isEmpty = true
    · simp only [empty,if_true]
    · simp only [if_neg empty]
      rw [ih,advanceCached_exact]

def solveCached {σ : Type} (cache : σ) (requests : List (CachedClause σ)) : Option Witness × σ :=
  runCached [] ((∅ : Pool).insert 0 ∅) cache requests (prepare (requests.map CachedClause.clause)).2

theorem solveCached_exact {σ : Type} (cache : σ) (requests : List (CachedClause σ)) :
    (solveCached cache requests).1 = solve (requests.map CachedClause.clause) :=
  runCached_exact _ _ cache requests

/-- The local assignment determined by the incoming key and the new bits. -/
def projectedInput (active fresh : List Point) (held : Nat) (bits : SiteBits fresh) : Config :=
  fun p => if fresh.contains p then decodeSites fresh bits p else held.testBit (active.idxOf p)

private theorem projectedInput_agrees (active : List Point) (clause : LocalClause Point) (prior : Witness)
    (bits : SiteBits (freshSites active clause)) (held : Nat) (known : held = key active (read prior)) :
    ∀ p ∈ clause.sites,
      projectedInput active (freshSites active clause) held bits p =
        read (overwrite (freshSites active clause) (decodeSites _ bits) prior) p := by
  intro p listed
  rw [projectedInput,overwrite_read]
  by_cases fresh : p ∈ freshSites active clause
  · simp only [List.contains_iff_mem.mpr fresh,if_true,if_pos fresh]
  · have carried : p ∈ active := by
      by_cases present : p ∈ active
      · exact present
      · exact (fresh ((mem_fresh active clause p).mpr ⟨listed,present⟩)).elim
    simp only [List.contains_eq_mem,decide_eq_false fresh,Bool.false_eq_true,if_false,if_neg fresh,known]
    exact decodeSites_encode_at active (read prior) carried

/-- The prepared wiring and the base for an incoming key are explicit
intermediate values before the loop over fresh assignments. -/
structure KeyedStage (σ : Type) (fresh : List Point) where
  width : Nat
  base : Nat → Fin (2^width)
  check : Fin (2^width) → SiteBits fresh → σ → Bool × σ

structure KeyedClause (σ : Type) where
  clause : LocalClause Point
  prepare : (active : List Point) → KeyedStage σ (freshSites active clause)
  exact : ∀ active held bits cache,
    let stage := prepare active
    (stage.check (stage.base held) bits cache).1 =
      clause.accepts (projectedInput active (freshSites active clause) held bits)

structure SearchWork where
  checked : Nat := 0
  materialized : Nat := 0
  deriving Repr

structure KeyedResult (σ : Type) where
  witness : Option Witness
  cache : σ
  work : SearchWork

private structure KeyedState (σ : Type) where
  pool : Pool
  cache : σ
  work : SearchWork

private def recordKeyed {σ : Type} (fresh carry : List Point) (prior : Witness)
    (check : SiteBits fresh → σ → Bool × σ) (bits : SiteBits fresh) (out : KeyedState σ) : KeyedState σ :=
  let (accepted,updated) := check bits out.cache
  let work := { out.work with checked := out.work.checked+1 }
  if accepted then
    let candidate := overwrite fresh (decodeSites fresh bits) prior
    ⟨out.pool.insert (key carry (read candidate)) candidate,updated,
      { work with materialized := work.materialized+1 }⟩
  else ⟨out.pool,updated,work⟩

private def advanceKeyed {σ : Type} (request : KeyedClause σ) (active carry : List Point)
    (state : KeyedState σ) : KeyedState σ :=
  let choices := List.finRange (2^(freshSites active request.clause).length)
  let stage := request.prepare active
  state.pool.toList.foldr (fun entry out =>
    let base := stage.base entry.1
    choices.foldr (recordKeyed _ carry entry.2 (stage.check base)) out) { state with pool := ∅ }

private theorem foldr_hom_on {α β γ : Type} (f : β → γ) (step : α → β → β) (plain : α → γ → γ)
    (items : List α) (initial : β) (agree : ∀ a ∈ items, ∀ next, f (step a next) = plain a (f next)) :
    f (items.foldr step initial) = items.foldr plain (f initial) := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.foldr_cons]
    rw [agree item List.mem_cons_self,ih (fun a listed => agree a (List.mem_cons_of_mem _ listed))]

private theorem advanceKeyed_exact {σ : Type} (request : KeyedClause σ) (active carry : List Point)
    (state : KeyedState σ) (consistent : Consistent active state.pool) :
    (advanceKeyed request active carry state).pool =
      advance request.clause (freshSites active request.clause) carry state.pool := by
  unfold advanceKeyed advance
  dsimp only
  apply foldr_hom_on (fun out : KeyedState σ => out.pool) _ _ _ { state with pool := ∅ }
  intro entry listed out
  symm
  apply List.foldr_hom (fun next : KeyedState σ => next.pool) (init := out)
  intro bits next
  have known := consistent entry.1 entry.2 (TreeMap.mem_toList_iff_getElem?_eq_some.mp listed)
  have agrees := projectedInput_agrees active request.clause entry.2 bits entry.1 known
  have same := (request.exact active entry.1 bits next.cache).trans (request.clause.localCongr _ _ agrees)
  simp only [record,recordKeyed,same]
  split <;> rfl

private def runKeyed {σ : Type} (active : List Point) (state : KeyedState σ) :
    List (KeyedClause σ) → List Layer → KeyedResult σ
  | request::requests, layer::layers =>
    if state.pool.isEmpty then ⟨none,state.cache,state.work⟩ else
      let carry := preparedCarry active layer
      runKeyed carry (advanceKeyed request active carry state) requests layers
  | _,_ => ⟨state.pool.toList.head?.map Prod.snd,state.cache,state.work⟩

private theorem runKeyed_exact {σ : Type} (active : List Point) (state : KeyedState σ)
    (requests : List (KeyedClause σ)) (valid : Consistent active state.pool) :
    (runKeyed active state requests (prepare (requests.map KeyedClause.clause)).2).witness =
      runPrepared active state.pool (prepare (requests.map KeyedClause.clause)).2 := by
  induction requests generalizing active state with
  | nil => rfl
  | cons q rest ih =>
    let layer : Layer := (q.clause,(prepare (rest.map KeyedClause.clause)).1)
    let layers := (prepare (rest.map KeyedClause.clause)).2
    change (runKeyed active state (q::rest) (layer::layers)).witness =
      runPrepared active state.pool (layer::layers)
    rw [runKeyed,runPrepared]
    by_cases empty : state.pool.isEmpty = true
    · simp only [empty,if_true]
    · simp only [if_neg empty]
      have same := advanceKeyed_exact q active (preparedCarry active layer) state valid
      have consistent : Consistent (preparedCarry active layer)
          (advanceKeyed q active (preparedCarry active layer) state).pool := by
        rw [same]
        exact advance_consistent _ _ _ _
      rw [ih _ _ consistent,same]

def solveKeyed {σ : Type} (cache : σ) (requests : List (KeyedClause σ)) : KeyedResult σ :=
  runKeyed [] ⟨(∅ : Pool).insert 0 ∅,cache,{}⟩ requests (prepare (requests.map KeyedClause.clause)).2

theorem solveKeyed_exact {σ : Type} (cache : σ) (requests : List (KeyedClause σ)) :
    (solveKeyed cache requests).witness = solve (requests.map KeyedClause.clause) := by
  apply runKeyed_exact
  intro i witness found
  by_cases zero : i = 0
  · exact zero
  · change ((∅ : Pool).insert 0 ∅)[i]? = some witness at found
    simp [TreeMap.getElem?_insert,compare_eq_iff_eq,Ne.symm zero] at found

private def profilePrepared (active : List Point) : List Layer → List (Nat × Nat)
  | [] => []
  | layer::rest =>
    (active.length,(freshSites active layer.1).length)::profilePrepared (preparedCarry active layer) rest

def profile (clauses : List (LocalClause Point)) : List (Nat × Nat) :=
  profilePrepared [] (prepare clauses).2

private theorem profilePrepared_length (active : List Point) (clauses : List (LocalClause Point)) :
    (profilePrepared active (prepare clauses).2).length = clauses.length := by
  induction clauses generalizing active with
  | nil => rfl
  | cons clause rest ih =>
    change (profilePrepared active ((clause,(prepare rest).1)::(prepare rest).2)).length = _
    simp only [profilePrepared,List.length_cons,ih]

theorem profile_length (clauses : List (LocalClause Point)) : (profile clauses).length = clauses.length :=
  profilePrepared_length [] clauses

/-- An upper bound for candidate checks, allowing all carried keys to be reachable. -/
def candidateBound (counts : List (Nat × Nat)) : Nat :=
  (counts.map fun (active,fresh) => (2 : Nat)^(active+fresh)).sum

theorem candidateBound_le (counts : List (Nat × Nat)) (width : Nat)
    (bounded : ∀ count ∈ counts, count.1+count.2 ≤ width) :
    candidateBound counts ≤ counts.length * 2^width := by
  induction counts with
  | nil => simp [candidateBound]
  | cons count rest ih =>
    have head := Nat.pow_le_pow_right Nat.zero_lt_two (bounded count List.mem_cons_self)
    have tail := ih (fun x found => bounded x (List.mem_cons_of_mem _ found))
    change 2^(count.1+count.2) + candidateBound rest ≤ (rest.length+1)*2^width
    rw [Nat.add_mul,Nat.one_mul,Nat.add_comm (rest.length*2^width)]
    exact Nat.add_le_add head tail

private theorem profilePrepared_bounded {β : Type} (make : β → LocalClause Point)
    (whole : List β) (width : Nat)
    (distinct : ∀ a ∈ whole, (make a).sites.Nodup)
    (cover : ∀ left a right, whole = left ++ a::right → ∃ bag : List Point, bag.length ≤ width ∧
      ∀ p, p ∈ (make a).sites ∨ Used (left.map make) p ∧ Used ((a::right).map make) p → p ∈ bag)
    (before remaining : List β) (active : List Point) (split : whole = before ++ remaining)
    (cut : AtCut (before.map make) (remaining.map make) active) (unique : active.Nodup) :
    ∀ count ∈ profilePrepared active (prepare (remaining.map make)).2, count.1+count.2 ≤ width := by
  induction remaining generalizing before active with
  | nil => simp [prepare,profilePrepared]
  | cons a rest ih =>
    have listed : a ∈ whole := by rw [split]; exact List.mem_append_right _ List.mem_cons_self
    have scopeUnique := regionUnion_distinct active (make a).sites unique (distinct a listed)
    change ∀ count ∈ profilePrepared active ((make a,(prepare (rest.map make)).1)::(prepare (rest.map make)).2), _
    simp only [profilePrepared,preparedCarry_exact,List.forall_mem_cons]
    constructor
    · obtain ⟨bag,card,contains⟩ := cover before a rest split
      have included : ∀ p ∈ regionUnion active (make a).sites, p ∈ bag := by
        intro p present
        rcases (mem_regionUnion ..).mp present with carried | current
        · exact contains p (.inr ((cut p).mp carried))
        · exact contains p (.inl current)
      have size := Nat.le_trans (nodup_length_of_subset _ _ scopeUnique included) card
      simpa only [regionUnion,List.length_append,freshSites] using size
    · have nextCut : AtCut ((before++[a]).map make) (rest.map make)
          (carrySites active (make a) (rest.map make)) := by
        simpa only [List.map_append,List.map_cons,List.map_nil] using
          (AtCut.step (clause := make a) cut)
      exact ih (before++[a]) _ (by simpa [List.append_assoc] using split) nextCut (scopeUnique.filter _)

/-- Any bag covering the next request and the live intersection bounds the
number of bits the solver considers together at that request. -/
theorem profile_bounded {β : Type} (make : β → LocalClause Point) (whole : List β) (width : Nat)
    (distinct : ∀ a ∈ whole, (make a).sites.Nodup)
    (cover : ∀ left a right, whole = left ++ a::right → ∃ bag : List Point, bag.length ≤ width ∧
      ∀ p, p ∈ (make a).sites ∨ Used (left.map make) p ∧ Used ((a::right).map make) p → p ∈ bag) :
    ∀ count ∈ profile (whole.map make), count.1+count.2 ≤ width := by
  exact profilePrepared_bounded make whole width distinct cover [] whole [] rfl (by simp [AtCut,Used]) List.nodup_nil

end CVLab.FrontierWitness

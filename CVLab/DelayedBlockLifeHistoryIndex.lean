import CVLab.DelayedBlockLifeHistoryUpdate
import Std.Data.TreeSet.Lemmas

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.ReverseIndex

open NamedDownwardFactors NamedLiteralClosure Incremental
open LifeIndependent (Edges LifeProgram)

variable {n : Nat} {g : Edges n}

abbrev Entry (n : Nat) := Fin n × Bool

/-- Read the incidences of the target rather than enumerating possible sources. -/
private def sources (idx : Incidence g) : Name n g.size → List (Entry n)
  | .inl i => (i,true) :: (idx.rows.get i).map fun p => (endpoint g p.1 (!p.2),false)
  | .inr j => [(endpoint g j false,false),(endpoint g j true,true)]

private theorem sources_exact (idx : Incidence g) (i : Name n g.size) (v : Fin n) (b : Bool) :
    (v,b) ∈ sources idx i ↔ Forces g (.inl v,true) (i,b) := by
  constructor
  · intro mem
    cases i with
    | inl i =>
      rcases List.mem_cons.mp mem with eq|rest
      · cases eq; exact .own _
      · obtain ⟨⟨j,d⟩,hit,eq⟩ := List.mem_map.mp rest
        cases eq
        have same := (idx.contains_iff i (j,d)).mp hit
        subst i
        simpa using Forces.neighbor (g := g) j (!d)
    | inr j =>
      rcases List.mem_cons.mp mem with eq|rest
      · cases eq; exact .step (.side j false)
      · cases List.mem_singleton.mp rest; exact .step (.side j true)
  · have back {a l : Pin g} (f : Forces g a l) (v : Fin n) (eq : a = (.inl v,true)) :
        (v,l.2) ∈ sources idx l.1 := by
      cases f with
      | own a => subst a; simp [sources]
      | step arrow =>
        cases arrow with
        | side j d => cases eq; cases d <;> simp [sources]
        | block j d => cases eq
      | neighbor j d =>
        cases eq
        apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨(j,!d),(idx.contains_iff _ _).mpr rfl,by simp⟩
    exact fun f => back f v rfl

structure Index (g : Edges n) where
  heavy : Vector Bool n
  rows : Vector (Std.TreeSet (Entry n)) n × Vector (Std.TreeSet (Entry n)) g.size
  exactRow : ∀ i v b, (v,b) ∈ readTables rows i ↔ heavy.get v = true ∧ Forces g (.inl v,true) (i,b)

def row (ix : Index g) (i : Name n g.size) := readTables ix.rows i

private def compileRow (idx : Incidence g) (heavy : Vector Bool n) (i : Name n g.size) :=
  Std.TreeSet.ofList ((sources idx i).filter fun p => heavy.get p.1)

def buildIndex (idx : Incidence g) (cutoff : Nat) : Index g :=
  let flags := Vector.ofFn fun v => decide (cutoff < (idx.rows.get v).length)
  let rows := tables (compileRow idx flags)
  ⟨flags,rows,by
    intro i v b
    simp only [rows,readTables_tables,compileRow,Std.TreeSet.mem_ofList,List.contains_iff_mem,
      List.mem_filter,sources_exact,and_comm]⟩

private theorem heavy_iff (idx : Incidence g) (cutoff : Nat) (v : Fin n) :
    (buildIndex idx cutoff).heavy.get v = true ↔ cutoff < (idx.rows.get v).length := by
  unfold buildIndex
  rw [show (Vector.ofFn _).get v = _ from Vector.getElem_ofFn v.isLt]
  simp

theorem row_bound (idx : Incidence g) (cutoff : Nat) (i : Name n g.size) :
    (row (buildIndex idx cutoff) i).size ≤
      (match i with | .inl v => (idx.rows.get v).length+1 | .inr _ => 2) := by
  simp only [row,buildIndex,readTables_tables,compileRow]
  apply Nat.le_trans Std.TreeSet.size_ofList_le
  apply Nat.le_trans (List.length_filter_le _ _)
  cases i <;> simp [sources]

theorem isolated_row (idx : Incidence g) (cutoff : Nat) (v : Fin n) (alone : idx.rows.get v = []) :
    (row (buildIndex idx cutoff) (.inl v)).size = 0 := by
  have no : (buildIndex idx cutoff).heavy.get v = false := by
    cases h : (buildIndex idx cutoff).heavy.get v with
    | false => rfl
    | true => have bad := (heavy_iff ..).mp h; simp [alone] at bad
  simp only [row,buildIndex,readTables_tables,compileRow,sources,alone,List.map_nil]
  simp [show (Vector.ofFn (fun u => decide (cutoff < (idx.rows.get u).length))).get v = false from no]

/-- A branch owns exactly one set of selected sources, and a map of ordinary
    writes. Both are persistent, independently of the number of observations. -/
structure Data (g : Edges n) where
  raw : Store g
  active : Std.TreeSet (Fin n) := ∅

variable {α β : Type}

/-- Short-circuit an ordered tree traversal without constructing its list of keys. -/
private def visit (test : α → Option β) (_ : Unit) (a : α) : Except β Unit :=
  match test a with | some b => .error b | none => .ok ()

@[nospecialize] private def search [Ord α] (s : Std.TreeSet α) (test : α → Option β) : Option β :=
  match s.foldlM (visit test) () with | .error b => some b | .ok _ => none

private theorem search_spec [Ord α] (s : Std.TreeSet α) (test : α → Option β) :
    search s test = s.toList.findSome? test := by
  have aux (xs : List α) : xs.foldlM (visit test) () =
      (match xs.findSome? test with | some b => Except.error b | none => .ok ()) := by
    induction xs with
    | nil => rfl
    | cons a as ih => cases h : test a <;> simp [visit,List.findSome?,h,ih,bind,Except.bind]
  unfold search
  rw [Std.TreeSet.foldlM_eq_foldlM_toList,aux]
  cases s.toList.findSome? test <;> rfl

private def fromSource (r : Std.TreeSet (Entry n)) (v : Fin n) : Option (Entry n) :=
  if (v,false) ∈ r then some (v,false) else if (v,true) ∈ r then some (v,true) else none

private theorem fromSource_hit {r : Std.TreeSet (Entry n)} {v e} (hit : fromSource r v = some e) :
    e.1 = v ∧ e ∈ r := by
  unfold fromSource at hit
  split at hit
  · cases hit; exact ⟨rfl,by assumption⟩
  · split at hit
    · cases hit; exact ⟨rfl,by assumption⟩
    · cases hit

private theorem fromSource_miss (r : Std.TreeSet (Entry n)) (v) :
    fromSource r v = none ↔ ∀ b, (v,b) ∉ r := by
  by_cases lo : (v,false) ∈ r <;> by_cases hi : (v,true) ∈ r <;> simp [fromSource,lo,hi,Bool.forall_bool]

private def fromRow (active : Std.TreeSet (Fin n)) (e : Entry n) : Option (Entry n) :=
  if e.1 ∈ active then some e else none

/-- Intersect the activated sources with just this name's possible sources.
    Size is stored at the tree root. Only the smaller side is traversed. -/
def first (ix : Index g) (active : Std.TreeSet (Fin n)) (i : Name n g.size) : Option (Entry n) :=
  let r := row ix i
  if r.size ≤ active.size then search r (fromRow active) else search active (fromSource r)

def read (ix : Index g) (s : Data g) (i : Name n g.size) : Fin 3 :=
  match first ix s.active i with
  | some (_,b) => digit b
  | none => s.raw.read i

def Hit (ix : Index g) (active : Std.TreeSet (Fin n)) (i : Name n g.size) (b : Bool) :=
  ∃ v, v ∈ active ∧ (v,b) ∈ readTables ix.rows i

private theorem first_hit {ix : Index g} {active} {i} {e : Entry n} (found : first ix active i = some e) :
    Hit ix active i e.2 := by
  simp only [first] at found
  split at found <;> rw [search_spec] at found
  · obtain ⟨p,mem,ok⟩ := List.exists_of_findSome?_eq_some found
    unfold fromRow at ok
    split at ok
    · cases ok; exact ⟨e.1,by assumption,Std.TreeSet.mem_toList.mp mem⟩
    · cases ok
  · obtain ⟨v,mem,ok⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨eq,hit⟩ := fromSource_hit ok
    exact ⟨e.1,eq ▸ Std.TreeSet.mem_toList.mp mem,hit⟩

private theorem first_none (ix : Index g) (active) (i) :
    first ix active i = none ↔ ∀ b, ¬ Hit ix active i b := by
  simp only [first]
  split <;> rw [search_spec,List.findSome?_eq_none_iff]
  · constructor
    · rintro all b ⟨v,yes,hit⟩
      have no := all (v,b) (Std.TreeSet.mem_toList.mpr hit)
      simp [fromRow,yes] at no
    · intro absent p mem
      have no : p.1 ∉ active := fun yes => absent p.2 ⟨p.1,yes,Std.TreeSet.mem_toList.mp mem⟩
      simp [fromRow,no]
  · simp only [Std.TreeSet.mem_toList,fromSource_miss]
    exact ⟨fun all b ⟨v,yes,hit⟩ => all v yes b hit,fun all v yes b hit => all b ⟨v,yes,hit⟩⟩

private theorem hit_insert (ix : Index g) (active) (v : Fin n) (i) (b) (selected : ix.heavy.get v = true) :
    Hit ix (active.insert v) i b ↔ Hit ix active i b ∨ Forces g (.inl v,true) (i,b) := by
  simp only [Hit,Std.TreeSet.mem_insert,Std.compare_eq_iff_eq,or_and_right,exists_or]
  simp [ix.exactRow,selected,or_comm]

/-- If a query has no active source, every old digit comes directly from raw storage. -/
theorem read_miss (ix : Index g) (s : Data g) (i) (miss : ∀ b, ¬ Hit ix s.active i b) :
    read ix s i = s.raw.read i := by simp [read,(first_none ix _ _).mpr miss]

private def Coherent (ix : Index g) (s : Data g) : Prop :=
  ∀ i b, Hit ix s.active i b → read ix s i = digit b

structure Cache (ix : Index g) where
  data : Data g
  registered : ∀ v ∈ data.active, ix.heavy.get v = true
  coherent : Coherent ix data
  normal : Tight (system g) (read ix data)

abbrev State (ix : Index g) := Option (Cache ix)

def decode {ix : Index g} (s : State ix) : Residual (system g) :=
  s.map fun c => ⟨read ix c.data,c.normal⟩

private theorem first_empty (ix : Index g) (i) : first ix ∅ i = none := by
  apply (first_none ..).mpr
  simp [Hit]

def start (ix : Index g) (r : Residual (system g)) : State ix := r.map fun p =>
  ⟨⟨⟨p.val,∅⟩,∅⟩,by simp,by simp [Coherent,Hit],by
    have eq : read ix ⟨⟨p.val,∅⟩,∅⟩ = p.val := funext fun i => by simp [read,first_empty,Store.read]
    exact eq.symm ▸ p.property⟩

theorem decode_start (ix : Index g) (r : Residual (system g)) : decode (start ix r) = r := by
  cases r with
  | none => rfl
  | some p =>
    apply congrArg some
    apply Subtype.ext
    funext i
    simp [read,first_empty,Store.read]

private theorem coherent_of_witness (ix : Index g) (s : Data g) (w : Name n g.size → Bool)
    (sound : ∀ i b, Hit ix s.active i b → w i = b) : Coherent ix s := by
  intro i b hit
  cases found : first ix s.active i with
  | none => exact ((first_none ..).mp found b hit).elim
  | some e =>
    have eq := (sound i e.2 (first_hit found)).symm.trans (sound i b hit)
    simp [read,found,eq]

def hot? (ix : Index g) : Pin g → Option (Fin n)
  | (.inl v,true) => if ix.heavy.get v then some v else none
  | _ => none

private theorem hot_spec {ix : Index g} {a : Pin g} {v} (h : hot? ix a = some v) :
    a = (.inl v,true) ∧ ix.heavy.get v = true := by
  rcases a with ⟨u|j,b⟩
  · cases b with
    | false => cases h
    | true =>
      by_cases flag : ix.heavy.get u = true
      · have eq : u = v := by simpa [hot?,flag] using h
        subst v; exact ⟨rfl,flag⟩
      · simp [hot?,flag] at h
  · cases b <;> cases h

def edit (ix : Index g) (idx : Incidence g) (s : Data g) (a : Pin g) : Data g :=
  match hot? ix a with
  | some v => {s with active := s.active.insert v}
  | none => {s with raw := patch idx s.raw a}

private theorem edit_registered (ix : Index g) (idx : Incidence g) (c : Cache ix) (a : Pin g) :
    ∀ v ∈ (edit ix idx c.data a).active, ix.heavy.get v = true := by
  unfold edit
  cases eq : hot? ix a with
  | none => exact c.registered
  | some u =>
    intro v h
    rcases Std.TreeSet.mem_insert.mp h with same|old
    · rw [← Std.compare_eq_iff_eq.mp same]; exact (hot_spec eq).2
    · exact c.registered v old

private theorem edit_writes (ix : Index g) (idx : Incidence g) (c : Cache ix) (a : Pin g)
    (allowed : allows (read ix c.data a.1) a.2 = true) :
    Coherent ix (edit ix idx c.data a) ∧ Writes (Forces g a) (read ix c.data) (read ix (edit ix idx c.data a)) := by
  obtain ⟨w,model,atReq⟩ := (complete_iff ..).mpr c.normal _ _ allowed
  have oldHit i b (hit : Hit ix c.data.active i b) : w i = b := by
    simpa [c.coherent i b hit,allows_digit] using model.1 i
  have forced i b (f : Forces g a (i,b)) : w i = b := (consequences g a).sound w model.2 atReq _ f
  unfold edit
  cases high : hot? ix a with
  | some v =>
    obtain ⟨rfl,hot⟩ := hot_spec high
    let out : Data g := {c.data with active := c.data.active.insert v}
    have hits i b := hit_insert ix c.data.active v i b hot
    have consistent : Coherent ix out := coherent_of_witness ix out w (fun i b h =>
      ((hits i b).mp h).elim (oldHit i b) (forced i b))
    refine ⟨consistent,⟨fun i b h => consistent i b ((hits i b).mpr (Or.inr h)),?_⟩⟩
    intro i untouched
    by_cases old : ∃ b, Hit ix c.data.active i b
    · obtain ⟨b,h⟩ := old
      exact (consistent i b ((hits i b).mpr (Or.inl h))).trans (c.coherent i b h).symm
    · rw [read_miss ix out i (fun b h => ((hits i b).mp h).elim (fun k => old ⟨b,k⟩) (fun k => untouched ⟨b,k⟩)),
        read_miss ix c.data i (fun b h => old ⟨b,h⟩)]
  | none =>
    let out : Data g := {c.data with raw := patch idx c.data.raw a}
    have consistent := coherent_of_witness ix out w oldHit
    have writesRaw := patch_with_witness idx c.data.raw a w model.2 atReq
    refine ⟨consistent,⟨?_,?_⟩⟩
    · intro i b h
      by_cases old : ∃ d, Hit ix c.data.active i d
      · obtain ⟨d,hd⟩ := old
        exact (consistent i d hd).trans (congrArg digit ((oldHit i d hd).symm.trans (forced i b h)))
      · rw [read_miss ix out i (fun d hd => old ⟨d,hd⟩)]
        exact writesRaw.set i b h
    · intro i absent
      cases found : first ix c.data.active i with
      | none =>
        have miss := (first_none ..).mp found
        rw [read_miss ix out i miss,read_miss ix c.data i miss]
        exact writesRaw.keep i absent
      | some e => simp [read,found]

private theorem edit_correct (ix : Index g) (idx : Incidence g) (c : Cache ix) (a : Pin g)
    (allowed : allows (read ix c.data a.1) a.2 = true) :
    Coherent ix (edit ix idx c.data a) ∧ Tight (system g) (read ix (edit ix idx c.data a)) ∧
      ∀ w, Models (clauses g) (read ix (edit ix idx c.data a)) w ↔ Models (clauses g) (read ix c.data) w ∧ Holds w a := by
  obtain ⟨coherent,written⟩ := edit_writes ix idx c a allowed
  obtain ⟨valid,same⟩ := condition (consequences g a) written ((complete_iff ..).mpr c.normal) allowed
  exact ⟨coherent,(complete_iff ..).mp valid,same⟩

def push (ix : Index g) (idx : Incidence g) (state : State ix) (a : Pin g) : State ix :=
  match state with
  | none => none
  | some c =>
    let old := read ix c.data a.1
    if h : allows old a.2 then
      if old = digit a.2 then some c
      else some ⟨edit ix idx c.data a,edit_registered ix idx c a,(edit_correct ix idx c a h).1,(edit_correct ix idx c a h).2.1⟩
    else none

theorem push_exact (ix : Index g) (idx : Incidence g) (state : State ix) (a : Pin g) (w : Name n g.size → Bool) :
    Fits _ w (decode (push ix idx state a)) ↔ Fits _ w (decode state) ∧ Holds w a := by
  cases state with
  | none => exact ⟨False.elim,And.left⟩
  | some c =>
    by_cases ok : allows (read ix c.data a.1) a.2 = true
    · by_cases done : read ix c.data a.1 = digit a.2
      · simp only [push,dif_pos ok,if_pos done,decode,Option.map,Fits]
        exact ⟨fun h => ⟨h,by simpa [room,done,allows_digit,Holds] using h.1 a.1⟩,And.left⟩
      · simp only [push,dif_pos ok,if_neg done,decode,Option.map,Fits]
        simpa only [models_iff] using (edit_correct ix idx c a ok).2.2 w
    · simp only [push,dif_neg ok,decode,Option.map,Fits]
      exact ⟨False.elim,fun ⟨h,hit⟩ => ok (hit ▸ h.1 a.1)⟩

/-- Overlapping installed sources agree in every surviving physical model. -/
theorem hits_agree (ix : Index g) (c : Cache ix) (i : Name n g.size) {b d : Bool}
    (firstHit : Hit ix c.data.active i b) (secondHit : Hit ix c.data.active i d) :
    b = d := by
  have same := (c.coherent i b firstHit).symm.trans (c.coherent i d secondHit)
  cases b <;> cases d <;> simp_all [digit]

def observe (r : Prepared g) (ix : Index g) := routeObservation none (push ix r.index) r

def replay (r : Prepared g) (ix : Index g) (atlas : Atlas false) (s : State ix) (xs : List Observation) :=
  xs.foldl (observe r ix atlas) s

theorem replay_exact (r : Prepared g) (ix : Index g) (atlas : Atlas false) (s : State ix)
    (xs : List Observation) (p : LifeProgram g) :
    Fits _ (reading p) (decode (replay r ix atlas s xs)) ↔ Fits _ (reading p) (decode s) ∧ p.Matches xs := by
  induction xs generalizing s with
  | nil => simp [replay,Program.Matches]
  | cons o os ih =>
    change Fits _ _ (decode (replay r ix atlas (observe r ix atlas s o) os)) ↔ _
    rw [ih,show Fits _ _ (decode (observe r ix atlas s o)) ↔ _ from
      routeObservation_exact decode none rfl _ (push_exact ix r.index) r atlas s o p]
    simp only [Program.Matches,List.mem_cons,forall_eq_or_imp,and_assoc]

theorem replay_summary (r : Prepared g) (ix : Index g) (atlas : Atlas false) (s : State ix)
    (xs ys : List Observation) (past : decode s = summary g atlas xs) :
    decode (replay r ix atlas s ys) = summary g atlas (xs ++ ys) := by
  apply residual_ext_programs
  intro p
  rw [replay_exact,past,summary_exact,summary_exact]
  simp [Program.Matches,List.mem_append,or_imp,forall_and]

/-- Count source or row entries inspected in the in-order short-circuit traversal.
    This reference count is kept outside the production decoder. -/
private def visits (test : α → Option β) : List α → Nat
  | [] => 0
  | x::xs => if (test x).isSome then 1 else (visits test xs)+1

private theorem visits_le (test : α → Option β) (xs : List α) : visits test xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a as ih => cases h : test a <;> simp [visits,h] <;> omega

private theorem visits_miss (test : α → Option β) (xs : List α) (miss : xs.findSome? test = none) :
    visits test xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have noneAt := List.findSome?_eq_none_iff.mp miss x List.mem_cons_self
    have tail : xs.findSome? test = none := List.findSome?_eq_none_iff.mpr
      (fun y hy => List.findSome?_eq_none_iff.mp miss y (List.mem_cons_of_mem _ hy))
    simp [visits,noneAt,ih tail]

def probes (ix : Index g) (s : Data g) (i : Name n g.size) :=
  let r := row ix i
  if r.size ≤ s.active.size then visits (fromRow s.active) r.toList
  else visits (fromSource r) s.active.toList

theorem probes_le (ix : Index g) (s : Data g) (i) :
    probes ix s i ≤ min (row ix i).size s.active.size := by
  simp only [probes]
  split <;> rename_i h
  · rw [Nat.min_eq_left h]; simpa using visits_le (fromRow s.active) (row ix i).toList
  · rw [Nat.min_eq_right (by omega)]; simpa using visits_le (fromSource (row ix i)) s.active.toList

theorem probes_on_miss (ix : Index g) (s : Data g) (i) (miss : first ix s.active i = none) :
    probes ix s i = min (row ix i).size s.active.size := by
  by_cases h : (row ix i).size ≤ s.active.size
  · simp only [first,if_pos h,search_spec] at miss
    simp [probes,h,Nat.min_eq_left h,visits_miss _ _ miss]
  · simp only [first,if_neg h,search_spec] at miss
    simp [probes,h,Nat.min_eq_right (by omega : s.active.size ≤ (row ix i).size),visits_miss _ _ miss]

theorem active_budget (idx : Incidence g) (cutoff : Nat) (c : Cache (buildIndex idx cutoff)) :
    c.data.active.size * (cutoff+1) ≤ 2*g.size := by
  rw [← Std.TreeSet.length_toList]
  apply degree_budget
  · exact (Std.TreeSet.distinct_toList (t := c.data.active)).imp (fun h eq => h (Std.compare_eq_iff_eq.mpr eq))
  · exact fun v h => (heavy_iff idx cutoff v).mp (c.registered v (Std.TreeSet.mem_toList.mp h))

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.ReverseIndex

import CVLab.DelayedBlockLifeHistory
import CVLab.NamedLiteralClosure
import Std.Data.TreeMap.Lemmas

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.Incremental

open NamedDownwardFactors
open NamedLiteralClosure
open LifeIndependent (Edges LifeProgram)

variable {n : Nat} {g : Edges n}

abbrev Pin (g : Edges n) := Literal (Name n g.size)

/-- Low is the outgoing end, high is the incoming end. -/
def endpoint (g : Edges n) (j : Fin g.size) (high : Bool) : Fin n :=
  if high then g[j.val].2 else g[j.val].1

inductive Arrow (g : Edges n) : Pin g → Pin g → Prop
  | side (j : Fin g.size) (d : Bool) :
      Arrow g (.inl (endpoint g j d),true) (.inr j,d)
  | block (j : Fin g.size) (d : Bool) :
      Arrow g (.inr j,d) (.inl (endpoint g j (!d)),false)

def clauses (g : Edges n) : Rules (Name n g.size) where
  implies := Arrow g
  contrapose := fun h => by
    cases h with
    | side j d => simpa [NamedLiteralClosure.flip] using Arrow.block (g := g) j (!d)
    | block j d => exact Arrow.side j (!d)

private theorem local_arrows (x y z : Bool) :
    sideRule x y z = true ↔
      (∀ d : Bool, (if d then y else x) = true → z = d) ∧
        (∀ d : Bool, z = d → (if !d then y else x) = false) := by decide +revert

theorem legal_iff (g : Edges n) (w : Name n g.size → Bool) :
    NamedLiteralClosure.Legal (clauses g) w ↔ ∀ j : Fin g.size,
      sideRule (w (.inl g[j.val].1)) (w (.inl g[j.val].2)) (w (.inr j)) = true := by
  have atEnd (j : Fin g.size) (d : Bool) :
      w (.inl (endpoint g j d)) = (if d then w (.inl g[j.val].2) else w (.inl g[j.val].1)) := by cases d <;> rfl
  constructor
  · intro valid j
    apply (local_arrows ..).mpr
    constructor
    · intro d h
      exact valid _ _ (.side j d) ((atEnd j d).trans h)
    · intro d h
      exact (atEnd j (!d)).symm.trans (valid _ _ (.block j d) h)
  · intro h a b edge hit
    cases edge with
    | side j d => exact ((local_arrows ..).mp (h j)).1 d ((atEnd j d).symm.trans hit)
    | block j d => exact (atEnd j (!d)).trans (((local_arrows ..).mp (h j)).2 d hit)

theorem models_iff (g : Edges n) (p : Word n g.size) (w : Name n g.size → Bool) :
    Models (clauses g) p w ↔ Accepts (system g) (room p) w := and_congr Iff.rfl (legal_iff ..)

theorem complete_iff (g : Edges n) (p : Word n g.size) : Complete (clauses g) p ↔ Tight (system g) p := by
  rw [tight_exact]
  exact forall_congr' fun i => forall_congr' fun b => imp_congr_right fun _ =>
    exists_congr fun w => and_congr (models_iff g p w) Iff.rfl

/-- All directed implication paths have length at most two. A selected
    vertex fixes its incident sides and excludes the opposite vertices. -/
inductive Forces (g : Edges n) : Pin g → Pin g → Prop
  | own (a) : Forces g a a
  | step {a b} (h : Arrow g a b) : Forces g a b
  | neighbor (j : Fin g.size) (d : Bool) :
      Forces g (.inl (endpoint g j d),true) (.inl (endpoint g j (!d)),false)

private theorem no_off {a b : Pin g} (link : Arrow g a b) (v : Fin n) (eq : a = (.inl v,false)) : False := by
  cases link <;> simp at eq

theorem consequences (g : Edges n) (a : Pin g) : Consequences (clauses g) a (Forces g a) where
  own := .own _
  closed := fun f link => by
    cases f with
    | own => exact .step link
    | step h =>
      cases h with
      | side j d => cases link; exact .neighbor j d
      | block j d => exact (no_off link _ rfl).elim
    | neighbor j d => exact (no_off link _ rfl).elim
  sound := fun w legal hit l f => by
    cases f with
    | own => exact hit
    | step h => exact legal _ _ h hit
    | neighbor j d => exact legal _ _ (.block j d) (legal _ _ (.side j d) hit)

abbrev Port (g : Edges n) := Fin g.size × Bool
private abbrev Buckets (g : Edges n) := Vector (List (Port g)) n

private def ports (g : Edges n) : List (Port g) :=
  (List.finRange g.size).flatMap fun j => [(j,false),(j,true)]

private theorem mem_ports (p : Port g) : p ∈ ports g := by
  rcases p with ⟨j,d⟩
  exact List.mem_flatMap.mpr ⟨j,mem_finRange j,by cases d <;> simp⟩

private def consPort (g : Edges n) (rows : Buckets g) (p : Port g) : Buckets g :=
  let v := endpoint g p.1 p.2
  rows.set v.val (p :: rows.get v) v.isLt

private theorem cons_get (g : Edges n) (rows : Buckets g) (p : Port g) (v : Fin n) :
    (consPort g rows p).get v = (if endpoint g p.1 p.2 = v then p :: rows.get v else rows.get v) := by
  by_cases same : endpoint g p.1 p.2 = v
  · simp [consPort,same,Vector.get]
  · rw [if_neg same]
    exact Vector.getElem_set_ne (endpoint g p.1 p.2).isLt v.isLt (fun eq => same (Fin.ext eq))

private theorem fold_row (g : Edges n) (ps : List (Port g)) (rows : Buckets g) (v : Fin n) :
    (ps.foldl (consPort g) rows).get v = (ps.filter (fun p => endpoint g p.1 p.2 == v)).reverse ++ rows.get v := by
  induction ps generalizing rows with
  | nil => simp
  | cons p ps ih =>
    by_cases same : endpoint g p.1 p.2 = v <;> simp [ih,cons_get,same,List.filter_cons]

/-- The graph and both orientations of each edge are indexed once. -/
structure Incidence (g : Edges n) where
  rows : Buckets g
  row_spec : ∀ v, rows.get v = ((ports g).filter fun p => endpoint g p.1 p.2 == v).reverse

def prepare (g : Edges n) : Incidence g :=
  ⟨(ports g).foldl (consPort g) (Vector.replicate n []),fun v => by
    rw [fold_row,show (Vector.replicate n ([] : List (Port g))).get v = [] from Vector.getElem_replicate v.isLt]
    simp⟩

theorem Incidence.contains_iff (idx : Incidence g) (v : Fin n) (p : Port g) :
    p ∈ idx.rows.get v ↔ endpoint g p.1 p.2 = v := by
  simp [idx.row_spec,List.mem_filter,mem_ports]

private theorem bump_sum (vs : List (Fin n)) (unique : vs.Nodup) (x : Fin n) (f : Fin n → Nat) :
    (vs.map (fun v => (if x = v then 1 else 0) + f v)).sum =
      (if x ∈ vs then 1 else 0) + (vs.map f).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    simp only [List.map_cons,List.sum_cons,ih rest,List.mem_cons]
    by_cases eq : x = v <;> by_cases member : x ∈ vs <;> simp_all <;> omega

private theorem count_ports (ps : List (Port g)) (vs : List (Fin n)) (unique : vs.Nodup) :
    (vs.map (fun v => (ps.filter fun p => endpoint g p.1 p.2 == v).length)).sum ≤ ps.length := by
  induction ps with
  | nil =>
    clear unique
    simp
    induction vs <;> simp_all
  | cons p ps ih =>
    let x := endpoint g p.1 p.2
    let f v := (ps.filter fun q => endpoint g q.1 q.2 == v).length
    have inc (v : Fin n) :
        ((p::ps).filter fun q => endpoint g q.1 q.2 == v).length = (if x = v then 1 else 0) + f v := by
      by_cases eq : x = v <;> simp_all [List.filter_cons,x,f,Nat.add_comm]
    simp only [inc]
    rw [bump_sum vs unique x f]
    change (if x ∈ vs then 1 else 0) + (vs.map f).sum ≤ ps.length+1
    change (vs.map f).sum ≤ ps.length at ih
    split <;> omega

/-- Positive pins with more than D incidences have disjoint oriented ports.
    The bound also applies to any distinct sublist selected by a history. -/
theorem degree_budget (idx : Incidence g) (vs : List (Fin n)) (cutoff : Nat)
    (unique : vs.Nodup) (heavy : ∀ v ∈ vs, cutoff < (idx.rows.get v).length) :
    vs.length * (cutoff+1) ≤ 2*g.size := by
  have lower (us : List (Fin n)) (h : ∀ v ∈ us, cutoff < (idx.rows.get v).length) :
      us.length * (cutoff+1) ≤ (us.map (fun v => (idx.rows.get v).length)).sum := by
    induction us with
    | nil => simp
    | cons v us ih =>
      have head := h v List.mem_cons_self
      have tail := ih (fun w mem => h w (List.mem_cons_of_mem _ mem))
      simp only [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
      omega
  have bound := lower vs heavy
  simp only [idx.row_spec,List.length_reverse] at bound
  have size (js : List (Fin g.size)) : (js.flatMap (fun j => [(j,false),(j,true)])).length = 2*js.length := by
    induction js with
    | nil => rfl
    | cons j js ih => simp [List.flatMap_cons,ih,Nat.mul_add]
  have last := count_ports (ports g) vs unique
  have total : (ports g).length = 2*g.size := by simp [ports,size]
  exact total ▸ Nat.le_trans bound last

private def incidentWrites (g : Edges n) (p : Port g) : List (Pin g) :=
  [(.inr p.1,p.2),(.inl (endpoint g p.1 (!p.2)),false)]

def writes (idx : Incidence g) : Pin g → List (Pin g)
  | (.inl v,false) => [(.inl v,false)]
  | (.inl v,true) => (.inl v,true) :: (idx.rows.get v).flatMap (incidentWrites g)
  | (.inr j,d) => [(.inr j,d),(.inl (endpoint g j (!d)),false)]

theorem writes_exact (idx : Incidence g) (a l : Pin g) : l ∈ writes idx a ↔ Forces g a l := by
  constructor
  · rcases a with ⟨v|j,b⟩
    · cases b with
      | false => intro h; obtain rfl := List.mem_singleton.mp h; exact .own _
      | true =>
        intro member
        rcases List.mem_cons.mp member with rfl|rest
        · exact .own _
        obtain ⟨⟨j,d⟩,belongs,pair⟩ := List.mem_flatMap.mp rest
        have same := (idx.contains_iff v _).mp belongs
        subst v
        rcases List.mem_cons.mp pair with rfl|other
        · exact .step (.side j d)
        · obtain rfl := List.mem_singleton.mp other
          exact .neighbor j d
    · intro member
      rcases List.mem_cons.mp member with rfl|other
      · exact .own _
      · obtain rfl := List.mem_singleton.mp other
        exact .step (.block _ _)
  · intro h
    cases h with
    | own a => rcases a with ⟨v|j,b⟩ <;> cases b <;> simp [writes]
    | step h =>
      cases h with
      | side j d =>
        apply List.mem_cons_of_mem
        exact List.mem_flatMap.mpr ⟨(j,d),(idx.contains_iff _ _).mpr rfl,by simp [incidentWrites]⟩
      | block j d => simp [writes]
    | neighbor j d =>
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨(j,d),(idx.contains_iff _ _).mpr rfl,by simp [incidentWrites]⟩

theorem writes_vertex_on (idx : Incidence g) (v : Fin n) :
    (writes idx (.inl v,true)).length = 1 + 2*(idx.rows.get v).length := by
  have size (ps : List (Port g)) : (ps.flatMap (incidentWrites g)).length = 2*ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [incidentWrites,List.flatMap_cons,ih,Nat.mul_add]
  simp only [writes,List.length_cons,size,Nat.add_comm]

/-- The previous versions share the unchanged subtrees and the base readings. -/
structure Store (g : Edges n) where
  base : Word n g.size
  pins : Std.TreeMap Nat Bool := ∅

private def key : Name n m → Nat := Sum.elim Fin.val (fun j => n+j.val)

private theorem key_eq {i j : Name n m} : key i = key j ↔ i = j := by
  cases i <;> cases j <;> simp [key,Fin.ext_iff] <;> omega

def Store.read (s : Store g) (i : Name n g.size) : Fin 3 :=
  match s.pins[key i]? with
  | some b => digit b
  | none => s.base i

def Store.put (s : Store g) (p : Pin g) : Store g :=
  {s with pins := s.pins.insert (key p.1) p.2}

theorem read_put (s : Store g) (a : Pin g) (i : Name n g.size) :
    (s.put a).read i = if a.1 = i then digit a.2 else s.read i := by
  by_cases eq : a.1 = i <;> simp [Store.put,Store.read,Std.TreeMap.getElem?_insert,Std.compare_eq_iff_eq,key_eq,eq]

private theorem fold_keep (s : Store g) (ps : List (Pin g)) (i : Name n g.size)
    (absent : ∀ p ∈ ps, p.1 ≠ i) : (ps.foldl Store.put s).read i = s.read i := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons,ih _ (fun a h => absent a (List.mem_cons_of_mem _ h)),read_put,if_neg (absent p List.mem_cons_self)]

private theorem fold_set (s : Store g) (ps : List (Pin g)) (w : Name n g.size → Bool)
    (allHit : ∀ p ∈ ps, Holds w p) (p : Pin g) (hit : p ∈ ps) :
    (ps.foldl Store.put s).read p.1 = digit p.2 := by
  induction ps generalizing s with
  | nil => cases hit
  | cons a ps ih =>
    rw [List.foldl_cons]
    by_cases later : p ∈ ps
    · exact ih _ (fun l h => allHit l (List.mem_cons_of_mem _ h)) later
    · have same := (List.mem_cons.mp hit).resolve_right later
      subst a
      have absent (l : Pin g) (h : l ∈ ps) : l.1 ≠ p.1 := by
        intro eq
        have b : l.2 = p.2 := (allHit l (List.mem_cons_of_mem _ h)).symm.trans
          ((congrArg w eq).trans (allHit p List.mem_cons_self))
        exact later (Prod.ext eq b ▸ h)
      rw [fold_keep _ _ _ absent,read_put,if_pos rfl]

def patch (idx : Incidence g) (s : Store g) (req : Pin g) :=
  (writes idx req).foldl Store.put s

/-- The raw storage need not be normalized when a jointly admissible
    request supplies consistent bits for all entries in its write list. -/
theorem patch_with_witness (idx : Incidence g) (s : Store g) (req : Pin g) (w : Name n g.size → Bool)
    (legal : NamedLiteralClosure.Legal (clauses g) w) (hit : Holds w req) :
    Writes (Forces g req) s.read (patch idx s req).read := by
  have facts := consequences g req
  constructor
  · intro i b h
    exact fold_set _ _ w (fun l seen => facts.sound w legal hit l ((writes_exact ..).mp seen)) (i,b) ((writes_exact ..).mpr h)
  · intro i absent
    apply fold_keep
    rintro ⟨j,b⟩ h rfl
    exact absent ⟨_,(writes_exact ..).mp h⟩

private theorem patch_writes (idx : Incidence g) (s : Store g) (req : Pin g)
    (normal : Tight (system g) s.read) (allowed : allows (s.read req.1) req.2 = true) :
    Writes (Forces g req) s.read (patch idx s req).read := by
  obtain ⟨w,ok,hit⟩ := (complete_iff ..).mpr normal _ _ allowed
  exact patch_with_witness idx s req w ok.2 hit

theorem patch_correct (idx : Incidence g) (s : Store g) (req : Pin g)
    (normal : Tight (system g) s.read) (allowed : allows (s.read req.1) req.2 = true) :
    Tight (system g) (patch idx s req).read ∧
      ∀ w, Models (clauses g) (patch idx s req).read w ↔ Models (clauses g) s.read w ∧ Holds w req := by
  have prior := (complete_iff g _).mpr normal
  have facts := consequences g req
  have edits := patch_writes idx s req normal allowed
  obtain ⟨valid,equiv⟩ := condition facts edits prior allowed
  exact ⟨(complete_iff ..).mp valid,equiv⟩

structure Cache (g : Edges n) where
  data : Store g
  normal : Tight (system g) data.read

abbrev State (g : Edges n) := Option (Cache g)

def decode (state : State g) : Residual (system g) := state.map fun c => ⟨c.data.read,c.normal⟩

def start (r : Residual (system g)) : State g := r.map fun p =>
  ⟨⟨p.val,∅⟩,by simpa [Store.read] using p.property⟩

theorem decode_start (r : Residual (system g)) : decode (start r) = r := by
  cases r with
  | none => rfl
  | some p =>
    apply congrArg some
    apply Subtype.ext
    funext i
    simp [Store.read]

/-- Test the cached digit before producing the implication closure. A repeated
    pin shares the entire old map, and a contradiction fails immediately. -/
def step (idx : Incidence g) (state : State g) (req : Pin g) : State g :=
  match state with
  | none => none
  | some c =>
    let old := c.data.read req.1
    if h : allows old req.2 then
      if old = digit req.2 then some c
      else some ⟨patch idx c.data req,(patch_correct idx c.data req c.normal h).1⟩
    else none

theorem step_exact (idx : Incidence g) (state : State g) (req : Pin g) (w : Name n g.size → Bool) :
    Fits _ w (decode (step idx state req)) ↔ Fits _ w (decode state) ∧ Holds w req := by
  cases state with
  | none => exact ⟨False.elim,And.left⟩
  | some c =>
    by_cases ok : allows (c.data.read req.1) req.2 = true
    · by_cases done : c.data.read req.1 = digit req.2
      · simp only [step,dif_pos ok,if_pos done,decode,Option.map,Fits]
        exact ⟨fun h => ⟨h,by simpa [room,done,allows_digit,Holds] using h.1 req.1⟩,And.left⟩
      · simp only [step,dif_pos ok,if_neg done,decode,Option.map,Fits]
        simpa only [models_iff] using (patch_correct idx c.data req c.normal ok).2 w
    · simp only [step,dif_neg ok,decode,Option.map,Fits]
      exact ⟨False.elim,fun ⟨h,hit⟩ => ok (hit ▸ h.1 req.1)⟩

private theorem singleton_digit (x : Fin 3) (b : Bool) :
    (∀ a, allows x a = true → a = b) → x = digit b := by decide +revert

/-- Even when the cached request already holds, every consequence was fixed.
    All writes use one compatible witness, including with repeated incidences. -/
theorem step_writes (idx : Incidence g) (c : Cache g) (req : Pin g)
    (allowed : allows (c.data.read req.1) req.2 = true) :
    ∃ out, step idx (some c) req = some out ∧ Writes (Forces g req) c.data.read out.data.read := by
  by_cases done : c.data.read req.1 = digit req.2
  · refine ⟨c,by simp [step,done,allows_digit],⟨?_,fun _ _ => rfl⟩⟩
    intro i b forced
    apply singleton_digit
    intro a yes
    obtain ⟨w,ok,hit⟩ := (complete_iff ..).mpr c.normal i a yes
    have atReq : Holds w req := by simpa [done,allows_digit,Holds] using ok.1 req.1
    exact hit.symm.trans ((consequences g req).sound w ok.2 atReq _ forced)
  · exact ⟨⟨_,(patch_correct idx c.data req c.normal allowed).1⟩,by simp [step,allowed,done],patch_writes idx c.data req c.normal allowed⟩

/-- This is a criterion for a changed answer, not just a list of possible writes. -/
theorem changed_iff (idx : Incidence g) (c out : Cache g) (req : Pin g)
    (success : step idx (some c) req = some out) (i : Name n g.size) :
    out.data.read i ≠ c.data.read i ↔ Touched (Forces g req) i ∧ c.data.read i = 0 := by
  have allowed : allows (c.data.read req.1) req.2 = true := by
    apply Classical.byContradiction
    intro no
    simp [step,no] at success
  obtain ⟨other,found,edits⟩ := step_writes idx c req allowed
  obtain rfl := Option.some.inj (found.symm.trans success)
  by_cases t : Touched (Forces g req) i
  · obtain ⟨b,forced⟩ := t
    rw [edits.set i b forced,and_iff_right (show Touched (Forces g req) i from ⟨b,forced⟩)]
    obtain ⟨w,ok,hit⟩ := (complete_iff ..).mpr c.normal _ _ allowed
    have agree : w i = b := (consequences g req).sound w ok.2 hit _ forced
    have lemma_ (x : Fin 3) (v : Bool) : allows x v = true → (digit v ≠ x ↔ x = 0) := by decide +revert
    exact lemma_ _ b (agree ▸ ok.1 i)
  · simp [edits.keep i t,t]

/-- Share both the incidence index and the physical layout across all branches. -/
structure Prepared (g : Edges n) where
  index : Incidence g
  layout : Problem (n+g.size)
  layout_eq : layout = LifeIndependent.embed g

def build (g : Edges n) : Prepared g := ⟨prepare g,LifeIndependent.embed g,rfl⟩

private def splitName (i : Fin (n+m)) : Name n m := Fin.addCases Sum.inl Sum.inr i

private theorem flat_split (i : Fin (n+m)) : flat (splitName i) = i := by
  cases i using Fin.addCases <;> simp [flat,splitName]

def ExactPush (push : State g → Pin g → State g) : Prop :=
  ∀ state req w, Fits _ w (decode (push state req)) ↔ Fits _ w (decode state) ∧ Holds w req

private def restrictName (dead : σ) (push : σ → Pin g → σ) (state : σ) (i : Name n g.size)
    (lo hi : Bool) : σ :=
  match lo,hi with
  | true,true => state
  | false,false => dead
  | true,false => push state (i,false)
  | false,true => push state (i,true)

private theorem restrict_exact (view : σ → Residual (system g)) (dead : σ)
    (failed : view dead = none) (push : σ → Pin g → σ) (correct : ∀ s a w, Fits _ w (view (push s a)) ↔ Fits _ w (view s) ∧ Holds w a) (state : σ) (i : Name n g.size)
    (lo hi : Bool) (w : Name n g.size → Bool) :
    Fits _ w (view (restrictName dead push state i lo hi)) ↔ Fits _ w (view state) ∧ (if w i then hi else lo) = true := by
  cases lo <;> cases hi <;> cases h : w i <;> simp [restrictName,correct,Holds,h,failed] <;> simp [Fits]

def routeObservation (dead : σ) (push : σ → Pin g → σ) (r : Prepared g) (atlas : Atlas false) (state : σ) (o : Observation) : σ :=
  match o.effect atlas r.layout with
  | .inl accepted => if accepted then state else dead
  | .inr (j,mask) =>
    let i := splitName j
    restrictName dead push state i (mask.allows (glyph i false)) (mask.allows (glyph i true))

theorem routeObservation_exact (view : σ → Residual (system g)) (dead : σ)
    (failed : view dead = none) (push : σ → Pin g → σ) (correct : ∀ s a w, Fits _ w (view (push s a)) ↔ Fits _ w (view s) ∧ Holds w a) (r : Prepared g) (atlas : Atlas false) (state : σ)
    (o : Observation) (p : LifeProgram g) :
    Fits _ (reading p) (view (routeObservation dead push r atlas state o)) ↔
      Fits _ (reading p) (view state) ∧ evolve (rule false) o.time p.decode o.site = o.value := by
  have physical : (o.effect atlas r.layout).Holds p.values.get ↔
      evolve (rule false) o.time p.decode o.site = o.value := by
    rw [r.layout_eq,Program.decode,evolve_forecast false p.glyphs p.legal]
    exact o.effect_exact atlas _ _
  rw [← physical]
  unfold routeObservation
  cases e : o.effect atlas r.layout with
  | inl accepted => cases accepted <;> simp [Effect.Holds,failed,Fits]
  | inr pair =>
    obtain ⟨j,mask⟩ := pair
    rw [restrict_exact view dead failed push correct]
    apply and_congr_right
    intro _
    have same := glyph_reading p (splitName j)
    rw [flat_split] at same
    change _ ↔ mask.allows (p.values.get j) = true
    rw [← same]
    cases reading p (splitName j) <;> rfl

abbrev observeUsing (push : State g → Pin g → State g) := routeObservation none push

theorem observeUsing_exact (push : State g → Pin g → State g) (exactPush : ExactPush push) (r : Prepared g)
    (atlas : Atlas false) (state : State g) (o : Observation) (p : LifeProgram g) :
    Fits _ (reading p) (decode (observeUsing push r atlas state o)) ↔
      Fits _ (reading p) (decode state) ∧ evolve (rule false) o.time p.decode o.site = o.value :=
  routeObservation_exact decode none rfl push exactPush r atlas state o p

/-- A suffix can start at any cached version. -/
def replayUsing (push : State g → Pin g → State g) (r : Prepared g) (atlas : Atlas false) (state : State g) (xs : List Observation) : State g :=
  xs.foldl (observeUsing push r atlas) state

theorem replayUsing_exact (push : State g → Pin g → State g) (exactPush : ExactPush push) (r : Prepared g) (atlas : Atlas false) (state : State g)
    (xs : List Observation) (p : LifeProgram g) :
    Fits _ (reading p) (decode (replayUsing push r atlas state xs)) ↔ Fits _ (reading p) (decode state) ∧ p.Matches xs := by
  induction xs generalizing state with
  | nil => simp [replayUsing,Program.Matches]
  | cons o os ih =>
    change Fits _ _ (decode (replayUsing push r atlas (observeUsing push r atlas state o) os)) ↔ _
    rw [ih,observeUsing_exact push exactPush]
    simp only [Program.Matches,List.mem_cons,forall_eq_or_imp,and_assoc]

abbrev observe (r : Prepared g) := observeUsing (step r.index) r
abbrev replay (r : Prepared g) := replayUsing (step r.index) r

theorem replay_summary (r : Prepared g) (atlas : Atlas false)
    (state : State g) (xs ys : List Observation) (past : decode state = summary g atlas xs) :
    decode (replay r atlas state ys) = summary g atlas (xs ++ ys) := by
  apply residual_ext_programs
  intro p
  rw [replayUsing_exact _ (step_exact _),past,summary_exact,summary_exact]
  simp [Program.Matches,List.mem_append,or_imp,forall_and]

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.Incremental

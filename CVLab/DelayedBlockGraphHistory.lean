import CVLab.DelayedBlockHistoryResidual

namespace CVLab.DelayedBlocks.Dense.Named.HistoryResidual

open IndependentEncoding

private def on (a : Fin 3) := a.val == 2
private def off (a : Fin 3) := a.val == 1

def edgeTest (loop : Bool) (s t : Fin 3) : Bool :=
  if loop then off s else (!on s || off t) && (!on t || off s)

/-- A loop forces its vertex off. Across other edges an on digit forces its neighbor off. -/
def canonicalEdge (word : Partial n) (e : Fin n × Fin n) :=
  edgeTest (e.1 == e.2) (word e.1) (word e.2)

def Canonical (graph : List (Fin n × Fin n)) (word : Partial n) : Prop :=
  ∀ e ∈ graph, canonicalEdge word e = true

def Model (graph : List (Fin n × Fin n)) (word : Partial n) (bits : Fin n → Bool) : Prop :=
  Independent graph bits ∧ ∀ j, allows (word j) (bits j) = true

private theorem forced_value (s : Fin 3) : allows s (on s) = true := by decide +revert

private theorem loop_value (s : Fin 3) (b : Bool) (p : off s = true) (h : allows s b = true) : b = false := by
  decide +revert

private theorem edge_on (a b : Fin 3) (v : Bool) (good : (!on a || off b) && (!on b || off a))
    (permit : allows a v = true) : (v && on b) = false := by decide +revert

private theorem edge_on_right (a b : Fin 3) (v : Bool) (good : (!on a || off b) && (!on b || off a))
    (permit : allows b v = true) : (on a && v) = false := by decide +revert

theorem realizes_bit (graph : List (Fin n × Fin n)) (word : Partial n) (normal : Canonical graph word)
    (i : Fin n) (b : Bool) : (∃ bits, Model graph word bits ∧ bits i = b) ↔ allows (word i) b = true := by
  constructor
  · rintro ⟨bits,⟨_,permits⟩,hit⟩
    simpa [hit] using permits i
  · intro allowed
    let bits (j : Fin n) := if j = i then b else on (word j)
    have permits (j : Fin n) : allows (word j) (bits j) = true := by
      by_cases eq : j = i
      · subst j; simpa [bits] using allowed
      · simpa [bits,eq] using forced_value (word j)
    refine ⟨bits,⟨?_,permits⟩,by simp [bits]⟩
    rintro ⟨u,v⟩ mem
    have edge := normal (u,v) mem
    by_cases same : u = v
    · subst v
      have fixed : off (word u) = true := by simpa [canonicalEdge,edgeTest] using edge
      have dead := loop_value (word u) _ fixed (permits u)
      simp [dead]
    · have good : (!on (word u) || off (word v)) && (!on (word v) || off (word u)) := by
        simpa [canonicalEdge,edgeTest,same] using edge
      by_cases selected : u = i
      · have away : v ≠ i := fun h => same (selected.trans h.symm)
        change (bits u && bits v) = false
        rw [show bits v = on (word v) from if_neg away]
        exact edge_on _ _ _ good (permits _)
      · change (bits u && bits v) = false
        rw [show bits u = on (word u) from if_neg selected]
        exact edge_on_right _ _ _ good (permits _)

private theorem must_on (s : Fin 3) (v : Bool) (accepted : allows s v = true) (required : on s = true) :
    v = true := by decide +revert

private theorem hereditary (graph : List (Fin n × Fin n)) (small large : Fin n → Bool)
    (valid : Independent graph large) (sub : ∀ i, small i = true → large i = true) : Independent graph small := by
  rintro ⟨u,v⟩ mem
  have ok := valid (u,v) mem
  change (large u && large v) = false at ok
  change (small u && small v) = false
  cases left : small u <;> cases right : small v <;> try rfl
  simp [sub u left,sub v right] at ok

private def leastAt (word : Partial n) (i : Fin n) (b : Bool) (j : Fin n) :=
  if j = i then b else on (word j)

/-- Feasibility of a single bit in the presence of arbitrary ternary unary constraints.
    One candidate assignment and one pass over the input edges suffice. -/
def possibleAt (graph : List (Fin n × Fin n)) (word : Partial n) (i : Fin n) (b : Bool) :=
  allows (word i) b && Independent.check graph (leastAt word i b)

theorem possibleAt_exact (graph : List (Fin n × Fin n)) (word : Partial n) (i : Fin n) (b : Bool) :
    possibleAt graph word i b = true ↔ ∃ bits, Model graph word bits ∧ bits i = b := by
  rw [possibleAt,Bool.and_eq_true,Independent.check_exact]
  constructor
  · rintro ⟨yes,indep⟩
    refine ⟨leastAt word i b,⟨indep,fun j => ?_⟩,by simp [leastAt]⟩
    by_cases eq : j = i
    · subst j; simpa [leastAt] using yes
    · simpa [leastAt,eq] using forced_value (word j)
  · rintro ⟨bits,⟨indep,ok⟩,hit⟩
    refine ⟨by simpa [hit] using ok i,hereditary _ _ _ indep (fun j enabled => ?_)⟩
    by_cases eq : j = i
    · subst j; rw [hit]; simpa [leastAt] using enabled
    · exact must_on (word j) _ (ok j) (by simpa [leastAt,eq] using enabled)

private def synth (zero one : Bool) : Fin 3 := if zero then (if one then 0 else 1) else 2

private theorem synth_exact (a b v : Bool) (real : a || b) :
    allows (synth a b) v = (if v then b else a) := by decide +revert

def normalWord (graph : List (Fin n × Fin n)) (word : Partial n) : Partial n :=
  fun i => synth (possibleAt graph word i false) (possibleAt graph word i true)

theorem normalWord_exact (graph : List (Fin n × Fin n)) (word : Partial n) (someModel : ∃ bits, Model graph word bits)
    (i : Fin n) (v : Bool) : allows (normalWord graph word i) v = true ↔ ∃ bits, Model graph word bits ∧ bits i = v := by
  obtain ⟨one,h⟩ := someModel
  have realizable := (possibleAt_exact graph word i (one i)).mpr ⟨one,h,rfl⟩
  have nonempty : possibleAt graph word i false || possibleAt graph word i true := by
    cases hv : one i <;> simp_all
  unfold normalWord
  rw [synth_exact _ _ v nonempty]
  cases v <;> exact possibleAt_exact graph word i _

theorem normalWord_models (graph : List (Fin n × Fin n)) (word : Partial n) (present : ∃ bits, Model graph word bits)
    (bits : Fin n → Bool) : Model graph (normalWord graph word) bits ↔ Model graph word bits := by
  constructor
  · rintro ⟨ok,permits⟩
    refine ⟨ok,fun j => ?_⟩
    obtain ⟨other,valid,hit⟩ := (normalWord_exact graph word present j (bits j)).mp (permits j)
    simpa [hit] using valid.2 j
  · intro model
    exact ⟨model.1,fun i => (normalWord_exact graph word present i (bits i)).mpr ⟨bits,model,rfl⟩⟩

private theorem off_iff (a : Fin 3) : off a = true ↔ allows a true ≠ true := by decide +revert

theorem normalWord_canonical (graph : List (Fin n × Fin n)) (word : Partial n) (present : ∃ bits, Model graph word bits) :
    Canonical graph (normalWord graph word) := by
  let canon := normalWord graph word
  have forced (u : Fin n) (yes : on (canon u) = true) (bits : Fin n → Bool) (model : Model graph word bits) :
      bits u = true := must_on (canon u) (bits u) (((normalWord_models graph word present bits).mpr model).2 u) yes
  rintro ⟨u,v⟩ listed
  have impossible (bits : Fin n → Bool) (model : Model graph word bits) (xu : bits u = true) (xv : bits v = true) : False := by
    have bad := model.1 (u,v) listed
    change (bits u && bits v) = false at bad
    simp [xu,xv] at bad
  have zero (i : Fin n) (excludes : ∀ bits, Model graph word bits → bits i = true → False) : off (canon i) = true := by
    apply (off_iff _).mpr
    intro possible
    obtain ⟨bits,ok,hit⟩ := (normalWord_exact graph word present i true).mp possible
    exact excludes bits ok hit
  by_cases same : u = v
  · subst v
    simpa [canonicalEdge,edgeTest,canon] using zero u (fun bits ok hit => impossible bits ok hit hit)
  · have toRight (h : on (canon u) = true) := zero v (fun bits ok hit => impossible bits ok (forced u h bits ok) hit)
    have toLeft (h : on (canon v) = true) := zero u (fun bits ok hit => impossible bits ok hit (forced v h bits ok))
    change edgeTest (u == v) (canon u) (canon v) = true
    have ne : (u == v) = false := decide_eq_false same
    simp only [edgeTest,ne,Bool.false_eq_true,if_false]
    cases a : on (canon u) <;> cases b : on (canon v) <;> simp_all

private theorem same_digit (a b : Fin 3) : (∀ v, allows a v = true ↔ allows b v = true) → a = b := by
  decide +revert

theorem normalWord_fixed (graph : List (Fin n × Fin n)) (word : Partial n) (normal : Canonical graph word)
    (present : ∃ bits, Model graph word bits) : normalWord graph word = word := by
  funext i
  exact same_digit _ _ (fun b => (normalWord_exact graph word present i b).trans (realizes_bit graph word normal i b))

private def blocksFlip (word : Partial n) (i : Fin n) (edge : Fin n × Fin n) : Bool :=
  let (u,v) := edge
  ((u == i) && ((v == i) || on (word v))) || ((v == i) && on (word u))

theorem single_flip (graph : List (Fin n × Fin n)) (word : Partial n) (i : Fin n)
    (base : Independent graph (fun j => on (word j))) :
    Independent.check graph (leastAt word i true) = !(graph.any (blocksFlip word i)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Independent.check_exact]
  have edgeRule (e : Fin n × Fin n) (member : e ∈ graph) :
      (leastAt word i true e.1 && leastAt word i true e.2) = false ↔ blocksFlip word i e = false := by
    obtain ⟨u,v⟩ := e
    have safe := base (u,v) member
    change (on (word u) && on (word v)) = false at safe
    by_cases a : u = i <;> by_cases b : v = i <;> simp_all [leastAt,blocksFlip]
  simpa only [Independent,Bool.not_eq_true',List.any_eq_false,Bool.not_eq_true] using
    (show (∀ a ∈ graph, _ ) ↔ ∀ a ∈ graph, _ from
      ⟨fun h e member => (edgeRule e member).mp (h e member),fun h e member => (edgeRule e member).mpr (h e member)⟩)

private def flag (mask : Vector Bool n) (i : Fin n) (test : Bool) :=
  if test then mask.set i.val true i.isLt else mask

private theorem flag_get (mask : Vector Bool n) (i j : Fin n) (test : Bool) :
    (flag mask i test).get j = (mask.get j || (j == i && test)) := by
  cases test <;> by_cases eq : j = i
  all_goals first | subst j; simp [flag,Vector.get] | simp [flag,Vector.get,Vector.getElem_set,eq,Fin.ext_iff,Ne.symm (fun h => eq (Fin.ext h))]

private def flagEdge (word : Partial n) (mask : Vector Bool n) (edge : Fin n × Fin n) :=
  let (u,v) := edge
  flag (flag mask u (u == v || on (word v))) v (on (word u))

private theorem flagEdge_get (word : Partial n) (mask : Vector Bool n) (e : Fin n × Fin n) (i : Fin n) :
    (flagEdge word mask e).get i = (mask.get i || blocksFlip word i e) := by
  obtain ⟨u,v⟩ := e
  by_cases a : i = u <;> by_cases b : i = v <;> simp_all [flagEdge,flag_get,blocksFlip,BEq.beq, decide_eq_false_iff_not, Bool.or_assoc,Ne.symm]

private theorem flags_fold (word : Partial n) (es : List (Fin n × Fin n)) (seed : Vector Bool n) (i : Fin n) :
    (es.foldl (flagEdge word) seed).get i = (seed.get i || es.any (blocksFlip word i)) := by
  induction es generalizing seed with
  | nil => simp
  | cons e es ih => simp only [List.foldl_cons,ih,flagEdge_get,List.any_cons,Bool.or_assoc]

private theorem base_iff (graph : List (Fin n × Fin n)) (p : Partial n) :
    Independent graph (fun i => on (p i)) ↔ ∃ bits, Model graph p bits := by
  constructor
  · intro good
    exact ⟨_,good,fun i => forced_value (p i)⟩
  · rintro ⟨bits,good,permit⟩
    exact hereditary graph _ bits good (fun i h => must_on _ _ (permit i) h)

private def closedDigits (p : Partial n) (blocked : Vector Bool n) : Partial n :=
  fun i => synth (allows (p i) false) (allows (p i) true && !blocked.get i)

private theorem closedDigits_eq (graph : List (Fin n × Fin n)) (p : Partial n)
    (good : Independent graph (fun j => on (p j))) :
    closedDigits p (graph.foldl (flagEdge p) (Vector.replicate n false)) = normalWord graph p := by
  funext i
  have zero : Independent graph (leastAt p i false) := hereditary graph _ _ good (fun j h => by
    by_cases eq : j = i <;> simp_all [leastAt])
  rw [closedDigits,flags_fold]
  simp only [normalWord,possibleAt,(Independent.check_exact _ _).mpr zero,
    Bool.and_true,single_flip _ _ _ good,show (Vector.replicate n false).get i = false from Vector.getElem_replicate i.isLt,Bool.false_or]

abbrev Normal (graph : List (Fin n × Fin n)) := {p : Partial n // Canonical graph p}
abbrev Residual (graph : List (Fin n × Fin n)) := Option (Normal graph)

def normalize (graph : List (Fin n × Fin n)) : Option (Partial n) → Residual graph
  | none => none
  | some p =>
    if ok : Independent.check graph (fun i => on (p i)) then
      let blocked := graph.foldl (flagEdge p) (Vector.replicate n false)
      let word := closedDigits p blocked
      have base := (Independent.check_exact _ _).mp ok
      some ⟨word,by rw [show word = normalWord graph p from closedDigits_eq graph p base]
                    exact normalWord_canonical graph p ((base_iff graph p).mp base)⟩
    else none

def graphSummary (graph : List (Fin n × Fin n)) (atlas : Atlas true) (xs : List Observation) : Residual graph :=
  normalize graph (rawSummary atlas graph xs)

def Permits {graph : List (Fin n × Fin n)} (bits : Fin n → Bool) (s : Residual graph) : Prop := Holds bits (s.map Subtype.val)

theorem normalize_exact (graph : List (Fin n × Fin n)) (raw : Option (Partial n)) (bits : Fin n → Bool)
    (indep : Independent graph bits) : Permits bits (normalize graph raw) ↔ Holds bits raw := by
  cases raw with
  | none => rfl
  | some p =>
    simp only [normalize]
    split
    · rename_i ok
      have base := (Independent.check_exact _ _).mp ok
      change (∀ i, allows (closedDigits p _ i) (bits i) = true) ↔ _
      rw [closedDigits_eq graph p base]
      have same := normalWord_models graph p ((base_iff graph p).mp base) bits
      exact ⟨fun h => (same.mp ⟨indep,h⟩).2,fun h => (same.mpr ⟨indep,h⟩).2⟩
    · rename_i bad
      refine ⟨False.elim,fun h => bad ?_⟩
      exact (Independent.check_exact _ _).mpr ((base_iff graph p).mpr ⟨bits,indep,h⟩)

theorem graphSummary_exact (atlas : Atlas true) (w : Program (embed graph) true) (xs : List Observation) :
    Permits (selectedOf w) (graphSummary graph atlas xs) ↔ w.Matches xs :=
  (normalize_exact _ _ _ (selectedOf_exact w)).trans (rawSummary_exact atlas w xs)

private def overlap (p q : Fin 3) :=
  (allows p false && allows q false) || (allows p true && allows q true)

private def common (p q : Fin 3) : Fin 3 := if p.val = 0 then q else p

private theorem common_bit (p q : Fin 3) (b : Bool) (yes : overlap p q) :
    allows (common p q) b = (allows p b && allows q b) := by decide +revert

private theorem overlap_of_bit (p q : Fin 3) (b : Bool) (a : allows p b) (h : allows q b) :
    overlap p q = true := by decide +revert

private theorem common_edge (loop : Bool) (p q u v : Fin 3) (a : edgeTest loop p q) (b : edgeTest loop u v)
    (x : overlap p u) (y : overlap q v) : edgeTest loop (common p u) (common q v) = true := by decide +revert

private def materialize (p : Partial n) : Partial n :=
  let digits := Vector.ofFn p
  digits.get

private theorem materialize_eq (p : Partial n) : materialize p = p :=
  funext fun i => Vector.getElem_ofFn i.isLt

/-- Intersect two normalized histories without revisiting the graph's edges. -/
def meet {graph : List (Fin n × Fin n)} : Residual graph → Residual graph → Residual graph
  | some p,some q =>
    if ok : (List.finRange n).all (fun i => overlap (p.val i) (q.val i)) then
      let merged := fun i => common (p.val i) (q.val i)
      some ⟨materialize merged,by
        rw [materialize_eq]
        intro e member
        exact common_edge _ _ _ _ _ (p.property e member) (q.property e member)
          (List.all_eq_true.mp ok _ (mem_finRange _)) (List.all_eq_true.mp ok _ (mem_finRange _))⟩
    else none
  | _,_ => none

theorem meet_exact {graph : List (Fin n × Fin n)} (a b : Residual graph) (bits : Fin n → Bool) :
    Permits bits (meet a b) ↔ Permits bits a ∧ Permits bits b := by
  cases a with
  | none => simp [meet,Permits,Holds]
  | some p =>
    cases b with
    | none => simp [meet,Permits,Holds]
    | some q =>
      simp only [meet,materialize_eq]
      split
      · rename_i good
        have atName (i : Fin n) := List.all_eq_true.mp good i (mem_finRange i)
        change (∀ i, allows (common (p.val i) (q.val i)) (bits i) = true) ↔ _
        simp only [fun i => common_bit (p.val i) (q.val i) (bits i) (atName i),Bool.and_eq_true,forall_and]
        rfl
      · rename_i bad
        refine ⟨False.elim,fun ⟨lhs,rhs⟩ => bad (List.all_eq_true.mpr fun i _ =>
          overlap_of_bit _ _ (bits i) (lhs i) (rhs i))⟩

def GraphFeasible (graph : List (Fin n × Fin n)) (xs : List Observation) :=
  ∃ w : Program (embed graph) true, w.Matches xs

private theorem normal_inhabited {graph : List (Fin n × Fin n)} (p : Normal graph) :
    ∃ bits, Model graph p.val bits := by
  by_cases h : 0 < n
  · let i : Fin n := ⟨0,h⟩
    obtain ⟨bits,good,_⟩ := (realizes_bit graph p.val p.property i _).mpr (forced_value _)
    exact ⟨bits,good⟩
  · have eq : n = 0 := by omega
    subst n
    exact ⟨Fin.elim0,fun e _ => e.1.elim0,fun j => j.elim0⟩

theorem residual_present (s : Residual graph) :
    s.isSome = true ↔ ∃ w : Program (embed graph) true, Permits (selectedOf w) s := by
  cases s with
  | none => simp [Permits,Holds]
  | some p =>
    obtain ⟨bits,good,permit⟩ := normal_inhabited p
    exact ⟨fun _ => ⟨chosenProgram _ bits good,by rw [selected_chosen]; exact permit⟩,fun _ => rfl⟩

theorem meet_suffix (graph : List (Fin n × Fin n)) (atlas : Atlas true) (xs ys : List Observation) :
    (meet (graphSummary graph atlas xs) (graphSummary graph atlas ys)).isSome = true ↔ GraphFeasible graph (xs ++ ys) := by
  rw [residual_present]
  constructor
  · rintro ⟨w,ok⟩
    rw [meet_exact,graphSummary_exact,graphSummary_exact] at ok
    exact ⟨w,fun x listed => (List.mem_append.mp listed).elim (ok.1 x) (ok.2 x)⟩
  · rintro ⟨w,ok⟩
    refine ⟨w,?_⟩
    rw [meet_exact,graphSummary_exact,graphSummary_exact]
    exact ⟨fun x listed => ok x (List.mem_append_left _ listed),fun x listed => ok x (List.mem_append_right _ listed)⟩

def bitResponse {graph : List (Fin n × Fin n)} (s : Residual graph) (i : Fin n) (b : Bool) : Bool :=
  match s with
  | none => false
  | some p => allows (p.val i) b

theorem bitResponse_exact {graph : List (Fin n × Fin n)} (s : Residual graph) (i : Fin n) (b : Bool) :
    bitResponse s i b = true ↔ ∃ w : Program (embed graph) true, Permits (selectedOf w) s ∧ selectedOf w i = b := by
  cases s with
  | none => simp [bitResponse,Permits,Holds]
  | some p =>
    rw [bitResponse,← realizes_bit graph p.val p.property i b]
    constructor
    · rintro ⟨bits,⟨good,yes⟩,hit⟩
      exact ⟨chosenProgram graph bits good,by rw [selected_chosen]; exact ⟨yes,hit⟩⟩
    · rintro ⟨w,yes,hit⟩
      exact ⟨selectedOf w,⟨selectedOf_exact w,yes⟩,hit⟩

private theorem eq_of_permits {graph : List (Fin n × Fin n)} (a b : Residual graph)
    (same : ∀ w : Program (embed graph) true, Permits (selectedOf w) a ↔ Permits (selectedOf w) b) : a = b := by
  have presence : a.isSome = b.isSome :=
    Bool.eq_iff_iff.mpr ((residual_present a).trans ((exists_congr same).trans (residual_present b).symm))
  cases a <;> cases b <;> try contradiction
  · rfl
  · rename_i p q
    apply congrArg some
    apply Subtype.ext
    funext i
    apply fixed_distinct
    intro v
    apply Bool.eq_iff_iff.mpr
    exact (bitResponse_exact (some p) i v).trans ((exists_congr fun w => and_congr_left fun _ => same w).trans
      (bitResponse_exact (some q) i v).symm)

/-- Chronologically separate histories compose at the summary level, including contradictory pairs. -/
theorem graphSummary_append (graph : List (Fin n × Fin n)) (atlas : Atlas true) (xs ys : List Observation) :
    graphSummary graph atlas (xs ++ ys) = meet (graphSummary graph atlas xs) (graphSummary graph atlas ys) := by
  apply eq_of_permits
  intro w
  rw [meet_exact,graphSummary_exact,graphSummary_exact,graphSummary_exact]
  simp [Program.Matches,List.mem_append,or_imp,forall_and]

theorem meet_assoc {graph : List (Fin n × Fin n)} (a b c : Residual graph) :
    meet (meet a b) c = meet a (meet b c) := by
  apply eq_of_permits
  intro w
  simp only [meet_exact,and_assoc]

theorem meet_self {graph : List (Fin n × Fin n)} (a : Residual graph) : meet a a = a := by
  apply eq_of_permits
  intro w
  simp [meet_exact]

def witnessHistory {graph : List (Fin n × Fin n)} (i₀ : Fin n) : Residual graph → List Observation
  | some p => graphHistoryOf graph p.val
  | none => [graphProbe graph i₀ false,graphProbe graph i₀ true]

theorem summary_witnessHistory {graph : List (Fin n × Fin n)} (atlas : Atlas true) (i₀ : Fin n) (s : Residual graph) :
    graphSummary graph atlas (witnessHistory i₀ s) = s := by
  apply eq_of_permits
  intro w
  rw [graphSummary_exact]
  cases s with
  | some p => exact graphHistoryOf_exact w p.val
  | none =>
    refine ⟨fun ok => ?_,False.elim⟩
    have left := (graphProbe_exact w i₀ false).mp (ok _ (by simp [witnessHistory]))
    have right := (graphProbe_exact w i₀ true).mp (ok _ (by simp [witnessHistory]))
    simp [left] at right

theorem graphSummary_probe {graph : List (Fin n × Fin n)} (atlas : Atlas true) (xs : List Observation)
    (i : Fin n) (b : Bool) :
    bitResponse (graphSummary graph atlas xs) i b = true ↔ GraphFeasible graph (xs ++ [graphProbe graph i b]) := by
  rw [bitResponse_exact]
  constructor
  · rintro ⟨w,a,h⟩
    have prior := (graphSummary_exact atlas w xs).mp a
    refine ⟨w,fun x mem => ?_⟩
    rcases List.mem_append.mp mem with left|right
    · exact prior x left
    · have eq : x = graphProbe graph i b := List.mem_singleton.mp right
      subst x
      exact (graphProbe_exact w i b).mpr h
  · rintro ⟨w,ok⟩
    exact ⟨w,(graphSummary_exact atlas w xs).mpr (fun x h => ok x (List.mem_append_left _ h)),
      (graphProbe_exact w i b).mp (ok _ (List.mem_append_right _ (by simp)))⟩

private theorem bitResponse_injective {graph : List (Fin n × Fin n)} (i₀ : Fin n) (a b : Residual graph)
    (same : bitResponse a = bitResponse b) : a = b := by
  cases a <;> cases b
  · rfl
  · rename_i q
    have hit := congrFun (congrFun same i₀) (on (q.val i₀))
    simp [bitResponse,forced_value] at hit
  · rename_i p
    have hit := congrFun (congrFun same i₀) (on (p.val i₀))
    simp [bitResponse,forced_value] at hit
  · exact congrArg some (Subtype.ext (funext fun i => fixed_distinct _ _ (congrFun (congrFun same i))))

theorem suffix_equivalence {graph : List (Fin n × Fin n)} (i₀ : Fin n) (atlas : Atlas true)
    (xs ys : List Observation) : graphSummary graph atlas xs = graphSummary graph atlas ys ↔
      ∀ next, GraphFeasible graph (xs ++ next) ↔ GraphFeasible graph (ys ++ next) := by
  constructor
  · intro eq next
    rw [← meet_suffix graph atlas,← meet_suffix graph atlas,eq]
  · intro same
    apply bitResponse_injective i₀
    funext i b
    exact Bool.eq_iff_iff.mpr ((graphSummary_probe atlas xs i b).trans
      ((same _).trans (graphSummary_probe atlas ys i b).symm))

/-- Reserve the last label for an impossible history. The tag check is a single
    integer comparison, including for catalogs with very large capacity. -/
def residualCode (code : NamedTreeCounts.Code (Normal graph) k) : NamedTreeCounts.Code (Residual graph) (k+1) where
  rank
    | none => Fin.last k
    | some p => (code.rank p).castSucc
  unrank := fun key => if h : key.val < k then some (code.unrank ⟨key.val,h⟩) else none
  left_inv := fun a => by
    cases a with
    | none => simp [Fin.last]
    | some p => simp [Fin.coe_castSucc,(code.rank p).isLt,code.left_inv]
  right_inv := fun key => by
    by_cases h : key.val < k
    · simp only [dif_pos h]
      change (code.rank (code.unrank ⟨key.val,h⟩)).castSucc = key
      rw [code.right_inv]
      rfl
    · simp only [dif_neg h]
      apply Fin.ext
      have bound := key.isLt
      change k = key.val
      omega

theorem graph_suffix_capacity {graph : List (Fin n × Fin n)} (i₀ : Fin n) (atlas : Atlas true)
    (code : NamedTreeCounts.Code (Normal graph) k) (labels : Nat) :
    (∃ (encode : List Observation → Fin labels) (answer : Fin labels → List Observation → Bool),
      ∀ xs ys, answer (encode xs) ys = true ↔ GraphFeasible graph (xs ++ ys)) ↔ k+1 ≤ labels := by
  constructor
  · rintro ⟨encode,answer,correct⟩
    apply (TreeEncoding.image_capacity (residualCode code) bitResponse (fun _ _ => false)
      (bitResponse_injective i₀) labels).mp
    refine ⟨fun s => encode (witnessHistory i₀ s),fun key i b => answer key [graphProbe graph i b],fun s => ?_⟩
    funext i b
    have law := (correct (witnessHistory i₀ s) [graphProbe graph i b]).trans
      (graphSummary_probe atlas _ i b).symm
    rw [summary_witnessHistory] at law
    exact Bool.eq_iff_iff.mpr law
  · intro room
    let codec := residualCode code
    let encode := fun xs => Fin.castLE room (codec.rank (graphSummary graph atlas xs))
    let answer (key : Fin labels) (ys : List Observation) := if h : key.val < k+1 then
      (meet (codec.unrank ⟨key.val,h⟩) (graphSummary graph atlas ys)).isSome else false
    refine ⟨encode,answer,fun xs ys => ?_⟩
    have bound : (encode xs).val < k+1 := (codec.rank _).isLt
    simp only [answer,dif_pos bound]
    change (meet (codec.unrank (codec.rank _)) _).isSome = true ↔ _
    rw [codec.left_inv,meet_suffix]

end CVLab.DelayedBlocks.Dense.Named.HistoryResidual

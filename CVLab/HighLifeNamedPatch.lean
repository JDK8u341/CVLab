import CVLab.HighLifeSummaryWitness

namespace CVLab.HighLifeRowBlocks.Clause

/-- A replacement may remove names from its old support while preserving its exposed ports. -/
def UsesOnly (new old : List (Clause Name)) : Prop := ∀ key, Uses new key → Uses old key

theorem UsesOnly.refl (clauses : List (Clause Name)) : UsesOnly clauses clauses := fun _ used => used

theorem UsesOnly.append (first : UsesOnly newLeft oldLeft) (second : UsesOnly newRight oldRight) :
    UsesOnly (newLeft ++ newRight) (oldLeft ++ oldRight) := by
  intro key used
  obtain ⟨c,member,mentions⟩ := used
  rcases List.mem_append.mp member with localLeft | localRight
  · obtain ⟨d,found,touches⟩ := first key ⟨c,localLeft,mentions⟩
    exact ⟨d,List.mem_append_left _ found,touches⟩
  · obtain ⟨d,found,touches⟩ := second key ⟨c,localRight,mentions⟩
    exact ⟨d,List.mem_append_right _ found,touches⟩

theorem UsesOnly.of_subset {new old : List (Clause Name)} (subset : new ⊆ old) : UsesOnly new old := by
  rintro key ⟨clause,member,mentions⟩
  exact ⟨clause,subset member,mentions⟩

/-- Self-implications reserve a leaf's editable names and constrain no model. -/
def reserve (names : List Name) (clauses : List (Clause Name)) : List (Clause Name) :=
  names.map (fun key => .arrow key key) ++ clauses

theorem reserve_models (names : List Name) (clauses : List (Clause Name)) (f : Name → Bool) :
    (reserve names clauses).all (eval f) = clauses.all (eval f) := by
  have always : (names.map (fun key : Name => Clause.arrow key key)).all (eval f) = true := by
    rw [List.all_map,List.all_eq_true]
    intro key _
    cases hit : f key <;> simp [eval,hit]
  rw [reserve,List.all_append,always,Bool.true_and]

theorem UsesOnly.reserve (names : List Name) (before after : List (Clause Name))
    (within : ∀ key, Uses after key → key ∈ names) : UsesOnly (Clause.reserve names after) (Clause.reserve names before) := by
  intro key used
  obtain ⟨c,member,mentions⟩ := used
  rcases List.mem_append.mp member with attached | changed
  · exact ⟨c,List.mem_append_left _ attached,mentions⟩
  · exact ⟨.arrow key key,List.mem_append_left _ (List.mem_map.mpr ⟨key,within key ⟨c,changed,mentions⟩,rfl⟩),Or.inl rfl⟩

@[nospecialize] def checkReserved [DecidableEq Name] (names : List Name) (clauses : List (Clause Name)) : Bool :=
  clauses.all fun
    | .reject => true
    | .pin key _ => names.contains key
    | .arrow fromKey toKey => names.contains fromKey && names.contains toKey

theorem checkReserved_exact [DecidableEq Name] (names : List Name) (clauses : List (Clause Name)) :
    checkReserved names clauses = true ↔ ∀ key, Uses clauses key → key ∈ names := by
  rw [checkReserved,List.all_eq_true]
  constructor
  · intro check key used
    obtain ⟨c,member,endpoint⟩ := used
    have allowed := check c member
    cases c with
    | reject => contradiction
    | pin name value =>
      change key = name at endpoint
      subst key
      exact List.contains_iff_mem.mp allowed
    | arrow a b =>
      have both := Bool.and_eq_true_iff.mp allowed
      change key = a ∨ key = b at endpoint
      rcases endpoint with rfl | rfl
      · exact List.contains_iff_mem.mp both.1
      · exact List.contains_iff_mem.mp both.2
  · intro scope c member
    cases c with
    | reject => rfl
    | pin key value => exact List.contains_iff_mem.mpr (scope key ⟨_,member,rfl⟩)
    | arrow a b =>
      exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr (scope a ⟨_,member,Or.inl rfl⟩),
        List.contains_iff_mem.mpr (scope b ⟨_,member,Or.inr rfl⟩)⟩

theorem NamedAssembly.restrict {a : Assembly l r k} {name : Fin a.size → Name}
    (source : NamedAssembly a name oldLeft oldRight) (left : UsesOnly newLeft oldLeft)
    (right : UsesOnly newRight oldRight) : NamedAssembly a name newLeft newRight where
  distinct := source.distinct
  leftVisible := fun j used => source.leftVisible j (left _ used)
  rightVisible := fun j used => source.rightVisible j (right _ used)
  common := fun key one two => source.common key (left key one) (right key two)

/-- A witness view kept alongside its erased certificate. The supplied view may be shared. -/
structure Prepared (program : NamedNetwork n k) where
  view : WitnessView n k
  exactView : view = program.withWitness

def Prepared.build (program : NamedNetwork n k) : Prepared program := ⟨program.withWitness,rfl⟩

def prepareReserved (names : List (Fin n)) (clauses : List (Clause (Fin n)))
    (ports : Fin k → Fin n) : Option (Prepared (.leaf (reserve names clauses) ports)) :=
  if checkReserved names clauses then some (Prepared.build _) else none

theorem prepareReserved_exact (names : List (Fin n)) (clauses : List (Clause (Fin n))) (ports : Fin k → Fin n) :
    (prepareReserved names clauses ports).isSome = true ↔ ∀ key, Uses clauses key → key ∈ names := by
  rw [← checkReserved_exact]
  unfold prepareReserved
  cases checkReserved names clauses <;> rfl

def Prepared.join (a : Assembly l r k) (left : Prepared first) (right : Prepared second) :
    Prepared (.join a first second) :=
  ⟨WitnessView.join a left.view right.view,by rw [left.exactView,right.exactView]; rfl⟩

def Prepared.openSession {program : NamedNetwork n k} (ready : Prepared program) (requested : Fin k → Bool) : Option (Session ready.view) :=
  ready.view.openSession requested

def Prepared.read {program : NamedNetwork n k} (ready : Prepared program) (session : Session ready.view)
    (whereAt : At n program expose clauses address key) : Bool :=
  (ready.view.query session.requested address).get (by
    have valid : program.withWitness.summary.Accepts session.requested := ready.exactView ▸ session.valid
    obtain ⟨bit,defined,_⟩ := whereAt.query_least session.requested valid
    apply Option.isSome_iff_exists.mpr
    exact ⟨bit,by simpa only [ready.exactView] using defined⟩)

theorem Prepared.read_common {program : NamedNetwork n k} (ready : Prepared program) (session : Session ready.view)
    (rep : program.Represents n expose clauses) :
    ∃ full : Fin n → Bool, clauses.all (eval full) = true ∧
      (∀ i, full (expose i) = session.requested i) ∧
      ∀ address key (atName : At n program expose clauses address key), ready.read session atName = full key := by
  have valid : program.withWitness.summary.Accepts session.requested := ready.exactView ▸ session.valid
  obtain ⟨full,good,boundary,_,reads⟩ := At.global_least rep session.requested valid
  refine ⟨full,good,boundary,fun address key found => ?_⟩
  have answer : ready.view.query session.requested address = some (full key) := by
    simpa only [ready.exactView] using reads address key found
  unfold Prepared.read
  exact Option.some.inj ((Option.some_get _).trans answer)

/-- Each frame stores an assembly and a prepared sibling. Clause lists and
    global name maps appear only in the separate certificate. -/
inductive WitnessPath (n h : Nat) : Nat → Type where
  | here : WitnessPath n h h
  | left (a : Assembly l r k) (inside : WitnessPath n h l)
      {right : NamedNetwork n r} (prepared : Prepared right) : WitnessPath n h k
  | right (a : Assembly l r k) {left : NamedNetwork n l} (prepared : Prepared left)
      (inside : WitnessPath n h r) : WitnessPath n h k

def WitnessPath.plug (replacement : NamedNetwork n h) : WitnessPath n h k → NamedNetwork n k
  | .here => replacement
  | .left a inside (right := sibling) _ => .join a (plug replacement inside) sibling
  | .right a (left := sibling) _ inside => .join a sibling (plug replacement inside)

def WitnessPath.apply {new : NamedNetwork n h} (replacement : Prepared new) :
    (path : WitnessPath n h k) → Prepared (path.plug new)
  | .here => replacement
  | .left a inside stable => Prepared.join a (apply replacement inside) stable
  | .right a stable inside => Prepared.join a stable (apply replacement inside)

def WitnessPath.summaryPath : WitnessPath n h k → SummaryPath h k
  | .here => .here
  | .left a inside stable => .left a inside.summaryPath stable.view.summary
  | .right a stable inside => .right a stable.view.summary inside.summaryPath

theorem WitnessPath.apply_summary (path : WitnessPath n h k) {new : NamedNetwork n h}
    (replacement : Prepared new) :
    (path.apply replacement).view.summary = path.summaryPath.plug replacement.view.summary := by
  induction path with
  | here => rfl
  | left a inside stable ih =>
    simp only [apply,Prepared.join,WitnessView.join_summary,summaryPath,SummaryPath.plug,ih]
  | right a stable inside ih =>
    simp only [apply,Prepared.join,WitnessView.join_summary,summaryPath,SummaryPath.plug,ih]

/-- Count the joins along the same execution that constructs the updated view. -/
def WitnessPath.applyCounted {new : NamedNetwork n h} (replacement : Prepared new) :
    (path : WitnessPath n h k) → Prepared (path.plug new) × Nat
  | .here => (replacement,0)
  | .left a inside stable =>
    let (changed,count) := applyCounted replacement inside
    (Prepared.join a changed stable,count+1)
  | .right a stable inside =>
    let (changed,count) := applyCounted replacement inside
    (Prepared.join a stable changed,count+1)

theorem WitnessPath.applyCounted_exact (path : WitnessPath n h k) {new : NamedNetwork n h}
    (replacement : Prepared new) : path.applyCounted replacement = (path.apply replacement,path.summaryPath.reads) := by
  induction path with
  | here => rfl
  | left a inside stable ih => simp [applyCounted,apply,summaryPath,SummaryPath.reads,ih]
  | right a stable inside ih => simp [applyCounted,apply,summaryPath,SummaryPath.reads,ih]

def WitnessPath.compose (inner : WitnessPath n j h) : WitnessPath n h k → WitnessPath n j k
  | .here => inner
  | .left a below stable => .left a (compose inner below) stable
  | .right a stable below => .right a stable (compose inner below)

theorem WitnessPath.summaryPath_compose (outer : WitnessPath n h k) (inner : WitnessPath n j h) :
    (WitnessPath.compose inner outer).summaryPath = outer.summaryPath.compose inner.summaryPath := by
  induction outer with
  | here => rfl
  | left a below stable ih => simp [compose,summaryPath,SummaryPath.compose,ih]
  | right a stable below ih => simp [compose,summaryPath,SummaryPath.compose,ih]

theorem WitnessPath.plug_compose (outer : WitnessPath n h k) (inner : WitnessPath n j h)
    (replacement : NamedNetwork n j) :
    (WitnessPath.compose inner outer).plug replacement = outer.plug (inner.plug replacement) := by
  induction outer with
  | here => rfl
  | left a below stable ih => simp [compose,plug,ih]
  | right a stable below ih => simp [compose,plug,ih]

theorem WitnessPath.apply_compose (outer : WitnessPath n h k) (inner : WitnessPath n j h)
    {new : NamedNetwork n j} (replacement : Prepared new) :
    ((WitnessPath.compose inner outer).apply replacement).view = (outer.apply (inner.apply replacement)).view := by
  rw [((WitnessPath.compose inner outer).apply replacement).exactView,
    (outer.apply (inner.apply replacement)).exactView,outer.plug_compose inner]

/-- A certificate for the exact change to the formula made by one edit.
    It checks the original named overlaps, then restricts them to the new support. -/
inductive NamedPatch (n : Nat) (holeNames : Fin h → Fin n) (old edited : List (Clause (Fin n))) :
    {k : Nat} → WitnessPath n h k → (Fin k → Fin n) →
      List (Clause (Fin n)) → List (Clause (Fin n)) → Prop where
  | here (subset : UsesOnly edited old) : NamedPatch n holeNames old edited .here holeNames old edited
  | left (a : Assembly l r k) (name : Fin a.size → Fin n)
      (inside : NamedPatch n holeNames old edited path (name ∘ a.leftSlot) leftOld leftNew)
      (prepared : Prepared right) (rightOK : right.Represents n (name ∘ a.rightSlot) rightText)
      (ok : NamedAssembly a name leftOld rightText) :
      NamedPatch n holeNames old edited (.left a path prepared) (name ∘ a.keep)
        (a.localClauses.map (rename name) ++ leftOld ++ rightText)
        (a.localClauses.map (rename name) ++ leftNew ++ rightText)
  | right (a : Assembly l r k) (name : Fin a.size → Fin n)
      (prepared : Prepared left) (leftOK : left.Represents n (name ∘ a.leftSlot) leftText)
      (inside : NamedPatch n holeNames old edited path (name ∘ a.rightSlot) rightOld rightNew)
      (ok : NamedAssembly a name leftText rightOld) :
      NamedPatch n holeNames old edited (.right a prepared path) (name ∘ a.keep)
        (a.localClauses.map (rename name) ++ leftText ++ rightOld)
        (a.localClauses.map (rename name) ++ leftText ++ rightNew)

variable {holeNames : Fin h → Fin n} {root : Fin k → Fin n} {path : WitnessPath n h k}

theorem NamedPatch.uses (patch : NamedPatch n holeNames old edited path root original changed) :
    UsesOnly changed original := by
  induction patch with
  | here subset => exact subset
  | left _ _ _ _ _ _ ih => exact ((UsesOnly.refl _).append ih).append (UsesOnly.refl _)
  | right _ _ _ _ _ _ ih => exact (UsesOnly.refl _).append ih

theorem NamedPatch.before (patch : NamedPatch n holeNames old edited path root original changed)
    {previous : NamedNetwork n h} (rep : previous.Represents n holeNames old) :
    (path.plug previous).Represents n root original := by
  induction patch with
  | here => exact rep
  | left a name _ _ stable ok ih => exact .join a name ih stable ok
  | right a name _ stable _ ok ih => exact .join a name stable ih ok

theorem NamedPatch.after (patch : NamedPatch n holeNames old edited path root original changed)
    {replacement : NamedNetwork n h} (rep : replacement.Represents n holeNames edited) :
    (path.plug replacement).Represents n root changed := by
  induction patch with
  | here => exact rep
  | left a name inside _ stable ok ih =>
    exact .join a name ih stable (ok.restrict inside.uses (UsesOnly.refl _))
  | right a name _ stable inside ok ih =>
    exact .join a name stable ih (ok.restrict (UsesOnly.refl _) inside.uses)

/-- Nest two certified paths without checking the unaffected siblings again. -/
theorem NamedPatch.compose {innerPath : WitnessPath n j h} {innerNames : Fin j → Fin n}
    (outer : NamedPatch n holeNames old edited path root original changed)
    (inner : NamedPatch n innerNames previous replacement innerPath holeNames old edited) :
    NamedPatch n innerNames previous replacement (WitnessPath.compose innerPath path) root original changed := by
  induction outer with
  | here => exact inner
  | left a name _ stable cert joins ih => exact .left a name ih stable cert joins
  | right a name stable cert _ joins ih => exact .right a name stable cert ih joins

theorem NamedPatch.apply_exact (patch : NamedPatch n holeNames old edited path root original changed)
    {new : NamedNetwork n h} (replacement : Prepared new) (rep : new.Represents n holeNames edited)
    (values : Fin k → Bool) :
    (path.apply replacement).view.summary.check values = true ↔
      ∃ full : Fin n → Bool, changed.all (eval full) = true ∧ ∀ i, full (root i) = values i := by
  rw [(path.apply replacement).exactView,NamedNetwork.witness_summary,Summary.check_exact]
  exact NamedNetwork.compile_exact (patch.after rep) values

end CVLab.HighLifeRowBlocks.Clause

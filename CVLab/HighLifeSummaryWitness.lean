import CVLab.HighLifeSummaryNames

namespace CVLab.HighLifeRowBlocks.Clause

/-- A query follows one explicit occurrence through the compiled views. -/
inductive Address (n : Nat) where
  | leaf : Fin n → Address n
  | bag : Nat → Address n
  | left : Address n → Address n
  | right : Address n → Address n

def Address.depth : Address n → Nat
  | .left tail | .right tail => tail.depth+1
  | .leaf _ | .bag _ => 0

inductive LocalAddress (n : Nat) where
  | leaf : Fin n → LocalAddress n
  | bag : Nat → LocalAddress n

def LocalAddress.address : LocalAddress n → Address n
  | .leaf key => .leaf key
  | .bag i => .bag i

/-- Requests at a common prefix share one node. Results follow a
    depth-first order, with direct requests before the children. -/
inductive Batch (n : Nat) where
  | empty : Batch n
  | node : List (LocalAddress n) → Batch n → Batch n → Batch n

def Batch.addresses : Batch n → List (Address n)
  | .empty => []
  | .node current left right =>
    current.map LocalAddress.address ++ left.addresses.map Address.left ++ right.addresses.map Address.right

def Batch.nodes : Batch n → Nat
  | .empty => 0
  | .node _ left right => 1+left.nodes+right.nodes

structure WitnessView (n k : Nat) where
  summary : Summary k
  query : (Fin k → Bool) → Address n → Option Bool
  batch : (Fin k → Bool) → Batch n → List (Option Bool)

private def leafQuery (view : LocalWitness (Fin n) k) (v : Fin k → Bool) : Address n → Option Bool
  | .leaf key => some (view.choose v key)
  | _ => none

def WitnessView.leaf (view : LocalWitness (Fin n) k) : WitnessView n k :=
  ⟨view.summary,leafQuery view,fun v pending => pending.addresses.map (leafQuery view v)⟩

private theorem snapshot_exact (v : Fin k → Bool) : (Vector.ofFn v).get = v := by
  funext i
  exact Vector.getElem_ofFn i.isLt

private def bagQuery (bag : Fin size → Bool) (i : Nat) : Option Bool :=
  if h : i < size then some (bag ⟨i,h⟩) else none

private def childBatch (view : WitnessView n k) (incoming : Fin k → Bool)
    (pending : Batch n) : List (Option Bool) :=
  match pending with
  | .empty => []
  | .node .. =>
    let child := Vector.ofFn incoming
    view.batch child.get pending

private theorem childBatch_exact (view : WitnessView n k) (v : Fin k → Bool) (p : Batch n)
    (rule : ∀ v p, view.batch v p = p.addresses.map (view.query v)) :
    childBatch view v p = p.addresses.map (view.query v) := by
  cases p <;> simp [childBatch,snapshot_exact,Batch.addresses,rule]

/-- The path table and propagated base pins are prepared once at each
    bag. A query enters only the requested child, or reads the bag itself. -/
@[noinline] def WitnessView.join (a : Assembly l r k) (left : WitnessView n l) (right : WitnessView n r) :
    WitnessView n k :=
  let table := summarize (a.constraints left.summary right.summary) id
  ⟨table.restrict a.keep,fun v address =>
    let bag := table.choose a.keep v
    match address with
    | .bag i => bagQuery bag i
    | .left rest =>
      let child := Vector.ofFn (bag ∘ a.leftSlot)
      left.query child.get rest
    | .right rest =>
      let child := Vector.ofFn (bag ∘ a.rightSlot)
      right.query child.get rest
    | .leaf _ => none,
   fun v pending =>
    match pending with
    | .empty => []
    | .node current lbatch rbatch =>
      let bag := table.choose a.keep v
      (current.map fun request => match request with
        | .bag i => bagQuery bag i
        | .leaf _ => none) ++ childBatch left (bag ∘ a.leftSlot) lbatch ++ childBatch right (bag ∘ a.rightSlot) rbatch⟩

theorem WitnessView.join_summary (a : Assembly l r k) (left : WitnessView n l) (right : WitnessView n r) :
    (WitnessView.join a left right).summary = a.join left.summary right.summary :=
  restrict_summarize _ _

def NamedNetwork.withWitness : NamedNetwork n k → WitnessView n k
  | .leaf clauses expose => .leaf (prepareLocal clauses expose)
  | .join a left right => .join a left.withWitness right.withWitness

theorem NamedNetwork.witness_summary (net : NamedNetwork n k) :
    net.withWitness.summary = net.compile := by
  induction net with
  | leaf clauses expose => exact prepareLocal_summary clauses expose
  | join a left right one two =>
    simp only [withWitness,WitnessView.join_summary,compile,one,two]

theorem WitnessView.join_batch (a : Assembly l r k) (left : WitnessView n l) (right : WitnessView n r)
    (leftExact : ∀ v p, left.batch v p = p.addresses.map (left.query v))
    (rightExact : ∀ v p, right.batch v p = p.addresses.map (right.query v))
    (v : Fin k → Bool) (p : Batch n) :
    (join a left right).batch v p = p.addresses.map ((join a left right).query v) := by
  cases p with
  | empty => rfl
  | node here first second =>
    simp only [join,Batch.addresses,List.map_append,List.map_map,childBatch_exact left _ _ leftExact,
      childBatch_exact right _ _ rightExact,Function.comp_def,snapshot_exact]
    congr 2
    apply List.map_congr_left
    intro ending _
    cases ending <;> rfl

theorem NamedNetwork.batch_exact (net : NamedNetwork n k) (v : Fin k → Bool) (p : Batch n) :
    net.withWitness.batch v p = p.addresses.map (net.withWitness.query v) := by
  induction net generalizing p with
  | leaf clauses expose => rfl
  | join a left right one two => exact WitnessView.join_batch a left.withWitness right.withWitness one two v p

private theorem uses_subset {first second : List (Clause Name)} (sub : ∀ c, c ∈ first → c ∈ second)
    {key : Name} (used : Uses first key) : Uses second key := by
  obtain ⟨c,present,atName⟩ := used
  exact ⟨c,sub c present,atName⟩

/-- A path certificate identifies its global name and checks each scope.
    A query uses its operational address and the proof is erased. -/
inductive At (n : Nat) : {k : Nat} → NamedNetwork n k → (Fin k → Fin n) →
    List (Clause (Fin n)) → Address n → Fin n → Prop where
  | leaf (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n) (key : Fin n)
      (inLeaf : Uses clauses key) : At n (.leaf clauses expose) expose clauses (.leaf key) key
  | bag (a : Assembly l r k) (name : Fin a.size → Fin n)
      (one : NamedNetwork.Represents n left (name ∘ a.leftSlot) first)
      (two : NamedNetwork.Represents n right (name ∘ a.rightSlot) second)
      (ok : NamedAssembly a name first second) (i : Fin a.size)
      (inBag : Uses (a.localClauses.map (rename name) ++ first ++ second) (name i)) :
      At n (.join a left right) (name ∘ a.keep) (a.localClauses.map (rename name) ++ first ++ second)
        (.bag i.val) (name i)
  | left (a : Assembly l r k) (name : Fin a.size → Fin n)
      (one : At n left (name ∘ a.leftSlot) first rest key)
      (two : NamedNetwork.Represents n right (name ∘ a.rightSlot) second)
      (ok : NamedAssembly a name first second) :
      At n (.join a left right) (name ∘ a.keep) (a.localClauses.map (rename name) ++ first ++ second)
        (.left rest) key
  | right (a : Assembly l r k) (name : Fin a.size → Fin n)
      (one : NamedNetwork.Represents n left (name ∘ a.leftSlot) first)
      (two : At n right (name ∘ a.rightSlot) second rest key)
      (ok : NamedAssembly a name first second) :
      At n (.join a left right) (name ∘ a.keep) (a.localClauses.map (rename name) ++ first ++ second)
        (.right rest) key

theorem At.used (atName : At n net expose clauses address key) : Uses clauses key := by
  induction atName with
  | leaf _ _ _ h => exact h
  | bag _ _ _ _ _ _ h => exact h
  | left _ _ _ _ _ ih => exact uses_subset (fun _ h => List.mem_append_left _ (List.mem_append_right _ h)) ih
  | right _ _ _ _ _ ih => exact uses_subset (fun _ h => List.mem_append_right _ h) ih

theorem At.represents (atName : At n net expose clauses address key) :
    NamedNetwork.Represents n net expose clauses := by
  induction atName with
  | leaf clauses expose => exact .leaf clauses expose
  | bag a name one two ok => exact .join a name one two ok
  | left a name _ two ok ih => exact .join a name ih two ok
  | right a name one _ ok ih => exact .join a name one ih ok

theorem At.covered (rep : NamedNetwork.Represents n net expose clauses) (key : Fin n)
    (used : Uses clauses key) : ∃ address, At n net expose clauses address key := by
  induction rep with
  | leaf clauses expose => exact ⟨.leaf key,.leaf clauses expose key used⟩
  | @join l r k left first right second a name one two ok ihA ihB =>
    obtain ⟨c,present,names⟩ := used
    rcases List.mem_append.mp present with old | tail
    · rcases List.mem_append.mp old with localClause | leftClause
      · obtain ⟨i,rfl⟩ := uses_rename a.localClauses name key ⟨c,localClause,names⟩
        exact ⟨.bag i.val,.bag a name one two ok i ⟨c,present,names⟩⟩
      · obtain ⟨rest,found⟩ := ihA ⟨c,leftClause,names⟩
        exact ⟨.left rest,.left a name found two ok⟩
    · obtain ⟨rest,found⟩ := ihB ⟨c,tail,names⟩
      exact ⟨.right rest,.right a name one found ok⟩

private theorem bag_model (a : Assembly l r k) (name : Fin a.size → Fin n)
    (first second : List (Clause (Fin n))) (left : NamedNetwork n l) (right : NamedNetwork n r)
    (one : NamedNetwork.Represents n left (name ∘ a.leftSlot) first)
    (two : NamedNetwork.Represents n right (name ∘ a.rightSlot) second)
    (other : Fin n → Bool)
    (model : (a.localClauses.map (rename name) ++ first ++ second).all (eval other) = true) :
    (a.constraints left.withWitness.summary right.withWitness.summary).all (eval (other ∘ name)) = true := by
  simp only [List.all_append,Bool.and_eq_true_iff,renamed_models] at model
  apply (a.constraints_exact ..).mpr
  rw [left.witness_summary,right.witness_summary]
  exact ⟨model.1.1,(NamedNetwork.compile_exact one _).mpr ⟨other,model.1.2,fun _ => rfl⟩,
    (NamedNetwork.compile_exact two _).mpr ⟨other,model.2,fun _ => rfl⟩⟩

private theorem bag_fit (a : Assembly l r k) (left : WitnessView n l) (right : WitnessView n r)
    (v : Fin k → Bool) (fits : (WitnessView.join a left right).summary.Accepts v) :
    let bag := (summarize (a.constraints left.summary right.summary) id).choose a.keep v
    a.localClauses.all (eval bag) = true ∧ left.summary.Accepts (bag ∘ a.leftSlot) ∧
      right.summary.Accepts (bag ∘ a.rightSlot) ∧ ∀ i, bag (a.keep i) = v i := by
  rw [WitnessView.join_summary] at fits
  have extension := choose_extends _ a.keep v fits
  simp only [a.constraints_exact, and_assoc] at extension
  exact extension

private theorem child_model {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (cert : NamedNetwork.Represents n net expose clauses)
    (v : Fin k → Bool) (ok : net.withWitness.summary.Accepts v) :
    ∃ full : Fin n → Bool, clauses.all (eval full) = true ∧ ∀ i, full (expose i) = v i := by
  apply (NamedNetwork.compile_exact cert v).mp
  rwa [← net.witness_summary]

private theorem assemble_model (a : Assembly l r k) (name : Fin a.size → Fin n)
    (first second : List (Clause (Fin n))) (valid : NamedAssembly a name first second)
    (bag : Fin a.size → Bool) (f g : Fin n → Bool)
    (localOK : a.localClauses.all (eval bag) = true)
    (lef : first.all (eval f) = true) (rig : second.all (eval g) = true)
    (leftPins : ∀ i, f (name (a.leftSlot i)) = bag (a.leftSlot i))
    (rightPins : ∀ i, g (name (a.rightSlot i)) = bag (a.rightSlot i)) :
    ∃ full : Fin n → Bool, (a.localClauses.map (rename name) ++ first ++ second).all (eval full) = true ∧
      (∀ j, full (name j) = bag j) ∧
      (∀ key, Uses first key → full key = f key) ∧ (∀ key, Uses second key → full key = g key) := by
  obtain ⟨full,bagAgrees,one,two,leftEq,rightEq⟩ :=
    valid.amalgamate a name first second bag f g lef rig leftPins rightPins
  refine ⟨full,?_,bagAgrees,leftEq,rightEq⟩
  rw [List.all_append,List.all_append,renamed_models,show full ∘ name = bag from funext bagAgrees,localOK,one,two]
  rfl

/-- A read bit has a full realization. A true bit is forced even in any
    other model that keeps all true interface values of the request. -/
structure LeastRead (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n)
    (v : Fin k → Bool) (key : Fin n) (bit : Bool) : Prop where
  realizes : ∃ full : Fin n → Bool, clauses.all (eval full) = true ∧
    (∀ i, full (expose i) = v i) ∧ full key = bit
  forced : ∀ other : Fin n → Bool, clauses.all (eval other) = true →
    (∀ i, v i = true → other (expose i) = true) → bit = true → other key = true

theorem At.query_least {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (addressOK : At n net expose clauses address key) (v : Fin k → Bool)
    (fits : net.withWitness.summary.Accepts v) :
    ∃ bit, net.withWitness.query v address = some bit ∧ LeastRead clauses expose v key bit := by
  induction addressOK with
  | leaf clauses expose key known =>
    let w := prepareLocal clauses expose
    let value := w.choose v
    obtain ⟨model,pins⟩ := prepareLocal_extends clauses expose v fits
    exact ⟨value key,rfl,⟨⟨value,model,pins,rfl⟩,fun other good includes =>
      prepareLocal_dominated clauses expose v other good includes key (Or.inl known)⟩⟩
  | @bag l r k left first right second a name one two ok i _ =>
    let cs := a.constraints left.withWitness.summary right.withWitness.summary
    let bag := (summarize cs id).choose a.keep v
    obtain ⟨localOK,leftOK,rightOK,pins⟩ := bag_fit a left.withWitness right.withWitness v fits
    obtain ⟨f,lf,lPins⟩ := child_model one (bag ∘ a.leftSlot) leftOK
    obtain ⟨g,rt,rPins⟩ := child_model two (bag ∘ a.rightSlot) rightOK
    obtain ⟨full,realizes,atBag,_,_⟩ := assemble_model a name first second ok bag f g localOK lf rt lPins rPins
    refine ⟨bag i,?_,⟨⟨full,realizes,fun j => (atBag _).trans (pins j),atBag i⟩,?_⟩⟩
    · simp [NamedNetwork.withWitness,WitnessView.join,bagQuery,i.isLt,bag,cs]
    · intro other good includes hit
      exact choose_dominated cs a.keep v (other ∘ name) (bag_model a name _ _ _ _ one two other good) includes i hit
  | @left l r k left first rest key right second a name one two ok ih =>
    let cs := a.constraints left.withWitness.summary right.withWitness.summary
    let bag := (summarize cs id).choose a.keep v
    obtain ⟨localOK,leftOK,rightOK,pins⟩ := bag_fit a left.withWitness right.withWitness v fits
    obtain ⟨bit,found,least⟩ := ih (bag ∘ a.leftSlot) leftOK
    obtain ⟨g,rt,rPins⟩ := child_model two (bag ∘ a.rightSlot) rightOK
    obtain ⟨f,lf,lPins,atKey⟩ := least.realizes
    obtain ⟨full,realizes,atBag,leftEq,_⟩ := assemble_model a name first second ok bag f g localOK lf rt lPins rPins
    refine ⟨bit,?_,⟨⟨full,realizes,fun j => (atBag _).trans (pins j),
      (leftEq key one.used).trans atKey⟩,?_⟩⟩
    · simpa only [NamedNetwork.withWitness,WitnessView.join,snapshot_exact,bag,cs] using found
    intro other good includes hit
    have otherBag : cs.all (eval (other ∘ name)) = true :=
      bag_model a name _ _ _ _ one.represents two other good
    apply least.forced other _ _ hit
    · simp only [List.all_append,Bool.and_eq_true_iff] at good
      exact good.1.2
    · exact fun j => choose_dominated cs a.keep v (other ∘ name) otherBag includes (a.leftSlot j)
  | @right l r k left first right second rest key a name one two ok ih =>
    let cs := a.constraints left.withWitness.summary right.withWitness.summary
    let bag := (summarize cs id).choose a.keep v
    obtain ⟨localOK,leftOK,rightOK,pins⟩ := bag_fit a left.withWitness right.withWitness v fits
    obtain ⟨bit,found,least⟩ := ih (bag ∘ a.rightSlot) rightOK
    obtain ⟨f,lf,lPins⟩ := child_model one (bag ∘ a.leftSlot) leftOK
    obtain ⟨g,rt,rPins,atKey⟩ := least.realizes
    obtain ⟨full,realizes,atBag,_,rightEq⟩ := assemble_model a name first second ok bag f g localOK lf rt lPins rPins
    refine ⟨bit,?_,⟨⟨full,realizes,fun j => (atBag _).trans (pins j),
      (rightEq key two.used).trans atKey⟩,?_⟩⟩
    · simpa only [NamedNetwork.withWitness,WitnessView.join,snapshot_exact,bag,cs] using found
    intro other good includes hit
    have otherBag : cs.all (eval (other ∘ name)) = true :=
      bag_model a name _ _ _ _ one two.represents other good
    apply least.forced other _ _ hit
    · simp only [List.all_append,Bool.and_eq_true_iff] at good
      exact good.2
    · exact fun j => choose_dominated cs a.keep v (other ∘ name) otherBag includes (a.rightSlot j)

theorem At.global_least {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (rep : NamedNetwork.Represents n net expose clauses) (v : Fin k → Bool)
    (fits : net.withWitness.summary.Accepts v) :
    ∃ full : Fin n → Bool, clauses.all (eval full) = true ∧ (∀ i, full (expose i) = v i) ∧
      (∀ name other, clauses.all (eval other) = true → (∀ i, other (expose i) = v i) →
        full name = true → other name = true) ∧
      ∀ address key, At n net expose clauses address key →
        net.withWitness.query v address = some (full key) := by
  rw [NamedNetwork.witness_summary] at fits
  have admissible := (NamedNetwork.compile_exact rep v).mp fits
  have selectable : (extend clauses expose v).isSome = true :=
    (extend_isSome clauses expose v).mpr ((boundaryCondition_exact clauses expose v).mpr admissible)
  obtain ⟨full,found⟩ := Option.isSome_iff_exists.mp selectable
  have checked := extend_some clauses expose v full found
  have below (key : Fin n) (other : Fin n → Bool) (valid : clauses.all (eval other) = true)
      (atEdge : ∀ i, other (expose i) = v i) (hit : full key = true) : other key = true := by
    have equal := (solve_some _ full found).2
    rw [equal] at hit
    apply candidate_least _ _ _ key hit
    exact extend_valid_inputs clauses expose v other valid atEdge
  refine ⟨full,checked.1,checked.2,below,?_⟩
  intro address key certificate
  rw [← NamedNetwork.witness_summary] at fits
  obtain ⟨bit,answer,small⟩ := certificate.query_least v fits
  rw [answer]
  congr 1
  cases h : bit with
  | true => exact (small.forced full checked.1 (fun i yes => (checked.2 i).trans yes) h).symm
  | false =>
    obtain ⟨other,model,values,atKey⟩ := small.realizes
    exact (Bool.eq_false_iff.mpr (fun hit => Bool.noConfusion
      ((atKey.trans h).symm.trans (below key other model values hit)))).symm

/-- Construction checks the boundary once. After this point each certified
    address has a bit even if the constraints have many different models. -/
structure Session (view : WitnessView n k) where
  requested : Fin k → Bool
  valid : view.summary.Accepts requested

def WitnessView.openSession (view : WitnessView n k) (requested : Fin k → Bool) :
    Option (Session view) :=
  let recorded := Vector.ofFn requested
  if h : view.summary.check recorded.get = true then
    some ⟨recorded.get,(view.summary.check_exact recorded.get).mp h⟩
  else none

theorem WitnessView.openSession_exact (view : WitnessView n k) (requested : Fin k → Bool) :
    (view.openSession requested).isSome = true ↔ view.summary.Accepts requested := by
  by_cases h : view.summary.check requested = true
  · simp [openSession,snapshot_exact,h,(view.summary.check_exact requested).mp h]
  · have bad : ¬ view.summary.Accepts requested := fun fits => h ((view.summary.check_exact requested).mpr fits)
    simp [openSession,snapshot_exact,h,bad]

def Session.read {net : NamedNetwork n k} {expose : Fin k → Fin n} (session : Session net.withWitness)
    (address : Address n) (cert : At n net expose clauses address key) : Bool :=
  (net.withWitness.query session.requested address).get
    (Option.isSome_iff_exists.mpr (by
      obtain ⟨bit,found,_⟩ := cert.query_least session.requested session.valid
      exact ⟨bit,found⟩))

theorem Session.read_common {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (session : Session net.withWitness) (rep : NamedNetwork.Represents n net expose clauses) :
    ∃ full : Fin n → Bool, clauses.all (eval full) = true ∧
      (∀ i, full (expose i) = session.requested i) ∧
      ∀ address key (located : At n net expose clauses address key),
        session.read address located = full key := by
  obtain ⟨full,valid,edge,_,answer⟩ := At.global_least rep session.requested session.valid
  refine ⟨full,valid,edge,?_⟩
  intro address key located
  unfold Session.read
  have checked := answer address key located
  exact Option.some.inj ((Option.some_get _).trans checked)

/-- For a physical row source, each referenced global name carries a valid
    address in the compiled witness tree. -/
structure ReadName (net : NamedNetwork n k) (expose : Fin k → Fin n)
    (clauses : List (Clause (Fin n))) where
  key : Fin n
  address : Address n
  valid : At n net expose clauses address key

def Session.decode {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (session : Session net.withWitness) (wire : Int → ReadName net expose clauses) (clock : Int) : Config :=
  HighLifeRowBlocks.read (fun i => session.read (wire i).address (wire i).valid) clock

theorem Session.decode_common {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (session : Session net.withWitness) (cert : NamedNetwork.Represents n net expose clauses)
    (wire : Int → ReadName net expose clauses) :
    ∃ full : Fin n → Bool, clauses.all (eval full) = true ∧
      (∀ i, full (expose i) = session.requested i) ∧
      ∀ clock, session.decode wire clock = HighLifeRowBlocks.read (fun i => full (wire i).key) clock := by
  obtain ⟨full,good,boundary,agrees⟩ := session.read_common cert
  have same : (fun i => session.read (wire i).address (wire i).valid) = fun i => full (wire i).key :=
    funext fun i => agrees _ _ (wire i).valid
  exact ⟨full,good,boundary,fun clock => congrArg (fun row => HighLifeRowBlocks.read row clock) same⟩

theorem Session.decode_advance {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (session : Session net.withWitness) (wire : Int → ReadName net expose clauses) (clock : Int) (extra : Nat) :
    session.decode wire (clock+extra) = evolve highLife extra (session.decode wire clock) :=
  HighLifeRowBlocks.read_advance _ _ extra

def unionValues (a b : Index → Bool) : Index → Bool := fun i => a i || b i

theorem model_union (clauses : List (Clause Name)) (a b : Name → Bool)
    (one : clauses.all (eval a) = true) (two : clauses.all (eval b) = true) :
    clauses.all (eval (unionValues a b)) = true := by
  apply List.all_eq_true.mpr
  intro c present
  have first := List.all_eq_true.mp one c present
  have second := List.all_eq_true.mp two c present
  cases c with
  | reject => exact first
  | pin key bit =>
    have p := pin_value clauses a one present
    have q := pin_value clauses b two present
    simp [eval,unionValues,p,q]
  | arrow src dst =>
    have merge : ∀ (p q r s : Bool), (!p || r) = true → (!q || s) = true →
        (!(p || q) || (r || s)) = true := by decide +kernel
    exact merge (a src) (b src) (a dst) (b dst) first second

/-- Admissible interface requests are closed under bitwise union. -/
theorem NamedNetwork.witness_union {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (rep : NamedNetwork.Represents n net expose clauses) (a b : Fin k → Bool)
    (one : net.withWitness.summary.Accepts a) (two : net.withWitness.summary.Accepts b) :
    net.withWitness.summary.Accepts (unionValues a b) := by
  obtain ⟨left,validA,onA⟩ := child_model rep a one
  obtain ⟨right,validB,onB⟩ := child_model rep b two
  rw [net.witness_summary,NamedNetwork.compile_exact rep]
  exact ⟨unionValues left right,model_union clauses left right validA validB,
    fun i => by simp [unionValues,onA i,onB i]⟩

/-- Least witness queries respect bitwise union on admissible requests.
    This equality reuses two computed bits without revisiting their route. -/
theorem At.query_union {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (route : At n net expose clauses address key) (a b : Fin k → Bool)
    (one : net.withWitness.summary.Accepts a) (two : net.withWitness.summary.Accepts b) :
    net.withWitness.query (unionValues a b) address =
      (net.withWitness.query a address).bind fun x =>
        (net.withWitness.query b address).map fun y => x || y := by
  obtain ⟨bitA,foundA,smallA⟩ := route.query_least a one
  obtain ⟨bitB,foundB,smallB⟩ := route.query_least b two
  obtain ⟨bit,found,small⟩ := route.query_least _ (NamedNetwork.witness_union route.represents a b one two)
  obtain ⟨left,validA,onA,atA⟩ := smallA.realizes
  obtain ⟨right,validB,onB,atB⟩ := smallB.realizes
  obtain ⟨joined,model,onBoth,atBoth⟩ := small.realizes
  have requestAgrees (i : Fin k) : unionValues left right (expose i) = unionValues a b i := by
    simp [unionValues,onA i,onB i]
  have le (on : bit = true) : (bitA || bitB) = true := by
    have force := small.forced (unionValues left right) (model_union clauses left right validA validB)
      (fun i yes => (requestAgrees i).trans yes) on
    simpa [unionValues,atA,atB] using force
  have ge (on : (bitA || bitB) = true) : bit = true := by
    rw [Bool.or_eq_true] at on
    rw [← atBoth]
    rcases on with yes | yes
    · exact smallA.forced joined model (fun i live => by simp [onBoth i,unionValues,live]) yes
    · exact smallB.forced joined model (fun i live => by simp [onBoth i,unionValues,live]) yes
  rw [found,foundA,foundB]
  exact congrArg some (Bool.eq_iff_iff.mpr ⟨le,ge⟩)

private def intersectionExample : WitnessView 3 2 :=
  (NamedNetwork.leaf [.arrow 0 2,.arrow 1 2] (fun i : Fin 2 => i.castAdd 1)).withWitness

theorem intersection_counterexample :
    let view := intersectionExample
    let left := fun i : Fin 2 => i == 0
    let right := fun i : Fin 2 => i == 1
    let meet := fun i => left i && right i
    view.summary.check left = true ∧ view.summary.check right = true ∧ view.summary.check meet = true ∧
      view.query left (.leaf 2) = some true ∧
      view.query right (.leaf 2) = some true ∧
      view.query meet (.leaf 2) = some false := by decide +kernel

end CVLab.HighLifeRowBlocks.Clause

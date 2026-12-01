import CVLab.SeamBranchObstruction

namespace CVLab.ContiguousSeam.CountTransfer

mutual
  /-- A hole binds a subtree with one two-bit inlet. The slot type
      identifies bindings, and a binding may have several occurrences. -/
  inductive JunctionForm (Slot : Type) where
    | hole (name : Slot)
    | node (accepts : Pair → Bool) (children : BranchesForm Slot)

  inductive BranchesForm (Slot : Type) where
    | empty
    | add (segment : List CountSpec) (child : JunctionForm Slot) (siblings : BranchesForm Slot)
end

mutual
  def JunctionForm.plug {Slot : Type} (bindings : Slot → Junction) : JunctionForm Slot → Junction
    | .hole name => bindings name
    | .node accepts children => .node accepts (children.plug bindings)

  def BranchesForm.plug {Slot : Type} (bindings : Slot → Junction) : BranchesForm Slot → Branches
    | .empty => .empty
    | .add segment child siblings => .add segment (child.plug bindings) (siblings.plug bindings)
end

mutual
  def JunctionForm.substitute {Slot Next : Type} (bindings : Slot → JunctionForm Next) :
      JunctionForm Slot → JunctionForm Next
    | .hole name => bindings name
    | .node accepts children => .node accepts (children.substitute bindings)

  def BranchesForm.substitute {Slot Next : Type} (bindings : Slot → JunctionForm Next) :
      BranchesForm Slot → BranchesForm Next
    | .empty => .empty
    | .add segment child siblings => .add segment (child.substitute bindings) (siblings.substitute bindings)
end

mutual
  theorem JunctionForm.substitute_assoc {Slot Mid Final : Type}
      (form : JunctionForm Slot) (first : Slot → JunctionForm Mid) (last : Mid → JunctionForm Final) :
      (form.substitute first).substitute last = form.substitute (fun name => (first name).substitute last) := by
    cases form with
    | hole name => rfl
    | node accepts children =>
      simp only [JunctionForm.substitute,BranchesForm.substitute_assoc children first last]

  theorem BranchesForm.substitute_assoc {Slot Mid Final : Type}
      (form : BranchesForm Slot) (first : Slot → JunctionForm Mid) (last : Mid → JunctionForm Final) :
      (form.substitute first).substitute last = form.substitute (fun name => (first name).substitute last) := by
    cases form with
    | empty => rfl
    | add segment child siblings =>
      simp only [BranchesForm.substitute,JunctionForm.substitute_assoc child first last,
        BranchesForm.substitute_assoc siblings first last]
end

mutual
  def JunctionForm.evaluate {Slot : Type} (bindings : Slot → Message) : JunctionForm Slot → Message
    | .hole name => bindings name
    | .node accepts children => intersect (tabulateMessage accepts) (children.evaluate bindings)

  def BranchesForm.evaluate {Slot : Type} (bindings : Slot → Message) : BranchesForm Slot → Message
    | .empty => tabulateMessage (fun _ => true)
    | .add segment child siblings =>
      intersect (pass (scan segment) (child.evaluate bindings)) (siblings.evaluate bindings)
end

mutual
  theorem JunctionForm.compile_plug {Slot : Type} (form : JunctionForm Slot) (bindings : Slot → Junction) :
      (form.plug bindings).compile = form.evaluate (fun name => (bindings name).compile) := by
    cases form with
    | hole name => rfl
    | node accepts children =>
      simp only [JunctionForm.plug,Junction.compile,JunctionForm.evaluate,BranchesForm.compile_plug children bindings]

  theorem BranchesForm.compile_plug {Slot : Type} (form : BranchesForm Slot) (bindings : Slot → Junction) :
      (form.plug bindings).compile = form.evaluate (fun name => (bindings name).compile) := by
    cases form with
    | empty => rfl
    | add segment child siblings =>
      simp only [BranchesForm.plug,Branches.compile,BranchesForm.evaluate,JunctionForm.compile_plug child bindings,
        BranchesForm.compile_plug siblings bindings]
end

mutual
  theorem JunctionForm.evaluate_substitute {Slot Next : Type} (form : JunctionForm Slot)
      (replacement : Slot → JunctionForm Next) (boundaries : Next → Message) :
      (form.substitute replacement).evaluate boundaries =
        form.evaluate (fun name => (replacement name).evaluate boundaries) := by
    cases form with
    | hole name => rfl
    | node accepts children =>
      simp only [JunctionForm.substitute,JunctionForm.evaluate,BranchesForm.evaluate_substitute children replacement boundaries]

  theorem BranchesForm.evaluate_substitute {Slot Next : Type} (form : BranchesForm Slot)
      (replacement : Slot → JunctionForm Next) (boundaries : Next → Message) :
      (form.substitute replacement).evaluate boundaries =
        form.evaluate (fun name => (replacement name).evaluate boundaries) := by
    cases form with
    | empty => rfl
    | add segment child siblings =>
      simp only [BranchesForm.substitute,BranchesForm.evaluate,JunctionForm.evaluate_substitute child replacement boundaries,
        BranchesForm.evaluate_substitute siblings replacement boundaries]
end

theorem JunctionForm.sound_complete {Slot : Type} (form : JunctionForm Slot) (bindings : Slot → Junction)
    (root : Pair) :
    readMessage (form.evaluate (fun name => (bindings name).compile)) root = true ↔
      (form.plug bindings).Realizes root := by
  rw [← JunctionForm.compile_plug]
  exact Junction.compile_exact _ _

theorem JunctionForm.replace_bindings {Slot : Type} (form : JunctionForm Slot) (a b : Slot → Junction)
    (same : ∀ name, (a name).compile = (b name).compile) :
    (form.plug a).compile = (form.plug b).compile := by
  rw [JunctionForm.compile_plug,JunctionForm.compile_plug,funext same]

/-- Complete contextual equivalence at a two-bit inlet. Every table
    entry can itself be observed by pinning the outer root. -/
theorem nested_context_iff (a b : Junction) :
    a.compile = b.compile ↔
      ∀ (context : JunctionForm Unit) (p : Pair),
        readMessage (context.plug (fun _ => a)).compile p =
          readMessage (context.plug (fun _ => b)).compile p := by
  constructor
  · intro same context root
    rw [context.replace_bindings _ _ (fun _ => same)]
  · intro same
    apply message_ext
    exact same (.hole ())

end CVLab.ContiguousSeam.CountTransfer

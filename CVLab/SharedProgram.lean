import Std

namespace CVLab.SharedProgram

universe u

variable {Kind : Type u} {Value : Kind → Type u}

inductive Ref : List Kind → Kind → Type u
  | here : Ref (s::Γ) s
  | there : Ref Γ s → Ref (t::Γ) s

inductive Env (Value : Kind → Type u) : List Kind → Type u
  | nil : Env Value []
  | cons : Value s → Env Value Γ → Env Value (s::Γ)

def Env.lookup (env : Env Value Γ) (ref : Ref Γ s) : Value s :=
  match ref, env with
  | .here, .cons value _ => value
  | .there old, .cons _ tail => tail.lookup old

abbrev Renaming (Γ Δ : List Kind) := ∀ {s}, Ref Γ s → Ref Δ s

def Renaming.lift (rename : Renaming Γ Δ) : Renaming (t::Γ) (t::Δ) := fun ref =>
  match ref with
  | .here => .here
  | .there old => .there (rename old)

def Renaming.attach (head : Ref Δ t) (rename : Renaming Γ Δ) : Renaming (t::Γ) Δ := fun ref =>
  match ref with
  | .here => head
  | .there old => rename old

/-- A primitive reads typed predecessor references and produces one value. -/
inductive Args (F : Kind → Type u) : List Kind → Type u
  | nil : Args F []
  | cons : F s → Args F Γ → Args F (s::Γ)

def Args.map {F G : Kind → Type u} (f : ∀ {s}, F s → G s) (args : Args F keys) : Args G keys :=
  match args with
  | .nil => .nil
  | .cons x rest => .cons (f x) (rest.map f)

def Args.length (args : Args F keys) : Nat :=
  match args with
  | .nil => 0
  | .cons _ tail => tail.length + 1

theorem Args.map_eq {F G H : Kind → Type u}
    (args : Args F keys) (f : ∀ {s}, F s → G s) (g : ∀ {s}, G s → H s) (h : ∀ {s}, F s → H s)
    (same : ∀ {s} (x : F s), g (f x) = h x) :
    (args.map f).map g = args.map h := by
  induction args with
  | nil => rfl
  | cons x rest prior => simp only [Args.map,same,prior]

variable {Op : List Kind → Kind → Type u}

/-- An ordered shared computation. References can point only to inputs
    or to values of instructions that precede the current instruction. -/
inductive Program (Op : List Kind → Kind → Type u) : List Kind → Kind → Type u
  | ret : Ref Γ s → Program Op Γ s
  | node : Op args val → Args (Ref Γ) args → Program Op (val::Γ) s → Program Op Γ s

abbrev Interpreter (Op : List Kind → Kind → Type u) (Value : Kind → Type u) :=
  ∀ {inputs s}, Op inputs s → Args Value inputs → Value s

def Program.eval (interpret : Interpreter Op Value) (env : Env Value Γ) (p : Program Op Γ s) : Value s :=
  match p with
  | .ret ref => env.lookup ref
  | .node op inputs body =>
    let value := interpret op (inputs.map (fun ref => env.lookup ref))
    body.eval interpret (.cons value env)

/-- Sum an instruction-local cost once per node, regardless of reference count. -/
def Program.instructionCost (p : Program Op Γ s) (cost : ∀ {inputs output}, Op inputs output → Nat) : Nat :=
  match p with
  | .ret _ => 0
  | .node op _ body => body.instructionCost cost + cost op

def Program.nodes (p : Program Op Γ s) : Nat :=
  p.instructionCost (fun _ => 1)

/-- The number of operand references. The final output reference is counted separately. -/
def Program.edges (p : Program Op Γ s) : Nat :=
  match p with
  | .ret _ => 0
  | .node _ inputs body => inputs.length + body.edges

theorem Program.eval_total (interpret : Interpreter Op Value) (env : Env Value Γ) (p : Program Op Γ s) :
    ∃ value, p.eval interpret env = value ∧
      ∀ other, p.eval interpret env = other → other = value := by
  exact ⟨p.eval interpret env,rfl,fun _ h => h.symm⟩

def Program.rename (rename : Renaming Γ Δ) (p : Program Op Γ s) : Program Op Δ s :=
  match p with
  | .ret ref => .ret (rename ref)
  | .node op inputs body =>
    .node op (inputs.map (fun ref => rename ref)) (body.rename rename.lift)

theorem Program.eval_rename (interpret : Interpreter Op Value) (rename : Renaming Γ Δ) (p : Program Op Γ s)
    (before : Env Value Γ) (after : Env Value Δ)
    (same : ∀ {t} (ref : Ref Γ t), after.lookup (rename ref) = before.lookup ref) :
    (p.rename rename).eval interpret after = p.eval interpret before := by
  induction p generalizing Δ with
  | ret ref => exact same ref
  | node op inputs body prior =>
    simp only [Program.eval,Program.rename]
    have read := Args.map_eq inputs (fun ref => rename ref) (fun ref => after.lookup ref) (fun ref => before.lookup ref) same
    rw [read]
    apply prior
    intro key ref
    cases ref with
    | here => rfl
    | there known => exact same known

private def Program.bindInto (p : Program Op Γ val) (rename : Renaming Δ Γ)
    (body : Program Op (val::Δ) out) : Program Op Γ out :=
  match p with
  | .ret ref => body.rename (Renaming.attach ref rename)
  | .node op args next => .node op args (next.bindInto (fun ref => .there (rename ref)) body)

/-- Plug a computation into an open program without copying its instructions.
    All uses of its result point to the same bound value. -/
def Program.bind (p : Program Op Γ val) (body : Program Op (val::Γ) out) : Program Op Γ out :=
  p.bindInto (fun ref => ref) body

private theorem Program.eval_bindInto (interpret : Interpreter Op Value) (p : Program Op Γ val)
    (rename : Renaming Δ Γ) (body : Program Op (val::Δ) out) (inputs : Env Value Δ) (env : Env Value Γ)
    (same : ∀ {t} (ref : Ref Δ t), env.lookup (rename ref) = inputs.lookup ref) :
    (p.bindInto rename body).eval interpret env =
      body.eval interpret (.cons (p.eval interpret env) inputs) := by
  induction p with
  | ret ref =>
    apply Program.eval_rename
    intro key r
    cases r with
    | here => rfl
    | there old => exact same old
  | node op args next prior =>
    simp only [Program.bindInto,Program.eval]
    exact prior _ _ _ (fun ref => same ref)

theorem Program.eval_bind (interpret : Interpreter Op Value) (p : Program Op Γ val)
    (body : Program Op (val::Γ) out) (env : Env Value Γ) :
    (p.bind body).eval interpret env = body.eval interpret (.cons (p.eval interpret env) env) :=
  Program.eval_bindInto interpret p (fun ref => ref) body env env (fun _ => rfl)

theorem Program.rename_instructionCost (rename : Renaming Γ Δ) (p : Program Op Γ s)
    (cost : ∀ {inputs output}, Op inputs output → Nat) :
    (p.rename rename).instructionCost cost = p.instructionCost cost := by
  induction p generalizing Δ with
  | ret _ => rfl
  | node op args body prior => simp only [Program.rename,Program.instructionCost,prior]

theorem Program.rename_nodes (rename : Renaming Γ Δ) (p : Program Op Γ s) :
    (p.rename rename).nodes = p.nodes :=
  Program.rename_instructionCost rename p (fun _ => 1)

private theorem Program.bindInto_instructionCost (p : Program Op Γ val) (rename : Renaming Δ Γ)
    (body : Program Op (val::Δ) out) (cost : ∀ {inputs output}, Op inputs output → Nat) :
    (p.bindInto rename body).instructionCost cost = p.instructionCost cost + body.instructionCost cost := by
  induction p with
  | ret _ => simp [Program.bindInto,Program.rename_instructionCost,Program.instructionCost]
  | node op args next prior =>
    simp only [Program.bindInto,Program.instructionCost,prior]
    omega

theorem Program.bind_instructionCost (p : Program Op Γ val) (body : Program Op (val::Γ) out)
    (cost : ∀ {inputs output}, Op inputs output → Nat) :
    (p.bind body).instructionCost cost = p.instructionCost cost + body.instructionCost cost :=
  Program.bindInto_instructionCost p (fun ref => ref) body cost

theorem Program.bind_nodes (p : Program Op Γ val) (body : Program Op (val::Γ) out) :
    (p.bind body).nodes = p.nodes + body.nodes :=
  Program.bind_instructionCost p body (fun _ => 1)

theorem Program.eval_bind_assoc (interpret : Interpreter Op Value) (p : Program Op Γ a)
    (q : Program Op (a::Γ) b) (r : Program Op (b::Γ) c) (env : Env Value Γ) :
    ((p.bind q).bind r).eval interpret env =
      (p.bind (q.bind (r.rename (Renaming.lift (fun ref => .there ref))))).eval interpret env := by
  simp only [Program.eval_bind]
  symm
  apply Program.eval_rename
  intro key ref
  cases ref <;> rfl

end CVLab.SharedProgram

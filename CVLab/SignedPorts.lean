import CVLab.Dynamics

namespace CVLab

universe u v w

/-- A port may expose a fixed value or either polarity of one shared bit. -/
inductive SignedPort (Name : Type u)
  | const : Bool → SignedPort Name
  | lit : Name → Bool → SignedPort Name
  deriving DecidableEq, Repr

namespace SignedPort

variable {Name : Type u}

def eval (bits : Name → Bool) : SignedPort Name → Bool
  | .const value => value
  | .lit name negated => Bool.xor (bits name) negated

def key : SignedPort Name → Option Name
  | .const _ => none
  | .lit name _ => some name

def negateIf (flip : Bool) : SignedPort Name → SignedPort Name
  | .const value => .const (Bool.xor value flip)
  | .lit name negated => .lit name (Bool.xor negated flip)

@[simp] theorem eval_negateIf (bits : Name → Bool) (flip : Bool) (port : SignedPort Name) :
    (port.negateIf flip).eval bits = Bool.xor (port.eval bits) flip := by
  cases port <;> simp [eval,negateIf,Bool.xor_assoc]

def subst {Outer : Type v} (assignment : Name → SignedPort Outer) : SignedPort Name → SignedPort Outer
  | .const value => .const value
  | .lit name negated => (assignment name).negateIf negated

@[simp] theorem eval_subst {Outer : Type v} (assignment : Name → SignedPort Outer) (bits : Outer → Bool)
    (port : SignedPort Name) :
    (port.subst assignment).eval bits = port.eval (fun name => (assignment name).eval bits) := by
  cases port with
  | const _ => rfl
  | lit _ flip => exact eval_negateIf bits flip _

theorem subst_assoc {Outer : Type v} {Top : Type w} (assignment : Name → SignedPort Outer)
    (outer : Outer → SignedPort Top) (port : SignedPort Name) :
    (port.subst assignment).subst outer = port.subst (fun name => (assignment name).subst outer) := by
  cases port with
  | const _ => rfl
  | lit name flip =>
    cases h : assignment name <;> simp [subst,negateIf,h]
    rename_i other negated
    cases outer other <;> simp [negateIf,Bool.xor_assoc]

/-- With independent boundary names, these descriptions have unique semantics. -/
theorem eval_injective [DecidableEq Name] {first second : SignedPort Name}
    (same : ∀ bits, first.eval bits = second.eval bits) : first = second := by
  cases first <;> cases second
  · exact congrArg SignedPort.const (same (fun _ => false))
  · have f := same (fun _ => false)
    have t := same (fun _ => true)
    simp [eval] at f t
    cases f
    simp at t
  · have f := same (fun _ => false)
    have t := same (fun _ => true)
    simp [eval] at f t
    cases f
    simp at t
  · rename_i first flip second other
    have sameFlip : flip = other := by simpa [eval] using same (fun _ => false)
    subst other
    by_cases names : first = second
    · rw [names]
    · have different := same (fun name => decide (name = first))
      simp [eval,Ne.symm names] at different

end SignedPort

end CVLab

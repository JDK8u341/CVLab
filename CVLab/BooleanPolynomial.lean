import CVLab.Algebra

namespace CVLab

universe u v w

/-- An unexpanded GF(2) polynomial in Boolean inputs. Multiplication evaluates
    as AND and addition as XOR. -/
inductive BooleanPolynomial (Variable : Type u)
  | const : Bool → BooleanPolynomial Variable
  | var : Variable → BooleanPolynomial Variable
  | add : BooleanPolynomial Variable → BooleanPolynomial Variable → BooleanPolynomial Variable
  | mul : BooleanPolynomial Variable → BooleanPolynomial Variable → BooleanPolynomial Variable

namespace BooleanPolynomial

variable {Variable : Type u}

def eval (read : Variable → Bool) : BooleanPolynomial Variable → Bool
  | .const value => value
  | .var name => read name
  | .add left right => Bool.xor (left.eval read) (right.eval read)
  | .mul left right => left.eval read && right.eval read

def variables : BooleanPolynomial Variable → List Variable
  | .const _ => []
  | .var name => [name]
  | .add left right | .mul left right => left.variables ++ right.variables

def subst {Target : Type v} (assign : Variable → BooleanPolynomial Target) :
    BooleanPolynomial Variable → BooleanPolynomial Target
  | .const value => .const value
  | .var name => assign name
  | .add left right => .add (left.subst assign) (right.subst assign)
  | .mul left right => .mul (left.subst assign) (right.subst assign)

theorem eval_congr (formula : BooleanPolynomial Variable) {left right : Variable → Bool}
    (same : ∀ name ∈ formula.variables, left name = right name) :
    formula.eval left = formula.eval right := by
  induction formula with
  | const value => rfl
  | var name => exact same name List.mem_cons_self
  | add a b ia ib =>
    simp only [eval,ia (fun name listed => same name (List.mem_append_left _ listed)),
      ib (fun name listed => same name (List.mem_append_right _ listed))]
  | mul a b ia ib =>
    simp only [eval,ia (fun name listed => same name (List.mem_append_left _ listed)),
      ib (fun name listed => same name (List.mem_append_right _ listed))]

theorem eval_subst {Target : Type v} (formula : BooleanPolynomial Variable)
    (assign : Variable → BooleanPolynomial Target) (read : Target → Bool) :
    (formula.subst assign).eval read = formula.eval (fun name => (assign name).eval read) := by
  induction formula <;> simp_all [subst,eval]

theorem subst_assoc {Middle : Type v} {Target : Type w} (formula : BooleanPolynomial Variable)
    (first : Variable → BooleanPolynomial Middle) (second : Middle → BooleanPolynomial Target) :
    (formula.subst first).subst second = formula.subst (fun name => (first name).subst second) := by
  induction formula <;> simp_all [subst]

/-- An elementary symmetric polynomial, expressed by Pascal's recurrence. -/
def elementary : List (BooleanPolynomial Variable) → Nat → BooleanPolynomial Variable
  | _, 0 => .const true
  | [], _+1 => .const false
  | head :: tail, degree+1 => .add (elementary tail (degree+1)) (.mul head (elementary tail degree))

theorem elementary_variables (inputs : List (BooleanPolynomial Variable)) (degree : Nat)
    {name : Variable} (listed : name ∈ (elementary inputs degree).variables) :
    ∃ input ∈ inputs, name ∈ (input : BooleanPolynomial Variable).variables := by
  induction inputs generalizing degree with
  | nil => cases degree <;> simp [elementary,variables] at listed
  | cons head rest ih =>
    cases degree with
    | zero => simp [elementary,variables] at listed
    | succ d =>
      simp only [elementary,variables,List.mem_append] at listed
      rcases listed with high | atHead | low
      · obtain ⟨input,present,depends⟩ := ih _ high
        exact ⟨input,List.mem_cons_of_mem _ present,depends⟩
      · exact ⟨head,List.mem_cons_self,atHead⟩
      · obtain ⟨input,present,depends⟩ := ih _ low
        exact ⟨input,List.mem_cons_of_mem _ present,depends⟩

def parity (n : Nat) : Bool := decide (n % 2 = 1)

theorem parity_add (a b : Nat) : parity (a+b) = Bool.xor (parity a) (parity b) := by
  have aCases : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have bCases : b % 2 = 0 ∨ b % 2 = 1 := by omega
  unfold parity
  rw [Nat.add_mod a b 2]
  rcases aCases with evenA | oddA <;> rcases bCases with evenB | oddB <;>
    simp_all <;> decide

theorem parity_bit (b : Bool) : parity (bit b) = b := by
  cases b <;> decide

theorem eval_elementary (inputs : List (BooleanPolynomial Variable)) (degree : Nat) (read : Variable → Bool) :
    (elementary inputs degree).eval read = parity (choose (inputs.filter (eval read)).length degree) := by
  induction inputs generalizing degree with
  | nil => cases degree <;> rfl
  | cons head tail ih =>
    cases degree with
    | zero => simp [elementary,eval,choose,parity]
    | succ d =>
      change Bool.xor ((elementary tail (d+1)).eval read) (head.eval read && (elementary tail d).eval read) = _
      cases active : head.eval read
      · simp [active,List.filter_cons,ih]
      · simp only [List.filter_cons,active,if_true,List.length_cons,choose,ih,Bool.true_and,
          parity_add,Bool.xor_comm]

end BooleanPolynomial

end CVLab

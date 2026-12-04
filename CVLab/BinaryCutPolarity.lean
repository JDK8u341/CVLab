import CVLab.BooleanCostPath
import CVLab.SignedSeamSolver

namespace CVLab.FiniteCapacityFlow.BinaryCut

def Table.recode (f : Table) (left right : Bool) : Table :=
  fromFn fun a b => f.eval (Bool.xor a left) (Bool.xor b right)

@[simp] theorem Table.recode_eval (f : Table) (left right a b : Bool) :
    (f.recode left right).eval a b = f.eval (Bool.xor a left) (Bool.xor b right) :=
  eval_fromFn _ _ _

/-- Strict interaction fixes the XOR of the two choices of input polarity; a tie is free. -/
def Table.requiredParity (f : Table) : Option Bool :=
  if f.ff+f.tt < f.ft+f.tf then some false
  else if f.ft+f.tf < f.ff+f.tt then some true
  else none

theorem Table.recode_submodular_iff (f : Table) (a b : Bool) :
    (f.recode a b).Submodular ↔ ∀ parity, f.requiredParity = some parity → Bool.xor a b = parity := by
  have addr (g : Table) : g.Submodular ↔ g.eval false false+g.eval true true ≤ g.eval false true+g.eval true false := Iff.rfl
  rw [addr]
  simp only [recode_eval,Table.requiredParity]
  by_cases strict : f.ff+f.tt < f.ft+f.tf
  · rw [if_pos strict]
    cases a <;> cases b <;> simp [Table.eval] <;> omega
  · by_cases opposite : f.ft+f.tf < f.ff+f.tt
    · rw [if_neg strict,if_pos opposite]
      cases a <;> cases b <;> simp [Table.eval] <;> omega
    · rw [if_neg strict,if_neg opposite]
      cases a <;> cases b <;> simp [Table.eval] <;> omega

/-- The next polarity of an open path can be chosen after its shared predecessor. -/
def Table.nextPolarity (f : Table) (before : Bool) : Bool :=
  Bool.xor before (f.requiredParity.getD false)

theorem Table.nextPolarity_ok (f : Table) (before : Bool) :
    (f.recode before (f.nextPolarity before)).Submodular := by
  rw [recode_submodular_iff]
  intro phase prescribed
  simp [Table.nextPolarity,prescribed]

namespace Polarity

def path : List Table → Bool → List Bool
  | [],start => [start]
  | f::rest,start => start :: path rest (f.nextPolarity start)

def PathValid : List Table → List Bool → Prop
  | [],[_] => True
  | f::rest,first::second::tail => (f.recode first second).Submodular ∧ PathValid rest (second::tail)
  | _,_ => False

theorem path_valid (tables : List Table) (start : Bool) : PathValid tables (path tables start) := by
  induction tables generalizing start with
  | nil => trivial
  | cons f rest ih =>
    cases rest with
    | nil => exact ⟨f.nextPolarity_ok start,trivial⟩
    | cons g rest => exact ⟨f.nextPolarity_ok start,ih (f.nextPolarity start)⟩

theorem path_length (tables : List Table) (start : Bool) : (path tables start).length = tables.length+1 := by
  induction tables generalizing start with
  | nil => rfl
  | cons f rest ih => simp [path,ih]

structure Interaction (n : Nat) where
  left : Fin n
  right : Fin n
  cost : Table

private def Interaction.constraint (edge : Interaction n) : Option (SignedEdge n) :=
  edge.cost.requiredParity.map fun p => ⟨edge.left,edge.right,p⟩

private def constraints (edges : List (Interaction n)) : List (SignedEdge n) :=
  edges.filterMap Interaction.constraint

def Valid (edges : List (Interaction n)) (sign : Fin n → Bool) : Prop :=
  ∀ edge ∈ edges, (edge.cost.recode (sign edge.left) (sign edge.right)).Submodular

private theorem constraints_exact (edges : List (Interaction n)) (sign : Fin n → Bool) :
    (∀ edge ∈ constraints edges, Bool.xor (sign edge.first) (sign edge.second) = edge.parity) ↔ Valid edges sign := by
  constructor
  · intro valid e used
    rw [Table.recode_submodular_iff]
    intro p req
    exact valid ⟨e.left,e.right,p⟩ (List.mem_filterMap.mpr ⟨e,used,by simp [Interaction.constraint,req]⟩)
  · intro valid eq used
    obtain ⟨e,here,hit⟩ := List.mem_filterMap.mp used
    unfold Interaction.constraint at hit
    obtain ⟨p,req,rfl⟩ := Option.map_eq_some'.mp hit
    exact (e.cost.recode_submodular_iff _ _).mp (valid e here) p req

/-- Reuse signed equality solving for a network of pairs sharing arbitrary named ports. -/
def solve (edges : List (Interaction n)) : Option (Fin n → Bool) :=
  (SignedLabels.solve n (constraints edges)).map SignedLabels.phase

theorem solve_sound (edges : List (Interaction n)) (sign : Fin n → Bool) (found : solve edges = some sign) :
    Valid edges sign := by
  obtain ⟨labels,ok,rfl⟩ := Option.map_eq_some'.mp found
  have free : labels.interface.realizable labels.phase := ⟨fun _ => false,by
    intro i
    simp [SignedLabels.interface,SignedPort.eval]⟩
  exact (constraints_exact edges _).mp ((SignedLabels.solve_iff ..).mp ⟨labels,ok,free⟩)

theorem solve_isSome (edges : List (Interaction n)) :
    (solve edges).isSome = true ↔ ∃ sign, Valid edges sign := by
  constructor
  · intro ok
    obtain ⟨sign,found⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨sign,solve_sound edges sign found⟩
  · rintro ⟨sign,valid⟩
    obtain ⟨labels,found,_⟩ := (SignedLabels.solve_iff ..).mpr ((constraints_exact edges sign).mpr valid)
    simp [solve,found]

private def opposite : Table := ⟨1,1,0,1⟩

private def triangle : List (Interaction 3) :=
  [⟨0,1,opposite⟩,⟨1,2,opposite⟩,⟨2,0,opposite⟩]

/-- All three individual tables admit a flip, but their shared names cannot satisfy the odd cycle. -/
theorem odd_cycle_obstruction : ¬ ∃ sign, Valid triangle sign := by
  intro possible
  have accepted := (solve_isSome triangle).mpr possible
  have rejected : (solve triangle).isSome = false := by decide +kernel
  rw [rejected] at accepted
  contradiction

end Polarity
end CVLab.FiniteCapacityFlow.BinaryCut

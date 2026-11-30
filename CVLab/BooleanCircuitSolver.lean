import CVLab.AffineSeamSolver
import CVLab.CausalCircuitEmbedding

namespace CVLab

namespace BooleanCircuit

variable {names : Nat}

private def pinEquation (name : Fin names) (value : Bool) : AffinePort names :=
  (AffinePort.coordinate name).add (AffinePort.constant names value)

private def equalEquation (first second : Fin names) : AffinePort names :=
  (AffinePort.coordinate first).add (AffinePort.coordinate second)

private def parityEquation (gate : CircuitGate names) : AffinePort names :=
  ((AffinePort.coordinate gate.output).add (AffinePort.coordinate gate.left)).add
    (AffinePort.coordinate gate.right)

private def lowEquations (gate : CircuitGate names) : List (AffinePort names) :=
  match gate.operation with
  | .xor => [parityEquation gate]
  | .and => [pinEquation gate.left false,pinEquation gate.output false]

private def highEquations (gate : CircuitGate names) : List (AffinePort names) :=
  [pinEquation gate.left true,equalEquation gate.output gate.right]

private def equationsHold (equations : List (AffinePort names)) (values : Fin names → Bool) : Prop :=
  ∀ equation ∈ equations, equation.eval values = false

private theorem gate_equations (gate : CircuitGate names) (values : Fin names → Bool) :
    (equationsHold (lowEquations gate) values ∨
      (gate.operation = .and ∧ equationsHold (highEquations gate) values)) ↔
    values gate.output = gate.operation.eval (values gate.left) (values gate.right) := by
  have xorTest : ∀ a b c : Bool, Bool.xor (Bool.xor a b) c = false ↔ a = Bool.xor b c := by decide
  have equalTest : ∀ a b : Bool, Bool.xor a b = false ↔ a = b := by decide
  cases kind : gate.operation
  · have splitAnd : ∀ a b c : Bool,
        (a = false ∧ c = false ∨ a = true ∧ c = b) ↔ c = (a && b) := by decide
    simpa [lowEquations,highEquations,kind,equationsHold,BinaryGate.eval,pinEquation,equalEquation,
      AffinePort.eval_add,AffinePort.eval_variable,AffinePort.eval_constant,equalTest] using
      splitAnd (values gate.left) (values gate.right) (values gate.output)
  · simp [lowEquations,kind,equationsHold,parityEquation,BinaryGate.eval,AffinePort.eval_add,
      AffinePort.eval_variable,xorTest]

private def holdsGates (gates : List (CircuitGate names)) (values : Fin names → Bool) : Prop :=
  ∀ gate ∈ gates, values gate.output = gate.operation.eval (values gate.left) (values gate.right)

structure SearchResult where
  found : Bool
  attempts : Nat

@[nospecialize] private def tryAffineStep (imposed : Option (AffineSeamTable names))
    (resume : AffineSeamTable names → SearchResult) : SearchResult :=
  match imposed with
  | none => ⟨false,1⟩
  | some table =>
    let result := resume table
    ⟨result.found,result.attempts+1⟩

@[simp] private theorem tryAffineStep_found (imposed : Option (AffineSeamTable names))
    (resume : AffineSeamTable names → SearchResult) :
    (tryAffineStep imposed resume).found = imposed.elim false (fun table => (resume table).found) := by
  cases imposed <;> rfl

/-- XOR gates add one affine equation. An AND gate splits on its left
    input. A branch attempt applies one batch of affine equations. -/
def searchStats (table : AffineSeamTable names) : List (CircuitGate names) → SearchResult
  | [] => ⟨true,0⟩
  | gate :: rest =>
    let attempt (equations : List (AffinePort names)) :=
      tryAffineStep (table.imposeAll equations) (fun next => searchStats next rest)
    let low := attempt (lowEquations gate)
    if low.found then low
    else if gate.operation == .and then
      let high := attempt (highEquations gate)
      ⟨high.found,low.attempts+high.attempts⟩
    else low

def search (table : AffineSeamTable names) (gates : List (CircuitGate names)) : Bool :=
  (searchStats table gates).found

private theorem search_cons (table : AffineSeamTable names) (gate : CircuitGate names)
    (rest : List (CircuitGate names)) :
    search table (gate :: rest) =
      ((table.imposeAll (lowEquations gate)).elim false (fun next => search next rest) ||
        ((gate.operation == .and) &&
          (table.imposeAll (highEquations gate)).elim false (fun next => search next rest))) := by
  let low := tryAffineStep (table.imposeAll (lowEquations gate)) (fun next => searchStats next rest)
  let high := tryAffineStep (table.imposeAll (highEquations gate)) (fun next => searchStats next rest)
  change (if low.found then low else if gate.operation == .and then
    ⟨high.found,low.attempts+high.attempts⟩ else low).found = _
  have lowFound : low.found = (table.imposeAll (lowEquations gate)).elim false (fun next => search next rest) :=
    tryAffineStep_found _ _
  have highFound : high.found = (table.imposeAll (highEquations gate)).elim false (fun next => search next rest) :=
    tryAffineStep_found _ _
  rw [← lowFound,← highFound]
  cases chosen : low.found <;> cases kind : gate.operation <;> simp [chosen,kind]

def nonlinearCount (gates : List (CircuitGate names)) : Nat :=
  gates.countP (fun gate => gate.operation == .and)

theorem search_attempts_bound (table : AffineSeamTable names) (gates : List (CircuitGate names)) :
    (searchStats table gates).attempts ≤ gates.length * 2^(nonlinearCount gates) := by
  induction gates generalizing table with
  | nil => simp [searchStats]
  | cons gate rest ih =>
    let cap := rest.length * 2^(nonlinearCount rest)
    have powers : 1 ≤ 2^(nonlinearCount rest) := Nat.two_pow_pos _
    let attempt (equations : List (AffinePort names)) :=
      tryAffineStep (table.imposeAll equations) (fun next => searchStats next rest)
    have costs (equations : List (AffinePort names)) : (attempt equations).attempts ≤ cap+1 := by
      cases imposed : table.imposeAll equations with
      | none => simp [attempt,imposed,tryAffineStep]
      | some next =>
        simpa [attempt,imposed,tryAffineStep,cap] using Nat.add_le_add_right (ih next) 1
    let low := attempt (lowEquations gate)
    let high := attempt (highEquations gate)
    change (if low.found then low else if gate.operation == .and then
      ⟨high.found,low.attempts+high.attempts⟩ else low).attempts ≤ _
    have costA : low.attempts ≤ cap+1 := costs _
    have costB : high.attempts ≤ cap+1 := costs _
    have costsAll : low.attempts+high.attempts ≤ 2*(cap+1) := by omega
    have costLinear : cap+1 ≤ (rest.length+1)*2^(nonlinearCount rest) := by
      dsimp [cap]
      rw [Nat.add_mul,Nat.one_mul]
      omega
    have costSplit : 2*(cap+1) ≤ (rest.length+1)*2^(nonlinearCount rest + 1) := by
      have doubled := Nat.mul_le_mul_left 2 costLinear
      rw [Nat.pow_succ]
      rw [show (rest.length+1) * (2^(nonlinearCount rest)*2) =
        2*((rest.length+1)*2^(nonlinearCount rest)) by ac_rfl]
      exact doubled
    cases shape : gate.operation with
    | and =>
      have total : nonlinearCount (gate :: rest) = nonlinearCount rest+1 := by simp [nonlinearCount,shape]
      rw [List.length_cons,total]
      cases chosen : low.found
      · simpa [chosen,shape] using Nat.le_trans costsAll costSplit
      · have first : low.attempts ≤ 2*(cap+1) := by omega
        simpa [chosen,shape] using Nat.le_trans first costSplit
    | xor =>
      have total : nonlinearCount (gate :: rest) = nonlinearCount rest := by simp [nonlinearCount,shape]
      rw [List.length_cons,total]
      cases chosen : low.found <;> simpa [chosen,shape] using Nat.le_trans costA costLinear

theorem search_iff (table : AffineSeamTable names) (gates : List (CircuitGate names)) :
    search table gates = true ↔ ∃ values, table.realizable values ∧ holdsGates gates values := by
  induction gates generalizing table with
  | nil =>
    constructor
    · intro _
      exact ⟨fun name => (table.row name).eval (fun _ => false),⟨fun _ => false,fun _ => rfl⟩,by simp [holdsGates]⟩
    · intro _
      rfl
  | cons gate rest ih =>
    have attempt (equations : List (AffinePort names)) :
        (table.imposeAll equations).elim false (fun next => search next rest) = true ↔
          ∃ values, table.realizable values ∧ equationsHold equations values ∧ holdsGates rest values := by
      cases computed : table.imposeAll equations with
      | none =>
        simp only [Option.elim_none,Bool.false_eq_true, false_iff]
        rintro ⟨values,existing,extra,_⟩
        obtain ⟨_,same,_⟩ := (AffineSeamTable.imposeAll_iff table equations values).mpr ⟨existing,extra⟩
        rw [computed] at same
        contradiction
      | some next =>
        have compiled (values : Fin names → Bool) :
            next.realizable values ↔ table.realizable values ∧ equationsHold equations values := by
          simpa [computed,equationsHold] using AffineSeamTable.imposeAll_iff table equations values
        simp only [Option.elim_some,ih next,compiled,and_assoc]
    simp only [search_cons,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,attempt]
    constructor
    · rintro (⟨values,existing,extra,tail⟩ | ⟨kind,values,existing,extra,tail⟩)
      · exact ⟨values,existing,fun other member => by
          rcases List.mem_cons.mp member with rfl | inTail
          · exact (gate_equations _ values).mp (Or.inl extra)
          · exact tail other inTail⟩
      · exact ⟨values,existing,fun other member => by
          rcases List.mem_cons.mp member with rfl | inTail
          · exact (gate_equations _ values).mp (Or.inr ⟨kind,extra⟩)
          · exact tail other inTail⟩
    · rintro ⟨values,existing,satisfies⟩
      have tail := fun other member => satisfies other (List.mem_cons_of_mem _ member)
      rcases (gate_equations gate values).mpr (satisfies gate List.mem_cons_self) with low | ⟨kind,high⟩
      · exact Or.inl ⟨values,existing,low,tail⟩
      · exact Or.inr ⟨kind,values,existing,high,tail⟩

private def isAffineGate (gate : CircuitGate names) : Bool := gate.operation == BinaryGate.xor

private def affineFirst (gates : List (CircuitGate names)) : List (CircuitGate names) :=
  gates.filter isAffineGate ++ gates.filter (fun gate => !(isAffineGate gate))

private theorem affineFirst_perm (gates : List (CircuitGate names)) :
    (affineFirst gates).Perm gates := List.filter_append_perm isAffineGate gates

theorem search_perm (table : AffineSeamTable names) {first second : List (CircuitGate names)}
    (same : first.Perm second) : search table first = search table second := by
  apply Bool.eq_iff_iff.mpr
  rw [search_iff,search_iff]
  constructor
  · rintro ⟨bits,valid,agrees⟩
    exact ⟨bits,valid,fun gate listed => agrees gate (same.mem_iff.mpr listed)⟩
  · rintro ⟨bits,valid,agrees⟩
    exact ⟨bits,valid,fun gate listed => agrees gate (same.mem_iff.mp listed)⟩

private def pinEquations (circuit : BooleanCircuit names) : List (AffinePort names) :=
  circuit.fixed.map (fun (name,value) => pinEquation name value)

/-- Apply initial pins, then process all XOR gates before any AND branch. -/
def solveStats (circuit : BooleanCircuit names) : SearchResult :=
  (AffineSeamTable.solve names circuit.pinEquations).elim ⟨false,0⟩
    (fun table => searchStats table (affineFirst circuit.gates))

def decideSatisfiable (circuit : BooleanCircuit names) : Bool := circuit.solveStats.found

theorem solve_attempts_bound (circuit : BooleanCircuit names) :
    circuit.solveStats.attempts ≤ circuit.gates.length * 2^(nonlinearCount circuit.gates) := by
  unfold solveStats
  cases computed : AffineSeamTable.solve names circuit.pinEquations with
  | none => exact Nat.zero_le _
  | some table =>
    have count := search_attempts_bound table (affineFirst circuit.gates)
    have same := affineFirst_perm circuit.gates
    rwa [same.length_eq,show nonlinearCount (affineFirst circuit.gates) = nonlinearCount circuit.gates from
      same.countP_eq _] at count

theorem decideSatisfiable_iff (circuit : BooleanCircuit names) :
    circuit.decideSatisfiable = true ↔ ∃ bits, circuit.models bits := by
  let pins := circuit.pinEquations
  have holds (bits : Fin names → Bool) :
      equationsHold pins bits ↔ ∀ name value, (name,value) ∈ circuit.fixed → bits name = value := by
    have equalTest : ∀ a b : Bool, Bool.xor a b = false ↔ a = b := by decide
    constructor
    · intro constraints name value known
      have eq := constraints _ (List.mem_map.mpr ⟨(name,value),known,rfl⟩)
      simpa [pinEquation,AffinePort.eval_variable,equalTest] using eq
    · intro fixed equation listed
      obtain ⟨⟨name,value⟩,known,rfl⟩ := List.mem_map.mp listed
      simpa [pinEquation,AffinePort.eval_variable,equalTest] using fixed name value known
  have gateList (bits : Fin names → Bool) :
      holdsGates circuit.gates bits ↔
        ∀ index, bits (circuit.gate index).output =
          (circuit.gate index).operation.eval (bits (circuit.gate index).left) (bits (circuit.gate index).right) := by
    constructor
    · intro all index
      exact all _ (List.getElem_mem index.isLt)
    · intro all gate listed
      obtain ⟨i,bound,rfl⟩ := List.mem_iff_getElem.mp listed
      exact all ⟨i,bound⟩
  have reduces : circuit.decideSatisfiable =
      Option.elim (AffineSeamTable.solve names pins) false (fun table => search table circuit.gates) := by
    unfold decideSatisfiable solveStats
    change ((AffineSeamTable.solve names pins).elim ⟨false,0⟩
      (fun table => searchStats table (affineFirst circuit.gates))).found = _
    cases ok : AffineSeamTable.solve names pins with
    | none => rfl
    | some state => exact search_perm state (affineFirst_perm circuit.gates)
  rw [reduces]
  cases evaluated : AffineSeamTable.solve names pins with
  | none =>
    simp only [Option.elim_none,Bool.false_eq_true,false_iff]
    rintro ⟨bits,_,fixed⟩
    obtain ⟨_,written,_⟩ := (AffineSeamTable.solve_iff ..).mpr ((holds bits).mpr fixed)
    rw [evaluated] at written
    contradiction
  | some table =>
    have adequate (bits : Fin names → Bool) : table.realizable bits ↔ equationsHold pins bits := by
      simpa [evaluated,equationsHold] using AffineSeamTable.solve_iff names pins bits
    simp only [Option.elim_some,search_iff,adequate,holds,gateList,models]
    exact ⟨fun ⟨bits,pins,gates⟩ => ⟨bits,gates,pins⟩,fun ⟨bits,gates,pins⟩ => ⟨bits,pins,gates⟩⟩

theorem decidePlanar_iff {rule : Rule} (encoding : LocalPolynomialRule rule)
    (supported : rule = life ∨ rule = highLife) (circuit : BooleanCircuit names) :
    circuit.decideSatisfiable = true ↔
      ∃ trace, (SpacetimeSystem rule).ValidOn (fun gate => gate ∈ circuit.layoutChecks) trace ∧
        circuit.layoutCondition.eval trace = true :=
  (decideSatisfiable_iff circuit).trans (layout_iff encoding supported circuit).symm

end BooleanCircuit

end CVLab

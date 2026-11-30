import CVLab.AffineSelectorCover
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

private def selectorsDetermine (table : AffineSeamTable names) (basis : List (AffinePort names))
    (gates : List (CircuitGate names)) : Prop :=
  ∀ gate ∈ gates, gate.operation = .and → table.Determines basis (AffinePort.coordinate gate.left)

private theorem feasibleReference (table : AffineSeamTable names) :
    ∃ values, table.realizable values :=
  ⟨fun port => (table.row port).eval (fun _ => false),fun _ => false,fun _ => rfl⟩

private theorem search_forced_bound (table : AffineSeamTable names) (gates : List (CircuitGate names))
    (forced : selectorsDetermine table [] gates) :
    (searchStats table gates).attempts ≤ 2*gates.length := by
  induction gates generalizing table with
  | nil => simp [searchStats]
  | cons gate rest ih =>
    let attempt (equations : List (AffinePort names)) :=
      tryAffineStep (table.imposeAll equations) (fun next => searchStats next rest)
    have cost (equations : List (AffinePort names)) : (attempt equations).attempts ≤ 2*rest.length+1 := by
      cases t : table.imposeAll equations with
      | none => simp [attempt,tryAffineStep,t]
      | some next =>
        have subset {values} (ok : next.realizable values) : table.realizable values :=
          ((AffineSeamTable.imposeAll_iff table equations values).mp ⟨next,t,ok⟩).1
        have forcedRest : selectorsDetermine next [] rest := by
          intro other listed nonlin a b fa fb agreement
          exact forced other (List.mem_cons_of_mem _ listed) nonlin a b (subset fa) (subset fb) agreement
        have continued := ih next forcedRest
        simpa [attempt,t,tryAffineStep] using Nat.add_le_add_right continued 1
    let low := attempt (lowEquations gate)
    let high := attempt (highEquations gate)
    change (if low.found then low else if gate.operation == .and then
      ⟨high.found,low.attempts+high.attempts⟩ else low).attempts ≤ 2*(rest.length+1)
    have reduced : low.attempts ≤ 2*(rest.length+1) := by
      have v : low.attempts ≤ 2*rest.length+1 := cost _
      omega
    cases enters : low.found with
    | true => simpa [enters] using reduced
    | false =>
      cases operator : gate.operation with
      | xor => simpa [enters,operator] using reduced
      | and =>
        have oneEmpty : table.imposeAll (lowEquations gate) = none ∨
            table.imposeAll (highEquations gate) = none := by
          cases before : table.imposeAll (lowEquations gate) with
          | none => exact Or.inl rfl
          | some t0 =>
            cases after : table.imposeAll (highEquations gate) with
            | none => exact Or.inr rfl
            | some t1 =>
              obtain ⟨a,admittedA⟩ := feasibleReference t0
              obtain ⟨b,admittedB⟩ := feasibleReference t1
              have lo := (AffineSeamTable.imposeAll_iff table _ a).mp ⟨t0,before,admittedA⟩
              have hi := (AffineSeamTable.imposeAll_iff table _ b).mp ⟨t1,after,admittedB⟩
              have valA := lo.2 (pinEquation gate.left false) (by simp [lowEquations,operator])
              have valB := hi.2 (pinEquation gate.left true) (by simp [highEquations])
              have same := forced gate List.mem_cons_self operator a b lo.1 hi.1 (by simp)
              simp only [AffinePort.eval_variable] at same
              have zero : a gate.left = false := by
                simpa only [pinEquation,AffinePort.eval_add,AffinePort.eval_variable,AffinePort.eval_constant,
                  Bool.xor_false] using valA
              have one : b gate.left = true := by
                simp only [pinEquation,AffinePort.eval_add,AffinePort.eval_variable,AffinePort.eval_constant,
                  Bool.xor_true] at valB
                cases h : b gate.left <;> simp_all
              rw [zero,one] at same
              contradiction
        have count : low.attempts+high.attempts ≤ 2*(rest.length+1) := by
          rcases oneEmpty with a | b
          · have once : low.attempts = 1 := by simp [low,attempt,a,tryAffineStep]
            have other : high.attempts ≤ 2*rest.length+1 := cost _
            omega
          · have once : high.attempts = 1 := by simp [high,attempt,b,tryAffineStep]
            have other : low.attempts ≤ 2*rest.length+1 := cost _
            omega
        simpa [enters,operator] using count

private def selectorEquation (row : AffinePort names) (bit : Bool) : AffinePort names :=
  row.add (AffinePort.constant names bit)

private theorem selectorEquation_iff (row : AffinePort names) (bit : Bool) (values : Fin names → Bool) :
    (selectorEquation row bit).eval values = false ↔ row.eval values = bit := by
  simp only [selectorEquation,AffinePort.eval_add,AffinePort.eval_constant]
  cases row.eval values <;> cases bit <;> decide

/-- Branch on the chosen affine readouts before processing the residual
    gates. The terminal search has forced selectors when the basis is exact. -/
def searchProjected (table : AffineSeamTable names) (gates : List (CircuitGate names)) :
    List (AffinePort names) → SearchResult
  | [] => searchStats table gates
  | row :: tail =>
    let low := tryAffineStep (table.impose (selectorEquation row false)) (fun t => searchProjected t gates tail)
    if low.found then low else
      let high := tryAffineStep (table.impose (selectorEquation row true)) (fun t => searchProjected t gates tail)
      ⟨high.found,low.attempts+high.attempts⟩

theorem searchProjected_iff (table : AffineSeamTable names) (gates : List (CircuitGate names))
    (basis : List (AffinePort names)) :
    (searchProjected table gates basis).found = true ↔
      ∃ values, table.realizable values ∧ holdsGates gates values := by
  induction basis generalizing table with
  | nil => exact search_iff table gates
  | cons row tail ih =>
    let attempt (b : Bool) :=
      tryAffineStep (table.impose (selectorEquation row b)) (fun t => searchProjected t gates tail)
    have trial (b : Bool) : (attempt b).found = true ↔
        ∃ values, table.realizable values ∧ holdsGates gates values ∧ row.eval values = b := by
      cases exactResult : table.impose (selectorEquation row b) with
      | none =>
        simp only [attempt,exactResult,tryAffineStep,Bool.false_eq_true,false_iff]
        rintro ⟨values,admitted,_,agrees⟩
        obtain ⟨_,same,_⟩ := (AffineSeamTable.impose_iff table _ values).mpr
          ⟨admitted,(selectorEquation_iff row b values).mpr agrees⟩
        rw [exactResult] at same
        contradiction
      | some next =>
        have relation (values : Fin names → Bool) :
            next.realizable values ↔ table.realizable values ∧ row.eval values = b := by
          simpa [exactResult,selectorEquation_iff] using
            AffineSeamTable.impose_iff table (selectorEquation row b) values
        simp only [attempt,exactResult,tryAffineStep,ih,relation]
        apply exists_congr
        intro values
        exact ⟨fun ⟨⟨already,reads⟩,passes⟩ => ⟨already,passes,reads⟩,
          fun ⟨already,passes,reads⟩ => ⟨⟨already,reads⟩,passes⟩⟩
    have formula : (searchProjected table gates (row :: tail)).found = ((attempt false).found || (attempt true).found) := by
      change (if (attempt false).found then (attempt false)
        else ⟨(attempt true).found,(attempt false).attempts+(attempt true).attempts⟩).found = _
      cases low : (attempt false).found <;> simp [low]
    rw [formula,Bool.or_eq_true,trial false,trial true]
    constructor
    · rintro (⟨values,feasible,valid,_⟩ | ⟨values,feasible,valid,_⟩) <;> exact ⟨values,feasible,valid⟩
    · rintro ⟨values,feasible,valid⟩
      cases b : row.eval values
      · exact Or.inl ⟨values,feasible,valid,b⟩
      · exact Or.inr ⟨values,feasible,valid,b⟩

private theorem selectorsDetermined_after {table next : AffineSeamTable names} (gates : List (CircuitGate names))
    (row : AffinePort names) (tail : List (AffinePort names)) (bit : Bool)
    (imposed : table.impose (selectorEquation row bit) = some next)
    (determines : selectorsDetermine table (row :: tail) gates) :
    selectorsDetermine next tail gates := by
  intro gate listed nonlin a b wa wb eqTail
  have one := (AffineSeamTable.impose_iff table _ a).mp ⟨next,imposed,wa⟩
  have two := (AffineSeamTable.impose_iff table _ b).mp ⟨next,imposed,wb⟩
  apply determines gate listed nonlin a b one.1 two.1
  intro other known
  rcases List.mem_cons.mp known with rfl | smaller
  · exact ((selectorEquation_iff _ _ _).mp one.2).trans ((selectorEquation_iff _ _ _).mp two.2).symm
  · exact eqTail other smaller

theorem searchProjected_attempts_bound (table : AffineSeamTable names) (gates : List (CircuitGate names))
    (basis : List (AffinePort names)) (determines : selectorsDetermine table basis gates) :
    (searchProjected table gates basis).attempts + 2 ≤ (2*gates.length+2)*2^basis.length := by
  induction basis generalizing table with
  | nil =>
    have counted := search_forced_bound table gates determines
    simp only [searchProjected,List.length_nil,Nat.pow_zero,Nat.mul_one]
    omega
  | cons row tail ih =>
    let cap := (2*gates.length+2)*2^tail.length
    let attempt (b : Bool) :=
      tryAffineStep (table.impose (selectorEquation row b)) (fun t => searchProjected t gates tail)
    have positive : 2 ≤ cap := by
      have power : 1 ≤ 2^tail.length := Nat.two_pow_pos _
      have expand := Nat.mul_le_mul_left (2*gates.length+2) power
      dsimp [cap]
      omega
    have cost (bit : Bool) : (attempt bit).attempts+1 ≤ cap := by
      cases compiled : table.impose (selectorEquation row bit) with
      | none => simpa [attempt,compiled,tryAffineStep] using positive
      | some next =>
        have bound := ih next (selectorsDetermined_after gates row tail bit compiled determines)
        simpa [attempt,compiled,tryAffineStep,cap,Nat.add_assoc] using bound
    have boundBoth : (attempt false).attempts+(attempt true).attempts+2 ≤ 2*cap := by
      have a := cost false
      have b := cost true
      omega
    have boundLow : (attempt false).attempts+2 ≤ 2*cap := by omega
    change (if (attempt false).found then (attempt false)
      else ⟨(attempt true).found,(attempt false).attempts+(attempt true).attempts⟩).attempts+2
      ≤ (2*gates.length+2)*2^(tail.length+1)
    rw [show (2*gates.length+2)*2^(tail.length+1) = 2*cap by dsimp [cap]; rw [Nat.pow_succ]; ac_rfl]
    cases starts : (attempt false).found
    · simpa [starts] using boundBoth
    · simpa [starts] using boundLow

/-- The equations imposed by pinned names and XOR gates. -/
def affineSystem (circuit : BooleanCircuit names) : List (AffinePort names) :=
  circuit.pinEquations ++ (circuit.gates.filter isAffineGate).map parityEquation

private def residualGates (circuit : BooleanCircuit names) : List (CircuitGate names) :=
  circuit.gates.filter (fun gate => !(isAffineGate gate))

private theorem residualLength (circuit : BooleanCircuit names) :
    circuit.residualGates.length = nonlinearCount circuit.gates := by
  unfold residualGates nonlinearCount
  rw [List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro gate _
  cases kind : gate.operation <;> simp [isAffineGate,kind]

private theorem systems_iff (circuit : BooleanCircuit names) (bits : Fin names → Bool) :
    equationsHold circuit.affineSystem bits ∧ holdsGates circuit.residualGates bits ↔ circuit.models bits := by
  have affine (gate : CircuitGate names) (kind : gate.operation = .xor) :
      (parityEquation gate).eval bits = false ↔
        bits gate.output = gate.operation.eval (bits gate.left) (bits gate.right) := by
    have law : ∀ a b c : Bool, Bool.xor (Bool.xor a b) c = false ↔ a = Bool.xor b c := by decide
    simp [parityEquation,AffinePort.eval_add,AffinePort.eval_variable,law,kind,BinaryGate.eval]
  have fixed (name : Fin names) (value : Bool) : (pinEquation name value).eval bits = false ↔ bits name = value := by
    have law : ∀ a b : Bool, Bool.xor a b = false ↔ a = b := by decide
    simp [pinEquation,AffinePort.eval_add,AffinePort.eval_variable,AffinePort.eval_constant,law]
  constructor
  · rintro ⟨linear,nonlinear⟩
    constructor
    · intro index
      have listed : circuit.gate index ∈ circuit.gates := List.getElem_mem index.isLt
      cases kind : (circuit.gate index).operation
      · simpa only [kind] using nonlinear _ (List.mem_filter.mpr ⟨listed,by simp [isAffineGate,kind]⟩)
      · simpa only [kind] using (affine _ kind).mp (linear _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨listed,by simp [isAffineGate,kind]⟩,rfl⟩)))
    · intro name value declared
      exact (fixed name value).mp (linear _ (List.mem_append_left _
        (List.mem_map.mpr ⟨(name,value),declared,rfl⟩)))
  · intro models
    have each (gate : CircuitGate names) (listed : gate ∈ circuit.gates) :
        bits gate.output = gate.operation.eval (bits gate.left) (bits gate.right) := by
      obtain ⟨i,bound,rfl⟩ := List.mem_iff_getElem.mp listed
      exact models.1 ⟨i,bound⟩
    constructor
    · intro eq listed
      rcases List.mem_append.mp listed with pin | parity
      · obtain ⟨⟨name,value⟩,has,rfl⟩ := List.mem_map.mp pin
        exact (fixed name value).mpr (models.2 name value has)
      · obtain ⟨gate,belongs,rfl⟩ := List.mem_map.mp parity
        obtain ⟨inside,xor⟩ := List.mem_filter.mp belongs
        exact (affine gate (beq_iff_eq.mp xor)).mpr (each gate inside)
    · intro gate member
      exact each gate (List.mem_filter.mp member).1

/-- Coordinate readouts at the currently chosen AND inputs. -/
def selectorRows (circuit : BooleanCircuit names) : List (AffinePort names) :=
  circuit.residualGates.map fun gate => AffinePort.coordinate gate.left

/-- First solve the affine subsystem, then choose independent left inputs
    of AND gates on its solution space. Return the number of selected bits
    together with the search counts after affine preprocessing. -/
def projectedSolveStats (circuit : BooleanCircuit names) : SearchResult × Nat :=
  match AffineSeamTable.solve names circuit.affineSystem with
  | none => (⟨false,0⟩,0)
  | some solution =>
    let basis := solution.projectionBasis circuit.selectorRows
    (searchProjected solution circuit.residualGates basis,basis.length)

theorem projected_satisfiable_iff (circuit : BooleanCircuit names) :
    (circuit.projectedSolveStats.1).found = true ↔ ∃ bits, circuit.models bits := by
  unfold projectedSolveStats
  cases evaluated : AffineSeamTable.solve names circuit.affineSystem with
  | none =>
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨bits,valid⟩
    have allowed := ((systems_iff circuit bits).mpr valid).1
    obtain ⟨_,computed,_⟩ := (AffineSeamTable.solve_iff names circuit.affineSystem bits).mpr allowed
    rw [evaluated] at computed
    contradiction
  | some solution =>
    have represents (bits : Fin names → Bool) :
        solution.realizable bits ↔ equationsHold circuit.affineSystem bits := by
      simpa [evaluated,equationsHold] using AffineSeamTable.solve_iff names circuit.affineSystem bits
    simp only [searchProjected_iff,represents,systems_iff]

theorem projected_attempts_bound (circuit : BooleanCircuit names) :
    let stats := circuit.projectedSolveStats
    stats.2 ≤ nonlinearCount circuit.gates ∧
      stats.1.attempts+2 ≤ (2*nonlinearCount circuit.gates+2)*2^stats.2 := by
  unfold projectedSolveStats
  cases computed : AffineSeamTable.solve names circuit.affineSystem with
  | none => simp
  | some solution =>
    let basis := solution.projectionBasis circuit.selectorRows
    have covers := (solution.projectionBasis_exact circuit.selectorRows).2.1
    have sufficient : selectorsDetermine solution basis circuit.residualGates := by
      intro gate listed _
      exact covers _ (List.mem_map.mpr ⟨gate,listed,rfl⟩)
    have width := solution.projectionBasis_length circuit.selectorRows
    have work := searchProjected_attempts_bound solution circuit.residualGates basis sufficient
    simp only [selectorRows,List.length_map,residualLength] at width
    rw [residualLength] at work
    exact ⟨width,work⟩

theorem projectedPlanar_iff {rule : Rule} (encoding : LocalPolynomialRule rule)
    (supported : rule = life ∨ rule = highLife) (circuit : BooleanCircuit names) :
    (circuit.projectedSolveStats.1).found = true ↔
      ∃ trace, (SpacetimeSystem rule).ValidOn (fun gate => gate ∈ circuit.layoutChecks) trace ∧
        circuit.layoutCondition.eval trace = true :=
  (projected_satisfiable_iff circuit).trans (layout_iff encoding supported circuit).symm

private def flipInputs (gate : CircuitGate names) : CircuitGate names :=
  {gate with left := gate.right, right := gate.left}

private def orientedGate (reverse : CircuitGate names → Bool) (gate : CircuitGate names) : CircuitGate names :=
  if reverse gate then flipInputs gate else gate

/-- The selector of an AND may be chosen at either input. Reorienting the
    gate only changes the split used by the solver, even with shared signals. -/
def orient (circuit : BooleanCircuit names) (reverse : CircuitGate names → Bool) : BooleanCircuit names :=
  {circuit with gates := circuit.gates.map (orientedGate reverse)}

private theorem holds_oriented_iff (gates : List (CircuitGate names)) (reverse : CircuitGate names → Bool)
    (bits : Fin names → Bool) : holdsGates (gates.map (orientedGate reverse)) bits ↔ holdsGates gates bits := by
  have gate_eq (gate : CircuitGate names) :
      bits (orientedGate reverse gate).output =
        (orientedGate reverse gate).operation.eval (bits (orientedGate reverse gate).left)
          (bits (orientedGate reverse gate).right) ↔
      bits gate.output = gate.operation.eval (bits gate.left) (bits gate.right) := by
    cases selected : reverse gate
    · simp [orientedGate,selected]
    · cases kind : gate.operation
      · simp [orientedGate,selected,flipInputs,kind,BinaryGate.eval,Bool.and_comm]
      · simp [orientedGate,selected,flipInputs,kind,BinaryGate.eval,Bool.xor_comm]
  constructor
  · intro scheduled gate known
    exact (gate_eq gate).mp (scheduled _ (List.mem_map.mpr ⟨gate,known,rfl⟩))
  · intro original gate known
    obtain ⟨prior,member,rfl⟩ := List.mem_map.mp known
    exact (gate_eq prior).mpr (original prior member)

theorem orient_models_iff (circuit : BooleanCircuit names) (reverse : CircuitGate names → Bool)
    (bits : Fin names → Bool) :
    (circuit.orient reverse).models bits ↔ circuit.models bits := by
  have asList (one : BooleanCircuit names) :
      one.models bits ↔ holdsGates one.gates bits ∧
        ∀ name value, (name,value) ∈ one.fixed → bits name = value := by
    constructor
    · intro models
      refine ⟨?_,models.2⟩
      intro gate member
      obtain ⟨index,bound,rfl⟩ := List.mem_iff_getElem.mp member
      exact models.1 ⟨index,bound⟩
    · rintro ⟨gates,pins⟩
      exact ⟨fun index => gates _ (List.getElem_mem index.isLt),pins⟩
  rw [asList,asList]
  exact and_congr_left' (holds_oriented_iff circuit.gates reverse bits)

theorem projected_orient_found (circuit : BooleanCircuit names) (reverse : CircuitGate names → Bool) :
    ((circuit.orient reverse).projectedSolveStats.1).found = circuit.projectedSolveStats.1.found := by
  apply Bool.eq_iff_iff.mpr
  simp only [projected_satisfiable_iff,orient_models_iff]

/-- Choosing allowed coordinates on all left inputs after reorientation is
    exactly the vertex-cover condition on the AND operand pairs. -/
theorem orientSelectors_iff (circuit : BooleanCircuit names) (allowed : Fin names → Bool) :
    (∃ reverse : CircuitGate names → Bool, ∀ gate ∈ (circuit.orient reverse).gates,
      gate.operation = .and → allowed gate.left = true) ↔
    ∀ gate ∈ circuit.gates, gate.operation = .and →
      allowed gate.left = true ∨ allowed gate.right = true := by
  constructor
  · rintro ⟨reverse,uses⟩ gate listed kind
    have inLayout : orientedGate reverse gate ∈ (circuit.orient reverse).gates :=
      List.mem_map.mpr ⟨gate,listed,rfl⟩
    have kept := uses _ inLayout (by
      cases switch : reverse gate <;> simp [orientedGate,switch,flipInputs,kind])
    cases switch : reverse gate
    · exact Or.inl (by simpa [orientedGate,switch] using kept)
    · exact Or.inr (by simpa [orientedGate,switch,flipInputs] using kept)
  · intro covers
    let reverse (gate : CircuitGate names) := !(allowed gate.left)
    refine ⟨reverse,?_⟩
    intro after listed active
    obtain ⟨gate,belongs,rfl⟩ := List.mem_map.mp listed
    cases read : allowed gate.left with
    | false =>
      have andGate : gate.operation = .and := by simpa [orientedGate,reverse,read,flipInputs] using active
      have other := (covers gate belongs andGate).resolve_left (by simp [read])
      simpa [orientedGate,reverse,read,flipInputs] using other
    | true => simp [orientedGate,reverse,read]

def selectorPairs (circuit : BooleanCircuit names) : List (SelectorPair names) :=
  circuit.residualGates.map fun gate =>
    (AffinePort.coordinate gate.left,AffinePort.coordinate gate.right)

private theorem residual_iff (circuit : BooleanCircuit names) (gate : CircuitGate names) :
    gate ∈ circuit.residualGates ↔ gate ∈ circuit.gates ∧ gate.operation = .and := by
  cases kind : gate.operation <;> simp [residualGates,isAffineGate,kind]

private theorem coversPairs_iff (circuit : BooleanCircuit names) (table : AffineSeamTable names)
    (basis : List (AffinePort names)) :
    table.CoversSelectors basis circuit.selectorPairs ↔
      ∀ gate ∈ circuit.gates, gate.operation = .and →
        table.Determines basis (AffinePort.coordinate gate.left) ∨
          table.Determines basis (AffinePort.coordinate gate.right) := by
  constructor
  · intro covered gate listed kind
    exact covered _ (List.mem_map.mpr ⟨gate,(circuit.residual_iff gate).mpr ⟨listed,kind⟩,rfl⟩)
  · intro covered edge listed
    obtain ⟨gate,actual,rfl⟩ := List.mem_map.mp listed
    obtain ⟨listed,kind⟩ := (circuit.residual_iff gate).mp actual
    exact covered gate listed kind

private theorem knowsRows_iff (circuit : BooleanCircuit names) (table : AffineSeamTable names)
    (basis : List (AffinePort names)) :
    (∀ row ∈ circuit.selectorRows, table.Determines basis row) ↔
      ∀ gate ∈ circuit.gates, gate.operation = .and → table.Determines basis (AffinePort.coordinate gate.left) := by
  constructor
  · intro reads gate listed kind
    exact reads _ (List.mem_map.mpr ⟨gate,(circuit.residual_iff gate).mpr ⟨listed,kind⟩,rfl⟩)
  · intro reads row listed
    obtain ⟨gate,actual,rfl⟩ := List.mem_map.mp listed
    obtain ⟨listed,kind⟩ := (circuit.residual_iff gate).mp actual
    exact reads gate listed kind

private theorem covers_iff_orient (circuit : BooleanCircuit names) (table : AffineSeamTable names)
    (basis : List (AffinePort names)) :
    table.CoversSelectors basis circuit.selectorPairs ↔
      ∃ reverse, ∀ row ∈ (circuit.orient reverse).selectorRows, table.Determines basis row := by
  have equivalent := circuit.orientSelectors_iff (fun name => table.determines basis (AffinePort.coordinate name))
  simpa only [AffineSeamTable.determines_iff,← knowsRows_iff,← coversPairs_iff] using equivalent.symm

/-- A selector cover of the stated size exists exactly when some orientation
    attains that projection rank on the given affine solution space. -/
theorem selectorCover_rank_iff (circuit : BooleanCircuit names) (table : AffineSeamTable names) (budget : Nat) :
    (table.searchSelectorCover circuit.selectorPairs budget []).basis.isSome = true ↔
      ∃ reverse, (table.projectionBasis (circuit.orient reverse).selectorRows).length ≤ budget := by
  rw [table.searchSelectorCover_iff]
  constructor
  · rintro ⟨basis,width,covered⟩
    obtain ⟨reverse,reads⟩ := (circuit.covers_iff_orient table basis).mp covered
    exact ⟨reverse,Nat.le_trans (table.projectionBasis_minimal _ _ reads) width⟩
  · rintro ⟨reverse,width⟩
    let rows := (circuit.orient reverse).selectorRows
    exact ⟨table.projectionBasis rows,width,
      (circuit.covers_iff_orient table _).mpr ⟨reverse,(table.projectionBasis_exact rows).2.1⟩⟩

private def coverOrientation (table : AffineSeamTable names) (basis : List (AffinePort names))
    (gate : CircuitGate names) : Bool :=
  !(table.determines basis (AffinePort.coordinate gate.left))

private theorem coverOrientedDetermines (circuit : BooleanCircuit names) (table : AffineSeamTable names)
    (basis : List (AffinePort names)) (covered : table.CoversSelectors basis circuit.selectorPairs) :
    selectorsDetermine table basis (circuit.residualGates.map (orientedGate (coverOrientation table basis))) := by
  intro gate listed _
  obtain ⟨prior,actual,rfl⟩ := List.mem_map.mp listed
  obtain ⟨listed,kind⟩ := (circuit.residual_iff prior).mp actual
  have allows := (circuit.coversPairs_iff table basis).mp covered prior listed kind
  cases known : table.determines basis (AffinePort.coordinate prior.left)
  · have right := allows.resolve_left (fun left =>
      Bool.noConfusion (known.symm.trans ((table.determines_iff basis _).mpr left)))
    simpa [orientedGate,coverOrientation,flipInputs,known] using right
  · simpa [orientedGate,coverOrientation,known] using (table.determines_iff basis _).mp known

private def searchWithCover (circuit : BooleanCircuit names) (table : AffineSeamTable names)
    (basis : List (AffinePort names)) : SearchResult :=
  searchProjected table (circuit.residualGates.map (orientedGate (coverOrientation table basis))) basis

private theorem searchWithCover_exact (circuit : BooleanCircuit names) (table : AffineSeamTable names)
    (compiled : AffineSeamTable.solve names circuit.affineSystem = some table) (basis : List (AffinePort names))
    (covered : table.CoversSelectors basis circuit.selectorPairs) :
    ((circuit.searchWithCover table basis).found = true ↔ ∃ bits, circuit.models bits) ∧
      (circuit.searchWithCover table basis).attempts+2 ≤ (2*nonlinearCount circuit.gates+2)*2^basis.length := by
  constructor
  · have represents (bits : Fin names → Bool) : table.realizable bits ↔ equationsHold circuit.affineSystem bits := by
      simpa [compiled,equationsHold] using AffineSeamTable.solve_iff names circuit.affineSystem bits
    simp only [searchWithCover,searchProjected_iff,represents,holds_oriented_iff,systems_iff]
  · have enough := circuit.coverOrientedDetermines table basis covered
    simpa only [searchWithCover,List.length_map,residualLength] using searchProjected_attempts_bound table _ basis enough

private theorem noModels_of_affineFailure (circuit : BooleanCircuit names)
    (failed : AffineSeamTable.solve names circuit.affineSystem = none) :
    ¬ ∃ bits, circuit.models bits := by
  rintro ⟨bits,valid⟩
  have allowed := ((systems_iff circuit bits).mpr valid).1
  obtain ⟨_,computed,_⟩ := (AffineSeamTable.solve_iff names circuit.affineSystem bits).mpr allowed
  rw [failed] at computed
  contradiction

/-- An insufficient rank budget yields none. A returned answer is a
    satisfiability result, including false when the affine subsystem fails. -/
@[nospecialize] def budgetedSolve (circuit : BooleanCircuit names) (budget : Nat) : Option (SearchResult × Nat) :=
  match AffineSeamTable.solve names circuit.affineSystem with
  | none => some (⟨false,0⟩,0)
  | some table =>
    ((table.searchSelectorCover circuit.selectorPairs budget []).basis).map fun basis =>
      (circuit.searchWithCover table basis,basis.length)

theorem budgetedSolve_available_iff (circuit : BooleanCircuit names) (budget : Nat)
    {table : AffineSeamTable names}
    (compiled : AffineSeamTable.solve names circuit.affineSystem = some table) :
    (circuit.budgetedSolve budget).isSome = true ↔
      ∃ reverse, (table.projectionBasis (circuit.orient reverse).selectorRows).length ≤ budget := by
  rw [← circuit.selectorCover_rank_iff table budget,budgetedSolve,compiled]
  change (Option.map _ (table.searchSelectorCover circuit.selectorPairs budget []).basis).isSome = true ↔ _
  cases (table.searchSelectorCover circuit.selectorPairs budget []).basis <;> rfl

theorem budgetedSolve_exact (circuit : BooleanCircuit names) (budget : Nat) {answer : SearchResult × Nat}
    (run : circuit.budgetedSolve budget = some answer) :
    (answer.1.found = true ↔ ∃ bits, circuit.models bits) ∧
      answer.2 ≤ budget ∧ answer.1.attempts+2 ≤ (2*nonlinearCount circuit.gates+2)*2^answer.2 := by
  unfold budgetedSolve at run
  cases compiled : AffineSeamTable.solve names circuit.affineSystem with
  | none =>
    simp only [compiled,Option.some.injEq] at run
    subst answer
    simp [circuit.noModels_of_affineFailure compiled]
  | some table =>
    cases cover : (table.searchSelectorCover circuit.selectorPairs budget []).basis with
    | none => simp [compiled,cover] at run
    | some basis =>
      simp only [compiled,cover] at run
      cases run
      obtain ⟨width,covered,_,_⟩ := table.searchSelectorCover_solution circuit.selectorPairs budget basis cover
      have ⟨exactDecision,cost⟩ := circuit.searchWithCover_exact table compiled basis covered
      exact ⟨exactDecision,width,cost⟩

theorem budgetedPlanar_iff {rule : Rule} (encoding : LocalPolynomialRule rule)
    (supported : rule = life ∨ rule = highLife) (circuit : BooleanCircuit names) (budget : Nat)
    {answer : SearchResult × Nat} (run : circuit.budgetedSolve budget = some answer) :
    answer.1.found = true ↔
      ∃ trace, (SpacetimeSystem rule).ValidOn (fun gate => gate ∈ circuit.layoutChecks) trace ∧
        circuit.layoutCondition.eval trace = true :=
  (circuit.budgetedSolve_exact budget run).1.trans (layout_iff encoding supported circuit).symm

structure OptimalSearchResult where
  search : SearchResult
  rank : Nat
  coverVisits : Nat

/-- Optimize the independent selectors after solving the affine subsystem.
    The two counters distinguish selection from the satisfiability search. -/
@[nospecialize] def optimalSolveStats (circuit : BooleanCircuit names) : OptimalSearchResult :=
  match AffineSeamTable.solve names circuit.affineSystem with
  | none => ⟨⟨false,0⟩,0,0⟩
  | some table =>
    let cover := table.minimumSelectorCover circuit.selectorPairs
    let basis := cover.basis.getD []
    ⟨circuit.searchWithCover table basis,basis.length,cover.visited⟩

theorem optimalSolveStats_exact (circuit : BooleanCircuit names) :
    let result := circuit.optimalSolveStats
    (result.search.found = true ↔ ∃ bits, circuit.models bits) ∧
      result.coverVisits+2 ≤ 2^(result.rank+2) ∧
      result.search.attempts+2 ≤ (2*nonlinearCount circuit.gates+2)*2^result.rank := by
  unfold optimalSolveStats
  cases compiled : AffineSeamTable.solve names circuit.affineSystem with
  | none => simp [circuit.noModels_of_affineFailure compiled]
  | some table =>
    obtain ⟨basis,valid,covered,_,visits⟩ := table.minimumSelectorCover_exact circuit.selectorPairs
    obtain ⟨decides,cost⟩ := circuit.searchWithCover_exact table compiled basis covered
    simpa [valid] using And.intro decides (And.intro visits cost)

theorem optimalSolveStats_minimizes (circuit : BooleanCircuit names) {table : AffineSeamTable names}
    (compiled : AffineSeamTable.solve names circuit.affineSystem = some table) :
    let rank := circuit.optimalSolveStats.rank
    (∃ reverse, (table.projectionBasis (circuit.orient reverse).selectorRows).length = rank) ∧
    (∀ reverse, rank ≤ (table.projectionBasis (circuit.orient reverse).selectorRows).length) := by
  obtain ⟨basis,valid,covered,minimal,_⟩ := table.minimumSelectorCover_exact circuit.selectorPairs
  have lower (reverse : CircuitGate names → Bool) :
      basis.length ≤ (table.projectionBasis (circuit.orient reverse).selectorRows).length := by
    let rows := (circuit.orient reverse).selectorRows
    exact minimal _ ((circuit.covers_iff_orient table _).mpr ⟨reverse,(table.projectionBasis_exact rows).2.1⟩)
  obtain ⟨reverse,reads⟩ := (circuit.covers_iff_orient table basis).mp covered
  have equal : (table.projectionBasis (circuit.orient reverse).selectorRows).length = basis.length :=
    Nat.le_antisymm (table.projectionBasis_minimal _ _ reads) (lower reverse)
  simpa [optimalSolveStats,compiled,valid] using And.intro (Exists.intro reverse equal) lower

theorem optimalPlanar_iff {rule : Rule} (encoding : LocalPolynomialRule rule)
    (supported : rule = life ∨ rule = highLife) (circuit : BooleanCircuit names) :
    circuit.optimalSolveStats.search.found = true ↔
      ∃ trace, (SpacetimeSystem rule).ValidOn (fun gate => gate ∈ circuit.layoutChecks) trace ∧
        circuit.layoutCondition.eval trace = true :=
  (circuit.optimalSolveStats_exact).1.trans (layout_iff encoding supported circuit).symm

end BooleanCircuit

end CVLab

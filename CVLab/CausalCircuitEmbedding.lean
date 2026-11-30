import CVLab.CausalSynthesis

namespace CVLab

inductive BinaryGate
  | and
  | xor
  deriving DecidableEq, Repr

def BinaryGate.eval : BinaryGate → Bool → Bool → Bool
  | .and => Bool.and
  | .xor => Bool.xor

structure CircuitGate (names : Nat) where
  operation : BinaryGate
  left : Fin names
  right : Fin names
  output : Fin names

/-- All signals are existentially assigned. A circuit can reuse signals
    across gates, and fixed signals express inputs, constants or outputs. -/
structure BooleanCircuit (names : Nat) where
  gates : List (CircuitGate names)
  fixed : List (Fin names × Bool)

namespace BooleanCircuit

variable {names : Nat}

def gate (circuit : BooleanCircuit names) (index : Fin circuit.gates.length) : CircuitGate names :=
  circuit.gates.get index

def models (circuit : BooleanCircuit names) (bits : Fin names → Bool) : Prop :=
  (∀ index, bits (circuit.gate index).output =
    (circuit.gate index).operation.eval (bits (circuit.gate index).left) (bits (circuit.gate index).right)) ∧
  ∀ name value, (name,value) ∈ circuit.fixed → bits name = value

private def origin (index : Nat) : Point := (4*(index : Int),0)

private def check (index : Nat) : SpacetimeSite := (0,origin index)

private def signal (name : Fin names) : SpacetimeSite := (2,(name.val,0))

private def leftOffset : Point := (-1,0)
private def rightOffset : Point := (1,0)
private def offsets : List Point := (0,0) :: moore

private def template (kind : BinaryGate) (a b : Bool) : Config :=
  fun offset => if offset = leftOffset then a else if offset = rightOffset then b else
    (offset == (0,-1)) || (kind == .xor && (offset == (0,1)))

private theorem template_step (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (kind : BinaryGate) (a b : Bool) : step rule (template kind a b) (0,0) = kind.eval a b := by
  rcases supported with rfl | rfl <;> cases kind <;> cases a <;> cases b <;> decide +kernel

private theorem offsetIn (d : Point) (listed : d ∈ offsets) : within 1 (0,0) d := by
  rcases List.mem_cons.mp listed with rfl | neighbor
  · decide
  · exact moore_bounds neighbor

private theorem placed (index : Nat) (d : Point) (listed : d ∈ offsets) :
    within 1 (origin index) (add (origin index) d) := by
  have relative := offsetIn d listed
  simp only [add,origin]
  omega

private theorem gates_separate {length : Nat} (a b : Fin length) (point : Point)
    (nearA : within 1 (origin a.val) point) (nearB : within 1 (origin b.val) point) : a = b := by
  apply Fin.ext
  simp only [origin] at nearA nearB
  omega

private theorem update_from_template (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (index : Nat) (kind : BinaryGate) (a b : Bool) (input : Config)
    (incoming : ∀ d ∈ offsets, input (add (origin index) d) = template kind a b d) :
    step rule input (origin index) = kind.eval a b := by
  have center := incoming (0,0) List.mem_cons_self
  have point : add (origin index) (0,0) = origin index := by
    simp [add]
  rw [point] at center
  have neighbors : neighborCount input (origin index) = neighborCount (template kind a b) (0,0) := by
    unfold neighborCount
    apply congrArg List.length
    apply List.filter_congr
    intro d member
    have atZero : add (0,0) d = d := by cases d; simp [add]
    rw [atZero,incoming d (List.mem_cons_of_mem _ member)]
  unfold step
  rw [center,neighbors]
  simpa only [step] using template_step rule supported kind a b

def layoutChecks (circuit : BooleanCircuit names) : List SpacetimeSite :=
  (List.finRange circuit.gates.length).map fun index => check index.val

private def gateConnections (circuit : BooleanCircuit names) (i : Fin circuit.gates.length) :
    List (SpacetimeSite × SpacetimeSite) :=
  let spec := circuit.gate i
  [((0,add (origin i.val) leftOffset),signal spec.left),
   ((0,add (origin i.val) rightOffset),signal spec.right),
   (causalOutput (check i.val),signal spec.output)]

private def gatePinValues (circuit : BooleanCircuit names) (i : Fin circuit.gates.length) :
    List (SpacetimeSite × Bool) :=
  (offsets.filter fun d => d != leftOffset && d != rightOffset).map fun d =>
    ((0,add (origin i.val) d),template (circuit.gate i).operation false false d)

def layoutConnections (circuit : BooleanCircuit names) : List (SpacetimeSite × SpacetimeSite) :=
  (List.finRange circuit.gates.length).flatMap circuit.gateConnections

def layoutPins (circuit : BooleanCircuit names) : List (SpacetimeSite × Bool) :=
  (List.finRange circuit.gates.length).flatMap circuit.gatePinValues ++
    circuit.fixed.map (fun (name,value) => (signal name,value))

private def pinCondition (pins : List (SpacetimeSite × Bool)) : BooleanPolynomial SpacetimeSite :=
  pins.foldr (fun (site,value) rest => .mul (.add (.var site) (.const (!value))) rest) (.const true)

private theorem pinCondition_iff (pins : List (SpacetimeSite × Bool)) (trace : Trace) :
    (pinCondition pins).eval trace = true ↔
      ∀ site value, (site,value) ∈ pins → trace site = value := by
  induction pins with
  | nil => simp [pinCondition,BooleanPolynomial.eval]
  | cons head tail ih =>
    rcases head with ⟨site,value⟩
    have law : ∀ a b : Bool, Bool.xor a (!b) = true ↔ a = b := by decide
    simp only [pinCondition,List.foldr_cons,BooleanPolynomial.eval,Bool.and_eq_true_iff,law,List.mem_cons] at *
    constructor
    · rintro ⟨fixed,agrees⟩ other target (same | member)
      · cases same
        exact fixed
      · exact (ih.mp agrees) other target member
    · intro all
      exact ⟨all site value (Or.inl rfl),ih.mpr (fun s v member => all s v (Or.inr member))⟩

def layoutCondition (circuit : BooleanCircuit names) : BooleanPolynomial SpacetimeSite :=
  .mul (pinCondition circuit.layoutPins) (causalConnections circuit.layoutConnections)

private theorem layoutCondition_iff (circuit : BooleanCircuit names) (trace : Trace) :
    circuit.layoutCondition.eval trace = true ↔
      (∀ site value, (site,value) ∈ circuit.layoutPins → trace site = value) ∧
      ∀ first second, (first,second) ∈ circuit.layoutConnections → trace first = trace second := by
  simp only [layoutCondition,BooleanPolynomial.eval,Bool.and_eq_true_iff,pinCondition_iff,causalConnections_iff]

private theorem allIndices {count : Nat} (index : Fin count) : index ∈ List.finRange count :=
  List.mem_ofFn.mpr ⟨index,rfl⟩

theorem layoutChecks_length (circuit : BooleanCircuit names) :
    circuit.layoutChecks.length = circuit.gates.length := by simp [layoutChecks]

private theorem uniform_flatMap_length {Input Result : Type} (items : List Input)
    (f : Input → List Result) (count : Nat) (uniform : ∀ item, (f item).length = count) :
    (items.flatMap f).length = count*items.length := by
  induction items with
  | nil => simp
  | cons item tail ih =>
    simp [List.flatMap_cons,List.length_append,uniform,ih,Nat.mul_succ,Nat.add_comm]

theorem layoutConnections_length (circuit : BooleanCircuit names) :
    circuit.layoutConnections.length = 3*circuit.gates.length := by
  unfold layoutConnections
  rw [uniform_flatMap_length _ _ 3 (fun _ => rfl),List.length_finRange]

theorem layoutPins_length (circuit : BooleanCircuit names) :
    circuit.layoutPins.length = 7*circuit.gates.length + circuit.fixed.length := by
  unfold layoutPins
  rw [List.length_append,List.length_map,uniform_flatMap_length _ _ 7 (fun _ => rfl),List.length_finRange]

private theorem pinCondition_variables (pins : List (SpacetimeSite × Bool)) :
    (pinCondition pins).variables.length = pins.length := by
  induction pins with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨site,value⟩
    simp [pinCondition,BooleanPolynomial.variables] at ih ⊢
    omega

private theorem causalConnections_variables (joins : List (SpacetimeSite × SpacetimeSite)) :
    (causalConnections joins).variables.length = 2*joins.length := by
  induction joins with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨a,b⟩
    simp [causalConnections,BooleanPolynomial.variables] at ih ⊢
    omega

theorem layoutCondition_variables (circuit : BooleanCircuit names) :
    circuit.layoutCondition.variables.length = 13*circuit.gates.length + circuit.fixed.length := by
  unfold layoutCondition
  rw [BooleanPolynomial.variables,List.length_append,pinCondition_variables,causalConnections_variables,
    layoutPins_length,layoutConnections_length]
  omega

private theorem gateConn_mem (circuit : BooleanCircuit names) (i : Fin circuit.gates.length)
    {pair : SpacetimeSite × SpacetimeSite} (listed : pair ∈ circuit.gateConnections i) :
    pair ∈ circuit.layoutConnections :=
  List.mem_flatMap.mpr ⟨i,allIndices i,listed⟩

private theorem gatePin_mem (circuit : BooleanCircuit names) (i : Fin circuit.gates.length)
    {pair : SpacetimeSite × Bool} (listed : pair ∈ circuit.gatePinValues i) :
    pair ∈ circuit.layoutPins :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,allIndices i,listed⟩)

private theorem check_mem (circuit : BooleanCircuit names) (i : Fin circuit.gates.length) :
    check i.val ∈ circuit.layoutChecks := List.mem_map.mpr ⟨i,allIndices i,rfl⟩

private theorem recognize (circuit : BooleanCircuit names) (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (trace : Trace) (valid : (SpacetimeSystem rule).ValidOn (fun gate => gate ∈ circuit.layoutChecks) trace)
    (holds : circuit.layoutCondition.eval trace = true) :
    circuit.models (fun name => trace (signal name)) := by
  obtain ⟨fixed,links⟩ := (layoutCondition_iff circuit trace).mp holds
  constructor
  · intro i
    let spec := circuit.gate i
    have connectedLeft : trace (0,add (origin i.val) leftOffset) = trace (signal spec.left) :=
      links _ _ (gateConn_mem circuit i (by simp [gateConnections,spec]))
    have connectedRight : trace (0,add (origin i.val) rightOffset) = trace (signal spec.right) :=
      links _ _ (gateConn_mem circuit i (by simp [gateConnections,spec]))
    have connectedOutput : trace (causalOutput (check i.val)) = trace (signal spec.output) :=
      links _ _ (gateConn_mem circuit i (by simp [gateConnections,spec]))
    have values (d : Point) (listed : d ∈ offsets) :
        trace (0,add (origin i.val) d) =
          template spec.operation (trace (signal spec.left)) (trace (signal spec.right)) d := by
      by_cases left : d = leftOffset
      · subst d
        simpa only [template,if_pos rfl] using connectedLeft
      · by_cases right : d = rightOffset
        · subst d
          simpa only [template,if_neg left,if_pos rfl] using connectedRight
        · have pin := fixed (0,add (origin i.val) d) (template spec.operation false false d)
            (gatePin_mem circuit i (List.mem_map.mpr ⟨d,List.mem_filter.mpr
              ⟨listed,by simp [left,right]⟩,rfl⟩))
          simpa only [template,if_neg left,if_neg right] using pin
    have update : trace (causalOutput (check i.val)) = step rule (layer trace 0) (origin i.val) :=
      valid (check i.val) (check_mem circuit i)
    exact connectedOutput.symm.trans (update.trans (update_from_template rule supported i.val _ _ _ (layer trace 0) values))
  · intro name value member
    exact fixed (signal name) value (List.mem_append_right _ (List.mem_map.mpr ⟨(name,value),member,rfl⟩))

private theorem signal_unwritten (circuit : BooleanCircuit names) (name : Fin names) :
    causalWritten circuit.layoutChecks.contains (signal name) = false := by
  apply Bool.eq_false_iff.mpr
  intro written
  change circuit.layoutChecks.contains (1,(name.val,0)) = true at written
  obtain ⟨index,_,same⟩ := List.mem_map.mp (List.contains_iff_mem.mp written)
  have wrongTime : 0 = 1 := congrArg Prod.fst same
  contradiction

private theorem realize {rule : Rule} (encoding : LocalPolynomialRule rule)
    (supported : rule = life ∨ rule = highLife) (circuit : BooleanCircuit names) (bits : Fin names → Bool)
    (valid : circuit.models bits) :
    ∃ trace, (SpacetimeSystem rule).ValidOn (fun gate => gate ∈ circuit.layoutChecks) trace ∧
      circuit.layoutCondition.eval trace = true := by
  classical
  let near (point : Point) := ∃ i : Fin circuit.gates.length, within 1 (origin i.val) point
  let signalAt (point : Point) := ∃ name : Fin names, (signal name).2 = point
  let boundary : Trace := fun site =>
    if site.1 = 0 then
      if h : near site.2 then
        let i := Classical.choose h
        let spec := circuit.gate i
        template spec.operation (bits spec.left) (bits spec.right) (sub site.2 (origin i.val))
      else false
    else if site.1 = 2 then
      if h : signalAt site.2 then bits (Classical.choose h) else false
    else false
  let trace := causalTrace encoding circuit.layoutChecks.contains boundary
  have input (i : Fin circuit.gates.length) (d : Point) (member : d ∈ offsets) :
      trace (0,add (origin i.val) d) =
        template (circuit.gate i).operation (bits (circuit.gate i).left) (bits (circuit.gate i).right) d := by
    have read := causalTrace_unwritten encoding circuit.layoutChecks.contains boundary
      (0,add (origin i.val) d) rfl
    have present : near (add (origin i.val) d) := ⟨i,placed i.val d member⟩
    have chosen : Classical.choose present = i :=
      gates_separate _ _ _ (Classical.choose_spec present) (placed i.val d member)
    have relative : sub (add (origin i.val) d) (origin i.val) = d := by
      rcases d with ⟨x,y⟩
      apply Prod.ext <;> simp [sub,add,origin] <;> omega
    rw [show trace (0,add (origin i.val) d) = boundary (0,add (origin i.val) d) from read]
    simp only [boundary,if_pos rfl,dif_pos present,chosen,relative]
  have signalValue (name : Fin names) : trace (signal name) = bits name := by
    have external := causalTrace_unwritten encoding circuit.layoutChecks.contains boundary _ (signal_unwritten circuit name)
    have existsSignal : signalAt (signal name).2 := ⟨name,rfl⟩
    have chosen : Classical.choose existsSignal = name := by
      have same := congrArg Prod.fst (Classical.choose_spec existsSignal)
      apply Fin.ext
      change ((Classical.choose existsSignal).val : Int) = (name.val : Int) at same
      omega
    rw [show trace (signal name) = boundary (signal name) from external]
    change (if (2 : Nat) = 0 then _ else if (2 : Nat) = 2 then
      if h : signalAt (signal name).2 then bits (Classical.choose h) else false else false) = bits name
    rw [if_neg (by decide),if_pos rfl,dif_pos existsSignal,chosen]
  have output (i : Fin circuit.gates.length) : trace (causalOutput (check i.val)) = bits (circuit.gate i).output := by
    have stepValue : trace (causalOutput (check i.val)) = step rule (layer trace 0) (origin i.val) :=
      causalTrace_valid encoding _ _ _ (List.contains_iff_mem.mpr (check_mem circuit i))
    exact stepValue.trans ((update_from_template rule supported i.val _ _ _ (layer trace 0) (input i)).trans
      (valid.1 i).symm)
  refine ⟨trace,fun gate present => causalTrace_valid encoding _ boundary gate (List.contains_iff_mem.mpr present),?_⟩
  apply (layoutCondition_iff circuit trace).mpr
  constructor
  · intro site value listed
    rcases List.mem_append.mp listed with gatePin | signalPin
    · obtain ⟨i,_,position⟩ := List.mem_flatMap.mp gatePin
      obtain ⟨offset,inside,same⟩ := List.mem_map.mp position
      obtain ⟨member,chosen⟩ := List.mem_filter.mp inside
      have notInput := Bool.and_eq_true_iff.mp chosen
      have distinctLeft := bne_iff_ne.mp notInput.1
      have distinctRight := bne_iff_ne.mp notInput.2
      cases same
      simpa only [template,if_neg distinctLeft,if_neg distinctRight] using input i offset member
    · obtain ⟨⟨name,pin⟩,required,same⟩ := List.mem_map.mp signalPin
      cases same
      exact (signalValue name).trans (valid.2 name _ required)
  · intro one two listed
    obtain ⟨i,_,port⟩ := List.mem_flatMap.mp listed
    simp only [gateConnections,List.mem_cons,List.not_mem_nil,or_false] at port
    rcases port with same | same | same <;> cases same
    · rw [input i leftOffset (by decide +kernel),signalValue]
      rfl
    · rw [input i rightOffset (by decide +kernel),signalValue]
      rfl
    · rw [output,signalValue]

/-- Arbitrary finite AND/XOR wiring is represented exactly by one physical
    planar check per gate and the exposed pins and connections. -/
theorem layout_iff {rule : Rule} (encoding : LocalPolynomialRule rule) (supported : rule = life ∨ rule = highLife)
    (circuit : BooleanCircuit names) :
    (∃ trace, (SpacetimeSystem rule).ValidOn (fun gate => gate ∈ circuit.layoutChecks) trace ∧
      circuit.layoutCondition.eval trace = true) ↔
      ∃ bits, circuit.models bits := by
  constructor
  · rintro ⟨trace,valid,holds⟩
    exact ⟨_,recognize circuit rule supported trace valid holds⟩
  · rintro ⟨bits,valid⟩
    exact realize encoding supported circuit bits valid

theorem layout_sparse_iff {rule : Rule} (encoding : LocalPolynomialRule rule)
    (supported : rule = life ∨ rule = highLife) (circuit : BooleanCircuit names) :
    (∃ input : SlicedSynthesisBoundary circuit.layoutChecks circuit.layoutCondition,
      circuit.layoutCondition.eval (sparseCausalObserve encoding circuit.layoutChecks
        circuit.layoutCondition.variables (extendSlicedSynthesisBoundary input)) = true) ↔
      ∃ bits, circuit.models bits :=
  (causalSynthesis_sliced_iff encoding _ _).symm.trans (layout_iff encoding supported circuit)

end BooleanCircuit

end CVLab

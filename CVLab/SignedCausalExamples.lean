import CVLab.SparseSignedCausal
import CVLab.SignedSeamGraph

namespace CVLab

/-- Two copies of one bit feed a gate which would distinguish the copies
    if they were independent. The optional live cell negates the right copy. -/
def signedCopyChecks : List SpacetimeSite := [(0,(-1,-1)),(0,(1,-1)),(1,(0,0))]

def signedCopyBoundary (negateRight : Bool) (site : SpacetimeSite) : SignedPort Unit :=
  if site = (0,(0,-1)) then .lit () false
  else .const ([(0,(0,-2)),(0,(0,0)),(1,(0,1)),(1,(1,1))].contains site ||
    (negateRight && (site == (0,(2,-1)))))

private theorem signedCopySchedule : sparseCausalSchedule signedCopyChecks = signedCopyChecks :=
  sparseCausalSchedule_eq _ (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 100000000 in
theorem signedCopy_recovers_shared_and_opposite (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ∀ flip : Bool,
      sparseSignedCausal rule signedCopyChecks (signedCopyBoundary flip) (1,(-1,-1)) = .lit (.inl ()) false ∧
      sparseSignedCausal rule signedCopyChecks (signedCopyBoundary flip) (1,(1,-1)) = .lit (.inl ()) flip ∧
      sparseSignedCausal rule signedCopyChecks (signedCopyBoundary flip) (2,(0,0)) = .const flip := by
  intro flip
  simp only [sparseSignedCausal_replay,signedCopySchedule]
  rcases supported with rfl | rfl <;> cases flip <;> decide +kernel

/-- The first three updates produce x XOR y, x, and y. The final update
    distinguishes an odd configuration of these wires from the actual one. -/
def signedParityChecks : List SpacetimeSite := [(0,(-1,-1)),(0,(-1,0)),(0,(0,-1)),(1,(0,0))]

def signedParityBoundary (site : SpacetimeSite) : SignedPort Bool :=
  if site = (0,(-2,-1)) then .lit false false
  else if site = (0,(-1,-2)) then .lit true false
  else .const ([(0,(-2,0)),(0,(0,0)),(0,(1,-2)),(1,(-1,1)),(1,(0,1))].contains site)

private theorem signedParitySchedule : sparseCausalSchedule signedParityChecks = signedParityChecks :=
  sparseCausalSchedule_eq _ (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 160000000 in
theorem signedParity_summary (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    sparseSignedCausal rule signedParityChecks signedParityBoundary (1,(-1,-1)) = .lit (.inr (1,(-1,-1))) false ∧
    sparseSignedCausal rule signedParityChecks signedParityBoundary (1,(-1,0)) = .lit (.inl false) false ∧
    sparseSignedCausal rule signedParityChecks signedParityBoundary (1,(0,-1)) = .lit (.inl true) false ∧
    sparseSignedCausal rule signedParityChecks signedParityBoundary (2,(0,0)) = .lit (.inr (2,(0,0))) false := by
  simp only [sparseSignedCausal_replay,signedParitySchedule]
  rcases supported with rfl | rfl <;> decide +kernel

private def updateValue (rule : Rule) (prior : Trace) (gate : SpacetimeSite) : Trace :=
  fun site => if site = causalOutput gate then step rule (layer prior gate.1) gate.2 else prior site

private theorem foldValues_read {rule : Rule} (encoding : LocalPolynomialRule rule) (base : Trace)
    (gates : List SpacetimeSite) (computed : SparseCausalValues) :
    readCausalValues base (gates.foldl (runCausalCheck encoding base) computed) =
      gates.foldl (updateValue rule) (readCausalValues base computed) := by
  induction gates generalizing computed with
  | nil => rfl
  | cons gate tail ih =>
    simp only [List.foldl_cons,ih]
    congr 1
    exact funext (readCausalValues_after encoding base computed gate)

private def twoBits (a b : Bool) (name : Bool) : Bool := if name then b else a

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem signedParity_concrete (a b : Bool) :
    let boundary : Trace := fun site => (signedParityBoundary site).eval (twoBits a b)
    let agrees {rule : Rule} (encoding : LocalPolynomialRule rule) :=
      let trace := sparseCausalTrace encoding signedParityChecks boundary
      trace (1,(-1,-1)) = Bool.xor a b ∧ trace (1,(-1,0)) = a ∧ trace (1,(0,-1)) = b ∧ trace (2,(0,0)) = false
    agrees lifeLocalPolynomial ∧ agrees highLifeLocalPolynomial := by
  simp only [sparseCausalTrace,signedParitySchedule,foldValues_read,readCausalValues_empty]
  cases a <;> cases b <;> decide +kernel

/-- Individual signed names lose the three-way parity relation, even when
    the two incoming names are independent. -/
theorem signedParity_constant (bits : Bool → Bool) :
    let boundary : Trace := fun site => (signedParityBoundary site).eval bits
    let agrees {rule : Rule} (encoding : LocalPolynomialRule rule) :=
      let trace := sparseCausalTrace encoding signedParityChecks boundary
      trace (1,(-1,-1)) = Bool.xor (bits false) (bits true) ∧
      trace (1,(-1,0)) = bits false ∧ trace (1,(0,-1)) = bits true ∧ trace (2,(0,0)) = false
    agrees lifeLocalPolynomial ∧ agrees highLifeLocalPolynomial := by
  have restore : twoBits (bits false) (bits true) = bits := by
    funext name
    cases name <;> rfl
  have checked := signedParity_concrete (bits false) (bits true)
  rw [restore] at checked
  exact checked

def signedParityPort (port : Fin 3) : SpacetimeSite :=
  if port = 0 then (1,(-1,-1)) else if port = 1 then (1,(-1,0)) else (1,(0,-1))

def EvenTriple (values : Fin 3 → Bool) : Prop :=
  values 0 = Bool.xor (values 1) (values 2)

theorem signedParity_image (values : Fin 3 → Bool) :
    (∃ input : Bool → Bool, ∀ port,
      sparseCausalTrace lifeLocalPolynomial signedParityChecks
        (fun site => (signedParityBoundary site).eval input) (signedParityPort port) = values port) ↔
    EvenTriple values := by
  constructor
  · rintro ⟨input,evaluates⟩
    obtain ⟨parity,first,second,_⟩ := (signedParity_constant input).1
    have a := (evaluates 0).symm.trans parity
    have b := (evaluates 1).symm.trans first
    have c := (evaluates 2).symm.trans second
    unfold EvenTriple
    rw [a,b,c]
  · intro parity
    let input := twoBits (values 1) (values 2)
    refine ⟨input,?_⟩
    intro port
    obtain ⟨xor,a,b,_⟩ := (signedParity_constant input).1
    have three : port = 0 ∨ port = 1 ∨ port = 2 :=
      (by decide +kernel : ∀ port : Fin 3, port = 0 ∨ port = 1 ∨ port = 2) port
    rcases three with rfl | rfl | rfl
    · exact xor.trans parity.symm
    · exact a
    · exact b

private def tripleFrom (code : Fin 4) (port : Fin 3) : Bool :=
  if port = 0 then Bool.xor (code.val.testBit 0) (code.val.testBit 1)
  else if port = 1 then code.val.testBit 0 else code.val.testBit 1

theorem evenTriple_pairs (first second : Fin 3) (different : first ≠ second) (a b : Bool) :
    ∃ values : Fin 3 → Bool, EvenTriple values ∧ values first = a ∧ values second = b := by
  have pairs : ∀ (first second : Fin 3) (a b : Bool), first ≠ second →
      (List.finRange 4).any (fun code => tripleFrom code first == a && tripleFrom code second == b) = true := by
    decide +kernel
  obtain ⟨code,_,found⟩ := List.any_eq_true.mp (pairs first second a b different)
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp found
  exact ⟨tripleFrom code,rfl,beq_iff_eq.mp left,beq_iff_eq.mp right⟩

/-- This obstruction applies to every signed-name parametrization with
    independent inputs, including ones with hidden or reordered names. -/
private def oddTriple (port : Fin 3) : Bool := port == 0

private theorem evenTriple_agrees_odd (first second : Fin 3) :
    ∃ values : Fin 3 → Bool,
      EvenTriple values ∧ values first = oddTriple first ∧ values second = oddTriple second := by
  have examples : ∀ first second : Fin 3,
      (List.finRange 4).any (fun code =>
        tripleFrom code first == oddTriple first && tripleFrom code second == oddTriple second) = true := by
    decide +kernel
  obtain ⟨code,_,found⟩ := List.any_eq_true.mp (examples first second)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp found
  exact ⟨tripleFrom code,rfl,beq_iff_eq.mp a,beq_iff_eq.mp b⟩

theorem evenTriple_no_signed_interface {Name : Type} (interface : SignedInterface Name (Fin 3)) :
    ¬ ∀ values, interface.realizable values ↔ EvenTriple values := by
  intro exactImage
  have forced := (SignedInterface.realizable_iff interface oddTriple).mpr (by
    constructor
    · intro port value fixed
      obtain ⟨witness,valid,same,_⟩ := evenTriple_agrees_odd port port
      have pinned := (SignedInterface.realizable_iff _ _).mp ((exactImage witness).mpr valid)
      exact same.symm.trans (pinned.1 port value fixed)
    · intro first second name a b pin₁ pin₂
      obtain ⟨witness,valid,left,right⟩ := evenTriple_agrees_odd first second
      have relation := (SignedInterface.realizable_iff _ _).mp ((exactImage witness).mpr valid)
      simpa only [left,right] using relation.2 first second name a b pin₁ pin₂)
  have impossible : true = false := (exactImage oddTriple).mp forced
  contradiction

/-- Adding any number of hidden vertices and a fixed zero vertex to a graph of
    signed pair equations cannot express the three-way relation. -/
theorem evenTriple_no_signed_graph {Vertex : Type} (graph : SignedSeamGraph Vertex)
    (expose : Option (Fin 3) → Vertex) :
    ¬ ∀ values, (∃ bits, graph.models bits ∧ bits (expose none) = false ∧
      ∀ port, bits (expose (some port)) = values port) ↔ EvenTriple values := by
  intro exactImage
  let visible (v : Fin 3 → Bool) : Option (Fin 3) → Bool := fun site => site.elim false v
  have lifts (v : Fin 3 → Bool) :
      (∃ bits, graph.models bits ∧ ∀ port, bits (expose port) = visible v port) ↔ EvenTriple v := by
    rw [← exactImage v]
    constructor
    · rintro ⟨bits,valid,reads⟩
      exact ⟨bits,valid,reads none,fun port => reads (some port)⟩
    · rintro ⟨bits,valid,root,reads⟩
      refine ⟨bits,valid,?_⟩
      intro port
      cases port
      · exact root
      · exact reads _
  have consistency : graph.cycleConsistent :=
    ((SignedSeamGraph.project_iff graph expose _).mp ((lifts (fun _ => false)).mpr rfl)).1
  have paths : ∀ a b sign, SignedSeamGraph.Path graph (expose a) (expose b) sign →
      Bool.xor (visible oddTriple a) (visible oddTriple b) = sign := by
    intro a b sign route
    obtain ⟨values,valid,atA,atB⟩ := evenTriple_agrees_odd (a.getD 0) (b.getD 0)
    have left : visible values a = visible oddTriple a := by
      cases a
      · rfl
      · exact atA
    have right : visible values b = visible oddTriple b := by
      cases b
      · rfl
      · exact atB
    have checked := ((SignedSeamGraph.project_iff graph expose _).mp ((lifts values).mpr valid)).2 a b sign route
    rwa [left,right] at checked
  have forced := (SignedSeamGraph.project_iff graph expose _).mpr ⟨consistency,paths⟩
  have impossible : true = false := (lifts oddTriple).mp forced
  contradiction

end CVLab

import CVLab.SparseSignedCausal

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

end CVLab

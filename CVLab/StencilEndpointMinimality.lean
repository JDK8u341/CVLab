import CVLab.Certificates.StencilEndsLife
import CVLab.Certificates.StencilEndsHighLife

namespace CVLab.StencilCompletion

abbrev EndpointAssignment := Fin 10 → Bool

private def lowIndex (i : Fin 5) : Fin 10 := ⟨i.val,by have := i.isLt; omega⟩
private def highIndex (i : Fin 5) : Fin 10 := ⟨i.val+5,by have := i.isLt; omega⟩

def endpointLow (a : EndpointAssignment) : Row5 :=
  (OddSupport.writeBits fun i : Fin 5 => a (lowIndex i)).toFin

def endpointHigh (a : EndpointAssignment) : Row5 :=
  (OddSupport.writeBits fun i : Fin 5 => a (highIndex i)).toFin

def endpointAccepts (high : Bool) (a : EndpointAssignment) : Bool :=
  singleWindowEnds high (endpointLow a) (endpointHigh a)

private theorem low_at (a : EndpointAssignment) (i : Fin 5) :
    (endpointLow a).val.testBit i.val = a (lowIndex i) :=
  OddSupport.readBits_writeBits (fun j => a (lowIndex j)) i

private theorem high_at (a : EndpointAssignment) (i : Fin 5) :
    (endpointHigh a).val.testBit i.val = a (highIndex i) :=
  OddSupport.readBits_writeBits (fun j => a (highIndex j)) i

theorem singleWindowEnds_formula (high : Bool) (bottom top : Row5) :
    singleWindowEnds high bottom top = endsFormula high bottom top := by
  cases high
  · exact EndsLife.exact_relation bottom top
  · exact EndsHighLife.exact_relation bottom top

def endpointPairCount (high : Bool) : Nat :=
  ((List.finRange 32).flatMap fun bottom => (List.finRange 32).map (Prod.mk bottom)).countP
    (fun (bottom, top) => singleWindowEnds high bottom top)

theorem endpointPairCount_exact : endpointPairCount false = 976 ∧ endpointPairCount true = 1024 := by
  simp only [endpointPairCount,singleWindowEnds_formula]
  decide +kernel

/-- Only the central three cells of each exterior row enter the exact
    endpoint relation for one marked window. -/
theorem endpoint_formula (high : Bool) (a : EndpointAssignment) :
    endpointAccepts high a = (high || !(a 1 && a 2 && a 3 && exactlyOneOf (a 6) (a 7) (a 8))) := by
  have l1 : (endpointLow a).val.testBit 1 = a 1 := low_at a 1
  have l2 : (endpointLow a).val.testBit 2 = a 2 := low_at a 2
  have l3 : (endpointLow a).val.testBit 3 = a 3 := low_at a 3
  have h1 : (endpointHigh a).val.testBit 1 = a 6 := high_at a 1
  have h2 : (endpointHigh a).val.testBit 2 = a 7 := high_at a 2
  have h3 : (endpointHigh a).val.testBit 3 = a 8 := high_at a 3
  rw [endpointAccepts,singleWindowEnds_formula,endsFormula,l1,l2,l3,h1,h2,h3]

def endpointCore : List (Fin 10) := [1,2,3,6,7,8]

def packEndpointCore (a : EndpointAssignment) : BitVec 6 :=
  OddSupport.writeBits (fun i : Fin 6 => a (endpointCore.get ⟨i.val,i.isLt⟩))

def lifeCoreReadout (bits : BitVec 6) : Bool :=
  let get := OddSupport.readBits bits
  !(get 0 && get 1 && get 2 && exactlyOneOf (get 3) (get 4) (get 5))

theorem lifeEndpoint_readout (a : EndpointAssignment) :
    endpointAccepts false a = lifeCoreReadout (packEndpointCore a) := by
  rw [endpoint_formula]
  simp only [lifeCoreReadout,packEndpointCore,OddSupport.readBits_writeBits,Bool.false_or]
  rfl

theorem lifeCore_count : (acceptingInputs lifeCoreReadout).length = 61 := by
  decide +kernel

theorem lifeCore_affineWidth (summary : Nat) :
    (∃ encode : BitVec 6 → BitVec summary, ∃ decode : BitVec summary → Bool,
      (∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0) ∧
      (∀ input, decode (encode input) = lifeCoreReadout input)) ↔ 6 ≤ summary := by
  apply affineReadoutWidth_iff
  apply no_period_of_odd_support
  rw [lifeCore_count]

def endpointCompletion (high : Bool) (pins : List (Fin 10)) (given : EndpointAssignment) : Prop :=
  ∃ input : EndpointAssignment, (∀ i ∈ pins, input i = given i) ∧ endpointAccepts high input = true

private def writeEndpoint (a : EndpointAssignment) (whereAt : Fin 10) (value : Bool) :
    EndpointAssignment := fun i => if i = whereAt then value else a i

private theorem unpinned_write (pins : List (Fin 10)) (given : EndpointAssignment) (slot : Fin 10)
    (free : slot ∉ pins) (value : Bool) :
    ∀ i ∈ pins, writeEndpoint given slot value i = given i := by
  intro i inside
  have different : i ≠ slot := by
    intro equal
    exact free (equal ▸ inside)
  simp only [writeEndpoint,if_neg different]

private theorem xor_not_alone (a b : Bool) :
    exactlyOneOf (Bool.xor a b) a b = false ∧
      exactlyOneOf a (Bool.xor a b) b = false ∧
      exactlyOneOf a b (Bool.xor a b) = false := by
  cases a <;> cases b <;> decide +kernel

theorem endpointCompletion_missing (high : Bool) (pins : List (Fin 10)) (given : EndpointAssignment)
    (i : Fin 10) (central : i ∈ endpointCore) (free : i ∉ pins) :
    endpointCompletion high pins given := by
  simp only [endpointCore,List.mem_cons,List.not_mem_nil,or_false] at central
  rcases central with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨writeEndpoint given 1 false,unpinned_write pins given 1 free false,?_⟩
    simp [endpoint_formula,writeEndpoint]
  · refine ⟨writeEndpoint given 2 false,unpinned_write pins given 2 free false,?_⟩
    simp [endpoint_formula,writeEndpoint]
  · refine ⟨writeEndpoint given 3 false,unpinned_write pins given 3 free false,?_⟩
    simp [endpoint_formula,writeEndpoint]
  · let val := Bool.xor (given 7) (given 8)
    refine ⟨writeEndpoint given 6 val,unpinned_write pins given 6 free val,?_⟩
    have off := (xor_not_alone (given 7) (given 8)).1
    simp [endpoint_formula,writeEndpoint,val,off]
  · let val := Bool.xor (given 6) (given 8)
    refine ⟨writeEndpoint given 7 val,unpinned_write pins given 7 free val,?_⟩
    have off := (xor_not_alone (given 6) (given 8)).2.1
    simp [endpoint_formula,writeEndpoint,val,off]
  · let val := Bool.xor (given 6) (given 7)
    refine ⟨writeEndpoint given 8 val,unpinned_write pins given 8 free val,?_⟩
    have off := (xor_not_alone (given 6) (given 7)).2.2
    simp [endpoint_formula,writeEndpoint,val,off]

def sixPinObstruction : EndpointAssignment := fun i => (78 : Nat).testBit i.val

theorem life_sixPin_failure (pins : List (Fin 10)) (contains : ∀ i ∈ endpointCore, i ∈ pins) :
    ¬ endpointCompletion false pins sixPinObstruction := by
  rintro ⟨input,same,accepted⟩
  rw [endpoint_formula] at accepted
  have a : input 1 = true := same 1 (contains 1 (by decide))
  have b : input 2 = true := same 2 (contains 2 (by decide))
  have c : input 3 = true := same 3 (contains 3 (by decide))
  have d : input 6 = true := same 6 (contains 6 (by decide))
  have e : input 7 = false := same 7 (contains 7 (by decide))
  have f : input 8 = false := same 8 (contains 8 (by decide))
  rw [a,b,c,d,e,f] at accepted
  exact Bool.noConfusion accepted

/-- The Life projection is full exactly when it omits some one of the six
    distinguished sites. Hence the unique minimal obstructed support is
    the two central triples. -/
theorem life_endpoint_projection_complete (pins : List (Fin 10)) :
    (∀ given, endpointCompletion false pins given) ↔ ∃ i ∈ endpointCore, i ∉ pins := by
  constructor
  · intro complete
    apply Classical.byContradiction
    intro all
    have covered (i : Fin 10) (central : i ∈ endpointCore) : i ∈ pins := by
      apply Classical.byContradiction
      intro missing
      exact all ⟨i,central,missing⟩
    exact life_sixPin_failure pins covered (complete sixPinObstruction)
  · rintro ⟨i,central,free⟩ given
    exact endpointCompletion_missing false pins given i central free

theorem life_five_pins_complete (pins : List (Fin 10)) (small : pins.length ≤ 5) (given : EndpointAssignment) :
    endpointCompletion false pins given := by
  have uncovered : ∃ i ∈ endpointCore, i ∉ pins := by
    apply Classical.byContradiction
    intro all
    have covered (i : Fin 10) (central : i ∈ endpointCore) : i ∈ pins := by
      apply Classical.byContradiction
      intro missing
      exact all ⟨i,central,missing⟩
    have bound : 6 ≤ pins.length :=
      nodup_length_of_subset endpointCore pins (by decide +kernel) covered
    omega
  exact (life_endpoint_projection_complete pins).mpr uncovered given

theorem highLife_endpoints_complete (pins : List (Fin 10)) (given : EndpointAssignment) :
    endpointCompletion true pins given := by
  exact ⟨given,fun _ _ => rfl,by rw [endpoint_formula]; rfl⟩

theorem endpointCompletion_fragment (high : Bool) (pins : List (Fin 10)) (given : EndpointAssignment) :
    endpointCompletion high pins given ↔
      ∃ input : EndpointAssignment, (∀ i ∈ pins, input i = given i) ∧
        ∃ below above, Nonempty (RowFragment high (endpointLow input,below) (above,endpointHigh input) [2,2,0]) := by
  simp only [endpointCompletion,endpointAccepts,singleWindowEnds_exact]

end CVLab.StencilCompletion

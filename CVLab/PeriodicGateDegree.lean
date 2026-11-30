import CVLab.PolynomialInteractionDegree
import CVLab.UniformRows

namespace CVLab.PeriodicColumns

open BooleanInteraction BooleanPolynomial

def planarRule (high : Bool) : Rule := if high then highLife else life

def gateOne (high : Bool) (b : Fin 3 → Bool) : Bool := UniformRows.law high (b 0) (b 1) (b 2)

-- The middle column is at offsets 0, 2, 4. The other column,
-- seen both to the left and right, is at offsets 1, 3, 5.
def gateTwo (high : Bool) (b : Fin 6 → Bool) : Bool :=
  planarRule high (b 2) (bit (b 0)+2*bit (b 1)+2*bit (b 3)+bit (b 4)+2*bit (b 5))

def eight : List (Fin 9) := (List.finRange 8).map Fin.castSucc
def gateFull (high : Bool) (b : Fin 9 → Bool) : Bool :=
  planarRule high (b 8) (eight.filter b).length

private def oneTerms (high : Bool) : List (BitVec 3) :=
  if high then [1,2,4,5] else [1,2,4,7]

private def twoTerms (high : Bool) : List (BitVec 6) :=
  if high then [3,6,7,9,12,13,18,21,22,24,27,28,33,36,37,42,48,51,52,57]
  else [3,6,7,9,12,13,18,21,22,24,28,31,33,36,37,43,46,47,48,52,55,58,61,62]

private theorem terms_correct {n : Nat} (terms : List (BitVec n)) (gate : (Fin n → Bool) → Bool)
    (checked : ∀ bits : Fin (2^n),
      termsEval terms (OddSupport.readBits (BitVec.ofFin bits)) = gate (OddSupport.readBits (BitVec.ofFin bits))) :
    termsEval terms = gate := by
  funext bits
  have ready := checked (OddSupport.writeBits bits).toFin
  simpa only [BitVec.ofFin_toFin,show OddSupport.readBits (OddSupport.writeBits bits) = bits from
      funext fun i => OddSupport.readBits_writeBits bits i] using ready

theorem gateOne_terms (high : Bool) : termsEval (oneTerms high) = gateOne high := by
  apply terms_correct
  cases high
  · exact (by decide +kernel : ∀ bits : Fin 8,
      termsEval (oneTerms false) (OddSupport.readBits (BitVec.ofFin bits)) =
      gateOne false (OddSupport.readBits (BitVec.ofFin bits)))
  · exact (by decide +kernel : ∀ bits : Fin 8,
      termsEval (oneTerms true) (OddSupport.readBits (BitVec.ofFin bits)) =
      gateOne true (OddSupport.readBits (BitVec.ofFin bits)))

theorem gateTwo_terms (high : Bool) : termsEval (twoTerms high) = gateTwo high := by
  apply terms_correct
  cases high
  · exact (by decide +kernel : ∀ bits : Fin 64,
      termsEval (twoTerms false) (OddSupport.readBits (BitVec.ofFin bits)) =
      gateTwo false (OddSupport.readBits (BitVec.ofFin bits)))
  · exact (by decide +kernel : ∀ bits : Fin 64,
      termsEval (twoTerms true) (OddSupport.readBits (BitVec.ofFin bits)) =
      gateTwo true (OddSupport.readBits (BitVec.ofFin bits)))

private def e (k : Nat) : BooleanPolynomial (Fin 9) := elementary (eight.map .var) k

private theorem eval_e (k : Nat) (state : Fin 9 → Bool) :
    (e k).eval state = parity (choose (eight.filter state).length k) := by
  rw [e,eval_elementary,List.filter_map,List.length_map]
  rfl

def fullFormula (high : Bool) : BooleanPolynomial (Fin 9) :=
  if high then .add (.add (e 3) (e 6)) (.mul (.var 8) (.add (e 2) (e 3)))
  else .add (.add (e 3) (e 7)) (.mul (.var 8) (.add (.add (e 2) (e 3)) (.add (e 6) (e 7))))

private theorem count_gate (high c : Bool) (n : Fin 9) :
    planarRule high c n =
      if high then Bool.xor (Bool.xor (parity (choose n 3)) (parity (choose n 6)))
        (c && Bool.xor (parity (choose n 2)) (parity (choose n 3)))
      else Bool.xor (Bool.xor (parity (choose n 3)) (parity (choose n 7)))
        (c && Bool.xor (Bool.xor (parity (choose n 2)) (parity (choose n 3)))
          (Bool.xor (parity (choose n 6)) (parity (choose n 7)))) := by
  revert high c n
  decide +kernel

theorem fullFormula_exact (high : Bool) : (fun state => (fullFormula high).eval state) = gateFull high := by
  funext state
  let n : Fin 9 := ⟨(eight.filter state).length,by
    have size := List.length_filter_le state eight
    have length : eight.length = 8 := by decide
    omega⟩
  have good := count_gate high (state 8) n
  cases high
  · simpa only [fullFormula,if_neg Bool.false_ne_true,eval,eval_e,gateFull,n] using good.symm
  · simpa only [fullFormula,if_true,eval,eval_e,gateFull,n] using good.symm

private def probeOne (high : Bool) : List (Fin 3) := if high then [0,2] else [0,1,2]
private def probeTwo (high : Bool) : List (Fin 6) := if high then [0,1,3,4] else [0,1,2,3,4]
private def probeFull (high : Bool) : List (Fin 9) := if high then [0,1,2,3,4,5] else [0,1,2,3,4,5,6,8]

theorem gateOne_degree (high : Bool) : ExactDegree (if high then 2 else 3) (gateOne high) := by
  constructor
  · rw [← gateOne_terms]
    apply terms_degree
    cases high <;> decide +kernel
  · intro d short
    refine probe_lower (gateOne high) (probeOne high) (by cases high <;> decide +kernel)
      (by cases high <;> decide +kernel) d ?_
    exact (show (probeOne high).length = (if high then 2 else 3) from by cases high <;> rfl) ▸ short

theorem gateTwo_degree (high : Bool) : ExactDegree (if high then 4 else 5) (gateTwo high) := by
  constructor
  · rw [← gateTwo_terms]
    apply terms_degree
    cases high <;> decide +kernel
  · intro d short
    refine probe_lower (gateTwo high) (probeTwo high) (by cases high <;> decide +kernel)
      (by cases high <;> decide +kernel) d ?_
    exact (show (probeTwo high).length = (if high then 4 else 5) from by cases high <;> rfl) ▸ short

theorem gateFull_degree (high : Bool) : ExactDegree (if high then 6 else 8) (gateFull high) := by
  constructor
  · rw [← fullFormula_exact]
    apply degree_mono (eval_degree _)
    cases high <;> decide +kernel
  · intro d short
    refine probe_lower (gateFull high) (probeFull high) (by cases high <;> decide +kernel)
      (by cases high <;> decide +kernel) d ?_
    exact (show (probeFull high).length = (if high then 6 else 8) from by cases high <;> rfl) ▸ short

end CVLab.PeriodicColumns

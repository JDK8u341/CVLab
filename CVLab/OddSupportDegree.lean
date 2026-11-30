import CVLab.OddSupportLinearLower
import CVLab.BooleanPolynomial

namespace CVLab.OddSupport

def readBits {n : Nat} (word : BitVec n) (i : Fin n) : Bool := word.getLsbD i.val

def writeBits {n : Nat} (config : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE ((List.finRange n).map config)).cast (by simp)

theorem readBits_writeBits {n : Nat} (config : Fin n → Bool) (i : Fin n) :
    readBits (writeBits config) i = config i := by
  simp only [readBits,writeBits,BitVec.getLsbD_cast,BitVec.getLsb_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_finRange] using i.isLt),List.getElem_finRange]
  rfl

theorem writeBits_readBits {n : Nat} (word : BitVec n) :
    writeBits (readBits word) = word := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  exact readBits_writeBits (readBits word) ⟨i,bound⟩

private theorem parity_accept {α : Type} (l : List α) (f g : α → Bool) :
    BooleanPolynomial.parity (l.filter (fun x => Bool.xor (f x) (g x))).length =
      Bool.xor (BooleanPolynomial.parity (l.filter f).length) (BooleanPolynomial.parity (l.filter g).length) := by
  induction l with
  | nil => rfl
  | cons head tail ih =>
    cases first : f head <;> cases second : g head <;>
      simp [List.filter,first,second,ih,BooleanPolynomial.parity_add] <;>
      cases BooleanPolynomial.parity (List.filter f tail).length <;>
      cases BooleanPolynomial.parity (List.filter g tail).length <;> decide

private theorem generator_even {n degree : Nat} (small : degree < n)
    (observe : (Fin n → Bool) → Bool) (slots : List (Fin n)) (short : slots.length ≤ degree)
    (hasSupport : DependsOnSlots (State := fun _ : Fin n => Bool) slots observe) :
    BooleanPolynomial.parity (acceptingInputs (fun word => observe (readBits word))).length = false := by
  have outside : ∃ i : Fin n, i ∉ slots := by
    apply Classical.byContradiction
    intro all
    have contained : ∀ i ∈ List.finRange n, i ∈ slots :=
      fun i _ => Classical.byContradiction (fun missing => all ⟨i,missing⟩)
    have bound := nodup_length_of_subset _ _ (finRange_distinct n) contained
    rw [List.length_finRange] at bound
    omega
  obtain ⟨index,missing⟩ := outside
  let delta : BitVec n := BitVec.ofNat n (2^index.val)
  have readsIndex (i : Fin n) : readBits delta i = decide (index.val = i.val) := by
    simp only [readBits,delta,BitVec.getLsbD_ofNat,Nat.testBit_two_pow,i.isLt,decide_true,Bool.true_and]
  have stable (word : BitVec n) : observe (readBits (word ^^^ delta)) = observe (readBits word) := by
    apply hasSupport
    intro i appeared
    have different : index.val ≠ i.val := fun eq => missing ((Fin.ext eq).symm ▸ appeared)
    change (word ^^^ delta).getLsbD i.val = word.getLsbD i.val
    simp only [BitVec.getLsbD_xor]
    change Bool.xor (readBits word i) (readBits delta i) = readBits word i
    rw [readsIndex]
    simp [different]
  apply Bool.eq_false_iff.mpr
  intro odd
  have remainder :
      (acceptingInputs (fun word => observe (readBits word))).length % 2 = 1 := of_decide_eq_true odd
  have zero := no_period_of_odd_support _ remainder delta stable
  have impossible := congrArg (fun w => readBits w index) zero
  change readBits delta index = readBits 0 index at impossible
  rw [readsIndex] at impossible
  simp only [decide_true] at impossible
  change true = (0#n).getLsbD index.val at impossible
  rw [BitVec.getLsbD_zero] at impossible
  cases impossible

/-- A Boolean predicate of odd support has full interaction degree, even
    when a term using fewer slots may be an arbitrary Boolean function. -/
theorem odd_support_degree_lower {n degree : Nat} (predicate : BitVec n → Bool)
    (odd : (acceptingInputs predicate).length % 2 = 1) (small : degree < n) :
    ¬ SlotDegree (State := fun _ : Fin n => Bool) degree (fun inputs => predicate (writeBits inputs)) := by
  intro decomposition
  have evenLayer (f : (Fin n → Bool) → Bool)
      (member : SlotDegree (State := fun _ : Fin n => Bool) degree f) :
      BooleanPolynomial.parity (acceptingInputs (fun w => f (readBits w))).length = false := by
    induction member with
    | zero =>
      have none : (acceptingInputs (fun word : BitVec n => zeroObservation (readBits word))).length = 0 := by
        unfold acceptingInputs
        rw [List.filter_eq_nil_iff.mpr (fun p _ no => by cases no)]
        rfl
      rw [none]
      rfl
    | generator basis =>
      obtain ⟨slots,short,depends⟩ := basis
      exact generator_even small _ slots short depends
    | @add f g _ _ left right =>
      simp only [acceptingInputs,Function.comp_def,addObservation] at left right ⊢
      have linear := parity_accept (List.finRange (2^n))
        (fun i => f (readBits (BitVec.ofFin i))) (fun i => g (readBits (BitVec.ofFin i)))
      rw [left,right] at linear
      exact linear
  have impossible := evenLayer _ decomposition
  simp only [writeBits_readBits] at impossible
  have positive : BooleanPolynomial.parity (acceptingInputs predicate).length = true := by
    change decide ((acceptingInputs predicate).length % 2 = 1) = true
    exact decide_eq_true odd
  rw [positive] at impossible
  cases impossible

end CVLab.OddSupport

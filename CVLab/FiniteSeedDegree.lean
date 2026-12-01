import CVLab.PackedRowParity

namespace CVLab.BooleanInteraction

open UniformRows.PackedParity (seedParity seedParity_congr seedParity_count)

def readSeed (n seed : Nat) : Fin n → Bool := fun i => seed.testBit i.val

abbrev seedCoefficient {n : Nat} (f : (Fin n → Bool) → Bool) : Bool :=
  seedParity n (fun seed => f (readSeed n seed))

private def extend {n : Nat} (a : Fin n → Bool) (last : Bool) : Fin (n+1) → Bool :=
  Fin.lastCases last a

private theorem extend_seed (n seed : Nat) (below : seed < 2^n) :
    extend (readSeed n seed) false = readSeed (n+1) seed ∧
      extend (readSeed n seed) true = readSeed (n+1) (2^n+seed) := by
  have last := Nat.testBit_lt_two_pow below
  constructor
  · funext i
    cases i using Fin.lastCases with
    | last => simp only [extend,Fin.lastCases_last,readSeed,Fin.val_last,last]
    | cast i => simp [extend,readSeed]
  · funext i
    cases i using Fin.lastCases with
    | last => simp only [extend,Fin.lastCases_last,readSeed,Fin.val_last,Nat.testBit_two_pow_add_eq,last,Bool.not_false]
    | cast i =>
      simp only [extend,Fin.lastCases_castSucc,readSeed]
      exact (Nat.testBit_two_pow_add_gt i.isLt _).symm

private theorem reconstruct {n : Nat} (a : Fin (n+1) → Bool) :
    extend (a ∘ Fin.castSucc) (a (Fin.last n)) = a := by
  funext i
  cases i using Fin.lastCases <;> simp [extend]

theorem degree_full (n : Nat) (f : (Fin n → Bool) → Bool) : SlotDegree (State := fun _ : Fin n => Bool) n f := by
  have h := slotDegree_of_complete_support (State := fun _ : Fin n => Bool) (List.finRange n)
    (fun _ => mem_finRange _) f
  simpa using h

theorem coefficient_step (n : Nat) (f : (Fin (n+1) → Bool) → Bool) :
    seedCoefficient f = seedCoefficient (fun a => Bool.xor (f (extend a false)) (f (extend a true))) := by
  change seedParity (n+1) (fun seed => f (readSeed _ seed)) = seedParity n _
  rw [seedParity]
  apply seedParity_congr
  intro seed below
  obtain ⟨lo,hi⟩ := extend_seed n seed below
  simp only [lo,hi]

/-- A zero full-cube parity removes the highest possible interaction
    term. The summands may be arbitrary functions of the remaining slots. -/
theorem even_seed_degree (n : Nat) (f : (Fin n → Bool) → Bool)
    (even : seedCoefficient f = false) : SlotDegree (State := fun _ : Fin n => Bool) (n-1) f := by
  induction n with
  | zero =>
    have vanishes : f = zeroObservation := by
      funext a
      rw [show a = readSeed 0 0 from funext fun i => Fin.elim0 i]
      exact even
    rw [vanishes]
    exact .zero
  | succ n ih =>
    let low (a : Fin n → Bool) := f (extend a false)
    let delta (a : Fin n → Bool) := Bool.xor (f (extend a false)) (f (extend a true))
    have deltaEven : seedCoefficient delta = false := (coefficient_step n f).symm.trans even
    have decomp : f = fun a => Bool.xor (low (a ∘ Fin.castSucc))
      (a (Fin.last n) && delta (a ∘ Fin.castSucc)) := by
      funext a
      have same := congrArg f (reconstruct a)
      cases last : a (Fin.last n)
      · rw [last] at same
        exact same.symm.trans (by simp [low,last])
      · rw [last] at same
        rw [← same]
        simp only [delta,low,last,Bool.true_and]
        cases f (extend (a ∘ Fin.castSucc) false) <;> cases f (extend (a ∘ Fin.castSucc) true) <;> decide
    have base := reindex Fin.castSucc (degree_full n low)
    by_cases empty : n = 0
    · subst n
      have zero (a : Fin 0 → Bool) : delta a = false := by
        rw [show a = readSeed 0 0 from funext fun i => Fin.elim0 i]
        exact deltaEven
      rw [decomp]
      simpa only [Nat.zero_add,Nat.sub_self,zero,Bool.and_false,Bool.xor_false] using base
    · have input : SlotDegree (State := fun _ : Fin (n+1) => Bool) 1 (fun a => a (Fin.last n)) :=
        .generator ⟨[Fin.last n],by simp,fun _ _ same => same _ (by simp)⟩
      have top := degree_product input (reindex Fin.castSucc (ih delta deltaEven))
      have top' := degree_mono top (show 1+(n-1) ≤ n by omega)
      rw [decomp]
      exact .add base top'

theorem seedCoefficient_cardinality (n : Nat) (f : (Fin n → Bool) → Bool) :
    seedCoefficient f =
      decide ((acceptingInputs (fun w => f (OddSupport.readBits w))).length%2 = 1) := by
  have values : (List.finRange (2^n)).map Fin.val = List.range (2^n) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_finRange,List.getElem_range]
      rfl
  rw [seedCoefficient,seedParity_count,← values,List.filter_map,List.length_map]
  rfl

theorem full_seed_degree (n : Nat) (positive : 0 < n) (f : (Fin n → Bool) → Bool) :
    seedCoefficient f = true ↔ ExactDegree n f := by
  constructor
  · intro odd
    rw [seedCoefficient_cardinality] at odd
    refine ⟨degree_full n f,fun d short => ?_⟩
    have sharp := OddSupport.odd_support_degree_lower (fun w => f (OddSupport.readBits w))
      (of_decide_eq_true odd) short
    have roundtrip (input : Fin n → Bool) : OddSupport.readBits (OddSupport.writeBits input) = input :=
      funext (OddSupport.readBits_writeBits input)
    simpa only [roundtrip] using sharp
  · intro full
    cases h : seedCoefficient f with
    | true => rfl
    | false => exact ((full.2 (n-1) (by omega)) (even_seed_degree n f h)).elim

end CVLab.BooleanInteraction

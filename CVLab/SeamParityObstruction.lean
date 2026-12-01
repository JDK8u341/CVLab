import CVLab.SeamCountTransfer

namespace CVLab.ContiguousSeam.CountTransfer

def emptyPair : Pair := (false,false)

def initiallyEmpty (p : Pair) : Bool := decide (p = emptyPair)

def finallyLive (p : Pair) : Bool := p.1 || p.2

def evenCount (n : Nat) : Bool := decide (n%2 = 0)

private theorem final_iff (p : Pair) : finallyLive p = true ↔ p ≠ emptyPair := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

private def parityStep (p : Pair) (odd : Bool) : Pair :=
  (p.2,Bool.xor (Bool.xor p.1 p.2) odd)

private theorem parityStep_zero (p : Pair) : parityStep p false = emptyPair → p = emptyPair := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

private theorem parityStep_even (a b c : Bool) (ok : evenCount (tripleCount a b c) = true) :
    parityStep (a,b) false = (b,c) :=
  (by decide +kernel : ∀ x y z : Bool, evenCount (tripleCount x y z) = true →
      parityStep (x,y) false = (y,z)) a b c ok

/-- An all-even chain transmits a forced zero pair to its far endpoint. -/
theorem even_chain_impossible (height : Nat) :
    feasible (List.replicate height evenCount) initiallyEmpty finallyLive = false := by
  apply Bool.eq_false_iff.mpr
  intro fit
  obtain ⟨p,start,finish,all⟩ := (feasible_iff ..).mp fit
  let input := p.getLsbD
  have stop := (final_iff _).mp finish
  apply stop
  let checks := List.replicate height evenCount
  have size : checks.length = height := List.length_replicate
  have atStart : edgeBits input 0 = emptyPair := of_decide_eq_true start
  have zeros (i : Nat) (inside : i ≤ height) : edgeBits input i = emptyPair := by
    induction i with
    | zero => exact atStart
    | succ j ih =>
      have allowed : evenCount (tripleCount (input j) (input (j+1)) (input (j+2))) = true := by
        have inRows : j < (List.replicate height evenCount).length := by simp; omega
        have here := all ⟨j,inRows⟩
        change (List.replicate height evenCount)[j] (tripleCount (input j) (input (j+1)) (input (j+2))) = true at here
        rwa [List.getElem_replicate] at here
      have next : parityStep (edgeBits input j) false = edgeBits input (j+1) :=
        parityStep_even _ _ _ allowed
      rw [ih (by omega)] at next
      exact next.symm
  exact zeros checks.length (by omega)

private def pulsePath (atRow : Nat) : Nat → Pair
  | 0 => emptyPair
  | i+1 => parityStep (pulsePath atRow i) (decide (i = atRow))

private theorem pulse_zero (atRow i : Nat) (before : i ≤ atRow) : pulsePath atRow i = emptyPair := by
  induction i with
  | zero => rfl
  | succ n ih =>
    rw [pulsePath,ih (by omega),decide_eq_false (by omega : n ≠ atRow)]
    rfl

private theorem pulse_live (atRow i : Nat) (after : atRow < i) : pulsePath atRow i ≠ emptyPair := by
  induction i with
  | zero => omega
  | succ n ih =>
    by_cases here : n = atRow
    · subst n
      rw [pulsePath,pulse_zero _ _ (Nat.le_refl _),decide_eq_true (rfl : atRow = atRow)]
      decide
    · rw [pulsePath,decide_eq_false here]
      exact fun zero => ih (by omega) (parityStep_zero _ zero)

private theorem pulse_parity (atRow j : Nat) (away : j ≠ atRow) :
    evenCount (tripleCount (pulsePath atRow j).1 (pulsePath atRow j).2 (pulsePath atRow (j+1)).2) = true := by
  rw [pulsePath,decide_eq_false away]
  have localRule : ∀ p : Pair, evenCount (tripleCount p.1 p.2 (parityStep p false).2) = true := by
    intro ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  exact localRule _

/-- Removing any one row test makes the two endpoint requirements
    compatible, regardless of the length of the shared column. -/
theorem one_row_omitted (height : Nat) (omitted : Fin height) :
    feasible (List.ofFn fun j : Fin height => if j = omitted then (fun _ => true) else evenCount)
      initiallyEmpty finallyLive = true := by
  let checks : List CountSpec := List.ofFn fun j : Fin height =>
    if j = omitted then (fun _ => true) else evenCount
  have size : checks.length = height := List.length_ofFn
  let input : Nat → Bool := fun i => (pulsePath omitted.val i).1
  have edge (i : Nat) : edgeBits input i = pulsePath omitted.val i := by
    apply Prod.ext <;> rfl
  have accepts : fits checks input := by
    apply (fits_iff_rows checks input).mpr
    intro j
    rw [show checks[j] = (if (⟨j.val,by have b := j.isLt; omega⟩ : Fin height) = omitted
        then (fun _ => true) else evenCount) by simp [checks]]
    by_cases atOmission : j.val = omitted.val
    · rw [if_pos (Fin.ext atOmission)]
    · rw [if_neg (fun h => atOmission (congrArg Fin.val h))]
      have a := congrArg Prod.snd (edge j.val)
      have b := congrArg Prod.snd (edge (j.val+1))
      change input (j.val+1) = _ at a
      change input (j.val+1+1) = _ at b
      rw [a,show j.val+2 = j.val+1+1 by omega,b]
      exact pulse_parity _ _ atOmission
  change feasible checks initiallyEmpty finallyLive = true
  have existsPort := (scan_signatures checks (edgeBits input 0) (edgeBits input checks.length)).mp
    ((scan_reads ..).mpr ⟨input,rfl,rfl,accepts⟩)
  obtain ⟨p,start,finish,rows⟩ := existsPort
  refine (feasible_iff ..).mpr ⟨p,?_,?_,rows⟩
  · rw [start]
    rfl
  · rw [finish,edge,final_iff]
    exact pulse_live _ _ (by have bound := omitted.isLt; omega)

end CVLab.ContiguousSeam.CountTransfer

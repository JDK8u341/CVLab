import CVLab.MovingBandSeamCapacity

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand
namespace SpacedSeam

/-- Count three successive lengths using one recursive call per length. -/
private def countTriple : Nat → Nat × Nat × Nat
  | 0 => (1,2,3)
  | n+1 =>
    let prior := countTriple n
    (prior.2.1,prior.2.2,prior.2.2+prior.1)

def count (n : Nat) : Nat := (countTriple n).1

@[simp] theorem count_zero : count 0 = 1 := rfl

theorem count_succ (n : Nat) : count (n+1) = count n + count (n-2) := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

theorem count_step (n : Nat) : count (n+3) = count (n+2) + count n := by
  simpa only [Nat.add_sub_cancel] using count_succ (n+2)

theorem count_le_binary (n : Nat) : count n ≤ 2^n := by
  induction n using Nat.strongRecOn with
  | ind n prior =>
    cases n with
    | zero => decide
    | succ n =>
      rw [count_succ,Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add (prior n (by omega))
        (Nat.le_trans (prior (n-2) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega)))

/-- A rational exponential lower estimate, with no real-number assumptions. -/
theorem count_lower_ratio (n : Nat) : 1465^n ≤ 1000^n * count n := by
  induction n using Nat.strongRecOn with
  | ind n prior =>
    match n with
    | 0 | 1 | 2 => decide
    | n+3 =>
      have second := prior (n+2) (by omega)
      have first := prior n (by omega)
      calc
        1465^(n+3) = 1465^n * 1465^3 := Nat.pow_add ..
        _ ≤ 1465^n * (1465^2*1000+1000^3) := Nat.mul_le_mul_left _ (by decide)
        _ = 1465^(n+2)*1000 + 1465^n*1000^3 := by rw [Nat.mul_add,Nat.pow_add,Nat.mul_assoc]
        _ ≤ (1000^(n+2)*count (n+2))*1000 + (1000^n*count n)*1000^3 :=
          Nat.add_le_add (Nat.mul_le_mul_right _ second) (Nat.mul_le_mul_right _ first)
        _ = 1000^(n+3)*count (n+3) := by
          rw [count_step,Nat.mul_add,Nat.pow_add 1000 n 3,Nat.pow_add 1000 n 2,
            show 1000^3 = 1000^2*1000 by rfl]
          ac_rfl

def Valid (n : Nat) (row : Nat → Bool) : Prop :=
  (∀ x, n ≤ x → row x = false) ∧ ∀ x, tripleReading row x ≤ 1

private def darkHead (row : Nat → Bool) : Nat → Bool
  | 0 => false
  | x+1 => row x

private def liveHead (row : Nat → Bool) : Nat → Bool
  | 0 => true
  | 1 | 2 => false
  | x+3 => row x

private theorem firstPair (row : Nat → Bool) (small : tripleReading row 0 ≤ 1) :
    bit (row 0) + bit (row 1) ≤ 1 := by
  change bit (row 0) + bit (row 1) + bit (row 2) ≤ 1 at small
  omega

private theorem darkHead_valid (n : Nat) (row : Nat → Bool) (valid : Valid n row) :
    Valid (n+1) (darkHead row) := by
  obtain ⟨ends,small⟩ := valid
  constructor
  · intro x outside
    cases x with
    | zero => rfl
    | succ x => exact ends x (by omega)
  · intro x
    cases x with
    | zero =>
      change 0 + bit (row 0) + bit (row 1) ≤ 1
      simpa only [Nat.zero_add] using firstPair row (small 0)
    | succ x => exact small x

private theorem liveHead_valid (n : Nat) (row : Nat → Bool) (valid : Valid (n-2) row) :
    Valid (n+1) (liveHead row) := by
  obtain ⟨ends,small⟩ := valid
  constructor
  · intro x outside
    cases x with
    | zero => omega
    | succ x =>
      cases x with
      | zero => rfl
      | succ x => cases x with
        | zero => rfl
        | succ x => exact ends x (by omega)
  · intro x
    cases x with
    | zero => exact show 1 ≤ 1 by decide
    | succ x =>
      cases x with
      | zero =>
        change bit false + bit false + bit (row 0) ≤ 1
        cases row 0 <;> decide
      | succ x =>
        cases x with
        | zero =>
          change 0 + bit (row 0) + bit (row 1) ≤ 1
          simpa only [Nat.zero_add] using firstPair row (small 0)
        | succ x => exact small x

/-- Unrank a spaced row. A dark head consumes one column. A live head
    consumes the next two dark columns, truncated at the end of the row. -/
def decode : (n : Nat) → Fin (count n) → Nat → Bool
  | 0, _ => fun _ => false
  | n+1, i =>
    if dark : i.val < count n then
      darkHead (decode n ⟨i.val,dark⟩)
    else
      liveHead (decode (n-2) ⟨i.val-count n,by
        have total := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq (count_succ n))
        omega⟩)
termination_by n _ => n

theorem decode_valid (n : Nat) (i : Fin (count n)) : Valid n (decode n i) := by
  induction n using Nat.strongRecOn with
  | ind n before =>
    cases n with
    | zero =>
      rw [decode]
      exact ⟨fun _ _ => rfl,fun _ => show 0 ≤ 1 by decide⟩
    | succ n =>
      rw [decode]
      split
      · exact darkHead_valid _ _ (before n (by omega) _)
      · exact liveHead_valid _ _ (before (n-2) (by omega) _)

theorem decode_injective (n : Nat) (a b : Fin (count n)) (same : decode n a = decode n b) : a = b := by
  induction n using Nat.strongRecOn with
  | ind n before =>
    cases n with
    | zero =>
      apply Fin.ext
      have aa := a.isLt
      have bb := b.isLt
      change a.val < 1 at aa
      change b.val < 1 at bb
      omega
    | succ n =>
      rw [decode,decode] at same
      by_cases dA : a.val < count n <;> by_cases dB : b.val < count n
      · simp only [dif_pos dA,dif_pos dB] at same
        have tails := funext fun x => congrFun same (x+1)
        have equal := congrArg Fin.val (before n (by omega) _ _ tails)
        apply Fin.ext
        exact equal
      · simp only [dif_pos dA,dif_neg dB] at same
        have bad := congrFun same 0
        contradiction
      · simp only [dif_neg dA,dif_pos dB] at same
        have bad := congrFun same 0
        contradiction
      · simp only [dif_neg dA,dif_neg dB] at same
        have tails := funext fun x => congrFun same (x+3)
        have equal := before (n-2) (by omega) _ _ tails
        have subtracted := congrArg Fin.val equal
        apply Fin.ext
        dsimp only at subtracted
        omega

private theorem drop_valid (n skip : Nat) (row : Nat → Bool) (valid : Valid n row) :
    Valid (n-skip) (fun j => row (skip+j)) := by
  refine ⟨fun j outside => valid.1 _ (by omega),fun j => ?_⟩
  simpa only [tripleReading,Nat.add_assoc] using valid.2 (skip+j)

private theorem restore_dark (row : Nat → Bool) (head : row 0 = false) :
    darkHead (fun j => row (1+j)) = row := by
  funext j
  cases j with
  | zero => exact head.symm
  | succ j => exact congrArg row (Nat.add_comm 1 j)

private theorem restore_live (row : Nat → Bool) (head : row 0 = true) (small : tripleReading row 0 ≤ 1) :
    liveHead (fun j => row (3+j)) = row := by
  change bit (row 0) + bit (row 1) + bit (row 2) ≤ 1 at small
  rw [head] at small
  have tailOne : row 1 = false := by cases h : row 1 <;> simp_all [bit] <;> omega
  have tailTwo : row 2 = false := by cases h : row 2 <;> simp_all [bit,tailOne]
  funext j
  match j with
  | 0 => exact head.symm
  | 1 => exact tailOne.symm
  | 2 => exact tailTwo.symm
  | j+3 => exact congrArg row (Nat.add_comm 3 j)

/-- Rank a legal row by reading its heads, using the two cases in the count recurrence. -/
def encode : (n : Nat) → (row : Nat → Bool) → Valid n row → Fin (count n)
  | 0, _, _ => ⟨0,by decide⟩
  | n+1, row, valid =>
    if row 0 then
      let tail := encode (n-2) (fun j => row (3+j)) (drop_valid (n+1) 3 row valid)
      ⟨count n + tail.val,by
        have bound := tail.isLt
        rw [count_succ]
        omega⟩
    else
      let tail := encode n (fun j => row (1+j)) (drop_valid (n+1) 1 row valid)
      ⟨tail.val,by have bound := tail.isLt; rw [count_succ]; omega⟩
termination_by n _ _ => n

theorem decode_encode (n : Nat) (row : Nat → Bool) (valid : Valid n row) : decode n (encode n row valid) = row := by
  induction n using Nat.strongRecOn generalizing row with
  | ind n before =>
    cases n with
    | zero =>
      rw [decode]
      exact funext fun j => (valid.1 j (Nat.zero_le _)).symm
    | succ n =>
      by_cases live : row 0 = true
      · rw [encode,if_pos live,decode]
        let tail := encode (n-2) (fun j => row (3+j)) (drop_valid (n+1) 3 row valid)
        change (if h : count n + tail.val < count n then _ else _) = row
        rw [dif_neg (by omega)]
        have restored : count n + tail.val - count n = tail.val := by omega
        rw [show (⟨count n + tail.val - count n, _⟩ : Fin (count (n-2))) = tail from Fin.ext restored]
        rw [before (n-2) (by omega) _ (drop_valid (n+1) 3 row valid)]
        exact restore_live row live (valid.2 0)
      · rw [encode,if_neg live,decode]
        let tail := encode n (fun j => row (1+j)) (drop_valid (n+1) 1 row valid)
        change (if h : tail.val < count n then _ else _) = row
        rw [dif_pos tail.isLt]
        rw [before n (by omega) _ (drop_valid (n+1) 1 row valid)]
        exact restore_dark row (Bool.eq_false_iff.mpr live)

theorem encode_decode (n : Nat) (i : Fin (count n)) : encode n (decode n i) (decode_valid n i) = i :=
  decode_injective n _ _ (decode_encode n _ _)

/-- Materialize a one-dimensional row in one pass through the rank. A live
    head always writes its two following zeros, including any padding. -/
def samples : (n : Nat) → Fin (count n) → List Bool
  | 0, _ => []
  | n+1, i =>
    if dark : i.val < count n then
      false :: samples n ⟨i.val,dark⟩
    else
      true :: false :: false :: samples (n-2) ⟨i.val-count n,by
        have total := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq (count_succ n))
        omega⟩
termination_by n _ => n

theorem samples_read (n : Nat) (i : Fin (count n)) (x : Nat) : (samples n i)[x]?.getD false = decode n i x := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n before =>
    cases n with
    | zero => rw [samples,decode]; rfl
    | succ n =>
      rw [samples,decode]
      by_cases dark : i.val < count n
      · simp only [dif_pos dark]
        cases x with
        | zero => rfl
        | succ x => exact before n (by omega) _ x
      · simp only [dif_neg dark]
        match x with
        | 0 | 1 | 2 => rfl
        | x+3 => exact before (n-2) (by omega) _ x

/-- Recover a row from sliding triple emptiness, starting at its dark end. -/
def recover (empty : Nat → Bool) (start : Nat) : Nat → List Bool
  | 0 => []
  | n+1 =>
    let tail := recover empty (start+1) n
    (!empty start && !tail[0]?.getD false && !tail[1]?.getD false) :: tail

theorem recover_length (empty : Nat → Bool) (start n : Nat) : (recover empty start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ n before => simp [recover,before]

theorem recover_read (empty : Nat → Bool) (start n : Nat) (row : Nat → Bool)
    (valid : Valid (start+n) row)
    (observed : ∀ x, start ≤ x → x < start+n → empty x = (tripleReading row x == 0))
    (i : Nat) : (recover empty start n)[i]?.getD false = row (start+i) := by
  induction n generalizing start i with
  | zero => exact (valid.1 _ (by omega)).symm
  | succ n before =>
    have ends : start+1+n = start+(n+1) := by omega
    have tail (j : Nat) : (recover empty (start+1) n)[j]?.getD false = row (start+1+j) :=
      before (start+1) (ends.symm ▸ valid) (fun x lower upper => observed x (by omega) (by omega)) j
    rw [recover]
    cases i with
    | zero =>
      change (!empty start && !(recover empty (start+1) n)[0]?.getD false &&
        !(recover empty (start+1) n)[1]?.getD false) = row start
      rw [observed start (by omega) (by omega),tail 0,tail 1]
      have small := valid.2 start
      change tripleReading row start ≤ 1 at small
      change (!(tripleReading row start == 0) && !row (start+1) && !row (start+2)) = row start
      cases a : row start <;> cases b : row (start+1) <;> cases c : row (start+2) <;>
        simp_all [tripleReading,tripleCount,bit]
    | succ i =>
      simpa only [List.getElem?_cons_succ,show start+1+i = start+(i+1) by omega] using tail i

/-- A legal length-\(n\) row leaves the last two columns dark. -/
def donor (n : Nat) (code : Fin (count n)) : MovingBand (n+1) := windowDonor (n+1) (decode n code)

theorem donor_test_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (n : Nat) (code : Fin (count n)) (start : Fin n) :
    checkPair rule 0 (donor n code) (windowTest (n+1) start.val) =
      (tripleReading (decode n code) start.val == 0) := by
  have valid := decode_valid n code
  have inside := start.isLt
  have intact := windowCount_untrimmed (n+1) (decode n code) (fun x outside => valid.1 x (by omega))
  rw [donor,windowTest_exact rule supported _ _ (by omega) _ (intact.symm ▸ valid.2),intact]

theorem recover_donor (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (n : Nat) (code : Fin (count n)) (x : Nat) :
    (recover (fun start => checkPair rule 0 (donor n code) (windowTest (n+1) start)) 0 n)[x]?.getD false =
      decode n code x := by
  have valid := decode_valid n code
  have observed (start : Nat) (_ : 0 ≤ start) (inside : start < 0+n) :=
    donor_test_exact rule supported n code ⟨start,by omega⟩
  simpa only [Nat.zero_add] using recover_read _ 0 n _ (by simpa only [Nat.zero_add] using valid) observed x

end SpacedSeam
end CVLab.CausalColumnSeam.ExteriorCut.MovingBand

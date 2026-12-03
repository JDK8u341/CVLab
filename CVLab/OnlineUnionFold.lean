import Std

namespace CVLab.OnlineUnionFold

/-- Least significant level first. A populated level i represents 2^i inputs. -/
abbrev Stack (α : Type u) := List (Option α)

def push (merge : α → α → α) : Stack α → α → Stack α
  | [], x => [some x]
  | none :: s, x => some x :: s
  | some y :: s, x => none :: push merge s (merge y x)

private def absorb (merge : α → α → α) : Option α → Option α → Option α
  | a, none => a
  | none, some y => some y
  | some x, some y => some (merge x y)

/-- Process small occupied levels first, skipping vacant levels. -/
def finish (merge : α → α → α) (empty : α) (s : Stack α) : α :=
  (s.foldl (absorb merge) none).getD empty

private def bitAt (bit : α → Bool) : Option α → Bool
  | none => false
  | some x => bit x

def read (bit : α → Bool) (s : Stack α) : Bool := s.any (bitAt bit)

theorem push_read (merge : α → α → α) (bit : α → Bool)
    (law : ∀ a b, bit (merge a b) = (bit a || bit b)) (s : Stack α) (x : α) :
    read bit (push merge s x) = (read bit s || bit x) := by
  induction s generalizing x with
  | nil => simp [push,read,bitAt]
  | cons item s ih =>
    cases item with
    | none => simp [push,read,bitAt,Bool.or_comm]
    | some y =>
      change (false || read bit (push merge s (merge y x))) = ((bit y || read bit s) || bit x)
      rw [ih,law]
      simp [Bool.or_left_comm,Bool.or_assoc,Bool.or_comm]

private theorem fold_read (merge : α → α → α) (bit : α → Bool)
    (law : ∀ a b, bit (merge a b) = (bit a || bit b)) (s : Stack α) (start : Option α) :
    bitAt bit (s.foldl (absorb merge) start) = (bitAt bit start || read bit s) := by
  induction s generalizing start with
  | nil => simp [read]
  | cons p s ih =>
    rw [List.foldl_cons,ih]
    cases p <;> cases start <;> simp [absorb,bitAt,read,law,Bool.or_assoc]

theorem finish_read (merge : α → α → α) (empty : α) (bit : α → Bool)
    (law : ∀ a b, bit (merge a b) = (bit a || bit b)) (zero : bit empty = false) (s : Stack α) :
    bit (finish merge empty s) = read bit s := by
  have h := fold_read merge bit law s none
  cases e : s.foldl (absorb merge) none <;> simpa [finish,e,bitAt,zero] using h

/-- Number of inputs represented, independent of merge results. -/
def count : Stack α → Nat
  | [] => 0
  | none :: s => 2 * count s
  | some _ :: s => 2 * count s + 1

theorem count_push (merge : α → α → α) (s : Stack α) (x : α) :
    count (push merge s x) = count s + 1 := by
  induction s generalizing x with
  | nil => rfl
  | cons p s ih => cases p <;> simp [push,count,ih] <;> omega

/-- Reachable stacks have no vacant most significant level. -/
def Trimmed : Stack α → Prop
  | [] => True
  | none :: s => s ≠ [] ∧ Trimmed s
  | some _ :: s => Trimmed s

theorem push_trimmed (merge : α → α → α) (s : Stack α) (x : α) (valid : Trimmed s) :
    Trimmed (push merge s x) := by
  have nonempty (s : Stack α) (x : α) : push merge s x ≠ [] := by
    cases s with
    | nil => simp [push]
    | cons a s => cases a <;> simp [push]
  induction s generalizing x with
  | nil => trivial
  | cons p s ih =>
    cases p with
    | none => exact valid.2
    | some y => exact ⟨nonempty s (merge y x),ih _ valid⟩

private theorem count_pos (s : Stack α) (valid : Trimmed s) (hs : s ≠ []) : 0 < count s := by
  induction s with
  | nil => contradiction
  | cons p s ih =>
    cases p with
    | none => have := ih valid.2 valid.1; simp [count]; omega
    | some y => simp [count]

theorem length_le_of_count_lt (s : Stack α) (valid : Trimmed s) (d : Nat)
    (fits : count s < 2^d) : s.length ≤ d := by
  induction d generalizing s with
  | zero =>
    by_cases empty : s = []
    · simp [empty]
    · have := count_pos s valid empty; simp at fits; omega
  | succ d ih =>
    cases s with
    | nil => simp
    | cons p s =>
      cases p <;> simp only [count,Nat.pow_succ] at fits
      · exact Nat.succ_le_succ (ih s valid.2 (by omega))
      · exact Nat.succ_le_succ (ih s valid (by omega))

theorem stack_length (s : Stack α) (valid : Trimmed s) : s.length ≤ (count s).log2+1 := by
  apply length_le_of_count_lt s valid
  by_cases zero : count s = 0
  · simp [zero]
  · exact (Nat.log2_lt zero).mp (Nat.lt_succ_self _)

/-- Charge a binary merge by the sum of its two input masses. These cost
    functions mirror the exact merges and are separate from the evaluator. -/
def pushCharge (merge : α → α → α) (mass : α → Nat) : Stack α → α → Nat
  | [], _ => 0
  | none :: _, _ => 0
  | some y :: s, x => mass y + mass x + pushCharge merge mass s (merge y x)

private def slotMass (mass : α → Nat) : Option α → Nat
  | none => 0
  | some x => mass x

private def credit (mass : α → Nat) : Nat → Stack α → Nat
  | _, [] => 0
  | d, p :: s => d * slotMass mass p + credit mass (d-1) s

private theorem push_credit (merge : α → α → α) (mass : α → Nat)
    (subadd : ∀ x y, mass (merge x y) ≤ mass x + mass y) (s : Stack α) (x : α)
    (d : Nat) (bounded : s.length ≤ d) :
    pushCharge merge mass s x + credit mass d (push merge s x) ≤ d*mass x + credit mass d s := by
  induction s generalizing x d with
  | nil => simp [pushCharge,credit,push,slotMass]
  | cons p s ih =>
    cases d with
    | zero => simp at bounded
    | succ d =>
      have shorter : s.length ≤ d := by simpa using bounded
      cases p with
      | none => simp [pushCharge,credit,push,slotMass]
      | some y =>
        have h := ih (merge y x) d shorter
        have shrink := Nat.mul_le_mul_left d (subadd y x)
        simp [Nat.mul_add] at shrink
        simp only [pushCharge,push,credit,slotMass,Nat.add_one_sub_one,Nat.mul_zero,Nat.zero_add,Nat.succ_mul]
        omega

private def flushCharge (merge : α → α → α) (mass : α → Nat) : Option α → Stack α → Nat
  | _, [] => 0
  | acc, none :: s => flushCharge merge mass acc s
  | none, some y :: s => flushCharge merge mass (some y) s
  | some x, some y :: s => mass x + mass y + flushCharge merge mass (some (merge x y)) s

def finishCharge (merge : α → α → α) (mass : α → Nat) (s : Stack α) :=
  flushCharge merge mass none s

private theorem flush_credit (merge : α → α → α) (mass : α → Nat)
    (subadd : ∀ x y, mass (merge x y) ≤ mass x + mass y) (s : Stack α) (start : Option α) (d : Nat)
    (bounded : s.length ≤ d) :
    flushCharge merge mass start s ≤ d * slotMass mass start + credit mass d s := by
  induction s generalizing start d with
  | nil => simp [flushCharge]
  | cons p s ih =>
    cases d with
    | zero => simp at bounded
    | succ d =>
      have shorter : s.length ≤ d := by simpa using bounded
      cases p with
      | none =>
        have h := ih start d shorter
        simp only [slotMass] at h
        simp only [flushCharge,credit,slotMass,Nat.add_one_sub_one,Nat.succ_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
        omega
      | some y =>
        cases start with
        | none =>
          have h := ih (some y) d shorter
          simp only [slotMass] at h
          simp only [flushCharge,credit,slotMass,Nat.add_one_sub_one,Nat.succ_mul,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
          omega
        | some x =>
          have h := ih (some (merge x y)) d shorter
          have shrink := Nat.mul_le_mul_left d (subadd x y)
          simp only [slotMass] at h
          simp only [Nat.mul_add] at shrink
          simp only [flushCharge,credit,slotMass,Nat.add_one_sub_one,Nat.succ_mul]
          omega

/-- Cost of pushing the remaining inputs and then flushing the stack. -/
def totalCharge (merge : α → α → α) (mass : α → Nat) (s : Stack α) : List α → Nat
  | [] => finishCharge merge mass s
  | x :: xs => pushCharge merge mass s x + totalCharge merge mass (push merge s x) xs

private theorem total_credit (merge : α → α → α) (mass : α → Nat)
    (subadd : ∀ x y, mass (merge x y) ≤ mass x + mass y)
    (xs : List α) (s : Stack α) (trimmed : Trimmed s) (d : Nat) (fits : count s + xs.length < 2^d) :
    totalCharge merge mass s xs ≤ credit mass d s + d*(xs.map mass).sum := by
  induction xs generalizing s with
  | nil =>
    have bounded := length_le_of_count_lt s trimmed d (by simpa using fits)
    simpa [totalCharge,finishCharge,slotMass] using flush_credit merge mass subadd s none d bounded
  | cons x xs ih =>
    have bounded := length_le_of_count_lt s trimmed d (by simp only [List.length_cons] at fits; omega)
    have next := ih (push merge s x) (push_trimmed merge s x trimmed) (by rw [count_push]; simp only [List.length_cons] at fits; omega)
    have step := push_credit merge mass subadd s x d bounded
    simp only [totalCharge,List.map_cons,List.sum_cons,Nat.mul_add]
    omega

theorem charge_bound (merge : α → α → α) (mass : α → Nat)
    (subadd : ∀ x y, mass (merge x y) ≤ mass x + mass y) (xs : List α) :
    totalCharge merge mass [] xs ≤ (xs.length.log2+1)*(xs.map mass).sum := by
  have h : xs.length < 2^(xs.length.log2+1) := by
    by_cases e : xs.length = 0
    · simp [e]
    · exact (Nat.log2_lt e).mp (Nat.lt_succ_self _)
  simpa [credit] using total_credit merge mass subadd xs [] trivial (xs.length.log2+1) (by simpa [count] using h)

def pushSelection (merge : α → α → α) (pick : β → Option α) (s : Stack α) (item : β) : Stack α :=
  match pick item with
  | none => s
  | some x => push merge s x

/-- Selecting an input online gives exactly the stack used to state the
    bound on the mathematical list of successful selections. -/
theorem fold_select (merge : α → α → α) (pick : β → Option α) (xs : List β) (s : Stack α) :
    xs.foldl (pushSelection merge pick) s = (xs.filterMap pick).foldl (push merge) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons p ps ih => cases h : pick p <;> simp [pushSelection,h,List.filterMap_cons,ih]

theorem count_fold (merge : α → α → α) (xs : List α) (s : Stack α) :
    count (xs.foldl (push merge) s) = count s + xs.length := by
  induction xs generalizing s with
  | nil => simp
  | cons p ps ih => simp [ih,count_push,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem trimmed_fold (merge : α → α → α) (xs : List α) (s : Stack α) (h : Trimmed s) :
    Trimmed (xs.foldl (push merge) s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons p ps ih => exact ih _ (push_trimmed merge s p h)

/-- Sum of represented payload lengths, independently of vacant levels. -/
def live (mass : α → Nat) (s : Stack α) : Nat := (s.map (slotMass mass)).sum

private theorem live_push (merge : α → α → α) (mass : α → Nat)
    (subadd : ∀ a b, mass (merge a b) ≤ mass a + mass b) (s : Stack α) (x : α) :
    live mass (push merge s x) ≤ live mass s + mass x := by
  induction s generalizing x with
  | nil => simp [live,push,slotMass]
  | cons p s ih =>
    cases p with
    | none => simp [live,push,slotMass,Nat.add_comm]
    | some y =>
      have next := ih (merge y x)
      have h := subadd y x
      change 0 + live mass (push merge s (merge y x)) ≤ mass y + live mass s + mass x
      omega

theorem live_bound (merge : α → α → α) (mass : α → Nat)
    (subadd : ∀ a b, mass (merge a b) ≤ mass a + mass b) (xs : List α) (s : Stack α) :
    live mass (xs.foldl (push merge) s) ≤ live mass s + (xs.map mass).sum := by
  induction xs generalizing s with
  | nil => simp
  | cons p ps ih =>
    have next := ih (push merge s p)
    have step := live_push merge mass subadd s p
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    omega

private def occupied (s : Stack α) := live (fun _ => 1) s

private theorem after_push_occupied (merge : α → α → α) (s : Stack α) (x : α) :
    0 < occupied (push merge s x) := by
  induction s generalizing x with
  | nil => exact Nat.zero_lt_one
  | cons p s ih =>
    cases p with
    | none => change 0 < 1 + occupied s; omega
    | some y => change 0 < 0 + occupied (push merge s (merge y x)); simpa using ih (merge y x)

private theorem push_unit_charge (merge : α → α → α) (s : Stack α) (x : α) :
    pushCharge merge (fun _ => 1) s x + 2 * occupied (push merge s x) = 2 * (occupied s + 1) := by
  induction s generalizing x with
  | nil => rfl
  | cons p s ih =>
    cases p with
    | none => simp [pushCharge,occupied,live,push,slotMass,Nat.add_comm]
    | some y =>
      have next := ih (merge y x)
      change 1+1+pushCharge merge (fun _ => 1) s (merge y x) + 2*(0 + occupied (push merge s (merge y x)))
        = 2*(1+occupied s+1)
      omega

private theorem flush_unit_charge (merge : α → α → α) (s : Stack α) (a : Option α) :
    flushCharge merge (fun _ => 1) a s = 2 * (slotMass (fun _ => 1) a + occupied s - 1) := by
  induction s generalizing a with
  | nil => cases a <;> rfl
  | cons p s ih =>
    cases p <;> cases a <;> simp [flushCharge,ih,slotMass,occupied,live] <;> omega

private theorem total_unit_charge (merge : α → α → α) (s : Stack α) (xs : List α) :
    totalCharge merge (fun _ => 1) s xs = 2 * (occupied s + xs.length - 1) := by
  induction xs generalizing s with
  | nil => simp [totalCharge,finishCharge,flush_unit_charge,slotMass]
  | cons x xs ih =>
    have step := push_unit_charge merge s x
    have nonempty := after_push_occupied merge s x
    rw [totalCharge,ih,List.length_cons]
    omega

/-- Each merge contributes two units when every operand has unit mass,
    including empty payloads. Thus exactly h−1 merges run on h>0 hits. -/
theorem merge_count_exact (merge : α → α → α) (xs : List α) :
    totalCharge merge (fun _ => 1) [] xs = 2 * (xs.length - 1) :=
  (total_unit_charge merge [] xs).trans (by simp [occupied,live])

end CVLab.OnlineUnionFold

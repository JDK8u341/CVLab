import CVLab.OnlineUnionFold

namespace CVLab.OnlineUnionFold

private def weightAt (d : Nat) : Stack Nat → Nat
  | [] => 0
  | p::s => d*p.getD 0 + weightAt (d+1) s

private theorem weightAt_push (d : Nat) (s : Stack Nat) (x : Nat) :
    weightAt d (push Nat.add s x) = pushCharge Nat.add id s x + d*x + weightAt d s := by
  induction s generalizing d x with
  | nil => simp [weightAt,push,pushCharge]
  | cons p s ih =>
    cases p with
    | none => simp [weightAt,push,pushCharge]
    | some y =>
      rw [push,pushCharge,weightAt,ih]
      simp [weightAt,Nat.add_mul,Nat.mul_add]
      omega

private theorem weightAt_total (s : Stack Nat) (xs : List Nat) :
    let result := xs.foldl (push Nat.add) s
    weightAt 0 result + finishCharge Nat.add id result = totalCharge Nat.add id s xs + weightAt 0 s := by
  induction xs generalizing s with
  | nil => simp [totalCharge,Nat.add_comm]
  | cons x xs ih =>
    simp only [List.foldl_cons,totalCharge]
    rw [ih,weightAt_push]
    simp
    omega

private theorem power_stack (k : Nat) (s : Stack α) (valid : Trimmed s) (h : count s = 2^k) :
    ∃ u, s = List.replicate k none ++ [some u] := by
  induction k generalizing s with
  | zero =>
    have bound := length_le_of_count_lt s valid 1 (by rw [h]; decide)
    cases s with
    | nil => contradiction
    | cons p tail =>
      cases tail with
      | nil => cases p with
        | none => contradiction
        | some x => exact ⟨_,rfl⟩
      | cons p' more => simp at bound
  | succ k ih =>
    have pos := Nat.two_pow_pos k
    cases s with
    | nil => simp only [count,Nat.pow_succ] at h; omega
    | cons p tail =>
      cases p with
      | some y => simp only [count,Nat.pow_succ] at h; omega
      | none =>
        have sub : count tail = 2^k := by simp only [count,Nat.pow_succ] at h; omega
        obtain ⟨u,eq⟩ := ih tail valid.2 sub
        exact ⟨u,by simp [eq,List.replicate_succ]⟩

private def payload (s : Stack Nat) := (s.map (fun p => p.getD 0)).sum

private theorem payload_push (s : Stack Nat) (x : Nat) :
    payload (push Nat.add s x) = payload s + x := by
  induction s generalizing x with
  | nil => simp [payload,push]
  | cons p s ih =>
    cases p with
    | none => simp [payload,push,Nat.add_comm]
    | some y =>
      change 0 + payload (push Nat.add s (y+x)) = y + payload s + x
      rw [ih]; omega

private theorem payload_fold (s : Stack Nat) (xs : List Nat) :
    payload (xs.foldl (push Nat.add) s) = payload s + xs.sum := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [ih,payload_push,Nat.add_assoc]

private theorem single_level (k u d : Nat) :
    weightAt d (List.replicate k none ++ [some u]) = (d+k)*u := by
  induction k generalizing d with
  | zero => simp [weightAt]
  | succ k ih => simp [List.replicate_succ,weightAt,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem flush_single (k u : Nat) :
    finishCharge Nat.add id (List.replicate k none ++ [some u]) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- Unit input lengths and no reduction attain R·log₂(h) for h a power
    of two. This counts the input lengths of the merges themselves. -/
theorem unit_charge_power (k : Nat) :
    totalCharge Nat.add id [] (List.replicate (2^k) 1) = k*2^k := by
  let xs := List.replicate (2^k) 1
  let s := xs.foldl (push Nat.add) []
  have size : count s = 2^k := by simp [s,xs,count_fold,count]
  obtain ⟨u,eq⟩ := power_stack k s (trimmed_fold Nat.add xs [] trivial) size
  have used := payload_fold ([] : Stack Nat) xs
  change payload s = payload [] + xs.sum at used
  rw [eq] at used
  have unit (n : Nat) : (List.replicate n 1).sum = n := by
    induction n <;> simp_all [List.replicate_succ,Nat.add_comm]
  have zeros (n : Nat) : (List.replicate n 0 ++ [u]).sum = u := by
    induction n <;> simp_all [List.replicate_succ]
  have mass : u = 2^k := by simpa [payload,xs,unit,zeros] using used
  have charged := weightAt_total ([] : Stack Nat) xs
  change weightAt 0 s + finishCharge Nat.add id s = totalCharge Nat.add id [] xs + 0 at charged
  rw [eq,single_level,flush_single,mass] at charged
  simpa [xs] using charged.symm

/-- Left fold of additive lengths, charging each merge by its input lengths.
    Initialize with the first length to skip any merge with an empty operand. -/
def eagerCharge (acc : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => acc + x + eagerCharge (acc+x) xs

/-- With a first operand of length a and n further unit operands, the
    doubled charge is n·(2a+n+1). -/
theorem eager_charge_units (a n : Nat) :
    2*eagerCharge a (List.replicate n 1) = n*(2*a+n+1) := by
  induction n generalizing a with
  | zero => simp [eagerCharge]
  | succ n ih =>
    simp only [List.replicate_succ,eagerCharge,Nat.mul_add,ih,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    omega

end CVLab.OnlineUnionFold

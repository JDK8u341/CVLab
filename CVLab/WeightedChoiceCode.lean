namespace CVLab.WeightedChoiceCode

def total : (count : Nat) → (Fin count → Nat) → Nat
  | 0, _ => 0
  | n+1, weight => weight 0 + total n (fun j => weight j.succ)

theorem total_mono (count : Nat) (left right : Fin count → Nat)
    (ordered : ∀ i, left i ≤ right i) : total count left ≤ total count right := by
  induction count with
  | zero => exact Nat.le_refl _
  | succ count prior =>
    exact Nat.add_le_add (ordered 0) (prior _ _ (fun i => ordered i.succ))

theorem total_add (count : Nat) (left right : Fin count → Nat) :
    total count (fun i => left i + right i) = total count left + total count right := by
  induction count with
  | zero => rfl
  | succ count prior =>
    rw [total,total,total,prior]
    omega

theorem total_mul_right (count : Nat) (weight : Fin count → Nat) (factor : Nat) :
    total count (fun i => weight i * factor) = total count weight * factor := by
  induction count with
  | zero => simp only [total,Nat.zero_mul]
  | succ count prior =>
    rw [total,total,prior,Nat.add_mul]

def encode : {count : Nat} → (weight : Fin count → Nat) → (choice : Fin count) →
    Fin (weight choice) → Fin (total count weight)
  | 0, _, choice, _ => Fin.elim0 choice
  | n+1, weight, choice, index =>
    Fin.cases (motive := fun j => Fin (weight j) → Fin (total (n+1) weight))
      (fun i => ⟨i.val,by have := i.isLt; rw [total]; omega⟩)
      (fun tag i =>
        let rest := encode (fun j : Fin n => weight j.succ) tag i
        ⟨weight 0+rest.val,by rw [total]; exact Nat.add_lt_add_left rest.isLt _⟩) choice index

/-- The weight of all earlier groups in the ordered choice. -/
def before : {n : Nat} → (Fin n → Nat) → Fin n → Nat
  | 0,_,i => i.elim0
  | n+1,weight,i => Fin.cases 0 (fun j => weight 0 + before (fun t : Fin n => weight t.succ) j) i

theorem encode_val (weights : Fin n → Nat) (choice : Fin n) (index : Fin (weights choice)) :
    (encode weights choice index).val = before weights choice + index.val := by
  induction n with
  | zero => exact choice.elim0
  | succ n prior =>
    cases choice using Fin.cases
    · simp only [encode,before,Fin.cases_zero,Fin.val_mk,Nat.zero_add]
    · simp only [encode,before,Fin.cases_succ,prior,Nat.add_assoc]

def decode : {count : Nat} → (weight : Fin count → Nat) → Fin (total count weight) →
    (choice : Fin count) × Fin (weight choice)
  | 0, _, i => Fin.elim0 i
  | n+1, weight, i =>
    if fits : i.val < weight 0 then ⟨0,⟨i.val,fits⟩⟩
    else
      let part := decode (fun j : Fin n => weight j.succ)
        ⟨i.val-weight 0,by have found := i.isLt; change i.val < weight 0 + total n (fun j => weight j.succ) at found; omega⟩
      ⟨part.1.succ,part.2⟩

theorem decode_encode {count : Nat} (weight : Fin count → Nat) (choice : Fin count)
    (index : Fin (weight choice)) :
    decode weight (encode weight choice index) = ⟨choice,index⟩ := by
  induction count with
  | zero => exact Fin.elim0 choice
  | succ n prior =>
    cases choice using Fin.cases with
    | zero =>
      simp only [encode,Fin.cases_zero,decode,Fin.val_mk,dif_pos index.isLt]
    | succ choice =>
      let rest := encode (fun j : Fin n => weight j.succ) choice index
      have outside : ¬ weight 0+rest.val < weight 0 := by omega
      have rec : (⟨weight 0+rest.val-weight 0,by have := rest.isLt; omega⟩ :
          Fin (total n (fun j => weight j.succ))) = rest := by
        apply Fin.ext
        simp only [Nat.add_sub_cancel_left]
      simp only [encode,Fin.cases_succ,decode,Fin.val_mk,show
        ¬ weight 0+(encode (fun j : Fin n => weight j.succ) choice index).val < weight 0 from outside,
        dif_neg]
      change (⟨_,_⟩ : (choice : Fin (n+1)) × Fin (weight choice)) = _
      have decoded := prior (fun j : Fin n => weight j.succ) choice index
      change decode (fun j : Fin n => weight j.succ) rest = _ at decoded
      let after (part : (j : Fin n) × Fin (weight j.succ)) :
          (j : Fin (n+1)) × Fin (weight j) := ⟨part.1.succ,part.2⟩
      have shift := congrArg after decoded
      rw [← rec] at shift
      exact shift

theorem encode_decode {count : Nat} (weight : Fin count → Nat) (code : Fin (total count weight)) :
    encode weight (decode weight code).1 (decode weight code).2 = code := by
  induction count with
  | zero => exact Fin.elim0 code
  | succ n prior =>
    by_cases first : code.val < weight 0
    · have branch : decode weight code = ⟨0,⟨code.val,first⟩⟩ := by
        rw [decode,dif_pos first]
      rw [branch]
      apply Fin.ext
      rfl
    · let tailWeights := fun j : Fin n => weight j.succ
      let remaining : Fin (total n tailWeights) :=
        ⟨code.val-weight 0,by have found := code.isLt; change code.val < weight 0 + total n tailWeights at found; omega⟩
      have branch : decode weight code = ⟨(decode tailWeights remaining).1.succ,(decode tailWeights remaining).2⟩ := by
        rw [decode,dif_neg first]
      rw [branch]
      apply Fin.ext
      change weight 0+(encode tailWeights (decode tailWeights remaining).1 (decode tailWeights remaining).2).val = _
      rw [prior tailWeights remaining]
      change weight 0+(code.val-weight 0) = code.val
      omega

end CVLab.WeightedChoiceCode

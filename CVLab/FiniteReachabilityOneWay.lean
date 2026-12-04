import CVLab.FiniteReachabilitySeparated

namespace CVLab.FiniteReachability

variable {n m : Nat}

/-- Across a one-way cut a path is a left prefix, one bridge, and a right suffix. -/
def bridgeBit (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (bridges : List (Fin n × Fin m)) (i : Fin n) (j : Fin m) : Bool :=
  bridges.any fun (a,b) => left i a && right b j

@[simp] theorem bridgeBit_cons (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (a : Fin n) (b : Fin m) (rest : List (Fin n × Fin m)) (i : Fin n) (j : Fin m) :
    bridgeBit left right ((a,b) :: rest) i j = ((left i a && right b j) || bridgeBit left right rest i j) := rfl

private theorem bridgeBit_join (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (old new : List (Fin n × Fin m)) (i : Fin n) (j : Fin m) :
    bridgeBit left right (old ++ new) i j = (bridgeBit left right old i j || bridgeBit left right new i j) :=
  List.any_append

@[simp] private theorem noSupport (read : Fin n → Fin n → Bool) (reverse : Bool) (i : Fin n) :
    supportBit read reverse [] i = false := rfl

def readOneWay (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (bridges : List (Fin n × Fin m)) (i j : Fin (n+m)) : Bool :=
  match splitOrdinal i,splitOrdinal j with
  | .inl a,.inl b => left a b
  | .inr a,.inr b => right a b
  | .inl a,.inr b => bridgeBit left right bridges a b
  | .inr _,.inl _ => false

@[simp] theorem readOneWay_left (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (bridges : List (Fin n × Fin m)) (i j : Fin n) :
    readOneWay left right bridges (i.castAdd m) (j.castAdd m) = left i j := by simp [readOneWay]

@[simp] theorem readOneWay_right (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (bridges : List (Fin n × Fin m)) (i j : Fin m) :
    readOneWay left right bridges (i.natAdd n) (j.natAdd n) = right i j := by simp [readOneWay]

@[simp] theorem readOneWay_cross (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (bridges : List (Fin n × Fin m)) (i : Fin n) (j : Fin m) :
    readOneWay left right bridges (i.castAdd m) (j.natAdd n) = bridgeBit left right bridges i j := by
  simp [readOneWay]

@[simp] theorem readOneWay_reverse (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (bridges : List (Fin n × Fin m)) (i : Fin m) (j : Fin n) :
    readOneWay left right bridges (i.natAdd n) (j.castAdd m) = false := by simp [readOneWay]

@[simp] theorem readOneWay_empty (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool) :
    readOneWay left right [] = readSeparated left right := by
  funext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [bridgeBit]

theorem readOneWay_trans (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (bridges : List (Fin n × Fin m))
    (l : ∀ {i j k}, left i j = true → left j k = true → left i k = true)
    (r : ∀ {i j k}, right i j = true → right j k = true → right i k = true)
    {i j k : Fin (n+m)} (first : readOneWay left right bridges i j = true)
    (second : readOneWay left right bridges j k = true) : readOneWay left right bridges i k = true := by
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> induction k using Fin.addCases <;>
    simp at first second ⊢
  · exact l first second
  · obtain ⟨⟨a,b⟩,mem,hit⟩ := List.any_eq_true.mp second
    obtain ⟨starts,finishes⟩ := Bool.and_eq_true_iff.mp hit
    exact List.any_eq_true.mpr ⟨(a,b),mem,Bool.and_eq_true_iff.mpr ⟨l first starts,finishes⟩⟩
  · obtain ⟨⟨a,b⟩,mem,hit⟩ := List.any_eq_true.mp first
    obtain ⟨starts,finishes⟩ := Bool.and_eq_true_iff.mp hit
    exact List.any_eq_true.mpr ⟨(a,b),mem,Bool.and_eq_true_iff.mpr ⟨starts,r finishes second⟩⟩
  · exact r first second

/-- Any transitive relation containing the two blocks and all bridges contains the one-way reader. -/
theorem readOneWay_least (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (bridges : List (Fin n × Fin m)) (accept : Fin (n+m) → Fin (n+m) → Prop)
    (trans : ∀ {i j k}, accept i j → accept j k → accept i k)
    (keepsLeft : ∀ i j, left i j = true → accept (i.castAdd m) (j.castAdd m))
    (keepsRight : ∀ i j, right i j = true → accept (i.natAdd n) (j.natAdd n))
    (keepsBridge : ∀ a b, (a,b) ∈ bridges → accept (a.castAdd m) (b.natAdd n))
    (i j : Fin (n+m)) (path : readOneWay left right bridges i j = true) : accept i j := by
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp at path
  · exact keepsLeft _ _ path
  · obtain ⟨⟨a,b⟩,mem,hit⟩ := List.any_eq_true.mp path
    obtain ⟨starts,finishes⟩ := Bool.and_eq_true_iff.mp hit
    exact trans (keepsLeft _ _ starts) (trans (keepsBridge a b mem) (keepsRight _ _ finishes))
  · exact keepsRight _ _ path

/-- Reflexivity inside the blocks ensures that the reader contains each listed bridge. -/
theorem readOneWay_keepsBridge (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (bridges : List (Fin n × Fin m)) (a : Fin n) (b : Fin m) (mem : (a,b) ∈ bridges)
    (l : left a a = true) (r : right b b = true) :
    readOneWay left right bridges (a.castAdd m) (b.natAdd n) = true := by
  rw [readOneWay_cross]
  exact List.any_eq_true.mpr ⟨(a,b),mem,Bool.and_eq_true_iff.mpr ⟨l,r⟩⟩

private theorem bit_forward_left (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (bridges : List (Fin n × Fin m)) (enter : List (Fin n)) (i : Fin n) :
    supportBit (readOneWay left right bridges) false (enter.map (Fin.castAdd m)) (i.castAdd m) =
      supportBit left false enter i := by
  induction enter with
  | nil => rfl
  | cons a rest ih => simp [supportBit_cons,ih]

private theorem bit_forward_right (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (bridges : List (Fin n × Fin m)) (enter : List (Fin n)) (i : Fin m) :
    supportBit (readOneWay left right bridges) false (enter.map (Fin.castAdd m)) (i.natAdd n) = false := by
  induction enter with
  | nil => rfl
  | cons a rest ih => simp [supportBit_cons,ih]

private theorem bit_reverse_left (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (bridges : List (Fin n × Fin m)) (leave : List (Fin m)) (i : Fin n) :
    supportBit (readOneWay left right bridges) true (leave.map (Fin.natAdd n)) (i.castAdd m) = false := by
  induction leave with
  | nil => rfl
  | cons a rest ih => simp [supportBit_cons,ih]

private theorem bit_reverse_right (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (bridges : List (Fin n × Fin m)) (leave : List (Fin m)) (i : Fin m) :
    supportBit (readOneWay left right bridges) true (leave.map (Fin.natAdd n)) (i.natAdd n) =
      supportBit right true leave i := by
  induction leave with
  | nil => rfl
  | cons a rest ih => simp [supportBit_cons,ih]

def bridgeAppend (bridges : List (Fin n × Fin m)) (enter : List (Fin n)) :
    List (Fin n × Fin (m+1)) :=
  bridges.map (fun (a,b) => (a,b.castSucc)) ++ enter.map (fun a => (a,Fin.last m))

private theorem bridgeBit_append (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (bridges : List (Fin n × Fin m)) (enter : List (Fin n)) (leave : List (Fin m))
    (i : Fin n) (j : Fin m) :
    bridgeBit left (readAppended right [] leave) (bridgeAppend bridges enter) i j.castSucc =
      (bridgeBit left right bridges i j ||
        (supportBit left false enter i && supportBit right true leave j)) := by
  have old : bridgeBit left (readAppended right [] leave)
      (bridges.map (fun (a,b) => (a,b.castSucc))) i j.castSucc = bridgeBit left right bridges i j := by
    induction bridges with
    | nil => rfl
    | cons edge rest ih =>
      obtain ⟨a,b⟩ := edge
      unfold bridgeBit at *
      simp [readAppended_old,supportBit,ih]
  have added : bridgeBit left (readAppended right [] leave)
      (enter.map (fun a => (a,Fin.last m))) i j.castSucc =
        (supportBit left false enter i && supportBit right true leave j) := by
    induction enter with
    | nil => rfl
    | cons a rest ih =>
      change ((left i a && readAppended right [] leave (Fin.last m) j.castSucc) ||
        bridgeBit left (readAppended right [] leave) (rest.map fun b => (b,Fin.last m)) i j.castSucc) = _
      rw [readAppended_out,ih,supportBit_cons]
      cases left i a <;> cases supportBit left false rest i <;> cases supportBit right true leave j <;> rfl
  rw [bridgeAppend,bridgeBit_join,old,added]

private theorem bridgeBit_append_last (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (bridges : List (Fin n × Fin m)) (enter : List (Fin n)) (leave : List (Fin m)) (i : Fin n) :
    bridgeBit left (readAppended right [] leave) (bridgeAppend bridges enter) i (Fin.last m) =
      supportBit left false enter i := by
  have before : bridgeBit left (readAppended right [] leave)
      (bridges.map (fun (a,b) => (a,b.castSucc))) i (Fin.last m) = false := by
    induction bridges with
    | nil => rfl
    | cons edge rest ih =>
      obtain ⟨a,b⟩ := edge
      simp [ih]
  have added : bridgeBit left (readAppended right [] leave)
      (enter.map (fun a => (a,Fin.last m))) i (Fin.last m) = supportBit left false enter i := by
    induction enter with
    | nil => rfl
    | cons a rest ih => simp [supportBit_cons,ih]
  rw [bridgeAppend,bridgeBit_join,before,added,Bool.false_or]

@[simp] private theorem castAdd_castSucc (i : Fin n) :
    (i.castAdd m).castSucc = i.castAdd (m+1) := rfl

@[simp] private theorem natAdd_castSucc (i : Fin m) :
    (i.natAdd n).castSucc = i.castSucc.natAdd n := rfl

@[simp] private theorem natAdd_last : (Fin.last m).natAdd n = Fin.last (n+m) := rfl

/-- An append with left entrances and right exits keeps the cut one-way, even after earlier bridges. -/
theorem readAppended_oneWay (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (bridges : List (Fin n × Fin m)) (enter : List (Fin n)) (leave : List (Fin m)) (i j : Fin (n+m+1)) :
    readAppended (readOneWay left right bridges) (enter.map (Fin.castAdd m)) (leave.map (Fin.natAdd n)) i j =
      readOneWay left (readAppended right [] leave) (bridgeAppend bridges enter) i j := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rw [readAppended_last,← natAdd_last (n := n) (m := m),readOneWay_right,readAppended_last]
    | cast j =>
      induction j using Fin.addCases with
      | left j =>
        rw [readAppended_out,bit_reverse_left,castAdd_castSucc,← natAdd_last (n := n) (m := m),readOneWay_reverse]
      | right j =>
        rw [readAppended_out,bit_reverse_right,natAdd_castSucc,← natAdd_last (n := n) (m := m),readOneWay_right,
          readAppended_out]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.addCases with
      | left i =>
        rw [readAppended_into,bit_forward_left,castAdd_castSucc,← natAdd_last (n := n) (m := m),readOneWay_cross,
          bridgeBit_append_last]
      | right i =>
        rw [readAppended_into,bit_forward_right,natAdd_castSucc,← natAdd_last (n := n) (m := m),readOneWay_right,
          readAppended_into]
        rfl
    | cast j =>
      rw [readAppended_old]
      induction i using Fin.addCases <;> induction j using Fin.addCases <;>
        simp [readAppended_old,bit_forward_left,bit_forward_right,bit_reverse_left,bit_reverse_right,bridgeBit_append]

/-- Reject a left support if even one occurrence is on the right. -/
def leftSupport? : List (Fin (n+m)) → Option (List (Fin n))
  | [] => some []
  | i :: support =>
    match splitOrdinal i with
    | .inl j => (leftSupport? support).map (j :: ·)
    | .inr _ => none

theorem leftSupport?_some (support : List (Fin (n+m))) (projected : List (Fin n)) :
    leftSupport? support = some projected ↔ projected.map (Fin.castAdd m) = support := by
  constructor
  · induction support generalizing projected with
    | nil => simp [leftSupport?]
    | cons i support ih =>
      simp only [leftSupport?]
      split
      · rename_i j routed
        intro found
        cases scan : leftSupport? support with
        | none => simp [scan] at found
        | some rest =>
          have eq : j :: rest = projected := by simpa [scan] using found
          subst projected
          rw [List.map_cons,splitOrdinal_eq_left i j routed,ih _ scan]
      · simp
  · intro same
    subst support
    induction projected with
    | nil => rfl
    | cons j rest ih => simp [leftSupport?,ih]

/-- Returning from the right can create a new path between previously unrelated left ordinals. -/
theorem reverseBridge_changes_left :
    readOneWay (n := 2) (m := 1) (· == ·) (· == ·) [(0,0)] 0 1 = false ∧
      readAppended (readOneWay (n := 2) (m := 1) (· == ·) (· == ·) [(0,0)]) [2] [1] 0 1 = true := by
  decide

end CVLab.FiniteReachability

import CVLab.FiniteReachabilityView

namespace CVLab.FiniteReachability

variable {n m : Nat}

/-- Route an ordinal at a contiguous cut, subtracting the cut only on the right. -/
@[inline] def splitOrdinal (i : Fin (n+m)) : Sum (Fin n) (Fin m) :=
  if h : i.val < n then .inl ⟨i.val,h⟩
  else .inr ⟨i.val-n,by have bound := i.isLt; omega⟩

@[simp] theorem splitOrdinal_left (i : Fin n) : splitOrdinal (i.castAdd m) = .inl i := by
  simp [splitOrdinal,Fin.castAdd,i.isLt,Fin.castLE]

@[simp] theorem splitOrdinal_right (j : Fin m) : splitOrdinal (j.natAdd n) = .inr j := by
  simp [splitOrdinal,Fin.natAdd,Nat.not_lt.mpr (Nat.le_add_right n j.val)]
  apply Fin.ext
  change n+j.val-n = j.val
  omega

theorem splitOrdinal_eq_left (i : Fin (n+m)) (a : Fin n) (hit : splitOrdinal i = .inl a) :
    a.castAdd m = i := by
  unfold splitOrdinal at hit
  split at hit
  · cases hit
    rfl
  · contradiction

theorem splitOrdinal_eq_right (i : Fin (n+m)) (b : Fin m) (hit : splitOrdinal i = .inr b) :
    b.natAdd n = i := by
  unfold splitOrdinal at hit
  split at hit
  · contradiction
  · cases hit
    apply Fin.ext
    change n+(i.val-n) = i.val
    omega

/-- Disjoint union of readers, preserving the left ordinals and shifting the right ordinals. -/
def readSeparated (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (i j : Fin (n+m)) : Bool :=
  match splitOrdinal i,splitOrdinal j with
  | .inl a,.inl b => left a b
  | .inr a,.inr b => right a b
  | _,_ => false

@[simp] theorem readSeparated_left (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool) (i j : Fin n) :
    readSeparated left right (i.castAdd m) (j.castAdd m) = left i j := by simp [readSeparated]

@[simp] theorem readSeparated_right (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool) (i j : Fin m) :
    readSeparated left right (i.natAdd n) (j.natAdd n) = right i j := by simp [readSeparated]

@[simp] theorem readSeparated_left_right (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (i : Fin n) (j : Fin m) : readSeparated left right (i.castAdd m) (j.natAdd n) = false := by
  simp [readSeparated]

@[simp] theorem readSeparated_right_left (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (i : Fin m) (j : Fin n) : readSeparated left right (i.natAdd n) (j.castAdd m) = false := by
  simp [readSeparated]

theorem readSeparated_refl (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (l : ∀ i, left i i = true) (r : ∀ i, right i i = true) (i : Fin (n+m)) :
    readSeparated left right i i = true := by
  induction i using Fin.addCases <;> simp [l,r]

theorem readSeparated_trans (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (l : ∀ {i j k}, left i j = true → left j k = true → left i k = true)
    (r : ∀ {i j k}, right i j = true → right j k = true → right i k = true)
    {i j k : Fin (n+m)} (first : readSeparated left right i j = true)
    (second : readSeparated left right j k = true) : readSeparated left right i k = true := by
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> induction k using Fin.addCases <;>
    simp at first second ⊢
  · exact l first second
  · exact r first second

@[simp] private theorem castAdd_castSucc (i : Fin n) :
    (i.castAdd m).castSucc = i.castAdd (m+1) := rfl

@[simp] private theorem natAdd_castSucc (i : Fin m) :
    (i.natAdd n).castSucc = i.castSucc.natAdd n := rfl

@[simp] private theorem natAdd_last : (Fin.last m).natAdd n = Fin.last (n+m) := rfl

@[simp] private theorem supportBit_right (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (reverse : Bool) (support : List (Fin m)) (i : Fin m) :
    supportBit (readSeparated left right) reverse (support.map (Fin.natAdd n)) (i.natAdd n) =
      supportBit right reverse support i := by
  induction support with
  | nil => rfl
  | cons j rest ih => cases reverse <;> simp [supportBit_cons,ih]

@[simp] private theorem supportBit_cross (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (reverse : Bool) (support : List (Fin m)) (i : Fin n) :
    supportBit (readSeparated left right) reverse (support.map (Fin.natAdd n)) (i.castAdd m) = false := by
  induction support with
  | nil => rfl
  | cons j rest ih => cases reverse <;> simp [supportBit_cons,ih]

/-- With both supports inside the right block, an append commutes with disjoint union. -/
theorem readAppended_separated (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (enter leave : List (Fin m)) (i j : Fin (n+m+1)) :
    readAppended (readSeparated left right) (enter.map (Fin.natAdd n)) (leave.map (Fin.natAdd n)) i j =
      readSeparated left (readAppended right enter leave) i j := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rw [readAppended_last,← natAdd_last (n := n) (m := m),readSeparated_right,readAppended_last]
    | cast j =>
      induction j using Fin.addCases with
      | left j =>
        rw [readAppended_out,supportBit_cross,castAdd_castSucc,← natAdd_last (n := n) (m := m),readSeparated_right_left]
      | right j =>
        rw [readAppended_out,supportBit_right,natAdd_castSucc,← natAdd_last (n := n) (m := m),readSeparated_right,
          readAppended_out]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.addCases with
      | left i =>
        rw [readAppended_into,supportBit_cross,castAdd_castSucc,← natAdd_last (n := n) (m := m),readSeparated_left_right]
      | right i =>
        rw [readAppended_into,supportBit_right,natAdd_castSucc,← natAdd_last (n := n) (m := m),readSeparated_right,
          readAppended_into]
    | cast j =>
      rw [readAppended_old]
      induction i using Fin.addCases <;> induction j using Fin.addCases <;>
        simp [readAppended_old]

/-- A bridge with one endpoint on each side creates a formerly absent crossing path. -/
theorem readAppended_separated_bridge (left : Fin n → Fin n → Bool) (right : Fin m → Fin m → Bool)
    (a : Fin n) (b : Fin m) (leftLoop : left a a = true) (rightLoop : right b b = true) :
    readAppended (readSeparated left right) [a.castAdd m] [b.natAdd n]
      (a.castAdd m).castSucc (b.natAdd n).castSucc = true := by
  rw [readAppended_old,supportBit_cons,supportBit_cons]
  simp [leftLoop,rightLoop]

/-- The list is accepted precisely when every occurrence is in the right block. -/
def rightSupport? : List (Fin (n+m)) → Option (List (Fin m))
  | [] => some []
  | i :: support =>
    match splitOrdinal i with
    | .inl _ => none
    | .inr j => (rightSupport? support).map (j :: ·)

theorem rightSupport?_some (support : List (Fin (n+m))) (projected : List (Fin m)) :
    rightSupport? support = some projected ↔ projected.map (Fin.natAdd n) = support := by
  constructor
  · induction support generalizing projected with
    | nil => simp [rightSupport?]
    | cons i support ih =>
      simp only [rightSupport?]
      split
      · simp
      · rename_i j routed
        intro found
        cases scan : rightSupport? support with
        | none => simp [scan] at found
        | some rest =>
          have eq : j :: rest = projected := by simpa [scan] using found
          subst projected
          rw [List.map_cons,splitOrdinal_eq_right i j routed,ih _ scan]
  · intro same
    subst support
    induction projected with
    | nil => rfl
    | cons j rest ih =>
      simp [rightSupport?,ih]

theorem rightSupport?_accepts (support : List (Fin (n+m))) :
    (rightSupport? support).isSome = true ↔ ∀ i ∈ support, n ≤ i.val := by
  induction support with
  | nil => simp [rightSupport?]
  | cons i rest ih =>
    simp only [rightSupport?,List.forall_mem_cons]
    split
    · rename_i a routed
      have eq := splitOrdinal_eq_left i a routed
      have impossible : ¬ n ≤ i.val := by rw [← eq]; exact Nat.not_le.mpr a.isLt
      simp [impossible]
    · rename_i b routed
      have eq := splitOrdinal_eq_right i b routed
      have inside : n ≤ i.val := by rw [← eq]; exact Nat.le_add_right n b.val
      cases found : rightSupport? rest <;> simp_all

end CVLab.FiniteReachability

import CVLab.QuietSeamMonitor

namespace CVLab.CausalColumnSeam.QuietProbe

/-- `key` is one below the smallest permitted incoming rank.
    An enabled clause preserves the input and can raise it to `floor`. -/
structure RankClause where
  key : Nat
  floor : Nat
  deriving DecidableEq, Repr

def RankClause.eval (clause : RankClause) (rank : Nat) : Nat :=
  if clause.key < rank then max rank clause.floor else 0

abbrev RankFunction := List RankClause

namespace RankFunction

def eval (clauses : RankFunction) (rank : Nat) : Nat := (clauses.map (·.eval rank)).foldr max 0

@[simp] theorem eval_nil (rank : Nat) : eval [] rank = 0 := rfl

@[simp] theorem eval_cons (clause : RankClause) (rest : RankFunction) (rank : Nat) :
    eval (clause::rest) rank = max (clause.eval rank) (eval rest rank) := rfl

def keys (clauses : RankFunction) : List Nat := clauses.map RankClause.key

theorem le_foldMax (values : List Nat) (k : Nat) (pos : 0 < k) :
    k ≤ values.foldr max 0 ↔ ∃ v ∈ values, k ≤ v := by
  induction values with
  | nil => simp [Nat.not_le.mpr pos]
  | cons v rest ih =>
    simp only [List.foldr_cons,List.mem_cons]
    have arbitrate : k ≤ max v (rest.foldr max 0) ↔ k ≤ v ∨ k ≤ rest.foldr max 0 := by omega
    rw [arbitrate,ih]
    constructor
    · rintro (head | ⟨w,next,bound⟩)
      · exact ⟨v,.inl rfl,head⟩
      · exact ⟨w,.inr next,bound⟩
    · rintro ⟨w,(rfl | next),bound⟩
      · exact .inl bound
      · exact .inr ⟨w,next,bound⟩

theorem eq_of_positive_le (a b : Nat) (same : ∀ k, 0 < k → (k ≤ a ↔ k ≤ b)) : a = b := by
  apply Nat.le_antisymm
  · by_cases ha : a = 0
    · omega
    · exact (same a (by omega)).mp (Nat.le_refl _)
  · by_cases hb : b = 0
    · omega
    · exact (same b (by omega)).mpr (Nat.le_refl _)

theorem le_eval (f : RankFunction) (k rank : Nat) (positive : 0 < k) :
    k ≤ eval f rank ↔ ∃ c ∈ f, c.key < rank ∧ k ≤ max rank c.floor := by
  unfold eval
  rw [le_foldMax _ _ positive]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_,⟨c,within,rfl⟩,ge⟩
    by_cases hit : c.key < rank
    · exact ⟨c,within,hit,by simpa only [RankClause.eval,if_pos hit] using ge⟩
    · simp only [RankClause.eval,if_neg hit] at ge
      omega
  · rintro ⟨c,within,hit,ge⟩
    exact ⟨c.eval rank,⟨c,within,rfl⟩,by simpa only [RankClause.eval,if_pos hit]⟩

@[simp] theorem eval_zero (f : RankFunction) : eval f 0 = 0 := by
  induction f with
  | nil => rfl
  | cons head tail ih => simp [RankClause.eval,ih]

theorem eval_mono (f : RankFunction) {a b : Nat} (order : a ≤ b) : eval f a ≤ eval f b := by
  by_cases zero : eval f a = 0
  · omega
  · have positive : 0 < eval f a := by omega
    obtain ⟨c,mem,hit,bound⟩ := (le_eval f _ a positive).mp (Nat.le_refl _)
    exact (le_eval f _ b positive).mpr ⟨c,mem,by omega,by omega⟩

theorem rank_le_eval (f : RankFunction) (r : Nat) (notZero : 0 < eval f r) : r ≤ eval f r := by
  by_cases start : r = 0
  · omega
  · obtain ⟨c,mem,hit,_⟩ := (le_eval f 1 r (by decide)).mp notZero
    exact (le_eval f r r (by omega)).mpr ⟨c,mem,hit,Nat.le_max_left _ _⟩

theorem eval_append (f g : RankFunction) (r : Nat) : eval (f++g) r = max (eval f r) (eval g r) := by
  induction f with
  | nil => simp
  | cons c rest ih => simp only [List.cons_append,eval_cons,ih,Nat.max_assoc]

def insert (clause : RankClause) : RankFunction → RankFunction
  | [] => [clause]
  | c::rest => if c.key = clause.key then ⟨c.key,max c.floor clause.floor⟩::rest else c::insert clause rest

theorem eval_insert (f : RankFunction) (clause : RankClause) (r : Nat) :
    eval (insert clause f) r = max (clause.eval r) (eval f r) := by
  induction f with
  | nil => simp [insert]
  | cons c rest ih =>
    by_cases same : c.key = clause.key
    · rw [insert,if_pos same,eval_cons,eval_cons]
      simp only [RankClause.eval,same]
      change max (if clause.key < r then max r (max c.floor clause.floor) else 0) _ = _
      by_cases openGate : clause.key < r
      · simp only [if_pos openGate]
        omega
      · simp [openGate]
    · simp only [insert,if_neg same,eval_cons,ih]
      omega

theorem keys_insert (f : RankFunction) (clause : RankClause) (k : Nat) :
    k ∈ keys (insert clause f) ↔ k = clause.key ∨ k ∈ keys f := by
  induction f with
  | nil => simp [keys,insert]
  | cons c rest ih =>
    by_cases same : c.key = clause.key
    · rw [insert,if_pos same]
      simp only [keys,List.map_cons,List.mem_cons,same]
      exact ⟨fun h => .inr h,fun h => h.elim Or.inl id⟩
    · simp only [insert,if_neg same,keys,List.map_cons,List.mem_cons]
      change (k = c.key ∨ k ∈ keys (insert clause rest)) ↔ _
      rw [ih]
      exact ⟨fun h => h.elim (fun eq => .inr (.inl eq)) (fun h => h.elim Or.inl (fun mem => .inr (.inr mem))),
        fun h => h.elim (fun eq => .inr (.inl eq)) (fun h => h.elim Or.inl (fun mem => .inr (.inr mem)))⟩

theorem keys_insert_nodup (f : RankFunction) (clause : RankClause) (unique : (keys f).Nodup) :
    (keys (insert clause f)).Nodup := by
  induction f with
  | nil => simp [keys,insert]
  | cons c rest ih =>
    change (c.key :: keys rest).Nodup at unique
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    by_cases same : c.key = clause.key
    · simp only [insert,if_pos same]
      exact unique
    · simp only [insert,if_neg same]
      apply List.nodup_cons.mpr
      exact ⟨fun listed => ((keys_insert rest clause c.key).mp listed).elim same fresh,ih tail⟩

/-- Merge terms with the same threshold by retaining the larger floor. -/
def normalize (f : RankFunction) : RankFunction := f.foldr insert []

@[simp] theorem eval_normalize (f : RankFunction) (r : Nat) : eval (normalize f) r = eval f r := by
  induction f with
  | nil => rfl
  | cons c rest ih => simp only [normalize,List.foldr_cons,eval_insert,eval_cons]; rw [← normalize,ih]

theorem keys_normalize (f : RankFunction) (k : Nat) : k ∈ keys (normalize f) ↔ k ∈ keys f := by
  induction f with
  | nil => rfl
  | cons c rest ih =>
    change k ∈ keys (insert c (normalize rest)) ↔ k ∈ (c.key :: keys rest)
    rw [keys_insert,ih,List.mem_cons]

theorem keys_normalize_nodup (f : RankFunction) : (keys (normalize f)).Nodup := by
  induction f with
  | nil => exact List.nodup_nil
  | cons c rest ih => exact keys_insert_nodup _ _ ih

theorem length_slice_bound (f : RankFunction) (allowed : List Nat)
    (within : ∀ k ∈ keys f, k ∈ allowed) : (normalize f).length ≤ allowed.length := by
  have count := nodup_length_of_subset _ allowed (keys_normalize_nodup f)
    (fun k h => within k ((keys_normalize f k).mp h))
  simpa only [keys,List.length_map] using count

def fromRow (check : MonitorRow) (a b c : Row) : RankFunction :=
  match check.test a b c with
  | none => []
  | some true => [⟨check.deadline-1,0⟩]
  | some false => [⟨if check.deadline ≤ check.stamp then 0 else check.deadline-1,check.stamp⟩]

theorem eval_fromRow (check : MonitorRow) (a b c : Row) (rank : Nat) :
    eval (fromRow check a b c) rank = advanceRank check a b c rank := by
  cases seen : check.test a b c with
  | none => simp [fromRow,advanceRank,seen]
  | some light =>
    cases light
    · simp only [fromRow,advanceRank,seen,Bool.false_eq_true,if_false,eval_cons,eval_nil,Nat.max_zero,RankClause.eval]
      by_cases time : check.deadline ≤ check.stamp
      · rw [if_pos time]
        have eq : (0 < rank ∧ check.deadline ≤ max rank check.stamp) ↔ 0 < rank := by omega
        simp only [eq]
      · rw [if_neg time]
        have eq : (0 < rank ∧ check.deadline ≤ max rank check.stamp) ↔ check.deadline-1 < rank := by omega
        simp only [eq]
    · simp only [fromRow,advanceRank,seen,if_true,eval_cons,eval_nil,Nat.max_zero,RankClause.eval]
      have eq : (0 < rank ∧ check.deadline ≤ rank) ↔ check.deadline-1 < rank := by omega
      simp only [eq]

theorem keys_fromRow (check : MonitorRow) (a b c : Row) (k : Nat) (mem : k ∈ keys (fromRow check a b c)) :
    k = 0 ∨ k = check.deadline-1 := by
  cases seen : check.test a b c with
  | none => simp [fromRow,seen,keys] at mem
  | some light =>
    cases light
    · by_cases stamp : check.deadline ≤ check.stamp <;> simp [fromRow,seen,keys,stamp] at mem <;> simp [mem]
    · exact .inr (by simpa [fromRow,seen,keys] using mem)

def NoUnitFloor (f : RankFunction) : Prop := ∀ c ∈ f, c.floor ≠ 1

private theorem noUnit_insert (f : RankFunction) (c : RankClause) (rest : NoUnitFloor f) (head : c.floor ≠ 1) :
    NoUnitFloor (insert c f) := by
  induction f with
  | nil => simpa [insert,NoUnitFloor]
  | cons old tail ih =>
    have bottom := rest old List.mem_cons_self
    have next : NoUnitFloor tail := fun d h => rest d (List.mem_cons_of_mem _ h)
    by_cases same : old.key = c.key
    · rw [insert,if_pos same]
      intro d mem
      rcases List.mem_cons.mp mem with rfl | mem
      · change max old.floor c.floor ≠ 1
        omega
      · exact next d mem
    · rw [insert,if_neg same]
      intro d mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact bottom
      · exact ih next d mem

theorem noUnit_normalize (f : RankFunction) (valid : NoUnitFloor f) : NoUnitFloor (normalize f) := by
  induction f with
  | nil => exact valid
  | cons c rest ih =>
    exact noUnit_insert (normalize rest) c (ih (fun d h => valid d (List.mem_cons_of_mem _ h))) (valid c List.mem_cons_self)

theorem noUnit_fromRow (check : MonitorRow) (a b c : Row) (stamp : check.stamp ≠ 1) :
    NoUnitFloor (fromRow check a b c) := by
  cases seen : check.test a b c with
  | none => simp [fromRow,seen,NoUnitFloor]
  | some live => cases live <;> simp [fromRow,seen,NoUnitFloor,stamp]

end RankFunction

end CVLab.CausalColumnSeam.QuietProbe

import CVLab.FrontSixthPairMeasure

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

/-- One requested output width, with both variables shared across all rows. -/
structure Row where
  p : Plan
  target : Nat
  deriving Repr, DecidableEq

def Row.Holds (r : Row) (u v : Nat) : Prop := r.p.atWidth u v = r.target

instance (r : Row) (u v : Nat) : Decidable (r.Holds u v) := by
  unfold Row.Holds
  infer_instance

def Row.zero : Row := ⟨⟨0,0,0⟩,0⟩

def Row.add (r s : Row) : Row :=
  ⟨⟨r.p.constant+s.p.constant, r.p.left+s.p.left, r.p.right+s.p.right⟩, r.target+s.target⟩

def Row.scale (r : Row) (k : Nat) : Row :=
  ⟨⟨k*r.p.constant,k*r.p.left,k*r.p.right⟩, k*r.target⟩

/-- Four weighted sums, stored as sixteen naturals. Each field names
    the component of the original row acting as its weight. -/
structure Moments where
  constant : Row
  left : Row
  right : Row
  target : Row
  deriving Repr, DecidableEq

def Moments.rows (m : Moments) : List Row := [m.constant,m.left,m.right,m.target]

theorem Moments.rows_length (m : Moments) : m.rows.length = 4 := rfl

def Moments.empty : Moments := ⟨.zero,.zero,.zero,.zero⟩

def Moments.singleton (r : Row) : Moments :=
  ⟨r.scale r.p.constant,r.scale r.p.left,r.scale r.p.right,r.scale r.target⟩

def Moments.merge (x y : Moments) : Moments :=
  ⟨x.constant.add y.constant,x.left.add y.left,x.right.add y.right,x.target.add y.target⟩

def Moments.push (m : Moments) (r : Row) : Moments := m.merge (.singleton r)

/-- A single left-to-right pass, with no dependence on the eventual
    choice of widths. The bit lengths of the sixteen entries may grow. -/
def summarize (rows : List Row) : Moments := rows.foldl Moments.push Moments.empty

theorem Moments.merge_assoc (x y z : Moments) :
    (x.merge y).merge z = x.merge (y.merge z) := by
  simp only [merge,Row.add,Nat.add_assoc]

theorem Moments.merge_comm (x y : Moments) : x.merge y = y.merge x := by
  simp only [merge,Row.add,Nat.add_comm]

@[simp] theorem Moments.empty_merge (x : Moments) : empty.merge x = x := by
  simp [merge,empty,Row.zero,Row.add]

@[simp] theorem Moments.merge_empty (x : Moments) : x.merge empty = x :=
  (merge_comm _ _).trans (empty_merge _)

/-- An existing accumulator can be extended by any new batch. -/
theorem Moments.fold_merge (x : Moments) (rows : List Row) :
    rows.foldl push x = x.merge (summarize rows) := by
  induction rows generalizing x with
  | nil => simp [summarize]
  | cons r rs ih =>
    rw [List.foldl_cons,ih,push,merge_assoc]
    change _ = x.merge (rs.foldl push (empty.push r))
    rw [push,empty_merge,ih]

theorem summarize_append (xs ys : List Row) :
    summarize (xs ++ ys) = (summarize xs).merge (summarize ys) := by
  rw [summarize,List.foldl_append,Moments.fold_merge]
  rfl

@[simp] theorem summarize_nil : summarize [] = Moments.empty := rfl

theorem summarize_cons (r : Row) (rows : List Row) :
    summarize (r :: rows) = (Moments.singleton r).merge (summarize rows) := by
  change rows.foldl Moments.push (Moments.empty.push r) = _
  rw [Moments.push,Moments.empty_merge,Moments.fold_merge]

private def residual (r : Row) (u v : Nat) : Int := (r.p.atWidth u v : Int)-r.target

private theorem residual_zero (r : Row) (u v : Nat) : residual r u v = 0 ↔ r.Holds u v := by
  rw [residual,Int.sub_eq_zero,Int.ofNat_inj,Row.Holds]

private theorem residual_add (r s : Row) (u v : Nat) :
    residual (r.add s) u v = residual r u v + residual s u v := by
  simp only [residual,Row.add,Plan.atWidth,Nat.add_mul,Int.ofNat_add]
  omega

private theorem residual_scale (r : Row) (k u v : Nat) :
    residual (r.scale k) u v = (k : Int)*residual r u v := by
  simp only [residual,Row.scale,Plan.atWidth,Nat.mul_assoc,← Nat.mul_add,Int.ofNat_mul,Int.mul_sub]

/-- Pairing the four signed residuals with (1,u,v,-1) recovers
    the sum of the squared residuals of the original equations. -/
private def energy (m : Moments) (u v : Nat) : Int :=
  residual m.constant u v + (u : Int)*residual m.left u v +
    (v : Int)*residual m.right u v - residual m.target u v

private theorem energy_merge (x y : Moments) (u v : Nat) :
    energy (x.merge y) u v = energy x u v + energy y u v := by
  simp only [energy,Moments.merge,residual_add,Int.mul_add]
  omega

private theorem energy_singleton (r : Row) (u v : Nat) :
    energy (Moments.singleton r) u v = residual r u v * residual r u v := by
  simp only [energy,Moments.singleton,residual_scale,← Int.mul_assoc,
    Int.mul_comm (u : Int) (r.p.left : Int),Int.mul_comm (v : Int) (r.p.right : Int),
    ← Int.add_mul,← Int.sub_mul]
  simp only [residual,Plan.atWidth,Int.ofNat_add,Int.ofNat_mul]

private theorem nonnegative (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg (by omega) (by omega)

private theorem energy_exact (rows : List Row) (u v : Nat) :
    0 ≤ energy (summarize rows) u v ∧
      (energy (summarize rows) u v = 0 ↔ ∀ r ∈ rows, r.Holds u v) := by
  induction rows with
  | nil => simp [energy,residual,Moments.empty,Row.zero,Plan.atWidth]
  | cons r rs ih =>
    rw [summarize_cons,energy_merge,energy_singleton]
    have h := nonnegative (residual r u v)
    refine ⟨Int.add_nonneg h ih.1,?_⟩
    have split : residual r u v * residual r u v + energy (summarize rs) u v = 0 ↔
        residual r u v * residual r u v = 0 ∧ energy (summarize rs) u v = 0 := by omega
    rw [split,Int.mul_eq_zero,or_self,residual_zero,ih.2,List.forall_mem_cons]

private theorem holds_of_rows (rows : List Row) (u v : Nat)
    (same : ∀ r ∈ rows, r.Holds u v) :
    ∀ r ∈ (summarize rows).rows, r.Holds u v := by
  induction rows with
  | nil => simp [Moments.rows,Moments.empty,Row.Holds,Row.zero,Plan.atWidth]
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp same
    have rest := ih tail
    simp only [summarize_cons,Moments.rows,Moments.merge,Moments.singleton,List.forall_mem_cons,
      List.not_mem_nil,implies_true,and_true,← residual_zero] at rest ⊢
    simp only [residual_add,residual_scale,(residual_zero r u v).mpr head,Int.mul_zero,Int.zero_add]
    exact rest

/-- The four equations preserve the entire solution set, including
    inconsistency. Every row refers to the very same pair of widths. -/
theorem summarize_exact (rows : List Row) (u v : Nat) :
    (∀ r ∈ (summarize rows).rows, r.Holds u v) ↔ ∀ r ∈ rows, r.Holds u v := by
  refine ⟨?_,holds_of_rows rows u v⟩
  intro same
  apply (energy_exact rows u v).2.mp
  let m := summarize rows
  have zero (r : Row) (member : r ∈ m.rows) := (residual_zero r u v).mpr (same r member)
  change energy m u v = 0
  rw [energy,zero m.constant (by simp [Moments.rows]),zero m.left (by simp [Moments.rows]),
    zero m.right (by simp [Moments.rows]),zero m.target (by simp [Moments.rows])]
  simp

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

import CVLab.PairPack

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

/-- A common inclusive bound for the three coefficients and the target. -/
def Row.Bounded (r : Row) (H : Nat) : Prop :=
  r.p.constant ≤ H ∧ r.p.left ≤ H ∧ r.p.right ≤ H ∧ r.target ≤ H

def Moments.Bounded (m : Moments) (H : Nat) : Prop :=
  ∀ r ∈ m.rows, r.Bounded H

theorem Moments.bounded_iff (m : Moments) (H : Nat) :
    m.Bounded H ↔ m.constant.Bounded H ∧ m.left.Bounded H ∧ m.right.Bounded H ∧ m.target.Bounded H := by
  simp [Bounded,rows]

theorem Row.Bounded.mono (small : Row.Bounded r H) (le : H ≤ K) : r.Bounded K := by
  unfold Row.Bounded at *
  omega

theorem Row.Bounded.add (a : Row.Bounded r H) (b : Row.Bounded s K) :
    (r.add s).Bounded (H+K) :=
  ⟨Nat.add_le_add a.1 b.1, Nat.add_le_add a.2.1 b.2.1,
    Nat.add_le_add a.2.2.1 b.2.2.1, Nat.add_le_add a.2.2.2 b.2.2.2⟩

theorem Row.Bounded.scale (a : Row.Bounded r H) (le : k ≤ K) :
    (r.scale k).Bounded (K*H) :=
  ⟨Nat.mul_le_mul le a.1, Nat.mul_le_mul le a.2.1,
    Nat.mul_le_mul le a.2.2.1, Nat.mul_le_mul le a.2.2.2⟩

theorem Moments.Bounded.merge (a : Moments.Bounded x H) (b : Moments.Bounded y K) :
    (x.merge y).Bounded (H+K) := by
  simp only [Moments.bounded_iff,Moments.merge] at a b ⊢
  exact ⟨a.1.add b.1,a.2.1.add b.2.1,a.2.2.1.add b.2.2.1,a.2.2.2.add b.2.2.2⟩

theorem Row.Bounded.singleton (small : Row.Bounded r H) :
    (Moments.singleton r).Bounded (H*H) := by
  simp only [Moments.bounded_iff,Moments.singleton]
  exact ⟨small.scale small.1,small.scale small.2.1,
    small.scale small.2.2.1,small.scale small.2.2.2⟩

/-- One pass accumulates products of pairs of input fields. This bound
    applies to every prefix of the input, including the empty prefix. -/
theorem summarize_bound (rows : List Row) (H : Nat) (small : ∀ r ∈ rows, r.Bounded H) :
    (summarize rows).Bounded (rows.length*H*H) := by
  induction rows with
  | nil => simp [Moments.Bounded,Moments.rows,Moments.empty,Row.zero,Row.Bounded]
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp small
    rw [summarize_cons,List.length_cons,Nat.succ_mul,Nat.add_mul,Nat.add_comm]
    exact head.singleton.merge (ih tail)

/-- The two multipliers in a conjunction sum to at most 4B+3. -/
def pairBound (B : Nat) := (4*B+3)*B

theorem Row.Bounded.both (a : Row.Bounded r B) (b : Row.Bounded s B) :
    (r.both s).Bounded (pairBound B) := by
  let k := r.target+s.target+1
  have lo : k ≤ 2*B+1 := by unfold k; have := a.2.2.2; have := b.2.2.2; omega
  have hi : k+1 ≤ 2*B+2 := by omega
  rw [pairBound,show 4*B+3 = (2*B+1)+(2*B+2) by omega,Nat.add_mul]
  exact (a.scale lo).add (b.scale hi)

theorem Moments.Bounded.packed (a : Moments.Bounded m B) :
    m.packed.Bounded (pairBound (pairBound B)) := by
  rw [Moments.bounded_iff] at a
  exact (a.1.both a.2.1).both (a.2.2.1.both a.2.2.2)

theorem summarize_packed_bound (rows : List Row) (H : Nat)
    (small : ∀ r ∈ rows, r.Bounded H) :
    (summarize rows).packed.Bounded (pairBound (pairBound (rows.length*H*H))) :=
  (summarize_bound rows H small).packed

private theorem mul_bits (left : x < 2^a) (right : y < 2^b) : x*y < 2^(a+b) := by
  rw [Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt left))
    (Nat.mul_lt_mul_of_pos_left right (Nat.two_pow_pos a))

theorem pairBound_bits (bound : B < 2^w) : pairBound B < 2^(2*w+2) := by
  have left : 4*B+3 < 2^(w+2) := by rw [Nat.pow_add]; omega
  rw [show 2*w+2 = w+2+w by omega]
  exact mul_bits left bound

/-- If the number of observations fits in k bits and every original
    field in b bits, each of the four packed fields fits in 4k+8b+6 bits. -/
theorem summarize_packed_bits (rows : List Row) (H : Nat)
    (small : ∀ r ∈ rows, r.Bounded H) (count : rows.length < 2^k) (fields : H < 2^b) :
    (summarize rows).packed.Bounded (2^(4*k+8*b+6)-1) := by
  have total := pairBound_bits (pairBound_bits (mul_bits (mul_bits count fields) fields))
  rw [show 2*(2*(k+b+b)+2)+2 = 4*k+8*b+6 by omega] at total
  exact (summarize_packed_bound rows H small).mono (by omega)

private def uniformRow (H : Nat) : Row := ⟨⟨H,H,H⟩,H⟩

private theorem uniform_both (B : Nat) :
    (uniformRow B).both (uniformRow B) = uniformRow (pairBound B) := by
  have cost : (B+B+1)*B + (B+B+1+1)*B = pairBound B := by
    rw [← Nat.add_mul,pairBound,show B+B+1+(B+B+1+1) = 4*B+3 by omega]
  simp only [Row.both,Row.add,Row.scale,uniformRow,cost]

private theorem uniform_summary (n H : Nat) :
    summarize (List.replicate n (uniformRow H)) =
      let r := uniformRow (n*H*H)
      Moments.mk r r r r := by
  induction n with
  | zero => simp [Moments.empty,Row.zero,uniformRow]
  | succ n ih =>
    rw [List.replicate_succ,summarize_cons,ih,Nat.succ_mul,Nat.add_mul,Nat.add_comm]
    rfl

/-- The polynomial bounds are attained simultaneously by all fields.
    Repetition is allowed, and (0,0) satisfies every row of this example. -/
theorem bounds_attained (n H : Nat) :
    ∃ rows : List Row, rows.length = n ∧ (∀ r ∈ rows, r.Bounded H ∧ r.Holds 0 0) ∧
      (∀ r ∈ (summarize rows).rows, r = ⟨⟨n*H*H,n*H*H,n*H*H⟩,n*H*H⟩) ∧
      (let B := pairBound (pairBound (n*H*H))
       (summarize rows).packed = ⟨⟨B,B,B⟩,B⟩) := by
  refine ⟨List.replicate n (uniformRow H),List.length_replicate,?_,?_,?_⟩
  · intro r mem
    rw [(List.mem_replicate.mp mem).2]
    simp [uniformRow,Row.Bounded,Row.Holds,Plan.atWidth]
  · rw [uniform_summary]
    simp [Moments.rows,uniformRow]
  · simp only [uniform_summary,Moments.packed,uniform_both]
    rfl

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

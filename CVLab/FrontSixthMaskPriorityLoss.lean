import CVLab.FrontSixthMaskPriorityCodes

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority.Code.Loss

open ContiguousSeam.CountTransfer (edgeBits)

/-- A single disabled window followed by k groups [b,false,false].
    The active triples in distinct groups have disjoint supports. -/
def family (s : Nat → Bool) : Nat → List Bool
  | 0 => [false]
  | k+1 => family s k ++ [s k,false,false]

theorem family_length (s : Nat → Bool) (k : Nat) : (family s k).length = 3*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [family,List.length_append,List.length_cons,List.length_nil,ih]; omega

theorem family_rank (s : Nat → Bool) (k : Nat) :
    rank (family s (k+1)) = 3 := by
  have step3 (m : List Bool) (b : Bool) :
      rank (m ++ [b,false,false]) = step (step (step (rank m) b) false) false := by
    rw [rank,rank,List.foldl_append]
    rfl
  induction k with
  | zero => rw [family,step3]; cases s 0 <;> rfl
  | succ k ih => rw [family,step3,ih]; cases s (k+1) <;> rfl

private theorem block (b : Bool) (x : Nat → Bool) :
    Valid [b,false,false] x ↔
      (b = true → (x 0).toNat + (x 1).toNat + (x 2).toNat = 1) := by
  rw [valid_iff]
  constructor
  · exact fun h => h 0 (by simp)
  · intro yes i bound kept
    simp at bound
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact yes kept
    · contradiction
    · contradiction

private theorem valid (s x : Nat → Bool) (k : Nat) :
    Valid (family s k) x ↔ ∀ j < k, s j = true →
      (x (3*j+1)).toNat + (x (3*j+2)).toNat + (x (3*j+3)).toNat = 1 := by
  induction k with
  | zero => simp [family,Valid,ContiguousSeam.CountTransfer.fits,test]
  | succ k ih =>
    rw [family,valid_append,ih,block,family_length]
    constructor
    · rintro ⟨earlier,last⟩ j small
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ small) with rfl | lt
      · exact last
      · exact earlier j lt
    · exact fun h => ⟨fun j lt => h j (by omega),h k (by omega)⟩

/-- Keep the first two bits of each group zero and place the required
    one, if any, as far to the right as possible. -/
def witness (s : Nat → Bool) (i : Nat) : Bool :=
  if 3 ≤ i ∧ i%3 = 0 then s (i/3-1) else false

private theorem first (s : Nat → Bool) (j : Nat) : witness s (3*j+1) = false :=
  if_neg (by omega)

private theorem second (s : Nat → Bool) (j : Nat) : witness s (3*j+2) = false :=
  if_neg (by omega)

theorem read_bit (s : Nat → Bool) (j : Nat) : witness s (3*j+3) = s j := by
  rw [witness,if_pos (by omega),show (3*j+3)/3-1 = j by omega]

/-- Both ends are fixed to 00 throughout. -/
def Least (m : List Bool) (x : Nat → Bool) :=
  Fits m (false,false) (false,false) x ∧
    ∀ y, Fits m (false,false) (false,false) y → Lex m.length x y

theorem least (s : Nat → Bool) (k : Nat) : Least (family s k) (witness s) := by
  constructor
  · refine ⟨rfl,?_,(valid s _ k).mpr ?_⟩
    · rw [family_length,edgeBits,first,show 3*k+1+1 = 3*k+2 by omega,second]
    · intro j _ kept
      rw [first,second,read_bit,kept]
      rfl
  · intro y good i inside prior hit
    rw [family_length] at inside
    have pos : 3 ≤ i ∧ i%3 = 0 := by
      unfold witness at hit
      split at hit
      · assumption
      · contradiction
    let j := i/3-1
    have eq : i = 3*j+3 := by dsimp only [j]; omega
    have a := (prior (3*j+1) (by omega)).symm.trans (first s j)
    have b := (prior (3*j+2) (by omega)).symm.trans (second s j)
    rw [eq,read_bit] at hit
    have sum := (valid s y k).mp good.2.2 j (by omega) hit
    rw [a,b,show false.toNat = 0 from rfl,Nat.zero_add] at sum
    rw [eq]
    exact Bool.toNat_eq_one.mp sum

theorem four :
    rank [false,false,false,false] = rank [false,true,false,false] ∧
    ∃ x y, Least [false,false,false,false] x ∧ Least [false,true,false,false] y ∧
      x 3 = false ∧ y 3 = true :=
  ⟨rfl,_,_,least (fun _ => false) 1,least (fun _ => true) 1,rfl,rfl⟩

/-- A decoder is given the full priority code and a b-bit supplement.
    It need answer only internal bits, at the single boundary 00 to 00.
    It may depend on n and need only work when a least witness exists. -/
def Stores (n b : Nat) :=
  ∃ (save : List Bool → BitVec b) (read : Fin 94 → BitVec b → Nat → Bool),
    ∀ m : List Bool, m.length = n → ∀ x, Least m x →
      ∀ i, 2 ≤ i → i < n → read (rank m) (save m) i = x i

theorem lower (k b : Nat) (ok : Stores (3*k+1) b) : k ≤ b := by
  obtain ⟨save,read,exact⟩ := ok
  let bits := fun w : Fin (2^k) => (BitVec.ofFin w).getLsbD
  let mask := fun w => family (bits w) k
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  apply finCode_card_le (fun w => (save (mask w)).toFin)
  intro a d hit
  have eq : rank (mask a) = rank (mask d) := by
    unfold mask
    cases k with
    | zero => rfl
    | succ k => rw [family_rank,family_rank]
  have point (w : Fin (2^k)) (j : Nat) (inside : j < k) :
      read (rank (mask w)) (save (mask w)) (3*j+3) = bits w j :=
    (exact _ (family_length (bits w) k) _ (least (bits w) k) _ (by omega) (by omega)).trans
      (read_bit _ _)
  have same : BitVec.ofFin a = BitVec.ofFin d := by
    apply BitVec.eq_of_getLsbD_eq
    intro j inside
    change bits a j = bits d j
    rw [← point a j inside,← point d j inside,eq,BitVec.toFin_inj.mp hit]
  exact congrArg BitVec.toFin same

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority.Code.Loss

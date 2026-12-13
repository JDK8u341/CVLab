import CVLab.FrontSixthMask

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.MaskCode

open CVLab.ContiguousSeam.CountTransfer

/-- Number states in breadth-first order, starting from the empty mask, with
    false before true. The finite closure and separation checks are below. -/
def start : Fin 40 := 0

private def transitions : Vector (Fin 40 × Fin 40) 40 :=
  #v[(1,2),(3,4),(5,6),(3,7),(8,9),(10,11),(12,13),(3,7),
     (3,14),(1,15),(10,16),(17,18),(10,19),(20,2),(3,21),(8,4),
     (10,16),(10,22),(5,23),(24,25),(10,26),(8,27),(10,28),(17,11),
     (10,29),(12,30),(31,32),(3,14),(17,33),(10,34),(24,19),(10,35),
     (20,36),(10,22),(24,37),(10,38),(31,26),(10,29),(31,39),(10,35)]

/-- Append a single mask bit. The two entries are for an omitted or a
    required one-in-three test, respectively. -/
def step (i : Fin 40) (bit : Bool) : Fin 40 :=
  if bit then transitions[i.val].2 else transitions[i.val].1

def rank (mask : List Bool) : Fin 40 := mask.foldl step start

private def words : Vector (List Bool) 40 :=
  #v[[],[false],
     [true],[false,false],
     [false,true],[true,false],
     [true,true],[false,false,true],
     [false,true,false],[false,true,true],
     [true,false,false],[true,false,true],
     [true,true,false],[true,true,true],
     [false,true,false,true],[false,true,true,true],
     [true,false,false,true],[true,false,true,false],
     [true,false,true,true],[true,true,false,true],
     [true,true,true,false],[false,true,false,true,true],
     [true,false,true,false,true],[true,false,true,true,true],
     [true,true,false,true,false],[true,true,false,true,true],
     [true,true,true,false,true],[false,true,false,true,true,true],
     [true,false,true,false,true,true],[true,true,false,true,false,true],
     [true,true,false,true,true,true],[true,true,true,false,true,false],
     [true,true,true,false,true,true],[true,false,true,false,true,true,true],
     [true,true,false,true,false,true,true],[true,true,true,false,true,false,true],
     [true,true,true,false,true,true,true],[true,true,false,true,false,true,true,true],
     [true,true,true,false,true,false,true,true],[true,true,true,false,true,false,true,true,true]]

def reprMask (i : Fin 40) := words[i.val]

private def signatures : Vector Nat 40 :=
  #v[33825,43605,532,65535,4454,1370,322,30583,
     22015,17459,4095,1633,1445,1057,26231,8789,
     1911,4085,820,1558,2645,13175,1910,1362,
     3935,835,358,21879,1907,1895,1317,1535,
     1075,1909,1847,1655,597,1879,887,1399]

def decode (i : Fin 40) : Transfer :=
  .ofFn fun l => .ofFn fun r => (signatures[i.val]).testBit (4*l.val+r.val)

/-- Bounded composition by replaying the right representative. -/
def compose (i j : Fin 40) := (reprMask j).foldl step i

theorem decode_start : decode start = identity := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- Only the 80 local transitions are checked. In particular this certificate
    is independent of the length and does not try all masks up to that length. -/
theorem decode_step (i : Fin 40) (b : Bool) :
    decode (step i b) = join (decode i) (one (test b)) := by
  rw [← beq_iff_eq]
  revert i b
  decide +kernel

set_option maxHeartbeats 0 in
theorem rank_reprMask (i : Fin 40) : rank (reprMask i) = i := by
  revert i
  decide +kernel

theorem decode_fold (i : Fin 40) (mask : List Bool) :
    decode (mask.foldl step i) = join (decode i) (table mask) := by
  induction mask generalizing i with
  | nil => exact (identity_right _).symm
  | cons b mask ih => rw [List.foldl_cons,ih,decode_step,join_assoc,table_cons]

theorem decode_rank (mask : List Bool) : decode (rank mask) = table mask := by
  rw [rank,decode_fold,decode_start,join_identity]

/-- Read a single packed bit without constructing a vector of rows. -/
def lookup (i : Fin 40) (l r : Pair) : Bool :=
  signatures[i.val].testBit (4*(l.1.toNat + 2*l.2.toNat) + (r.1.toNat + 2*r.2.toNat))

theorem lookup_decode (i : Fin 40) (l r : Pair) : lookup i l r = entry (decode i) l r := by
  rcases l with ⟨a,b⟩
  rcases r with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem lookup_rank (mask : List Bool) (l r : Pair) :
    lookup (rank mask) l r = entry (table mask) l r := by
  rw [lookup_decode,decode_rank]

theorem table_reprMask (i : Fin 40) : table (reprMask i) = decode i := by
  rw [← decode_rank,rank_reprMask]

theorem decode_compose (i j : Fin 40) : decode (compose i j) = join (decode i) (decode j) := by
  rw [compose,decode_fold,table_reprMask]

set_option maxHeartbeats 0 in
private theorem sig_unique : ∀ i j : Fin 40, signatures[i.val] = signatures[j.val] → i = j := by
  decide +kernel

private def nibble (t : Transfer) (p : Pair) : Nat :=
  (entry t p (false,false)).toNat + 2*(entry t p (true,false)).toNat +
  4*(entry t p (false,true)).toNat + 8*(entry t p (true,true)).toNat

private def fingerprint (t : Transfer) : Nat :=
  nibble t (false,false) + 16*nibble t (true,false) +
  256*nibble t (false,true) + 4096*nibble t (true,true)

set_option maxHeartbeats 0 in
private theorem fingerprint_decode (i : Fin 40) : fingerprint (decode i) = signatures[i.val] := by
  revert i
  decide +kernel

theorem decode_injective {i j : Fin 40} (eq : decode i = decode j) : i = j := by
  apply sig_unique
  rw [← fingerprint_decode,← fingerprint_decode,eq]

theorem rank_iff (xs ys : List Bool) : rank xs = rank ys ↔ table xs = table ys := by
  rw [← decode_rank,← decode_rank]
  exact ⟨congrArg decode,decode_injective⟩

theorem rank_append (xs ys : List Bool) : rank (xs ++ ys) = compose (rank xs) (rank ys) := by
  apply decode_injective
  rw [decode_compose,decode_rank,decode_rank,decode_rank,table_append]

theorem compose_assoc (i j k : Fin 40) :
    compose (compose i j) k = compose i (compose j k) := by
  apply decode_injective
  simp only [decode_compose,join_assoc]

theorem start_left (i : Fin 40) : compose start i = i := rank_reprMask i

theorem start_right (i : Fin 40) : compose i start = i := rfl

theorem reprMask_le (i : Fin 40) : (reprMask i).length ≤ 9 := by
  revert i
  decide +kernel

private theorem step_le (i : Fin 40) (b : Bool) :
    (reprMask (step i b)).length ≤ (reprMask i).length + 1 := by
  revert i b
  decide +kernel

private theorem fold_le (i : Fin 40) (xs : List Bool) :
    (reprMask (xs.foldl step i)).length ≤ (reprMask i).length + xs.length := by
  induction xs generalizing i with
  | nil => exact Nat.le_refl _
  | cons b xs ih =>
    rw [List.foldl_cons,List.length_cons]
    have h := ih (step i b)
    have k := step_le i b
    omega

/-- The representatives are shortest even against arbitrary-length alternatives. -/
theorem reprMask_shortest {i : Fin 40} {xs : List Bool} (eq : table xs = decode i) :
    (reprMask i).length ≤ xs.length := by
  have hit : rank xs = i := decode_injective ((decode_rank xs).trans eq)
  rw [← hit,rank]
  simpa only [show (reprMask start).length = 0 from rfl,Nat.zero_add] using fold_le start xs

theorem needs_nine : ∃ i : Fin 40, ∀ xs : List Bool, table xs = decode i → 9 ≤ xs.length :=
  ⟨39,fun _ eq => reprMask_shortest eq⟩

theorem entry_injective {i j : Fin 40}
    (eq : ∀ l r, entry (decode i) l r = entry (decode j) l r) : i = j := by
  apply decode_injective
  rw [← table_reprMask,← table_reprMask] at eq ⊢
  exact table_ext _ _ eq

/-- The lower bound concerns a stand-alone summary, with no separate length
    available at read time. It requires only exact individual entry reads. -/
theorem lower {labels : Nat} (encode : List Bool → Fin labels)
    (answer : Fin labels → Pair → Pair → Bool)
    (correct : ∀ xs l r, answer (encode xs) l r = entry (table xs) l r) : 40 ≤ labels := by
  apply finCode_card_le (fun i => encode (reprMask i))
  intro i j same
  apply entry_injective
  intro l r
  rw [← table_reprMask,← table_reprMask,← correct,← correct,same]

theorem capacity (labels : Nat) :
    (∃ (encode : List Bool → Fin labels) (answer : Fin labels → Pair → Pair → Bool),
      ∀ xs l r, answer (encode xs) l r = entry (table xs) l r) ↔ 40 ≤ labels := by
  constructor
  · rintro ⟨encode,answer,correct⟩
    exact lower encode answer correct
  · intro h
    refine ⟨fun xs => Fin.castLE h (rank xs), fun i l r =>
      if hi : i.val < 40 then lookup ⟨i.val,hi⟩ l r else false, ?_⟩
    intro xs l r
    dsimp only
    rw [dif_pos (show (Fin.castLE h (rank xs)).val < 40 from (rank xs).isLt)]
    exact lookup_rank xs l r

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.MaskCode

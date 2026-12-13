import CVLab.FrontSixthMaskPriorityAppend
import CVLab.FrontSixthMaskPriorityRowCodes

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority.Code

open ContiguousSeam.CountTransfer

/-- Breadth-first numbering from the empty mask, false before true.
    The local transition checks below certify completeness for all lengths. -/
def start : Fin 94 := 0

private def transitions : Vector (Fin 94 × Fin 94) 94 :=
  #v[(1,2),(3,4),(5,6),(3,7),(8,9),(10,11),(12,13),(14,15),
     (3,16),(1,17),(10,18),(19,20),(10,21),(22,2),(3,23),(3,23),
     (24,25),(26,4),(27,28),(10,29),(5,30),(31,32),(10,33),(3,7),
     (3,34),(8,35),(3,36),(10,37),(10,37),(38,39),(40,11),(10,41),
     (12,42),(43,44),(45,46),(3,16),(14,47),(10,18),(10,48),(19,49),
     (10,50),(51,52),(53,21),(10,54),(22,55),(3,56),(24,57),(26,58),
     (59,60),(10,29),(27,61),(10,62),(31,63),(10,64),(65,66),(67,33),
     (24,68),(3,34),(3,36),(10,69),(38,70),(40,71),(72,73),(10,41),
     (27,74),(10,75),(43,76),(10,77),(45,78),(38,79),(10,48),(10,50),
     (10,80),(51,81),(53,82),(83,84),(10,54),(27,85),(3,56),(59,86),
     (51,87),(10,62),(10,64),(10,88),(65,89),(67,90),(10,69),(72,91),
     (65,92),(10,75),(10,77),(10,80),(83,93),(10,88)]

/-- A step appends one Boolean mask entry. -/
def step (i : Fin 94) (bit : Bool) : Fin 94 :=
  if bit then transitions[i.val].2 else transitions[i.val].1

def rank (mask : List Bool) : Fin 94 := mask.foldl step start

private def words : Vector (List Bool) 94 :=
  #v[[],
     [false],
     [true],
     [false,false],
     [false,true],
     [true,false],
     [true,true],
     [false,false,true],
     [false,true,false],
     [false,true,true],
     [true,false,false],
     [true,false,true],
     [true,true,false],
     [true,true,true],
     [false,false,true,false],
     [false,false,true,true],
     [false,true,false,true],
     [false,true,true,true],
     [true,false,false,true],
     [true,false,true,false],
     [true,false,true,true],
     [true,true,false,true],
     [true,true,true,false],
     [false,false,true,false,true],
     [false,true,false,true,false],
     [false,true,false,true,true],
     [false,true,true,true,false],
     [true,false,false,true,false],
     [true,false,false,true,true],
     [true,false,true,false,true],
     [true,false,true,true,true],
     [true,true,false,true,false],
     [true,true,false,true,true],
     [true,true,true,false,true],
     [false,true,false,true,false,true],
     [false,true,false,true,true,true],
     [false,true,true,true,false,true],
     [true,false,false,true,false,true],
     [true,false,true,false,true,false],
     [true,false,true,false,true,true],
     [true,false,true,true,true,false],
     [true,true,false,true,false,true],
     [true,true,false,true,true,true],
     [true,true,true,false,true,false],
     [true,true,true,false,true,true],
     [false,true,false,true,false,true,false],
     [false,true,false,true,false,true,true],
     [false,true,true,true,false,true,true],
     [true,false,true,false,true,false,true],
     [true,false,true,false,true,true,true],
     [true,false,true,true,true,false,true],
     [true,true,false,true,false,true,false],
     [true,true,false,true,false,true,true],
     [true,true,false,true,true,true,false],
     [true,true,true,false,true,false,true],
     [true,true,true,false,true,true,true],
     [false,true,false,true,false,true,false,true],
     [false,true,false,true,false,true,true,true],
     [false,true,true,true,false,true,true,true],
     [true,false,true,false,true,false,true,false],
     [true,false,true,false,true,false,true,true],
     [true,false,true,true,true,false,true,true],
     [true,true,false,true,false,true,false,true],
     [true,true,false,true,false,true,true,true],
     [true,true,false,true,true,true,false,true],
     [true,true,true,false,true,false,true,false],
     [true,true,true,false,true,false,true,true],
     [true,true,true,false,true,true,true,false],
     [false,true,false,true,false,true,false,true,true],
     [true,false,true,false,true,false,true,false,true],
     [true,false,true,false,true,false,true,true,true],
     [true,false,true,true,true,false,true,true,true],
     [true,true,false,true,false,true,false,true,false],
     [true,true,false,true,false,true,false,true,true],
     [true,true,false,true,true,true,false,true,true],
     [true,true,true,false,true,false,true,false,true],
     [true,true,true,false,true,false,true,true,true],
     [true,true,true,false,true,true,true,false,true],
     [false,true,false,true,false,true,false,true,true,true],
     [true,false,true,false,true,false,true,false,true,true],
     [true,true,false,true,false,true,false,true,false,true],
     [true,true,false,true,false,true,false,true,true,true],
     [true,true,false,true,true,true,false,true,true,true],
     [true,true,true,false,true,false,true,false,true,false],
     [true,true,true,false,true,false,true,false,true,true],
     [true,true,true,false,true,true,true,false,true,true],
     [true,false,true,false,true,false,true,false,true,true,true],
     [true,true,false,true,false,true,false,true,false,true,true],
     [true,true,true,false,true,false,true,false,true,false,true],
     [true,true,true,false,true,false,true,false,true,true,true],
     [true,true,true,false,true,true,true,false,true,true,true],
     [true,true,false,true,false,true,false,true,false,true,true,true],
     [true,true,true,false,true,false,true,false,true,false,true,true],
     [true,true,true,false,true,false,true,false,true,false,true,true,true]]

def reprMask (i : Fin 94) : List Bool := words[i.val]

/-- Composition takes at most thirteen steps, independently of the
    length of either original input. -/
def compose (i j : Fin 94) : Fin 94 := (reprMask j).foldl step i

private def signatures : Vector Nat 94 :=
  #v[8638,14760,16662,20685,120,17309,16493,26595,11910,6045,
     17941,18144,17322,16870,29550,35460,23715,3000,18363,18568,
     18776,18040,17504,38415,29505,32475,11865,18574,18996,19202,
     17305,18490,18659,16584,38355,11940,23655,19207,17944,18365,
     17938,19137,17266,17398,17021,20730,26640,32520,18367,18988,
     18362,17983,18391,17899,18227,16720,26655,35475,11955,18571,
     18993,18995,18419,18884,18349,18529,18755,17353,35415,19203,
     19206,19198,18532,18954,18982,19147,17428,18167,38400,18366,
     19151,19193,19081,17986,18408,18800,18997,18405,18423,19011,
     17443,19010,18951,19192]

def digit (i : Fin 94) (l : Pair) : Fin 14 :=
  ⟨(signatures[i.val] / 14^(l.1.toNat+2*l.2.toNat)) % 14, Nat.mod_lt _ (by decide)⟩

/-- One base-14 digit of the signature suffices for one entrance. -/
def lookup (i : Fin 94) (l : Pair) : Row := RowCode.decode (digit i l)

def decode (i : Fin 94) : Summary := tabulatePairs (lookup i)

theorem lookup_decode (i : Fin 94) (l : Pair) : lookup i l = readPair (decode i) l :=
  (read_tabulate_pairs _ _).symm

theorem decode_start : decode start = initial := by decide +kernel

set_option maxHeartbeats 0 in
theorem digit_step (i : Fin 94) (b : Bool) (l : Pair) :
    digit (step i b) l = RowCode.step (digit i l) b := by
  rcases l with ⟨x,y⟩
  revert i b x y
  decide +kernel

theorem lookup_step (i : Fin 94) (b : Bool) (l : Pair) :
    lookup (step i b) l = advance (lookup i l) b := by
  rw [lookup,lookup,digit_step,RowCode.decode_step]

theorem decode_step (i : Fin 94) (b : Bool) :
    decode (step i b) = Priority.step (decode i) b := by
  unfold Priority.step decode
  apply congrArg (tabulatePairs (α := Row))
  funext l
  rw [read_tabulate_pairs,lookup_step]

set_option maxHeartbeats 0 in
theorem rank_reprMask (i : Fin 94) : rank (reprMask i) = i := by
  revert i
  decide +kernel

theorem decode_fold (i : Fin 94) (mask : List Bool) :
    decode (mask.foldl step i) = mask.foldl Priority.step (decode i) := by
  induction mask generalizing i with
  | nil => rfl
  | cons b mask ih => rw [List.foldl_cons,List.foldl_cons,ih,decode_step]

theorem decode_rank (mask : List Bool) : decode (rank mask) = summary mask := by
  rw [rank,decode_fold,decode_start,summary]

theorem lookup_rank (mask : List Bool) (l : Pair) :
    lookup (rank mask) l = readPair (summary mask) l := by
  rw [lookup_decode,decode_rank]

theorem summary_reprMask (i : Fin 94) : summary (reprMask i) = decode i := by
  rw [← decode_rank,rank_reprMask]

theorem decode_compose (i j : Fin 94) : decode (compose i j) = merge (decode i) (decode j) := by
  have hit : rank (reprMask i ++ reprMask j) = compose i j := by
    rw [rank,List.foldl_append,← rank,rank_reprMask,compose]
  rw [← hit,decode_rank,summary_append,summary_reprMask,summary_reprMask]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem signatures_unique : signatures.toList.Nodup := by decide +kernel

private theorem sig_unique (i j : Fin 94) (same : signatures[i.val] = signatures[j.val]) : i = j := by
  have neq := List.pairwise_iff_getElem.mp signatures_unique
  have hi : i.val < signatures.toList.length := by simp
  have hj : j.val < signatures.toList.length := by simp
  rcases Nat.lt_trichotomy i.val j.val with h|h|h
  · exact False.elim (neq _ _ hi hj h (by simpa only [Vector.getElem_toList] using same))
  · exact Fin.ext h
  · exact False.elim (neq _ _ hj hi h (by simpa only [Vector.getElem_toList] using same.symm))

private def pack (d : Pair → Fin 14) : Nat :=
  (d (false,false)).val + 14*(d (true,false)).val +
    196*(d (false,true)).val + 2744*(d (true,true)).val

private theorem pack_digit (i : Fin 94) : pack (digit i) = signatures[i.val] := by
  revert i
  decide +kernel

theorem decode_injective {i j : Fin 94} (eq : decode i = decode j) : i = j := by
  have same : digit i = digit j := by
    funext l
    apply RowCode.decode_injective
    change lookup i l = lookup j l
    rw [lookup_decode,lookup_decode,eq]
  apply sig_unique
  rw [← pack_digit,← pack_digit,same]

theorem rank_iff (xs ys : List Bool) : rank xs = rank ys ↔ summary xs = summary ys := by
  rw [← decode_rank,← decode_rank]
  exact ⟨congrArg decode,decode_injective⟩

theorem rank_append (xs ys : List Bool) : rank (xs ++ ys) = compose (rank xs) (rank ys) := by
  apply decode_injective
  rw [decode_compose,decode_rank,decode_rank,decode_rank,summary_append]

theorem compose_assoc (i j k : Fin 94) :
    compose (compose i j) k = compose i (compose j k) := by
  have eq := congrArg rank (List.append_assoc (reprMask i) (reprMask j) (reprMask k))
  simpa only [rank_append,rank_reprMask] using eq

theorem start_left (i : Fin 94) : compose start i = i := rank_reprMask i

theorem start_right (i : Fin 94) : compose i start = i := rfl

theorem reprMask_le (i : Fin 94) : (reprMask i).length ≤ 13 := by
  revert i
  decide +kernel

private theorem step_le (i : Fin 94) (b : Bool) :
    (reprMask (step i b)).length ≤ (reprMask i).length + 1 := by
  revert i b
  decide +kernel

private theorem fold_le (i : Fin 94) (xs : List Bool) :
    (reprMask (xs.foldl step i)).length ≤ (reprMask i).length + xs.length := by
  induction xs generalizing i with
  | nil => exact Nat.le_refl _
  | cons b xs ih =>
    rw [List.foldl_cons,List.length_cons]
    have h := ih (step i b)
    have k := step_le i b
    omega

/-- The representatives are shortest even against arbitrary-length alternatives. -/
theorem reprMask_shortest {i : Fin 94} {xs : List Bool} (eq : summary xs = decode i) :
    (reprMask i).length ≤ xs.length := by
  have hit : rank xs = i := decode_injective ((decode_rank xs).trans eq)
  rw [← hit,rank]
  simpa only [show (reprMask start).length = 0 from rfl,Nat.zero_add] using fold_le start xs

theorem needs_thirteen : ∃ i : Fin 94, ∀ xs : List Bool, summary xs = decode i → 13 ≤ xs.length :=
  ⟨93,fun _ eq => reprMask_shortest eq⟩

theorem lookup_injective {i j : Fin 94} (eq : ∀ l, lookup i l = lookup j l) : i = j :=
  decode_injective (congrArg (tabulatePairs (α := Row)) (funext eq))

/-- Exact ordered rows, given only the summary label and an entrance.
    The original length is not available to the reader. -/
theorem lower {labels : Nat} (encode : List Bool → Fin labels)
    (answer : Fin labels → Pair → Row)
    (correct : ∀ xs l, answer (encode xs) l = readPair (summary xs) l) : 94 ≤ labels := by
  apply finCode_card_le (fun i => encode (reprMask i))
  intro i j same
  apply lookup_injective
  intro l
  rw [lookup_decode,lookup_decode,← summary_reprMask,← summary_reprMask,← correct,← correct,same]

theorem capacity (labels : Nat) :
    (∃ (encode : List Bool → Fin labels) (answer : Fin labels → Pair → Row),
      ∀ xs l, answer (encode xs) l = readPair (summary xs) l) ↔ 94 ≤ labels := by
  constructor
  · rintro ⟨encode,answer,correct⟩
    exact lower encode answer correct
  · intro h
    refine ⟨fun xs => Fin.castLE h (rank xs), fun i l =>
      if hi : i.val < 94 then lookup ⟨i.val,hi⟩ l else [], ?_⟩
    intro xs l
    dsimp only
    rw [dif_pos (show (Fin.castLE h (rank xs)).val < 94 from (rank xs).isLt)]
    exact lookup_rank xs l

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority.Code

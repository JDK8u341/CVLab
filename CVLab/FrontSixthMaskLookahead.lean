import CVLab.FrontSixthMaskPriorityPick

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority.Code

open ContiguousSeam.CountTransfer

/-- Read the first compatible intermediate pair. Infeasibility has a
    separate result, so an actual 00 interface cannot be mistaken for it. -/
def route (i j : Fin 94) (l r : Pair) : Option Pair :=
  (lookup i l).find? (fun c => hit j c r)

/-- Check observations on only fourteen rows. The first field uses all
    four right endpoints at length zero, the second uses 00 and 10 after
    one omitted test, and the third uses 00 after two omitted tests. -/
private def evidence : Vector (Nat × Nat × Nat) 14 :=
  #v[(1,1,1),(10,2,2),(75,15,3),(500,20,4),(76,16,1),
     (510,22,2),(0,0,0),(586,16,1),(85,17,3),(86,17,3),
     (586,22,2),(11,2,2),(86,17,2),(86,16,1)]

private def rows0 : Vector (Fin 14) 14 :=
  #v[0,1,2,3,4,5,6,7,8,9,7,11,9,9]

private def save0 : Vector (Fin 40) 94 :=
  #v[0,1,2,3,4,5,6,7,8,9,10,11,12,13,3,7,
     14,15,16,17,18,19,20,7,3,21,8,10,16,22,23,24,
     25,26,7,27,14,16,10,28,17,29,30,31,32,3,7,21,
     16,33,22,10,34,24,35,36,7,7,27,10,16,28,16,37,
     29,10,38,31,7,16,16,33,10,16,34,16,39,35,7,16,
     16,16,37,10,16,38,16,16,16,16,39,16,16,16]

private def reps0 : Vector (Fin 94) 40 :=
  #v[0,1,2,3,4,5,6,7,8,9,10,11,12,13,16,17,
     18,19,20,21,22,25,29,30,31,32,33,35,39,41,42,43,
     44,49,52,54,55,63,66,76]

private def rows1 : Vector (Fin 14) 14 :=
  #v[0,1,2,3,4,5,6,7,8,9,10,11,9,13]

private def save1 : Vector (Fin 72) 94 :=
  #v[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,7,
     15,16,17,18,19,20,21,22,23,24,25,26,17,27,28,29,
     30,31,32,33,34,35,36,37,38,39,40,41,42,43,7,24,
     44,45,46,47,48,49,50,51,52,52,53,54,17,37,55,56,
     57,58,59,60,7,61,61,62,63,17,48,64,65,66,32,17,
     67,67,68,69,17,59,44,17,70,70,71,55,17,64]

private def reps1 : Vector (Fin 94) 72 :=
  #v[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,
     17,18,19,20,21,22,23,24,25,26,27,29,30,31,32,33,
     34,35,36,37,38,39,40,41,42,43,44,45,48,49,50,51,
     52,53,54,55,56,58,59,62,63,64,65,66,67,69,71,72,
     75,76,77,80,82,83,88,90]

private def answer (a : Fin 14) (v : List Bool) (r : Pair) : Option Pair :=
  (RowCode.decode a).find? (fun c => hit (rank v) c r)

private def value : Option Pair → Nat
  | none => 0
  | some (x,y) => 1+x.toNat+2*y.toNat

private def firstFour (f : Pair → Option Pair) : Nat :=
  value (f (false,false)) + 5*value (f (true,false)) +
  25*value (f (false,true)) + 125*value (f (true,true))

private def nextTwo (f : Pair → Option Pair) : Nat :=
  value (f (false,false)) + 5*value (f (true,false))

set_option maxHeartbeats 0 in
private theorem evidence_checked (a : Fin 14) :
    evidence[a.val] =
      (firstFour (answer a []),nextTwo (answer a [false]),
        value (answer a [false,false] (false,false))) := by
  revert a
  decide +kernel

private theorem separates (a b : Fin 14) :
    evidence[a.val].1 = evidence[b.val].1 →
    rows0[a.val] = rows0[b.val] ∧
    (evidence[a.val].2.1 = evidence[b.val].2.1 → rows1[a.val] = rows1[b.val]) ∧
    (evidence[a.val].2.2 = evidence[b.val].2.2 → a = b) := by
  revert a b
  decide +kernel

private theorem observations {a b : Fin 14} (h : ∀ r, answer a [] r = answer b [] r) :
    rows0[a.val] = rows0[b.val] ∧
    ((∀ r, answer a [false] r = answer b [false] r) → rows1[a.val] = rows1[b.val]) ∧
    (answer a [false,false] (false,false) = answer b [false,false] (false,false) → a = b) := by
  have test := separates a b
  rw [evidence_checked,evidence_checked] at test
  obtain ⟨e,x,y⟩ := test (congrArg firstFour (funext h))
  exact ⟨e,fun z => x (congrArg nextTwo (funext z)),fun z => y (congrArg value z)⟩

/-- Twenty fixed route probes suffice for exact identification. -/
theorem probe_ext {i j : Fin 94}
    (h : ∀ l r, route i (rank []) l r = route j (rank []) l r)
    (z : ∀ l, route i (rank [false,false]) l (false,false) =
      route j (rank [false,false]) l (false,false)) : i = j := by
  apply lookup_injective
  intro l
  have eq := observations (a := digit i l) (b := digit j l) (h l)
  exact congrArg RowCode.decode (eq.2.2 (z l))

theorem route_ext {i j : Fin 94} (h : ∀ (v : List Bool) (l r : Pair), v.length ≤ 2 →
    route i (rank v) l r = route j (rank v) l r) : i = j :=
  probe_ext (fun l r => h [] l r (by decide)) (fun l => h [false,false] l _ (by decide))

set_option maxHeartbeats 0 in
private theorem observation_preserved (a : Fin 14) (r : Pair) :
    answer rows0[a.val] [] r = answer a [] r ∧
    answer rows1[a.val] [] r = answer a [] r ∧
    ∀ b : Bool, answer rows1[a.val] [b] r = answer a [b] r := by
  rcases r with ⟨x,y⟩
  revert a x y
  decide +kernel

private def normalize : Nat → Fin 14 → Fin 14
  | 0, a => rows0[a.val]
  | 1, a => rows1[a.val]
  | _+2, a => a

private theorem normalized (d : Nat) (a : Fin 14) (v : List Bool) (r : Pair)
    (len : v.length ≤ d) : answer (normalize d a) v r = answer a v r := by
  obtain ⟨e,x,y⟩ := observation_preserved a r
  match d, v with
  | 0, [] => exact e
  | 0, _::_ => simp at len
  | 1, [] => exact x
  | 1, [b] => exact y b
  | 1, _::_::_ => simp at len
  | _+2, _ => rfl

private theorem normalize_eq (d : Nat) (a b : Fin 14) :
    normalize d a = normalize d b ↔
    ∀ (v : List Bool) (r : Pair), v.length ≤ d → answer a v r = answer b v r := by
  constructor
  · intro eq v r len
    rw [← normalized d a v r len,← normalized d b v r len,eq]
  · intro same
    obtain ⟨e,x,y⟩ := observations (a := a) (b := b) (fun r => same [] r (Nat.zero_le _))
    match d with
    | 0 => exact e
    | 1 => exact x fun r => same [false] r (by decide)
    | _+2 => exact y (same [false,false] (false,false) (by simp))

/-- Number of labels for exact routing with a bounded suffix. -/
def budget : Nat → Nat
  | 0 => 40
  | 1 => 72
  | _+2 => 94

def save : (d : Nat) → Fin 94 → Fin (budget d)
  | 0, i => save0[i.val]
  | 1, i => save1[i.val]
  | _+2, i => i

def restore : (d : Nat) → Fin (budget d) → Fin 94
  | 0, j => reps0[j.val]
  | 1, j => reps1[j.val]
  | _+2, j => j

def readRoute (d : Nat) (j : Fin (budget d)) (v : List Bool) (l r : Pair) : Option Pair :=
  route (restore d j) (rank v) l r

set_option maxHeartbeats 0 in
private theorem restored (d : Nat) (i : Fin 94) (l : Pair) :
    normalize d (digit (restore d (save d i)) l) = normalize d (digit i l) := by
  rcases l with ⟨x,y⟩
  match d with
  | 0 => revert i x y; decide +kernel
  | 1 => revert i x y; decide +kernel
  | _+2 => rfl

theorem readRoute_save (d : Nat) (i : Fin 94) (v : List Bool) (l r : Pair)
    (len : v.length ≤ d) : readRoute d (save d i) v l r = route i (rank v) l r :=
  (normalize_eq d _ _).mp (restored d i l) v r len

private def fingerprint (d : Nat) (j : Fin (budget d)) : Nat :=
  let f := fun l => (normalize d (digit (restore d j) l)).val
  f (false,false) + 14*f (true,false) + 196*f (false,true) + 2744*f (true,true)

set_option maxHeartbeats 0 in
private theorem nodup (d : Nat) (small : d ≤ 1) :
    ((List.finRange (budget d)).map (fingerprint d)).Nodup := by
  rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl <;> decide +kernel

private theorem unique (d : Nat) (small : d ≤ 1) (i j : Fin (budget d))
    (eq : fingerprint d i = fingerprint d j) : i = j := by
  let xs := (List.finRange (budget d)).map (fingerprint d)
  have len (k : Fin (budget d)) : k.val < xs.length := by simp [xs]
  have val (k : Fin (budget d)) : xs[k.val]'(len k) = fingerprint d k := by simp [xs]
  have ne := List.pairwise_iff_getElem.mp (nodup d small)
  rcases Nat.lt_trichotomy i.val j.val with h|h|h
  · exact False.elim (ne _ _ (len i) (len j) h ((val i).trans (eq.trans (val j).symm)))
  · exact Fin.ext h
  · exact False.elim (ne _ _ (len j) (len i) h ((val j).trans (eq.symm.trans (val i).symm)))

theorem readRoute_injective (d : Nat) (i j : Fin (budget d))
    (same : ∀ (v : List Bool) (l r : Pair), v.length ≤ d →
      readRoute d i v l r = readRoute d j v l r) : i = j := by
  by_cases small : d ≤ 1
  · have eq (l : Pair) : normalize d (digit (restore d i) l) =
        normalize d (digit (restore d j) l) :=
      (normalize_eq d _ _).mpr fun v r h => same v l r h
    apply unique d small
    simp only [fingerprint,eq]
  · match d with
    | 0 => contradiction
    | 1 => contradiction
    | k+2 => exact route_ext (fun v l r h => same v l r (by omega))

theorem lookahead (d k : Nat) :
    (∃ (save : Fin 94 → Fin k) (read : Fin k → List Bool → Pair → Pair → Option Pair),
      ∀ i v l r, v.length ≤ d → read (save i) v l r = route i (rank v) l r) ↔
      (if d = 0 then 40 else if d = 1 then 72 else 94) ≤ k := by
  have e : (if d = 0 then 40 else if d = 1 then 72 else 94) = budget d := by
    match d with
    | 0 | 1 | _+2 => rfl
  rw [e]
  constructor
  · rintro ⟨encode,reader,correct⟩
    apply finCode_card_le (fun i => encode (restore d i))
    intro i j eq
    apply readRoute_injective
    intro v l r h
    rw [readRoute,readRoute,← correct _ _ _ _ h,← correct _ _ _ _ h,eq]
  · intro h
    refine ⟨fun i => Fin.castLE h (save d i), fun j v l r =>
      if hj : j.val < budget d then readRoute d ⟨j.val,hj⟩ v l r else none, ?_⟩
    intro i v l r len
    dsimp only
    rw [dif_pos (show (Fin.castLE h (save d i)).val < budget d from (save d i).isLt)]
    exact readRoute_save d i v l r len

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority.Code

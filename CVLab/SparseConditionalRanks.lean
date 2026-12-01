import CVLab.SlidingRankScan

namespace CVLab.CausalColumnSeam.ConditionalRanks.Sparse

/-- Compile threshold values to table indices once. An unlisted value
    gets the out-of-range index `keys.length`. -/
def encodeKeys (keys : List Nat) (cap : Nat) : Nat → Nat :=
  let codes := Vector.ofFn fun i : Fin cap => keys.findIdx (· == i.val)
  fun k => if fits : k < cap then codes[k] else keys.length

private theorem encode_value (keys : List Nat) (cap k : Nat) (fits : k < cap) :
    encodeKeys keys cap k = keys.findIdx (· == k) := by
  simp only [encodeKeys,dif_pos fits,Vector.getElem_ofFn]

private theorem encode_lt (keys : List Nat) (cap k : Nat) (member : k ∈ keys) (fits : k < cap) :
    encodeKeys keys cap k < keys.length := by
  rw [encode_value keys cap k fits]
  apply List.findIdx_lt_length_of_exists
  exact ⟨k,member,by simp⟩

private theorem decode_value (keys : List Nat) (cap k : Nat) (coded : encodeKeys keys cap k < keys.length) :
    keys[encodeKeys keys cap k] = k := by
  by_cases fits : k < cap
  · have index := encode_value keys cap k fits
    have fitIndex : keys.findIdx (· == k) < keys.length := index ▸ coded
    have decoded := beq_iff_eq.mp (List.findIdx_getElem (p := (· == k)) (w := fitIndex))
    simpa only [encodeKeys,dif_pos fits,Vector.getElem_ofFn] using decoded
  · have outside : encodeKeys keys cap k = keys.length := dif_neg fits
    omega

abbrev Scores (base cells dim : Nat) (keys : List Nat) := Envelope base cells keys.length dim

def read (keys : List Nat) (code : Nat → Nat) (table : Scores base cells dim keys)
    (target : State base cells) (out : Thresholds dim) : Nat :=
  lookup table target (fun j => code (out j))

private theorem read_make (keys : List Nat) (cap : Nat) (f : State base cells → Thresholds dim → Nat)
    (target : State base cells) (out : Thresholds dim) (listed : ∀ j, out j ∈ keys) (small : ∀ v ∈ keys, v < cap) :
    read keys (encodeKeys keys cap) (Table.make fun p => Table.make fun k => f p (fun j => keys[(k j).val])) target out =
      f target out := by
  unfold read
  rw [lookup_make _ _ (fun j => encode_lt keys cap _ (listed j) (small _ (listed j)))]
  congr 1
  funext j
  exact decode_value keys cap _ (encode_lt keys cap _ (listed j) (small _ (listed j)))

def scanFrom (keys : List Nat) (code : Nat → Nat) (geometry : Geometry base cells) (script : Script base cells dim)
    (cap : Nat) : Nat → Scores base cells dim keys
  | 0 => Table.make fun _ => Table.make fun k => if ∀ j, keys[(k j).val] ≤ 1 then 1 else 0
  | i+1 =>
    let prev := scanFrom keys code geometry script cap i
    Table.make fun target =>
      let step := stepAt geometry script (read keys code prev) i cap target
      Table.make fun k => step (fun j => keys[(k j).val])

def scan (keys : List Nat) (geometry : Geometry base cells) (script : Script base cells dim)
    (cap n : Nat) : Scores base cells dim keys :=
  scanFrom keys (encodeKeys keys cap) geometry script cap n

def KeepsDeadlines (keys : List Nat) (script : Script base cells dim) (n : Nat) : Prop :=
  ∀ i, i < n → ∀ target tag j,
    ((script i target tag).1 j).deadline = 0 ∨ ((script i target tag).1 j).deadline ∈ keys

private theorem cutoff_membership (keys : List Nat) (gate : Gate) (i cap out : Nat) (start : 1 ∈ keys)
    (known : out ∈ keys) (deadline : gate.deadline = 0 ∨ gate.deadline ∈ keys) :
    gate.cutoff i cap out = cap ∨ gate.cutoff i cap out ∈ keys := by
  have choose (a b : Nat) (left : a ∈ keys) (right : b ∈ keys) : max a b ∈ keys := by
    by_cases order : a ≤ b
    · rwa [Nat.max_eq_right order]
    · rwa [Nat.max_eq_left (by omega)]
  have needed : max 1 (max gate.deadline out) ∈ keys := by
    apply choose _ _ start
    rcases deadline with zero|member
    · simpa only [zero,Nat.zero_max] using known
    · exact choose _ _ member known
  cases found : gate.pulse with
  | none => exact .inl (by simp only [Gate.cutoff,found])
  | some live =>
    apply Or.inr
    have shape : gate.cutoff i cap out = (if !live && decide (max 1 (max gate.deadline out) ≤ i+2)
        then 1 else max 1 (max gate.deadline out)) := by simp only [Gate.cutoff,found]
    rw [shape]
    split
    · exact start
    · exact needed

/-- Past ranks can be identified when they answer all retained
    threshold tests in the same way. -/
def Agrees (keys : List Nat) (a b : Nat) : Prop := ∀ k ∈ keys, k ≤ a ↔ k ≤ b

theorem advance_agrees (keys : List Nat) (gate : Gate) (i a b : Nat) (start : 1 ∈ keys)
    (deadline : gate.deadline = 0 ∨ gate.deadline ∈ keys) (same : Agrees keys a b) :
    Agrees keys (gate.advance i a) (gate.advance i b) := by
  intro k member
  by_cases zero : k = 0
  · simp only [zero,Nat.zero_le]
  · let cap := max a b+1
    have repr (r : Nat) (bound : r < cap) : k ≤ gate.advance i r ↔ gate.cutoff i cap k ≤ r := by
      have exactBound := gate.cutoff_exact i cap k r bound
      exact ⟨fun h => exactBound.mp ⟨by omega,h⟩,fun h => (exactBound.mpr h).2⟩
    have aFits : a < cap := by dsimp [cap]; omega
    have bFits : b < cap := by dsimp [cap]; omega
    rw [repr a aFits,repr b bFits]
    rcases cutoff_membership keys gate i cap k start member deadline with outside|key
    · rw [outside]
      omega
    · exact same _ key

def pendingKeys (schedule : List (Nat × Gate)) (final : List Nat) : List Nat :=
  1::(final ++ schedule.map fun row => row.2.deadline)

def finishRank (schedule : List (Nat × Gate)) (rank : Nat) : Nat :=
  schedule.foldl (fun past row => row.2.advance row.1 past) rank

theorem finishRank_agrees (schedule : List (Nat × Gate)) (final : List Nat) (a b : Nat)
    (same : Agrees (pendingKeys schedule final) a b) :
    Agrees (1::final) (finishRank schedule a) (finishRank schedule b) := by
  induction schedule generalizing a b with
  | nil => simpa [pendingKeys,finishRank] using same
  | cons row suffix previous =>
    have kept (j : Nat) (listed : j ∈ pendingKeys suffix final) : j ∈ pendingKeys (row::suffix) final := by
      simp only [pendingKeys,List.mem_cons,List.mem_append,List.map_cons] at listed ⊢
      exact listed.elim .inl (fun later => .inr (later.elim .inl (fun rest => .inr (.inr rest))))
    have tested : row.2.deadline ∈ pendingKeys (row::suffix) final := by
      simp [pendingKeys]
    have next := advance_agrees (pendingKeys (row::suffix) final) row.2 row.1 a b List.mem_cons_self (.inr tested) same
    refine previous _ _ (fun k mem => next k (kept k mem))

theorem single_probe_distinguishes (a b threshold i : Nat) (positive : 0 < a) (lower : threshold ≤ a)
    (higher : b < threshold) :
    0 < (Gate.mk (some true) threshold).advance i a ∧ (Gate.mk (some true) threshold).advance i b = 0 := by
  change 0 < (if 0 < a ∧ threshold ≤ a then a else 0) ∧
    (if 0 < b ∧ threshold ≤ b then b else 0) = 0
  rw [if_pos ⟨positive,lower⟩,if_neg (by omega)]
  exact ⟨positive,rfl⟩

/-- On every tuple of stored thresholds the compressed scan has
    exactly the same value as the dense scan. Failed gates still use
    the out-of-range threshold `cap`. -/
theorem read_scan (keys : List Nat) (geometry : Geometry base cells) (script : Script base cells dim)
    (cap n : Nat) (start : 1 ∈ keys) (small : ∀ v ∈ keys, v < cap) (deadlines : KeepsDeadlines keys script n)
    (target : State base cells) (out : Thresholds dim) (listed : ∀ j, out j ∈ keys) :
    read keys (encodeKeys keys cap) (scan keys geometry script cap n) target out =
      lookup (ConditionalRanks.scan geometry script cap n) target out := by
  induction n generalizing target out with
  | zero =>
    unfold scan
    rw [scanFrom,read_make keys cap (fun _ k => if ∀ j, k j ≤ 1 then 1 else 0) _ _ listed small]
    rw [ConditionalRanks.scan,lookup_make _ _ (fun j => small _ (listed j))]
  | succ n prior =>
    unfold scan
    rw [scanFrom,read_make _ _ (stepAt geometry script
      (read keys (encodeKeys keys cap) (scanFrom keys (encodeKeys keys cap) geometry script cap n)) n cap) _ _ listed small]
    rw [ConditionalRanks.scan,lookup_next _ _ _ _ _ _ (fun j => small _ (listed j)),stepAt_eq,stepAt_eq]
    congr 1
    apply List.map_congr_left
    intro tag _
    let gates := script n target tag
    let wants := fun j => (gates.1 j).cutoff n cap (out j)
    let source := geometry.prior target tag
    change gates.2.advance n (read keys (encodeKeys keys cap) (scan keys geometry script cap n) source wants) =
      gates.2.advance n (lookup (ConditionalRanks.scan geometry script cap n) source wants)
    congr 1
    by_cases retained : ∀ j, wants j ∈ keys
    · exact prior (fun i fits => deadlines i (by omega)) source wants retained
    · have absent : ∃ j, wants j ∉ keys := Classical.not_forall.mp retained
      obtain ⟨j,absent⟩ := absent
      have invalid : wants j = cap := (cutoff_membership keys _ _ _ _ start (listed j)
        (deadlines n (by omega) target tag j)).resolve_right absent
      have dense : ¬ (∀ j, wants j < cap) := fun fits => Nat.lt_irrefl cap (invalid ▸ fits j)
      have sparse : ¬ (∀ j, encodeKeys keys cap (wants j) < keys.length) := by
        intro fits
        have border := fits j
        rw [invalid,show encodeKeys keys cap cap = keys.length from dif_neg (Nat.lt_irrefl _)] at border
        omega
      simp only [read,lookup,dif_neg dense,dif_neg sparse]

def accepts (keys : List Nat) (geometry : Geometry base cells) (script : Script base cells dim)
    (cap n : Nat) : Bool :=
  let code := encodeKeys keys cap
  let result := scanFrom keys code geometry script cap n
  (words base cells).any fun p => 0 < read keys code result p (fun _ => 1)

theorem accepts_eq (keys : List Nat) (geometry : Geometry base cells) (script : Script base cells dim)
    (cap n : Nat) (start : 1 ∈ keys) (small : ∀ v ∈ keys, v < cap) (deadlines : KeepsDeadlines keys script n) :
    accepts keys geometry script cap n = hasScore (ConditionalRanks.scan geometry script cap n) := by
  unfold accepts hasScore
  dsimp only
  congr 1
  funext p
  change decide (0 < read keys (encodeKeys keys cap) (scan keys geometry script cap n) p (fun _ => 1)) = _
  rw [read_scan keys geometry script cap n start small deadlines p _ (fun _ => start)]

end CVLab.CausalColumnSeam.ConditionalRanks.Sparse

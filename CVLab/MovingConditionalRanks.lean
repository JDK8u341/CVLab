import CVLab.SparseConditionalRanks

namespace CVLab.CausalColumnSeam.ConditionalRanks.Moving

/-- A threshold alphabet for one boundary. An index at or beyond the
    alphabet's length denotes an absent threshold. -/
structure Alphabet where
  keys : List Nat
  index : Nat → Nat
  stored : ∀ k ∈ keys, index k < keys.length
  decoded : ∀ k (bound : index k < keys.length), keys[index k] = k

def Alphabet.ofList (keys : List Nat) : Alphabet where
  keys := keys
  index := fun k => keys.findIdx (· == k)
  stored := fun k member => List.findIdx_lt_length_of_exists ⟨k,member,by simp⟩
  decoded := fun _ bound => beq_iff_eq.mp (List.findIdx_getElem (w := bound))

abbrev Digit (sizes : Fin dim → Nat) := ∀ j, Fin (sizes j)

/-- A rectangular table in which each threshold coordinate has its own
    alphabet size. -/
def Grid (A : Type) : {dim : Nat} → (Fin dim → Nat) → Type
  | 0, _ => A
  | _+1, sizes => Vector (Grid A (fun j => sizes j.succ)) (sizes 0)

namespace Grid

def make {A : Type} : {dim : Nat} → {sizes : Fin dim → Nat} → (Digit sizes → A) → Grid A sizes
  | 0, _, f => f (fun j => Fin.elim0 j)
  | _+1, _, f => Vector.ofFn fun digit => make (fun rest => f (Fin.cases digit rest))

def get {A : Type} : {dim : Nat} → {sizes : Fin dim → Nat} → Grid A sizes → Digit sizes → A
  | 0, _, stored, _ => stored
  | _+1, sizes, stored, digits =>
    let column : Vector (Grid A (fun j => sizes j.succ)) (sizes 0) := stored
    get (column.get (digits 0)) (fun j => digits j.succ)

theorem get_make {A : Type} {sizes : Fin dim → Nat} (f : Digit sizes → A) (digits : Digit sizes) :
    (make f).get digits = f digits := by
  induction dim with
  | zero =>
    change f (fun j => Fin.elim0 j) = f digits
    congr 1
    funext j
    exact Fin.elim0 j
  | succ dim earlier =>
    change (get ((Vector.ofFn fun digit : Fin (sizes 0) => make (fun rest => f (Fin.cases digit rest)))[(digits 0).val])
      (fun j => digits j.succ)) = _
    rw [Vector.getElem_ofFn,earlier]
    congr 1
    funext j
    exact Fin.cases rfl (fun _ => rfl) j

end Grid

abbrev Scores (base cells : Nat) (alphabets : Vector Alphabet dim) :=
  Table (Grid Nat (fun j => (alphabets.get j).keys.length)) base cells

def read (alphabets : Vector Alphabet dim) (table : Scores base cells alphabets) (target : State base cells)
    (out : Thresholds dim) : Nat :=
  if fits : ∀ j, (alphabets.get j).index (out j) < (alphabets.get j).keys.length then
    (table.get target).get (fun j => ⟨(alphabets.get j).index (out j),fits j⟩)
  else 0

private theorem read_make (alphabets : Vector Alphabet dim) (make : State base cells → Thresholds dim → Nat)
    (target : State base cells) (out : Thresholds dim) (listed : ∀ j, out j ∈ (alphabets.get j).keys) :
    read alphabets (Table.make fun p => Grid.make fun k => make p (fun j => (alphabets.get j).keys[(k j).val])) target out =
      make target out := by
  have fits (j : Fin dim) := (alphabets.get j).stored _ (listed j)
  simp only [read,dif_pos fits,Table.get_make,Grid.get_make]
  congr 1
  funext j
  exact (alphabets.get j).decoded _ (fits j)

private theorem read_missing (alphabets : Vector Alphabet dim) (table : Scores base cells alphabets)
    (target : State base cells) (out : Thresholds dim) (j : Fin dim) (absent : out j ∉ (alphabets.get j).keys) :
    read alphabets table target out = 0 := by
  have outside : ¬ (∀ k, (alphabets.get k).index (out k) < (alphabets.get k).keys.length) := by
    intro fits
    have found := List.getElem_mem (l := (alphabets.get j).keys) (fits j)
    rw [(alphabets.get j).decoded _ (fits j)] at found
    exact absent found
  simp only [read,dif_neg outside]

def advance (alphabets : Nat → Vector Alphabet dim) (geometry : Geometry base cells)
    (script : Script base cells dim) (cap i : Nat) (previous : Scores base cells (alphabets i)) :
    Scores base cells (alphabets (i+1)) :=
  let past := alphabets i
  let toward := alphabets (i+1)
  Table.make fun target =>
    let step := stepAt geometry script (read past previous) i cap target
    Grid.make fun k => step (fun j => (toward.get j).keys[(k j).val])

def scan (alphabets : Nat → Vector Alphabet dim) (geometry : Geometry base cells) (script : Script base cells dim)
    (cap : Nat) : (n : Nat) → Scores base cells (alphabets n)
  | 0 =>
    let initial := alphabets 0
    Table.make fun _ => Grid.make fun k => if ∀ j, (initial.get j).keys[(k j).val] ≤ 1 then 1 else 0
  | i+1 => advance alphabets geometry script cap i (scan alphabets geometry script cap i)

def scanFrom (alphabets : Nat → Vector Alphabet dim) (geometry : Geometry base cells) (script : Script base cells dim)
    (cap cut : Nat) (initial : Scores base cells (alphabets cut)) : (rows : Nat) → Scores base cells (alphabets (cut+rows))
  | 0 => initial
  | rows+1 => advance alphabets geometry script cap (cut+rows) (scanFrom alphabets geometry script cap cut initial rows)

theorem scan_split (alphabets : Nat → Vector Alphabet dim) (geometry : Geometry base cells) (script : Script base cells dim)
    (cap cut rows : Nat) :
    scan alphabets geometry script cap (cut+rows) =
      scanFrom alphabets geometry script cap cut (scan alphabets geometry script cap cut) rows := by
  induction rows with
  | zero => rfl
  | succ rows earlier =>
    change advance alphabets geometry script cap (cut+rows) (scan alphabets geometry script cap (cut+rows)) =
      advance alphabets geometry script cap (cut+rows)
        (scanFrom alphabets geometry script cap cut (scan alphabets geometry script cap cut) rows)
    rw [earlier]

/-- The predecessor must hold each requested cutoff it could have reached.
    An impossible cutoff need not occupy a table entry. -/
def Compatible (alphabets : Nat → Vector Alphabet dim) (script : Script base cells dim) (cap n : Nat) : Prop :=
  ∀ i, i < n → ∀ target tag j k, k ∈ ((alphabets (i+1)).get j).keys →
    ((script i target tag).1 j).cutoff i cap k ≤ i+1 →
      ((script i target tag).1 j).cutoff i cap k ∈ ((alphabets i).get j).keys

private theorem dense_impossible (geometry : Geometry base cells) (script : Script base cells dim)
    (cap n : Nat) (room : n+1 < cap) (target : State base cells) (out : Thresholds dim)
    (j : Fin dim) (tooHigh : n+1 < out j) :
    lookup (ConditionalRanks.scan geometry script cap n) target out = 0 := by
  by_cases zero : lookup (ConditionalRanks.scan geometry script cap n) target out = 0
  · exact zero
  · have reach : 1 ≤ lookup (ConditionalRanks.scan geometry script cap n) target out := by omega
    obtain ⟨_,_,walk,accepted,_⟩ := (scan_exact geometry script n cap room target out 1 (by decide)).mp reach
    exact False.elim (Nat.not_le_of_lt tooHigh (Nat.le_trans (accepted j).2 (walk.early_bound j)))

theorem read_scan (alphabets : Nat → Vector Alphabet dim) (geometry : Geometry base cells) (script : Script base cells dim)
    (cap n : Nat) (room : n+1 < cap) (small : ∀ i, i ≤ n → ∀ j, ∀ k ∈ ((alphabets i).get j).keys, k < cap)
    (valid : Compatible alphabets script cap n) (target : State base cells) (out : Thresholds dim)
    (listed : ∀ j, out j ∈ ((alphabets n).get j).keys) :
    read (alphabets n) (scan alphabets geometry script cap n) target out =
      lookup (ConditionalRanks.scan geometry script cap n) target out := by
  induction n generalizing target out with
  | zero =>
    rw [scan,read_make (alphabets 0) (fun _ k => if ∀ j, k j ≤ 1 then 1 else 0) _ _ listed]
    rw [ConditionalRanks.scan,lookup_make _ _ (fun j => small 0 (by omega) j _ (listed j))]
  | succ i earlier =>
    rw [scan,advance,read_make _ (stepAt geometry script (read (alphabets i) (scan alphabets geometry script cap i)) i cap) _ _ listed]
    rw [ConditionalRanks.scan,lookup_next _ _ _ _ _ _ (fun j => small (i+1) (by omega) j _ (listed j)),stepAt_eq,stepAt_eq]
    congr 1
    apply List.map_congr_left
    intro tag _
    let gates := script i target tag
    let needs : Thresholds dim := fun j => (gates.1 j).cutoff i cap (out j)
    let source := geometry.prior target tag
    change gates.2.advance i (read (alphabets i) (scan alphabets geometry script cap i) source needs) =
      gates.2.advance i (lookup (ConditionalRanks.scan geometry script cap i) source needs)
    congr 1
    by_cases present : ∀ j, needs j ∈ ((alphabets i).get j).keys
    · apply earlier (by omega) (fun k bound => small k (by omega))
        (fun k bound => valid k (by omega)) _ _ present
    · obtain ⟨j,omitted⟩ := Classical.not_forall.mp present
      have high : i+1 < needs j := Nat.lt_of_not_ge (fun h =>
        omitted (valid i (by omega) target tag j (out j) (listed j) h))
      rw [read_missing _ _ _ _ j omitted,dense_impossible _ _ _ _ (by omega) _ _ j high]

def accepts (alphabets : Nat → Vector Alphabet dim) (geometry : Geometry base cells) (script : Script base cells dim)
    (cap n : Nat) : Bool :=
  let result := scan alphabets geometry script cap n
  (words base cells).any fun target => 0 < read (alphabets n) result target (fun _ => 1)

theorem accepts_eq (alphabets : Nat → Vector Alphabet dim) (geometry : Geometry base cells) (script : Script base cells dim)
    (cap n : Nat) (room : n+1 < cap) (small : ∀ i, i ≤ n → ∀ j, ∀ k ∈ ((alphabets i).get j).keys, k < cap)
    (valid : Compatible alphabets script cap n) (one : ∀ j, 1 ∈ ((alphabets n).get j).keys) :
    accepts alphabets geometry script cap n = hasScore (ConditionalRanks.scan geometry script cap n) := by
  unfold accepts hasScore
  dsimp only
  congr 1
  funext target
  rw [read_scan alphabets geometry script cap n room small valid target _ one]

end CVLab.CausalColumnSeam.ConditionalRanks.Moving

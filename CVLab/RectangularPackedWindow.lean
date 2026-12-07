import CVLab.FiniteBoard

namespace CVLab.RectangularPackedWindow

abbrev Pair (left right : Nat) := Fin left × Fin right

/-- Row-major index in a pool whose adjacent alphabets can differ. -/
def index {left right : Nat} (pair : Pair left right) : Fin (left*right) :=
  ⟨right*pair.1.val+pair.2.val,by
    have bound := Nat.add_lt_add_left pair.2.isLt (right*pair.1.val)
    rw [← Nat.mul_succ] at bound
    have result := Nat.lt_of_lt_of_le bound (Nat.mul_le_mul_left right pair.1.isLt)
    simpa only [Nat.mul_comm right left] using result⟩

def fromIndex {left right : Nat} (i : Fin (left*right)) : Pair left right :=
  have positive : 0 < right := by
    cases right with
    | zero => exact False.elim (by simpa using i.isLt : False)
    | succ n => exact Nat.zero_lt_succ n
  (⟨i.val/right, (Nat.div_lt_iff_lt_mul positive).mpr i.isLt⟩,⟨i.val%right,Nat.mod_lt _ positive⟩)

@[simp] theorem index_fromIndex {left right : Nat} (i : Fin (left*right)) : index (fromIndex i) = i :=
  Fin.ext (Nat.div_add_mod i.val right)

@[simp] theorem fromIndex_index {left right : Nat} (pair : Pair left right) : fromIndex (index pair) = pair := by
  have positive := Nat.zero_lt_of_lt pair.2.isLt
  have bound := pair.2.isLt
  apply Prod.ext <;> apply Fin.ext
  · change (right*pair.1.val+pair.2.val)/right = pair.1.val
    rw [Nat.mul_add_div positive,Nat.div_eq_of_lt bound,Nat.add_zero]
  · change (right*pair.1.val+pair.2.val)%right = pair.2.val
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt bound]

abbrev Edge (Label : Type) := Nat → Nat → Nat → Label → Bool

def full (left right : Nat) : Nat := 2^(left*right)-1

@[simp] theorem full_bit {left right : Nat} (pair : Pair left right) :
    (full left right).testBit (index pair).val = true := by
  rw [full,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (index pair).isLt

def poolSizes (left middle : Nat) : List Nat → List Nat
  | [] => [left*middle]
  | right::rest => left*middle :: poolSizes middle right rest

theorem poolSizes_adjacent (left middle : Nat) (rest : List Nat) :
    poolSizes left middle rest = List.zipWith (· * ·) (left::middle::rest) (middle::rest) := by
  induction rest generalizing left middle with
  | nil => rfl
  | cons right rest ih =>
    change left*middle :: poolSizes middle right rest =
      left*middle :: List.zipWith (· * ·) (middle::right::rest) (right::rest)
    rw [ih]

theorem capacity_le_uniform {a b width : Nat} (left : a ≤ width) (right : b ≤ width) :
    2^a * 2^b ≤ 2^(2*width) := by
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private def precedes {left middle right : Nat} {Label : Type} (edge : Edge Label)
    (mask : Nat) (label : Label) (next : Pair middle right) (first : Fin left) : Bool :=
  mask.testBit (index (first,next.1)).val && edge first.val next.1.val next.2.val label

/-- Each successor has exactly one rank in the new rectangle. Candidate
predecessors vary only in the old left column. -/
def advance (left middle right : Nat) {Label : Type} (edge : Edge Label) (mask : Nat) (label : Label) : Nat :=
  let predecessors := List.finRange left
  packBits (fun i =>
    if fit : i < middle*right then
      predecessors.any (precedes edge mask label (fromIndex ⟨i,fit⟩ : Pair middle right))
    else false) 0 (middle*right)

theorem advance_bound (left middle right : Nat) {Label : Type}
    (edge : Edge Label) (mask : Nat) (label : Label) :
    advance left middle right edge mask label < 2^(middle*right) :=
  packBits_bound _ _

theorem advance_bit {left middle right : Nat} {Label : Type} (edge : Edge Label)
    (mask : Nat) (label : Label) (next : Pair middle right) :
    (advance left middle right edge mask label).testBit (index next).val = true ↔
      ∃ first : Fin left, mask.testBit (index (first,next.1)).val = true ∧
        edge first.val next.1.val next.2.val label = true := by
  simp only [advance,testBit_packBits,Nat.zero_le,Nat.zero_add,true_and,
    if_pos (index next).isLt,dif_pos (index next).isLt,fromIndex_index,List.any_eq_true,
    mem_finRange,true_and,precedes,Bool.and_eq_true]
  change (∃ first : Fin left, _ ∧ _) ↔ _
  have same : fromIndex (⟨(index next).val,(index next).isLt⟩ : Fin (middle*right)) = next := fromIndex_index next
  rw [same]

/-- The next element of the word provides both a constraint and the
size of the newly introduced right alphabet. -/
inductive Path {Label : Type} (edge : Edge Label) :
    {left middle : Nat} → Pair left middle → List (Nat × Label) → List Nat → Prop
  | done (pair : Pair left middle) : Path edge pair [] []
  | extend {left middle right : Nat} {a : Fin left} {b : Fin middle} {c : Fin right}
      {label : Label} {rest : List (Nat × Label)} {tail : List Nat} :
      edge a.val b.val c.val label = true →
      Path edge (b,c) rest tail →
      Path edge (a,b) ((right,label)::rest) (c.val::tail)

/-- Forward propagation keeps only the current two-column rectangle.
Backtracking chooses one predecessor from each saved rectangle. -/
def solve {Label : Type} (edge : Edge Label) {left middle : Nat} (mask : Nat) :
    List (Nat × Label) → Option (Pair left middle × List Nat)
  | [] =>
    ((List.finRange (left*middle)).find? (fun i => mask.testBit i.val)).map (fun i => (fromIndex i,[]))
  | (right,label)::rest => do
    let (next,tail) ← solve edge (left := middle) (middle := right) (advance left middle right edge mask label) rest
    let first ← (List.finRange left).find? (precedes edge mask label next)
    pure ((first,next.1),next.2.val::tail)

theorem solve_correct {Label : Type} (edge : Edge Label) {left middle : Nat} (mask : Nat)
    (word : List (Nat × Label)) :
    match solve edge (left := left) (middle := middle) mask word with
    | none => ¬ ∃ start : Pair left middle, ∃ tail, mask.testBit (index start).val = true ∧ Path edge start word tail
    | some (start,tail) => mask.testBit (index start).val = true ∧ Path edge start word tail := by
  induction word generalizing left middle mask with
  | nil =>
    rw [solve]
    cases found : (List.finRange (left*middle)).find? (fun i => mask.testBit i.val) with
    | none =>
      rintro ⟨start,tail,reachable,_⟩
      exact List.find?_eq_none.mp found (index start) (mem_finRange _) reachable
    | some i =>
      have active : mask.testBit i.val = true :=
        List.find?_some (p := fun j : Fin (left*middle) => mask.testBit j.val) found
      exact ⟨by simpa only [index_fromIndex] using active,.done _⟩
  | cons layer rest ih =>
    obtain ⟨right,label⟩ := layer
    let forwarded := advance left middle right edge mask label
    have next := ih (left := middle) (middle := right) forwarded
    cases found : solve edge (left := middle) (middle := right) forwarded rest with
    | none =>
      rw [found] at next
      change ¬ ∃ start : Pair middle right, ∃ tail,
        forwarded.testBit (index start).val = true ∧ Path edge start rest tail at next
      have dead : solve edge (left := left) (middle := middle) mask ((right,label)::rest) = none := by
        simp only [solve,← show forwarded = advance left middle right edge mask label from rfl,found,Option.bind_none]
        rfl
      rw [dead]
      rintro ⟨start,tail,active,path⟩
      cases path with
      | extend accepted suffix =>
        exact next ⟨_,_,(advance_bit edge mask label _).mpr ⟨_,active,accepted⟩,suffix⟩
    | some answer =>
      obtain ⟨⟨b,c⟩,tail⟩ := answer
      rw [found] at next
      have active : forwarded.testBit (index (b,c)).val = true := next.1
      have path : Path edge (b,c) rest tail := next.2
      cases parent : (List.finRange left).find? (precedes edge mask label (b,c)) with
      | none =>
        obtain ⟨a,prior,pass⟩ := (advance_bit edge mask label (b,c)).mp active
        exact False.elim (List.find?_eq_none.mp parent a (mem_finRange _) (by simp [precedes,prior,pass]))
      | some a =>
        have good := Bool.and_eq_true_iff.mp (List.find?_some parent :
          precedes edge mask label (b,c) a = true)
        have direct : solve edge (left := left) (middle := middle) mask ((right,label)::rest) =
            some ((a,b),c.val::tail) := by
          simp only [solve,← show forwarded = advance left middle right edge mask label from rfl,found]
          change ((List.finRange left).find? (precedes edge mask label (b,c))).bind _ = _
          rw [parent]
          rfl
        rw [direct]
        exact ⟨good.1,.extend good.2 path⟩

theorem Path.edge_at {Label : Type} {edge : Edge Label} {left middle : Nat}
    {start : Pair left middle} {word : List (Nat × Label)} {tail : List Nat}
    (path : Path edge start word tail) (fallback : Label) {i : Nat} (inside : i < word.length) :
    let xs := start.1.val::start.2.val::tail
    edge (xs[i]?.getD 0) (xs[i+1]?.getD 0) (xs[i+2]?.getD 0)
      ((word[i]?.getD (0,fallback)).2) = true := by
  induction path generalizing i with
  | done => simp at inside
  | extend accepted remaining ih =>
    cases i with
    | zero => exact accepted
    | succ i => exact ih (Nat.lt_of_succ_lt_succ inside)

theorem Path.tail_length {Label : Type} {edge : Edge Label} {left middle : Nat}
    {start : Pair left middle} {word : List (Nat × Label)} {tail : List Nat}
    (path : Path edge start word tail) : tail.length = word.length := by
  induction path with
  | done => rfl
  | extend _ _ ih => simp only [List.length_cons,ih]

theorem Path.code_bound {Label : Type} {edge : Edge Label} {left middle : Nat}
    {start : Pair left middle} {word : List (Nat × Label)} {tail : List Nat}
    (path : Path edge start word tail) {i : Nat} (inside : i < word.length) :
    tail[i]?.getD 0 < word[i].1 := by
  induction path generalizing i with
  | done => simp at inside
  | @extend _ _ _ _ _ c _ rest _ _ _ ih =>
    cases i with
    | zero => exact c.isLt
    | succ i => exact ih (Nat.lt_of_succ_lt_succ inside)

theorem path_of_codes {Label : Type} (edge : Edge Label) (word : List (Nat × Label)) (codes : Nat → Nat)
    {left middle : Nat} (first : codes 0 < left) (second : codes 1 < middle)
    (bounds : ∀ i : Fin word.length, codes (i.val+2) < word[i.val].1)
    (law : ∀ i : Fin word.length, edge (codes i.val) (codes (i.val+1)) (codes (i.val+2)) word[i.val].2 = true) :
    ∃ tail, Path edge ((⟨codes 0,first⟩,⟨codes 1,second⟩) : Pair left middle) word tail := by
  induction word generalizing left middle codes with
  | nil => exact ⟨[],.done _⟩
  | cons x rest ih =>
    let zero : Fin (x::rest).length := ⟨0,by simp⟩
    have newBound : codes 2 < x.1 := bounds zero
    have later (i : Fin rest.length) : i.val+1 < (x::rest).length := Nat.succ_lt_succ i.isLt
    have bounded (i : Fin rest.length) : codes (i.val+2+1) < rest[i.val].1 := by
      simpa only [List.getElem_cons_succ,show i.val+1+2 = i.val+2+1 by omega] using bounds ⟨i.val+1,later i⟩
    have checked (i : Fin rest.length) : edge (codes (i.val+1)) (codes (i.val+1+1)) (codes (i.val+2+1)) rest[i.val].2 = true := by
      simpa only [List.getElem_cons_succ,show i.val+1+2 = i.val+2+1 by omega] using law ⟨i.val+1,later i⟩
    obtain ⟨tail,path⟩ := ih (fun j => codes (j+1)) second newBound bounded checked
    exact ⟨codes 2::tail,.extend (law zero) path⟩

end CVLab.RectangularPackedWindow

import CVLab.ColumnErosionProfile

namespace CVLab.CausalColumnSeam.ExteriorCut.ColumnProfile

abbrev Word (length : Nat) := Fin length → Bool

def tail (word : Word (length+1)) : Word length := fun i => word i.succ

def SpacedRows (extra : Nat) (word : Word length) : Prop :=
  ∀ a b : Fin length, a.val < b.val → word a = true → word b = true →
    (∀ j : Fin length, a.val < j.val → j.val < b.val → word j = false) →
    b.val = a.val+1 ∨ a.val+(extra+1) < b.val

/-- A previous run is either absent, or ends this many zero rows before
    the new word. Only the first live cell has to acknowledge it. -/
def FirstAllowed (extra : Nat) (previous : Option Nat) (i : Nat) : Prop :=
  match previous with
  | none => True
  | some gap => gap+i = 0 ∨ extra+1 ≤ gap+i

def FirstLive (extra : Nat) (previous : Option Nat) (word : Word length) : Prop :=
  ∀ i : Fin length, word i = true → (∀ j : Fin length, j.val < i.val → word j = false) →
    FirstAllowed extra previous i.val

private theorem spaced_cons (extra : Nat) (word : Word (length+1)) :
    SpacedRows extra word ↔ SpacedRows extra (tail word) ∧
      (word 0 = true → FirstLive extra (some 0) (tail word)) := by
  constructor
  · intro fits
    constructor
    · intro a b ab left right empty
      have between (j : Fin (length+1)) (lo : a.succ.val < j.val) (hi : j.val < b.succ.val) :
          word j = false := by
        cases j using Fin.cases with
        | zero => simp only [Fin.val_succ,Fin.val_zero] at lo; omega
        | succ j =>
          have alive := empty j (by simpa only [Fin.val_succ,Nat.add_lt_add_iff_right] using lo)
            (by simpa only [Fin.val_succ,Nat.add_lt_add_iff_right] using hi)
          exact alive
      rcases fits a.succ b.succ (by simpa only [Fin.val_succ,Nat.add_lt_add_iff_right] using ab)
        left right between with adjacent|far
      · exact .inl (by simp only [Fin.val_succ] at adjacent; omega)
      · exact .inr (by simp only [Fin.val_succ] at far; omega)
    · intro first b lit before
      have gap (j : Fin (length+1)) (lo : (0 : Fin (length+1)).val < j.val) (hi : j.val < b.succ.val) :
          word j = false := by
        cases j using Fin.cases with
        | zero => omega
        | succ j => exact before j (by simpa only [Fin.val_succ,Nat.add_lt_add_iff_right] using hi)
      rcases fits 0 b.succ (by simp only [Fin.val_zero,Fin.val_succ]; omega) first lit gap with adjacent|far
      · exact .inl (by simp only [Fin.val_succ,Fin.val_zero] at adjacent; omega)
      · exact .inr (by simp only [Fin.val_succ,Fin.val_zero] at far; omega)
  · rintro ⟨rest,seam⟩ a b ordered left right empty
    cases b using Fin.cases with
    | zero => simp only [Fin.val_zero] at ordered; omega
    | succ b =>
      cases a using Fin.cases with
      | zero =>
        have initial := seam left b right (fun j earlier => empty j.succ (by simp only [Fin.val_succ,Fin.val_zero]; omega)
          (by simpa only [Fin.val_succ,Nat.add_lt_add_iff_right] using earlier))
        change 0+b.val = 0 ∨ extra+1 ≤ 0+b.val at initial
        simp only [Fin.val_succ,Fin.val_zero]
        omega
      | succ a =>
        have internal := rest a b (by simpa only [Fin.val_succ,Nat.add_lt_add_iff_right] using ordered) left right
          (fun j lo hi => empty j.succ (by simpa only [Fin.val_succ,Nat.add_lt_add_iff_right] using lo)
            (by simpa only [Fin.val_succ,Nat.add_lt_add_iff_right] using hi))
        simp only [Fin.val_succ]
        omega

def canLive (extra : Nat) (previous : Option Nat) : Bool :=
  match previous with
  | none => true
  | some gap => decide (gap = 0 ∨ extra+1 ≤ gap)

def afterZero : Option Nat → Option Nat
  | none => none
  | some gap => some (gap+1)

private theorem firstLive_true (extra : Nat) (previous : Option Nat) (word : Word (length+1))
    (lit : word 0 = true) :
    FirstLive extra previous word ↔ canLive extra previous = true := by
  have atZero : FirstAllowed extra previous 0 ↔ canLive extra previous = true := by
    cases previous <;> simp [FirstAllowed,canLive]
  constructor
  · intro all
    exact atZero.mp (all 0 lit (fun _ under => False.elim (by simp only [Fin.val_zero] at under; omega)))
  · intro any i _ earlier
    cases i using Fin.cases with
    | zero => exact atZero.mpr any
    | succ i =>
      have no := earlier 0 (by simp only [Fin.val_zero,Fin.val_succ]; omega)
      rw [lit] at no
      contradiction

private theorem firstLive_false (extra : Nat) (previous : Option Nat) (word : Word (length+1))
    (dead : word 0 = false) :
    FirstLive extra previous word ↔ FirstLive extra (afterZero previous) (tail word) := by
  have indexes (j : Fin length) :
      FirstAllowed extra previous j.succ.val ↔ FirstAllowed extra (afterZero previous) j.val := by
    cases previous <;> simp [FirstAllowed,afterZero,Fin.val_succ] <;> omega
  constructor
  · intro fits i lit earlier
    apply (indexes i).mp
    apply fits i.succ lit
    intro j under
    cases j using Fin.cases with
    | zero => exact dead
    | succ j => exact earlier j (by simpa only [Fin.val_succ,Nat.add_lt_add_iff_right] using under)
  · intro fits i lit earlier
    cases i using Fin.cases with
    | zero => rw [dead] at lit; contradiction
    | succ i =>
      apply (indexes i).mpr
      exact fits i lit (fun j before =>
        earlier j.succ (by simpa only [Fin.val_succ,Nat.add_lt_add_iff_right] using before))

def accepts (extra : Nat) : (length : Nat) → Option Nat → Word length → Bool
  | 0, _, _ => true
  | length+1, previous, word =>
    if word 0 then canLive extra previous && accepts extra length (some 0) (tail word)
    else accepts extra length (afterZero previous) (tail word)

theorem accepts_iff (extra length : Nat) (previous : Option Nat) (word : Word length) :
    accepts extra length previous word = true ↔ SpacedRows extra word ∧ FirstLive extra previous word := by
  induction length generalizing previous with
  | zero =>
    have empty : ∀ i : Fin 0, False := fun i => Fin.elim0 i
    simp only [accepts,true_iff]
    exact ⟨fun i => False.elim (empty i),fun i => False.elim (empty i)⟩
  | succ length prior =>
    rw [spaced_cons]
    cases lit : word 0
    · rw [firstLive_false _ _ _ lit]
      simp only [accepts,lit,Bool.false_eq_true,if_false,false_implies,and_true,prior]
    · rw [firstLive_true _ _ _ lit]
      simp only [accepts,lit,if_true,Bool.and_eq_true,prior,true_implies]
      exact and_comm

/-- Two columns of length counts, starting with a free row and starting
    in a live run. Following a zero out of a run consumes the entire
    compulsory gap, or the remaining rows if the word ends sooner. -/
def countTable (extra : Nat) : (length : Nat) → Vector (Nat × Nat) (length+1)
  | 0 => #v[(1,1)]
  | length+1 =>
    let table := countTable extra length
    let last := table[length]
    table.push (last.1+last.2,last.2+table[length-extra].1)

def counts (extra length : Nat) : Nat × Nat := (countTable extra length)[length]

private theorem countTable_get (extra length k : Nat) (fits : k ≤ length) :
    (countTable extra length)[k] = counts extra k := by
  induction length with
  | zero =>
    have exactZero : k = 0 := by omega
    subst k
    rfl
  | succ length prior =>
    by_cases earlier : k < length+1
    · simp only [countTable,Vector.getElem_push_lt earlier,prior (by omega)]
    · have last : k = length+1 := by omega
      subst k
      rfl

theorem counts_step (extra n : Nat) :
    counts extra (n+1) =
      ((counts extra n).1+(counts extra n).2,(counts extra n).2+(counts extra (n-extra)).1) := by
  unfold counts
  simp only [countTable,Vector.getElem_push_eq,countTable_get extra n (n-extra) (by omega),counts]

def countFrom (extra length : Nat) (previous : Option Nat) : Nat :=
  match previous with
  | none => (counts extra length).1
  | some 0 => (counts extra length).2
  | some (k+1) => (counts extra (length-(extra+1-(k+1)))).1

theorem countFrom_zero (extra : Nat) (previous : Option Nat) : countFrom extra 0 previous = 1 := by
  cases previous with
  | none => rfl
  | some k =>
    cases k with
    | zero => rfl
    | succ k =>
      change (counts extra (0-(extra+1-(k+1)))).1 = 1
      rw [Nat.zero_sub]
      rfl

theorem countFrom_step (extra n : Nat) (previous : Option Nat) :
    countFrom extra (n+1) previous = countFrom extra n (afterZero previous) +
      (if canLive extra previous then countFrom extra n (some 0) else 0) := by
  cases previous with
  | none => simp only [countFrom,canLive,if_true,afterZero,counts_step]
  | some k =>
    cases k with
    | zero =>
      simp only [countFrom,canLive,decide_true,if_true,afterZero,Nat.zero_add,
        Nat.succ_sub_succ_eq_sub,Nat.sub_zero,counts_step]
      exact Nat.add_comm _ _
    | succ k =>
      by_cases ready : extra+1 ≤ k+1
      · have after : extra+1 ≤ k+1+1 := by omega
        simp only [countFrom,canLive,afterZero,Nat.succ_ne_zero,false_or,
          decide_eq_true ready,if_true,Nat.sub_eq_zero_of_le ready,Nat.sub_eq_zero_of_le after,
          Nat.sub_zero,counts_step]
      · have wait : n+1-(extra+1-(k+1)) = n-(extra+1-(k+1+1)) := by omega
        simp only [countFrom,canLive,afterZero,Nat.succ_ne_zero,false_or,
          decide_eq_false ready,Bool.false_eq_true,if_false,Nat.add_zero,wait]

/-- Lexicographic index in the space of valid continuations. It reads
    one bit at a time and uses the counts of its two possible branches. -/
def rank (extra : Nat) : (length : Nat) → Option Nat → Word length → Nat
  | 0, _, _ => 0
  | length+1, previous, word =>
    if word 0 then countFrom extra length (afterZero previous) + rank extra length (some 0) (tail word)
    else rank extra length (afterZero previous) (tail word)

def prepend (bit : Bool) (rest : Word length) : Word (length+1) := Fin.cases bit rest

@[simp] private theorem prepend_head (bit : Bool) (rest : Word length) :
    prepend bit rest 0 = bit := rfl

@[simp] private theorem prepend_tail (bit : Bool) (rest : Word length) :
    tail (prepend bit rest) = rest := funext fun _ => rfl

private theorem prepend_head_tail (word : Word (length+1)) :
    prepend (word 0) (tail word) = word := by
  funext i
  cases i using Fin.cases <;> rfl

/-- Decode an index by choosing the word's first permitted branch. -/
def unrank (extra : Nat) : (length : Nat) → Option Nat → Nat → Word length
  | 0, _, _ => Fin.elim0
  | length+1, previous, code =>
    let zeroCount := countFrom extra length (afterZero previous)
    if code < zeroCount then prepend false (unrank extra length (afterZero previous) code)
    else prepend true (unrank extra length (some 0) (code-zeroCount))

theorem rank_lt (extra length : Nat) (previous : Option Nat) (word : Word length)
    (valid : accepts extra length previous word = true) :
    rank extra length previous word < countFrom extra length previous := by
  induction length generalizing previous with
  | zero =>
    rw [rank,countFrom_zero]
    decide
  | succ length prior =>
    rw [rank,countFrom_step]
    cases first : word 0
    · simp only [first,Bool.false_eq_true,if_false,accepts] at valid ⊢
      exact Nat.lt_of_lt_of_le (prior _ _ valid) (Nat.le_add_right _ _)
    · simp only [accepts,first,if_true,Bool.and_eq_true] at valid
      simp only [first,if_true,valid.1]
      exact Nat.add_lt_add_left (prior _ _ valid.2) _

theorem unrank_valid (extra length : Nat) (previous : Option Nat) (code : Nat)
    (fits : code < countFrom extra length previous) :
    accepts extra length previous (unrank extra length previous code) = true ∧
      rank extra length previous (unrank extra length previous code) = code := by
  induction length generalizing previous code with
  | zero =>
    rw [countFrom_zero] at fits
    change true = true ∧ 0 = code
    exact ⟨rfl,by omega⟩
  | succ n prior =>
    let first := countFrom extra n (afterZero previous)
    by_cases inFirst : code < first
    · simp only [unrank,if_pos (show code < countFrom extra n (afterZero previous) from inFirst),
        accepts,rank,prepend_head,prepend_tail,Bool.false_eq_true,if_false]
      exact prior _ _ inFirst
    · have more : first ≤ code := by omega
      rw [countFrom_step] at fits
      change code < first+(if canLive extra previous then countFrom extra n (some 0) else 0) at fits
      have allowed : canLive extra previous = true := by
        cases h : canLive extra previous
        · simp [h] at fits
          omega
        · rfl
      simp only [allowed,if_true] at fits
      have within : code-first < countFrom extra n (some 0) := by omega
      obtain ⟨pass,number⟩ := prior (some 0) (code-first) within
      simp only [unrank,if_neg (show ¬ code < countFrom extra n (afterZero previous) from inFirst),
        accepts,rank,prepend_head,prepend_tail,if_true,allowed,Bool.true_and]
      refine ⟨pass,?_⟩
      change first+rank extra n (some 0) (unrank extra n (some 0) (code-first)) = code
      rw [number]
      omega

theorem unrank_rank (extra length : Nat) (previous : Option Nat) (word : Word length)
    (valid : accepts extra length previous word = true) :
    unrank extra length previous (rank extra length previous word) = word := by
  induction length generalizing previous with
  | zero => funext i; exact Fin.elim0 i
  | succ length prior =>
    let count := countFrom extra length (afterZero previous)
    cases head : word 0
    · have suffix : accepts extra length (afterZero previous) (tail word) = true := by
        simpa only [accepts,head,Bool.false_eq_true,if_false] using valid
      have contained : rank extra length (afterZero previous) (tail word) < count :=
        rank_lt extra length _ _ suffix
      simp only [rank,head,Bool.false_eq_true,if_false,unrank,show
        rank extra length (afterZero previous) (tail word) < countFrom extra length (afterZero previous) from contained,
        if_true,prior _ _ suffix]
      exact (congrArg (fun b => prepend b (tail word)) head).symm.trans (prepend_head_tail word)
    · have both : canLive extra previous = true ∧ accepts extra length (some 0) (tail word) = true := by
        simpa only [accepts,head,if_true,Bool.and_eq_true] using valid
      have suffix := both.2
      have absent : ¬ count+rank extra length (some 0) (tail word) < count := by omega
      have sub : count+rank extra length (some 0) (tail word)-count = rank extra length (some 0) (tail word) := by omega
      simp only [rank,head,if_true,unrank,show
        ¬ countFrom extra length (afterZero previous)+rank extra length (some 0) (tail word) <
          countFrom extra length (afterZero previous) from absent,if_false,show
        countFrom extra length (afterZero previous)+rank extra length (some 0) (tail word)-
          countFrom extra length (afterZero previous) = rank extra length (some 0) (tail word) from sub,prior _ _ suffix]
      exact (congrArg (fun b => prepend b (tail word)) head).symm.trans (prepend_head_tail word)

private def countIn (extra : Nat) (table : Vector (Nat × Nat) (limit+1))
    (length : Nat) (previous : Option Nat) : Nat :=
  let atLength := fun j => if fits : j < limit+1 then table[j] else (1,1)
  match previous with
  | none => (atLength length).1
  | some 0 => (atLength length).2
  | some (k+1) => (atLength (length-(extra+1-(k+1)))).1

private theorem countIn_exact (extra limit length : Nat) (previous : Option Nat) (fits : length ≤ limit) :
    countIn extra (countTable extra limit) length previous = countFrom extra length previous := by
  have cell (j : Nat) (enough : j ≤ limit) :
      (if inside : j < limit+1 then (countTable extra limit)[j] else (1,1)) = counts extra j := by
    rw [dif_pos (by omega),countTable_get extra limit j enough]
  cases previous with
  | none => simp [countIn,countFrom,cell length fits]
  | some k =>
    cases k with
    | zero => simp [countIn,countFrom,cell length fits]
    | succ k =>
      have within : length-(extra+1-(k+1)) ≤ limit := by omega
      simp only [countIn,countFrom,cell _ within]

private def rankIn (extra : Nat) (table : Vector (Nat × Nat) (limit+1)) :
    (length : Nat) → Option Nat → Word length → Nat
  | 0, _, _ => 0
  | length+1, previous, word =>
    if word 0 then countIn extra table length (afterZero previous) + rankIn extra table length (some 0) (tail word)
    else rankIn extra table length (afterZero previous) (tail word)

private def unrankIn (extra : Nat) (table : Vector (Nat × Nat) (limit+1)) :
    (length : Nat) → Option Nat → Nat → Word length
  | 0, _, _ => Fin.elim0
  | length+1, previous, code =>
    let first := countIn extra table length (afterZero previous)
    if code < first then prepend false (unrankIn extra table length (afterZero previous) code)
    else prepend true (unrankIn extra table length (some 0) (code-first))

def rankWithTable (extra length : Nat) (previous : Option Nat) (word : Word length) : Nat :=
  rankIn extra (countTable extra length) length previous word

def unrankWithTable (extra length : Nat) (previous : Option Nat) (code : Nat) : Word length :=
  unrankIn extra (countTable extra length) length previous code

theorem rankWithTable_eq (extra length : Nat) (previous : Option Nat) (word : Word length) :
    rankWithTable extra length previous word = rank extra length previous word := by
  have works (n : Nat) (fits : n ≤ length) (state : Option Nat) (input : Word n) :
      rankIn extra (countTable extra length) n state input = rank extra n state input := by
    induction n generalizing state with
    | zero => rfl
    | succ n prior =>
      have bound : n ≤ length := by omega
      simp only [rankIn,rank,countIn_exact _ _ _ _ bound,prior bound]
  exact works length (Nat.le_refl _) previous word

theorem unrankWithTable_eq (extra length : Nat) (previous : Option Nat) (code : Nat) :
    unrankWithTable extra length previous code = unrank extra length previous code := by
  have works (n : Nat) (fits : n ≤ length) (state : Option Nat) (code : Nat) :
      unrankIn extra (countTable extra length) n state code = unrank extra n state code := by
    induction n generalizing state code with
    | zero => rfl
    | succ n prior =>
      have bound : n ≤ length := by omega
      simp only [unrankIn,unrank,countIn_exact _ _ _ _ bound,prior bound]
  exact works length (Nat.le_refl _) previous code

theorem counts_live_short (extra length : Nat) (short : length ≤ extra+1) :
    (counts extra length).2 = length+1 := by
  induction length with
  | zero => rfl
  | succ n prior =>
    have noTail : n-extra = 0 := by omega
    rw [counts_step]
    change (counts extra n).2+(counts extra (n-extra)).1 = n+1+1
    rw [prior (by omega),noTail]
    rfl

theorem counts_free_short (extra length : Nat) (short : length ≤ extra+2) :
    (counts extra length).1 = 1+length*(length+1)/2 := by
  induction length with
  | zero => rfl
  | succ n prior =>
    rw [counts_step]
    change (counts extra n).1+(counts extra n).2 = 1+(n+1)*(n+1+1)/2
    rw [prior (by omega),counts_live_short extra n (by omega)]
    have areas : (n+1)*(n+1+1) = n*(n+1)+2*(n+1) := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
    rw [areas]
    omega

end CVLab.CausalColumnSeam.ExteriorCut.ColumnProfile

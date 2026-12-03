import CVLab.FinitePatterns

namespace CVLab.PeriodicWordCompare

/-- An explicitly stored period with a repetition count. Empty periods and
    zero counts contribute the empty word. -/
structure Run (α : Type) where
  period : Array α
  count : Nat

def copies (period : List α) : Nat → List α
  | 0 => []
  | k+1 => period ++ copies period k

def Run.word (run : Run α) : List α := copies run.period.toList run.count
def Run.size (run : Run α) : Nat := run.period.size * run.count

theorem copies_length (period : List α) (n : Nat) : (copies period n).length = period.length*n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies,ih,Nat.mul_succ,Nat.add_comm]

theorem Run.word_length (run : Run α) : run.word.length = run.size := by
  simp [Run.word,Run.size,copies_length]

def Run.read (run : Run α) (i : Nat) : Option α :=
  run.period[i%run.period.size]?

private theorem read_periodic (run : Run α) (i : Nat) :
    run.read (i+run.period.size) = run.read i := by
  simp [Run.read]

theorem Run.word_get (run : Run α) (i : Nat) (inside : i < run.size) :
    run.word[i]? = run.read i := by
  obtain ⟨values,n⟩ := run
  change i < values.size*n at inside
  change (copies values.toList n)[i]? = values[i%values.size]?
  induction n generalizing i with
  | zero => simp at inside
  | succ n ih =>
    rw [copies]
    by_cases first : i < values.size
    · rw [List.getElem?_append_left (by simpa),Nat.mod_eq_of_lt first]
      simp
    · have later : i-values.size < values.size*n := by
        rw [Nat.mul_succ] at inside
        omega
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt first)]
      simp only [Array.length_toList]
      rw [ih _ later]
      have same : (i-values.size)%values.size = i%values.size := by
        conv => rhs; rw [← Nat.sub_add_cancel (Nat.le_of_not_gt first)]
        simp
      rw [same]

/-- Agreement on the first p+q letters implies agreement of both entire
    periodic extensions. The induction moves through the two periods in
    opposite orders, using only comparisons at smaller indices. -/
theorem periodic_agree (f g : Nat → β) (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (passF : ∀ i, f (i+p) = f i) (passG : ∀ i, g (i+q) = g i)
    (initial : ∀ i, i < p+q → f i = g i) (i : Nat) : f i = g i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < p+q
    · exact initial i small
    have pastP := ih (i-p) (by omega)
    have pastQ := ih (i-q) (by omega)
    have both := ih (i-p-q) (by omega)
    calc
      f i = f (i-p) := by conv => lhs; rw [← show i-p+p=i by omega]; rw [passF]
      _ = g (i-p) := pastP
      _ = g (i-p-q) := by conv => lhs; rw [← show i-p-q+q=i-p by omega]; rw [passG]
      _ = f (i-p-q) := both.symm
      _ = f (i-q) := by conv => rhs; rw [← show i-p-q+p=i-q by omega]; rw [passF]
      _ = g (i-q) := pastQ
      _ = g i := by conv => rhs; rw [← show i-q+q=i by omega]; rw [passG]

/-- The finite period test applies to bilateral sequences as well.
    The common positive translation in the proof is never computed by the test. -/
theorem periodic_agree_int (f g : Int → β) (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (fShift : ∀ i, f (i+p) = f i) (gShift : ∀ i, g (i+q) = g i)
    (initial : ∀ i : Nat, i < p+q → f i = g i) (i : Int) : f i = g i := by
  have nonnegative := periodic_agree (fun n => f n) (fun n => g n) p q hp hq
    (fun n => by simpa using fShift n) (fun n => by simpa using gShift n) initial
  have times (h : Int → β) (d : Int) (one : ∀ x, h (x+d) = h x) (k : Nat) :
      h (i+(k : Int)*d) = h i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul,← Int.add_assoc,one,ih]
  let n := (-i).toNat
  let j := i+(n : Int)*((p : Int)*q)
  have pos : 1 ≤ (p : Int)*q := by
    have pn : 0 < (p : Int) := by omega
    have qn : 0 < (q : Int) := by omega
    have := Int.mul_pos pn qn
    omega
  have grow : (n : Int) ≤ (n : Int)*((p : Int)*q) := by
    simpa using Int.mul_le_mul_of_nonneg_left pos (show 0 ≤ (n : Int) by omega)
  have forward : 0 ≤ j := by dsimp [j,n] at *; omega
  have agree : f (j.toNat : Int) = g (j.toNat : Int) := nonnegative j.toNat
  rw [Int.toNat_of_nonneg forward] at agree
  have moveF : j = i+((n*q : Nat) : Int)*p := by simp [j,Int.mul_assoc,Int.mul_comm (p : Int)]
  have moveG : j = i+((n*p : Nat) : Int)*q := by simp [j,Int.mul_assoc]
  calc
    f i = f j := by rw [moveF,times f p fShift (n*q)]
    _ = g j := agree
    _ = g i := by rw [moveG,times g q gShift (n*p)]

structure Span (α : Type) where
  lo : Nat
  run : Run α

def Span.hi (span : Span α) := span.lo+span.run.size

def Span.read (span : Span α) (i : Nat) := span.run.read (i-span.lo)

def layout (lo : Nat) : List (Run α) → List (Span α)
  | [] => []
  | x::xs => ⟨lo,x⟩ :: layout (lo+x.size) xs

def unfoldRuns (runs : List (Run α)) : List α := runs.flatMap Run.word
def length (runs : List (Run α)) : Nat := (runs.map Run.size).sum

theorem unfoldRuns_length (runs : List (Run α)) : (unfoldRuns runs).length = length runs := by
  induction runs with
  | nil => rfl
  | cons x xs ih =>
    simp [unfoldRuns,length,Run.word_length,show (xs.flatMap Run.word).length = length xs from ih]

private theorem contains_span (lo i : Nat) (runs : List (Run α)) (low : lo ≤ i)
    (high : i < lo+length runs) :
    ∃ s ∈ layout lo runs, s.lo ≤ i ∧ i < s.hi := by
  induction runs generalizing lo with
  | nil => simp [length] at high; omega
  | cons x xs ih =>
    by_cases first : i < lo+x.size
    · exact ⟨⟨lo,x⟩,List.mem_cons_self,low,first⟩
    · have total : lo+length (x::xs) = lo+x.size+length xs := by simp [length,Nat.add_assoc]
      obtain ⟨s,mem,h₁,h₂⟩ := ih (lo+x.size) (by omega) (by omega)
      exact ⟨s,List.mem_cons_of_mem _ mem,h₁,h₂⟩

private theorem span_exact (lo i : Nat) (runs : List (Run α))
    (s : Span α) (mem : s ∈ layout lo runs) (low : s.lo ≤ i) (high : i < s.hi) :
    (unfoldRuns runs)[i-lo]? = s.read i := by
  induction runs generalizing lo with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with same | more
    · subst s
      have inside : i-lo < x.size := by dsimp [Span.hi] at high; dsimp at low; omega
      rw [unfoldRuns,List.flatMap_cons,List.getElem?_append_left (by simpa [Run.word_length] using inside),Run.word_get _ _ inside]
      rfl
    · have minStart (o : Nat) (ys : List (Run α)) (found : s ∈ layout o ys) : o ≤ s.lo := by
        induction ys generalizing o with
        | nil => contradiction
        | cons a ys prev =>
          rcases List.mem_cons.mp found with rfl | rest
          · exact Nat.le_refl _
          · exact Nat.le_trans (Nat.le_add_right ..) (prev _ rest)
      have go := minStart (lo+x.size) xs more
      have eq : i-lo-x.size = i-(lo+x.size) := by omega
      rw [unfoldRuns,List.flatMap_cons,List.getElem?_append_right (by rw [Run.word_length]; omega),Run.word_length,eq]
      exact ih (lo+x.size) more

/-- Number of scheduled probes before any early exit on a mismatch. -/
def Span.probes (a b : Span α) : Nat :=
  min (min a.hi b.hi - max a.lo b.lo) (a.run.period.size+b.run.period.size)

/-- On the common interval, compare at most the sum of the stored period
    lengths. The index magnitude and repetition counts do not affect this bound. -/
@[nospecialize] def Span.agrees [BEq α] (a b : Span α) : Bool :=
  let lo := max a.lo b.lo
  (List.range (a.probes b)).all fun j => a.read (lo+j) == b.read (lo+j)

theorem Span.agrees_iff [BEq α] [LawfulBEq α] (a b : Span α) :
    a.agrees b = true ↔ ∀ i, a.lo ≤ i → b.lo ≤ i → i < a.hi → i < b.hi → a.read i = b.read i := by
  let lo := max a.lo b.lo
  let hi := min a.hi b.hi
  let p := a.run.period.size
  let q := b.run.period.size
  change (List.range (min (hi-lo) (p+q))).all (fun j => a.read (lo+j) == b.read (lo+j)) = true ↔ _
  rw [List.all_eq_true]
  simp only [List.mem_range,beq_iff_eq]
  constructor
  · intro sampleOk i alo blo ahi bhi
    have start : lo ≤ i := by dsimp [lo]; omega
    have finish : i < hi := Nat.lt_min.mpr ⟨ahi,bhi⟩
    have one : 0 < p := by
      by_cases zero : p=0
      · have empty : a.run.period.size = 0 := zero
        simp [Span.hi,Run.size,empty] at ahi
        omega
      · omega
    have two : 0 < q := by
      by_cases zero : q=0
      · have empty : b.run.period.size = 0 := zero
        simp [Span.hi,Run.size,empty] at bhi
        omega
      · omega
    let j := i-lo
    have back : lo+j = i := by dsimp [j]; omega
    rw [← back]
    by_cases short : j < p+q
    · exact sampleOk j (by dsimp [j] at *; omega)
    · apply periodic_agree (fun k => a.read (lo+k)) (fun k => b.read (lo+k)) p q one two
      · intro k
        change a.run.read (lo+(k+p)-a.lo) = a.run.read (lo+k-a.lo)
        rw [show lo+(k+p)-a.lo = (lo+k-a.lo)+p by dsimp [lo]; omega]
        exact read_periodic _ _
      · intro k
        change b.run.read (lo+(k+q)-b.lo) = b.run.read (lo+k-b.lo)
        rw [show lo+(k+q)-b.lo = (lo+k-b.lo)+q by dsimp [lo]; omega]
        exact read_periodic _ _
      · intro v vb
        exact sampleOk v (by dsimp [j] at *; omega)
  · intro exactAt j hj
    apply exactAt (lo+j)
    all_goals dsimp [lo,hi] at * <;> omega

private theorem layout_ordered (lo : Nat) (runs : List (Run α)) :
    (layout lo runs).Pairwise (fun x y => x.hi ≤ y.lo) := by
  have begins (start : Nat) (xs : List (Run α)) (x : Span α) (mem : x ∈ layout start xs) :
      start ≤ x.lo := by
    induction xs generalizing start with
    | nil => contradiction
    | cons a xs ih =>
      rcases List.mem_cons.mp mem with rfl | later
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_add_right ..) (ih _ later)
  induction runs generalizing lo with
  | nil => simp [layout]
  | cons a rest ih =>
    rw [layout,List.pairwise_cons]
    exact ⟨fun x mem => begins (lo+a.size) rest x mem,ih _⟩

/-- Skip a span once all remaining spans on the other side start at or
    after its end. Only one overlap is examined at each iteration. -/
@[nospecialize] def sweep [BEq α] (left right : List (Span α)) : Bool :=
  match left,right with
  | a::xs,b::ys =>
    a.agrees b &&
      (if a.hi ≤ b.hi then sweep xs (b::ys) else sweep (a::xs) ys)
  | _,_ => true
termination_by left.length+right.length

private theorem sweep_iff [BEq α] [LawfulBEq α] (left right : List (Span α))
    (orderedL : left.Pairwise (fun x y => x.hi ≤ y.lo))
    (orderedR : right.Pairwise (fun x y => x.hi ≤ y.lo)) :
    sweep left right = true ↔ ∀ a ∈ left, ∀ b ∈ right, a.agrees b = true := by
  match left,right with
  | [],_ => simp [sweep]
  | _,[] => simp [sweep]
  | a::xs,b::ys =>
    rw [sweep,Bool.and_eq_true]
    have leftSplit := List.pairwise_cons.mp orderedL
    have rightSplit := List.pairwise_cons.mp orderedR
    by_cases first : a.hi ≤ b.hi
    · rw [if_pos first,sweep_iff xs (b::ys) leftSplit.2 orderedR]
      constructor
      · rintro ⟨pair,rest⟩ x hx y hy
        rcases List.mem_cons.mp hx with rfl | later
        · rcases List.mem_cons.mp hy with rfl | below
          · exact pair
          · have apart := Nat.le_trans first (rightSplit.1 y below)
            exact (Span.agrees_iff x y).mpr (fun i _ lo hi _ => by omega)
        · exact rest x later y hy
      · intro all
        exact ⟨all a List.mem_cons_self b List.mem_cons_self,
          fun x mem y hy => all x (List.mem_cons_of_mem _ mem) y hy⟩
    · rw [if_neg first,sweep_iff (a::xs) ys orderedL rightSplit.2]
      constructor
      · rintro ⟨pair,rest⟩ x hx y hy
        rcases List.mem_cons.mp hy with rfl | later
        · rcases List.mem_cons.mp hx with rfl | below
          · exact pair
          · have apart := Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge first)) (leftSplit.1 x below)
            exact (Span.agrees_iff x y).mpr (fun i lo _ _ hi => by omega)
        · exact rest x hx y later
      · intro all
        exact ⟨all a List.mem_cons_self b List.mem_cons_self,
          fun x hx y mem => all x hx y (List.mem_cons_of_mem _ mem)⟩
termination_by left.length+right.length

/-- Count the pair visits and all their scheduled probes, including
    visits that the Boolean comparator can skip after a mismatch. -/
def sweepWork (left right : List (Span α)) : Nat × Nat :=
  match left,right with
  | a::xs,b::ys =>
    let rest := if a.hi ≤ b.hi then sweepWork xs (b::ys) else sweepWork (a::xs) ys
    (rest.1+1,rest.2+a.probes b)
  | _,_ => (0,0)
termination_by left.length+right.length

theorem sweepWork_bound (left right : List (Span α)) (p q : Nat)
    (boundL : ∀ a ∈ left, a.run.period.size ≤ p)
    (boundR : ∀ b ∈ right, b.run.period.size ≤ q) :
    (sweepWork left right).1 ≤ left.length+right.length ∧
    (sweepWork left right).2 ≤ (left.length+right.length)*(p+q) := by
  match left,right with
  | [],_ => simp [sweepWork]
  | _,[] => simp [sweepWork]
  | a::xs,b::ys =>
    have probeBound : a.probes b ≤ p+q :=
      Nat.le_trans (Nat.min_le_right ..) (Nat.add_le_add
        (boundL a List.mem_cons_self) (boundR b List.mem_cons_self))
    rw [sweepWork]
    by_cases first : a.hi ≤ b.hi
    · rw [if_pos first]
      have ⟨visits,probes⟩ := sweepWork_bound xs (b::ys) p q
        (fun x mem => boundL x (List.mem_cons_of_mem _ mem)) boundR
      simp only [List.length_cons] at *
      rw [show xs.length+1+(ys.length+1) = (xs.length+(ys.length+1))+1 by omega,Nat.succ_mul]
      constructor <;> omega
    · rw [if_neg first]
      have ⟨visits,probes⟩ := sweepWork_bound (a::xs) ys p q
        boundL (fun y mem => boundR y (List.mem_cons_of_mem _ mem))
      simp only [List.length_cons] at *
      rw [show xs.length+1+(ys.length+1) = (xs.length+1+ys.length)+1 by omega,Nat.succ_mul]
      constructor <;> omega
termination_by left.length+right.length

@[nospecialize] def same [BEq α] (xs ys : List (Run α)) : Bool :=
  length xs == length ys && sweep (layout 0 xs) (layout 0 ys)

theorem same_iff [BEq α] [LawfulBEq α] (xs ys : List (Run α)) :
    same xs ys = true ↔ unfoldRuns xs = unfoldRuns ys := by
  simp only [same,Bool.and_eq_true,beq_iff_eq,sweep_iff _ _ (layout_ordered ..) (layout_ordered ..)]
  constructor
  · rintro ⟨len,agrees⟩
    apply List.ext_getElem?
    intro i
    by_cases inBounds : i < length xs
    · obtain ⟨a,am,al,ah⟩ := contains_span 0 i xs (Nat.zero_le _) (by simpa using inBounds)
      obtain ⟨b,bm,bl,bh⟩ := contains_span 0 i ys (Nat.zero_le _) (by simpa [← len] using inBounds)
      have eq := (Span.agrees_iff a b).mp (agrees a am b bm) i al bl ah bh
      rw [← span_exact 0 i xs a am al ah,← span_exact 0 i ys b bm bl bh] at eq
      simpa using eq
    · rw [List.getElem?_eq_none (by simpa [unfoldRuns_length] using Nat.le_of_not_gt inBounds),
        List.getElem?_eq_none (by simpa [unfoldRuns_length,← len] using Nat.le_of_not_gt inBounds)]
  · intro eq
    refine ⟨by simpa only [unfoldRuns_length] using congrArg List.length eq,?_⟩
    intro a am b bm
    apply (Span.agrees_iff a b).mpr
    intro i al bl ah bh
    rw [← span_exact 0 i xs a am al ah,← span_exact 0 i ys b bm bl bh,eq]

end CVLab.PeriodicWordCompare

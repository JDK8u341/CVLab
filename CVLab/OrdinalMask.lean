import CVLab.NamedBalancedFold

namespace CVLab

/-- A finite Boolean mask over the ordinals below `2^height`.
Uniform subtrees occupy one node, including at very large widths. -/
inductive OrdinalMask : Nat → Type
  | uniform (height : Nat) (marked : Bool) : OrdinalMask height
  | branch {height : Nat} (left right : OrdinalMask height) : OrdinalMask (height+1)

namespace OrdinalMask

def read : OrdinalMask height → Nat → Bool
  | .uniform _ marked, _ => marked
  | @branch h left right, i => if i < 2^h then left.read i else right.read (i-2^h)

def nodes : OrdinalMask height → Nat
  | .uniform .. => 1
  | .branch left right => 1+left.nodes+right.nodes

private def join (left right : OrdinalMask h) : OrdinalMask (h+1) :=
  match left,right with
  | .uniform _ a,.uniform _ b => if a = b then .uniform (h+1) a else .branch left right
  | _,_ => .branch left right

private theorem read_join (left right : OrdinalMask h) (i : Nat) :
    (join left right).read i = (.branch left right : OrdinalMask (h+1)).read i := by
  cases left <;> cases right <;> simp only [join]
  split
  · rename_i same
    simp [read,same]
  · rfl

/-- Mark a single in-range ordinal, rebuilding only its path and merging uniform siblings. -/
def mark (h : Nat) (mask : OrdinalMask h) (i : Nat) : OrdinalMask h :=
  match h with
  | 0 => .uniform 0 true
  | h+1 =>
    match mask with
    | .uniform _ true => mask
    | .uniform _ false =>
      let free := .uniform h false
      if i < 2^h then join (mark h free i) free else join free (mark h free (i-2^h))
    | .branch left right =>
      if i < 2^h then join (mark h left i) right else join left (mark h right (i-2^h))

theorem read_mark (h : Nat) (mask : OrdinalMask h) (i j : Nat) (inside : i < 2^h) (query : j < 2^h) :
    (mark h mask i).read j = (i == j || mask.read j) := by
  induction h generalizing i j with
  | zero =>
    have same : i = j := by simp at inside query; omega
    simp [mark,read,same]
  | succ h ih =>
    simp only [Nat.pow_succ] at inside query
    cases mask with
    | uniform _ marked =>
      cases marked with
      | true => simp [mark,read]
      | false =>
        simp only [mark]
        split <;> rename_i side <;> rw [read_join] <;> simp only [read]
        · split <;> rename_i side'
          · simp [ih _ _ _ side side',read]
          · have diff : i ≠ j := by omega
            simp [read,diff]
        · split <;> rename_i side'
          · have diff : i ≠ j := by omega
            simp [read,diff]
          · have shift : (i-2^h == j-2^h) = (i == j) := by apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
            rw [ih _ _ _ (by omega) (by omega),shift]
            simp [read]
    | branch left right =>
      simp only [mark]
      split <;> rename_i side <;> rw [read_join] <;> simp only [read]
      · split <;> rename_i side'
        · exact ih _ _ _ side side'
        · have diff : i ≠ j := by omega
          simp [diff]
      · split <;> rename_i side'
        · have diff : i ≠ j := by omega
          simp [diff]
        · have shift : (i-2^h == j-2^h) = (i == j) := by apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
          rw [ih _ _ _ (by omega) (by omega),shift]

/-- Least matching ordinal at or after `start`, or the right edge of the mask. -/
def seek : OrdinalMask height → Bool → Nat → Nat
  | .uniform h marked, want, start => if marked = want then min start (2^h) else 2^h
  | @branch h left right, want, start =>
    let half := 2^h
    if start < half then
      let hit := left.seek want start
      if hit < half then hit else half+right.seek want 0
    else half+right.seek want (start-half)

/-- A specification with the right edge as the sentinel, also for out-of-range starts. -/
def First (mask : OrdinalMask h) (want : Bool) (start result : Nat) : Prop :=
  min start (2^h) ≤ result ∧ result ≤ 2^h ∧
  (result < 2^h → mask.read result = want) ∧
  ∀ j, start ≤ j → j < result → mask.read j ≠ want

theorem seek_first (mask : OrdinalMask h) (want : Bool) (start : Nat) :
    mask.First want start (mask.seek want start) := by
  induction mask generalizing start with
  | uniform h marked =>
    by_cases same : marked = want
    · simp [seek,First,read,same,Nat.min_le_right]
      exact fun _ lower => Nat.le_trans (Nat.min_le_left ..) lower
    · simp [seek,First,read,same,Nat.min_le_right]
  | @branch h left right ihLeft ihRight =>
    simp only [First,Nat.pow_succ,seek]
    have ⟨lb,lcap,lc,lskip⟩ := ihLeft start
    have rightExact (i : Nat) := ihRight i
    by_cases startsLeft : start < 2^h
    · rw [if_pos startsLeft]
      by_cases hitsLeft : left.seek want start < 2^h
      · rw [if_pos hitsLeft]
        refine ⟨by omega,by omega,?_,?_⟩
        · intro _
          simp [read,hitsLeft,lc hitsLeft]
        · intro j lower upper
          have onLeft : j < 2^h := by omega
          exact (by simpa [read,onLeft] using lskip j lower upper)
      · rw [if_neg hitsLeft]
        obtain ⟨_,rcap,rc,rskip⟩ := rightExact 0
        refine ⟨by omega,by omega,?_,?_⟩
        · intro before
          have onRight : ¬ 2^h+right.seek want 0 < 2^h := by omega
          simpa [read,onRight,Nat.add_sub_cancel_left] using rc (by omega)
        · intro j lower upper
          by_cases onLeft : j < 2^h
          · simpa [read,onLeft] using lskip j lower (by omega)
          · simpa [read,onLeft] using rskip (j-2^h) (by omega) (by omega)
    · rw [if_neg startsLeft]
      obtain ⟨rb,rcap,rc,rskip⟩ := rightExact (start-2^h)
      refine ⟨by omega,by omega,?_,?_⟩
      · intro before
        have onRight : ¬ 2^h+right.seek want (start-2^h) < 2^h := by omega
        simpa [read,onRight,Nat.add_sub_cancel_left] using rc (by omega)
      · intro j lower upper
        have onRight : ¬ j < 2^h := by omega
        simpa [read,onRight] using rskip (j-2^h) (by omega) (by omega)

/-- A branch is needed only when its children do not share one uniform value. -/
def Canonical : OrdinalMask h → Prop
  | .uniform .. => True
  | .branch left right => left.Canonical ∧ right.Canonical ∧
    ∀ b, left = .uniform _ b → right ≠ .uniform _ b

private theorem join_canonical (left right : OrdinalMask h) (l : left.Canonical) (r : right.Canonical) :
    (join left right).Canonical := by
  cases left <;> cases right <;> simp [join,Canonical] at *
  · split
    · trivial
    · rename_i different
      refine ⟨trivial,trivial,?_⟩
      intro b first second
      exact different ((OrdinalMask.uniform.inj first).trans (OrdinalMask.uniform.inj second).symm)
  · exact r
  · exact l
  · exact ⟨l,r⟩

theorem mark_canonical (h : Nat) (mask : OrdinalMask h) (i : Nat) (ok : mask.Canonical) :
    (mark h mask i).Canonical := by
  induction h generalizing i with
  | zero => trivial
  | succ h ih =>
    cases mask with
    | uniform _ value =>
      cases value
      · simp only [mark]
        split
        · exact join_canonical _ _ (ih _ _ trivial) trivial
        · exact join_canonical _ _ trivial (ih _ _ trivial)
      · trivial
    | branch left right =>
      simp only [Canonical] at ok
      simp only [mark]
      split
      · exact join_canonical _ _ (ih _ _ ok.1) ok.2.1
      · exact join_canonical _ _ ok.1 (ih _ _ ok.2.1)

private theorem zero_miss_uniform (mask : OrdinalMask h) (want : Bool) (ok : mask.Canonical)
    (miss : mask.seek want 0 = 2^h) : mask = .uniform h (!want) := by
  induction mask with
  | uniform h value =>
    have positive : 0 < 2^h := by exact Nat.two_pow_pos h
    cases value <;> cases want <;> simp [seek] at miss ⊢ <;> omega
  | @branch h left right ihLeft ihRight =>
    have positive : 0 < 2^h := Nat.two_pow_pos h
    have leftBound := (left.seek_first want 0).2.1
    simp only [seek,if_pos positive,Nat.pow_succ] at miss
    simp only [Canonical] at ok
    split at miss
    · omega
    · have allLeft := ihLeft ok.1 (by omega)
      have allRight := ihRight ok.2.1 (by omega)
      exact False.elim (ok.2.2 _ allLeft allRight)

/-- Count the nodes examined by `seek` without charging a second traversal for decisions. -/
def seekVisits : OrdinalMask h → Bool → Nat → Nat
  | .uniform .., _, _ => 1
  | @branch h left right, want, start =>
    let half := 2^h
    if start < half then
      if left.seek want start < half then 1+left.seekVisits want start
      else 1+left.seekVisits want start+right.seekVisits want 0
    else 1+right.seekVisits want (start-half)

private theorem seekVisits_zero_le (mask : OrdinalMask h) (want : Bool) (ok : mask.Canonical) :
    mask.seekVisits want 0 ≤ 2*h+1 := by
  induction mask with
  | uniform => simp [seekVisits]
  | @branch h left right ihLeft ihRight =>
    obtain ⟨l,r,_⟩ := ok
    have leftBound := (left.seek_first want 0).2.1
    simp only [seekVisits,if_pos (Nat.two_pow_pos h)]
    split
    · have bound := ihLeft l
      omega
    · have same := zero_miss_uniform left want l (by omega)
      have bound := ihRight r
      rw [same]
      simp only [seekVisits]
      omega

private theorem seekVisits_miss_le (mask : OrdinalMask h) (want : Bool) (start : Nat)
    (ok : mask.Canonical) (miss : mask.seek want start = 2^h) :
    mask.seekVisits want start ≤ 2*h+1 := by
  induction mask generalizing start with
  | uniform => simp [seekVisits]
  | @branch h left right ihLeft ihRight =>
    obtain ⟨l,r,_⟩ := ok
    simp only [seekVisits]
    simp only [seek,Nat.pow_succ] at miss
    by_cases leftStart : start < 2^h
    · rw [if_pos leftStart] at miss ⊢
      have leftBound := (left.seek_first want start).2.1
      by_cases hits : left.seek want start < 2^h
      · rw [if_pos hits] at miss
        omega
      · rw [if_neg hits] at miss ⊢
        have same := zero_miss_uniform right want r (by omega)
        have bound := ihLeft start l (by omega)
        rw [same]
        simp only [seekVisits]
        omega
    · rw [if_neg leftStart] at miss ⊢
      have bound := ihRight (start-2^h) r (by omega)
      omega

theorem seekVisits_le (mask : OrdinalMask h) (want : Bool) (start : Nat) (ok : mask.Canonical) :
    mask.seekVisits want start ≤ 4*h+1 := by
  induction mask generalizing start with
  | uniform => simp [seekVisits]
  | @branch h left right ihLeft ihRight =>
    obtain ⟨l,r,_⟩ := ok
    simp only [seekVisits]
    split
    · split
      · have bound := ihLeft start l
        omega
      · have edge := (left.seek_first want start).2.1
        have lower := seekVisits_miss_le left want start l (by omega)
        have upper := seekVisits_zero_le right want r
        omega
    · have bound := ihRight (start-2^h) r
      omega

/-- The number of marked leaves in the conceptual mask, without expanding any leaf. -/
def cardinality : OrdinalMask h → Nat
  | .uniform h marked => if marked then 2^h else 0
  | .branch left right => left.cardinality+right.cardinality

private theorem cardinality_join (left right : OrdinalMask h) :
    (join left right).cardinality = left.cardinality+right.cardinality := by
  cases left <;> cases right <;> simp only [join,cardinality]
  split
  · rename_i a b same
    subst b
    cases a <;> simp [cardinality,Nat.pow_succ,Nat.mul_two]
  · rfl

theorem cardinality_mark (h : Nat) (mask : OrdinalMask h) (i : Nat) (inside : i < 2^h) :
    (mark h mask i).cardinality = mask.cardinality+(if mask.read i then 0 else 1) := by
  induction h generalizing i with
  | zero =>
    cases mask with
    | uniform _ marked => cases marked <;> rfl
  | succ h ih =>
    simp only [Nat.pow_succ] at inside
    cases mask with
    | uniform _ marked =>
      cases marked with
      | true => simp [mark,read]
      | false =>
        simp only [mark]
        split <;> rename_i side <;> rw [cardinality_join,ih _ _ (by omega)] <;> rfl
    | branch left right =>
      simp only [mark,cardinality,read]
      split <;> rename_i side <;> rw [cardinality_join,ih _ _ (by omega)] <;> omega

private theorem unmarked_uniform (mask : OrdinalMask h) (ok : mask.Canonical)
    (empty : mask.cardinality = 0) : mask = .uniform h false := by
  induction mask with
  | uniform h marked =>
    cases marked
    · rfl
    · simp [cardinality,Nat.ne_of_gt (Nat.two_pow_pos h)] at empty
  | branch left right ihLeft ihRight =>
    obtain ⟨l,r,different⟩ := ok
    simp only [cardinality] at empty
    exact False.elim (different false (ihLeft l (by omega)) (ihRight r (by omega)))

theorem nodes_le_cardinality (mask : OrdinalMask h) (ok : mask.Canonical) :
    mask.nodes ≤ 1+2*h*mask.cardinality := by
  induction mask with
  | uniform => simp [nodes]
  | @branch h left right ihLeft ihRight =>
    obtain ⟨l,r,different⟩ := ok
    have leftBound := ihLeft l
    have rightBound := ihRight r
    have positive : 0 < left.cardinality+right.cardinality := by
      by_cases hit : 0 < left.cardinality+right.cardinality
      · exact hit
      exact False.elim (different false (unmarked_uniform left l (by omega))
        (unmarked_uniform right r (by omega)))
    simp only [nodes,cardinality]
    rw [show 2*(h+1) = 2*h+2 by omega,Nat.add_mul,Nat.mul_add (2*h)]
    omega

private def halves : OrdinalMask (h+1) → OrdinalMask h × OrdinalMask h
  | .uniform _ marked => (.uniform h marked,.uniform h marked)
  | .branch left right => (left,right)

private theorem read_halves (mask : OrdinalMask (h+1)) (i : Nat) :
    mask.read i = if i < 2^h then mask.halves.1.read i else mask.halves.2.read (i-2^h) := by
  cases mask <;> simp [read,halves]

private theorem halves_canonical (mask : OrdinalMask (h+1)) (ok : mask.Canonical) :
    mask.halves.1.Canonical ∧ mask.halves.2.Canonical := by
  cases mask with
  | uniform => exact ⟨trivial,trivial⟩
  | branch => exact ⟨ok.1,ok.2.1⟩

private theorem cardinality_halves (mask : OrdinalMask (h+1)) :
    mask.cardinality = mask.halves.1.cardinality+mask.halves.2.cardinality := by
  cases mask with
  | uniform _ value => cases value <;> simp [halves,cardinality,Nat.pow_succ,Nat.mul_two]
  | branch => rfl

/-- Mark a half-open interval. Entirely covered or disjoint subtrees stop at their root. -/
def markRange (h : Nat) (mask : OrdinalMask h) (lo hi : Nat) : OrdinalMask h :=
  if hi ≤ lo ∨ 2^h ≤ lo then mask
  else if lo = 0 ∧ 2^h ≤ hi then .uniform h true
  else
    match h with
    | 0 => mask
    | h+1 =>
      let children := mask.halves
      join (markRange h children.1 lo hi) (markRange h children.2 (lo-2^h) (hi-2^h))

theorem read_markRange (h : Nat) (mask : OrdinalMask h) (lo hi i : Nat) (inside : i < 2^h) :
    (markRange h mask lo hi).read i = (decide (lo ≤ i ∧ i < hi) || mask.read i) := by
  induction h generalizing lo hi i with
  | zero =>
    simp only [Nat.pow_zero] at inside
    by_cases disjoint : hi ≤ lo ∨ 1 ≤ lo
    · have outside : ¬ (lo ≤ i ∧ i < hi) := by omega
      simp [markRange,disjoint,outside]
    · have covers : lo = 0 ∧ 1 ≤ hi := by omega
      have selected : lo ≤ i ∧ i < hi := by omega
      rw [markRange,if_neg disjoint,if_pos covers]
      simp [selected,read]
  | succ h ih =>
    by_cases disjoint : hi ≤ lo ∨ 2^(h+1) ≤ lo
    · have outside : ¬ (lo ≤ i ∧ i < hi) := by omega
      simp [markRange,disjoint,outside]
    · by_cases covers : lo = 0 ∧ 2^(h+1) ≤ hi
      · have selected : lo ≤ i ∧ i < hi := by omega
        rw [markRange,if_neg disjoint,if_pos covers]
        simp [selected,read]
      · rw [markRange,if_neg disjoint,if_neg covers,read_join]
        simp only [read,read_halves mask]
        by_cases left : i < 2^h
        · rw [if_pos left,if_pos left,ih _ _ _ _ left]
        · have room : i-2^h < 2^h := by rw [Nat.pow_succ] at inside; omega
          have same : (lo-2^h ≤ i-2^h ∧ i-2^h < hi-2^h) ↔ (lo ≤ i ∧ i < hi) := by omega
          rw [if_neg left,if_neg left,ih _ _ _ _ room]
          simp [same]

theorem markRange_canonical (h : Nat) (mask : OrdinalMask h) (lo hi : Nat) (ok : mask.Canonical) :
    (markRange h mask lo hi).Canonical := by
  induction h generalizing lo hi with
  | zero =>
    simp only [markRange]
    split
    · exact ok
    · split
      · trivial
      · exact ok
  | succ h ih =>
    simp only [markRange]
    split
    · exact ok
    · split
      · trivial
      · have halvesOK := mask.halves_canonical ok
        exact join_canonical _ _ (ih _ _ _ halvesOK.1) (ih _ _ _ halvesOK.2)

private theorem uniform_free (mask : OrdinalMask h) (ok : mask.Canonical)
    (free : ∀ i, i < 2^h → mask.read i = false) : mask = .uniform h false := by
  have ⟨_,upper,hit,_⟩ := mask.seek_first true 0
  have miss : mask.seek true 0 = 2^h := by
    apply Nat.le_antisymm upper
    by_cases before : mask.seek true 0 < 2^h
    · rw [free _ before] at hit
      exact False.elim (Bool.noConfusion (hit before))
    · omega
  exact zero_miss_uniform mask true ok miss

theorem cardinality_markRange (h : Nat) (mask : OrdinalMask h) (lo hi : Nat) (ok : mask.Canonical)
    (free : ∀ i, i < 2^h → lo ≤ i → i < hi → mask.read i = false) :
    (markRange h mask lo hi).cardinality = mask.cardinality+(min hi (2^h)-lo) := by
  induction h generalizing lo hi with
  | zero =>
    by_cases disjoint : hi ≤ lo ∨ 1 ≤ lo
    · have width : min hi 1-lo = 0 := by omega
      simp [markRange,disjoint,width]
    · have covers : lo = 0 ∧ 1 ≤ hi := by omega
      have same := uniform_free mask ok (by intro i inside; exact free i inside (by omega) (by omega))
      rw [markRange,if_neg disjoint,if_pos covers]
      simp [same,cardinality,covers.1,Nat.min_eq_right covers.2]
  | succ h ih =>
    by_cases disjoint : hi ≤ lo ∨ 2^(h+1) ≤ lo
    · have width : min hi (2^(h+1))-lo = 0 := by omega
      simp [markRange,disjoint,width]
    · by_cases covers : lo = 0 ∧ 2^(h+1) ≤ hi
      · have same := uniform_free mask ok (by intro i inside; exact free i inside (by omega) (by omega))
        rw [markRange,if_neg disjoint,if_pos covers]
        simp [same,cardinality,covers.1,Nat.min_eq_right covers.2]
      · have halvesOK := mask.halves_canonical ok
        have leftFree (i : Nat) (inside : i < 2^h) (lower : lo ≤ i) (upper : i < hi) :
            mask.halves.1.read i = false := by
          have room : i < 2^(h+1) := by rw [Nat.pow_succ]; omega
          simpa [read_halves mask,inside] using free i room lower upper
        have rightFree (i : Nat) (inside : i < 2^h) (lower : lo-2^h ≤ i) (upper : i < hi-2^h) :
            mask.halves.2.read i = false := by
          have room : 2^h+i < 2^(h+1) := by rw [Nat.pow_succ]; omega
          have onRight : ¬ 2^h+i < 2^h := by omega
          simpa [read_halves mask,onRight,Nat.add_sub_cancel_left] using free _ room (by omega) (by omega)
        rw [markRange,if_neg disjoint,if_neg covers,cardinality_join,
          ih _ _ _ halvesOK.1 leftFree,ih _ _ _ halvesOK.2 rightFree,cardinality_halves mask,Nat.pow_succ]
        omega

/-- Count the recursive calls of a range mark. The partition choices depend only on the bounds. -/
def rangeVisits : Nat → Nat → Nat → Nat
  | 0,_,_ => 1
  | h+1,lo,hi =>
    if (hi ≤ lo ∨ 2^(h+1) ≤ lo) ∨ (lo = 0 ∧ 2^(h+1) ≤ hi) then 1
    else 1+rangeVisits h lo hi+rangeVisits h (lo-2^h) (hi-2^h)

private theorem rangeVisits_stop (h lo hi : Nat)
    (stop : (hi ≤ lo ∨ 2^h ≤ lo) ∨ (lo = 0 ∧ 2^h ≤ hi)) : rangeVisits h lo hi = 1 := by
  cases h <;> simp [rangeVisits,stop]

private theorem rangeVisits_boundary (h lo hi : Nat) (side : lo = 0 ∨ 2^h ≤ hi) :
    rangeVisits h lo hi ≤ 2*h+1 := by
  induction h generalizing lo hi with
  | zero => simp [rangeVisits]
  | succ h ih =>
    simp only [rangeVisits]
    split
    · omega
    · have width : 2^(h+1) = 2^h*2 := Nat.pow_succ ..
      rcases side with rfl | upper
      · by_cases crosses : 2^h < hi
        · have left := rangeVisits_stop h 0 hi (.inr ⟨rfl,by omega⟩)
          have right := ih (0-2^h) (hi-2^h) (.inl (Nat.zero_sub _))
          omega
        · have left := ih 0 hi (.inl rfl)
          have right := rangeVisits_stop h (0-2^h) (hi-2^h) (.inl (.inl (by omega)))
          omega
      · by_cases enters : lo < 2^h
        · have left := ih lo hi (.inr (by omega))
          have right := rangeVisits_stop h (lo-2^h) (hi-2^h) (.inr ⟨by omega,by omega⟩)
          omega
        · have left := rangeVisits_stop h lo hi (.inl (.inr (by omega)))
          have right := ih (lo-2^h) (hi-2^h) (.inr (by omega))
          omega

theorem rangeVisits_le (h lo hi : Nat) : rangeVisits h lo hi ≤ 4*h+1 := by
  induction h generalizing lo hi with
  | zero => simp [rangeVisits]
  | succ h ih =>
    simp only [rangeVisits]
    split
    · omega
    · by_cases enters : lo < 2^h
      · by_cases crosses : 2^h < hi
        · have left := rangeVisits_boundary h lo hi (.inr (by omega))
          have right := rangeVisits_boundary h (lo-2^h) (hi-2^h) (.inl (by omega))
          omega
        · have left := ih lo hi
          have right := rangeVisits_stop h (lo-2^h) (hi-2^h) (.inl (.inl (by omega)))
          omega
      · have left := rangeVisits_stop h lo hi (.inl (.inr (by omega)))
        have right := ih (lo-2^h) (hi-2^h)
        omega

end OrdinalMask

/-- A persistent mask clipped to the original logical inventory. -/
structure RetiredOrdinals (count : Nat) where
  tree : OrdinalMask (NamedBalancedFold.levels count)
  canonical : tree.Canonical
  size : Nat
  size_eq : size = tree.cardinality
  padding : ∀ i, count ≤ i → i < 2^(NamedBalancedFold.levels count) → tree.read i = false

namespace RetiredOrdinals

def empty (count : Nat) : RetiredOrdinals count := ⟨.uniform _ false,trivial,0,rfl,fun _ _ _ => rfl⟩

def contains (retired : RetiredOrdinals count) (i : Nat) : Bool :=
  if i < count then retired.tree.read i else false

@[simp] theorem contains_empty (count i : Nat) : (empty count).contains i = false := by
  simp [empty,contains,OrdinalMask.read]

def insert (retired : RetiredOrdinals count) (i : Nat) (inside : i < count) : RetiredOrdinals count := by
  let h := NamedBalancedFold.levels count
  have room := NamedBalancedFold.levels_bound count
  let tree := OrdinalMask.mark h retired.tree i
  refine ⟨tree,OrdinalMask.mark_canonical _ _ _ retired.canonical,
    retired.size+(if retired.contains i then 0 else 1),?_,?_⟩
  · rw [OrdinalMask.cardinality_mark _ _ _ (Nat.lt_of_lt_of_le inside room),retired.size_eq]
    simp [contains,inside]
  · intro j edge span
    have different : i ≠ j := by omega
    exact (OrdinalMask.read_mark _ _ _ _ (Nat.lt_of_lt_of_le inside room) span).trans
      (by simp [different,retired.padding j edge span])

theorem size_insert (retired : RetiredOrdinals count) (i : Nat) (inside : i < count) :
    (retired.insert i inside).size = retired.size+(if retired.contains i then 0 else 1) := rfl

theorem contains_insert (retired : RetiredOrdinals count) (i j : Nat) (inside : i < count) :
    (retired.insert i inside).contains j = (i == j || retired.contains j) := by
  by_cases query : j < count
  · simp only [contains,if_pos query,insert]
    have room := NamedBalancedFold.levels_bound count
    exact OrdinalMask.read_mark _ _ _ _ (Nat.lt_of_lt_of_le inside room) (Nat.lt_of_lt_of_le query room)
  · have different : i ≠ j := by omega
    simp [contains,query,different]

/-- A bounded interval is unmarked exactly when the next marked ordinal is outside it. -/
theorem range_free (retired : RetiredOrdinals count) (lo hi : Nat) (endBound : hi ≤ count) :
    hi ≤ retired.tree.seek true lo ↔ ∀ i, lo ≤ i → i < hi → retired.contains i = false := by
  have room := Nat.le_trans endBound (NamedBalancedFold.levels_bound count)
  obtain ⟨lower,_,hit,skipped⟩ := retired.tree.seek_first true lo
  constructor
  · intro bound i after before
    have notMarked := skipped i after (by omega)
    simpa [contains,show i < count by omega] using notMarked
  · intro free
    by_cases bound : hi ≤ retired.tree.seek true lo
    · exact bound
    · have inside : retired.tree.seek true lo < 2^(NamedBalancedFold.levels count) := by omega
      have marked := hit inside
      have nonempty := free (retired.tree.seek true lo) (by omega) (by omega)
      simp [contains,show retired.tree.seek true lo < count by omega,marked] at nonempty

/-- Retire a certified unmarked interval, updating the exact cardinality by its length. -/
def insertRange (retired : RetiredOrdinals count) (lo hi : Nat) (endBound : hi ≤ count)
    (free : ∀ i, lo ≤ i → i < hi → retired.contains i = false) : RetiredOrdinals count := by
  let h := NamedBalancedFold.levels count
  have room := NamedBalancedFold.levels_bound count
  refine ⟨OrdinalMask.markRange h retired.tree lo hi,
    OrdinalMask.markRange_canonical _ _ _ _ retired.canonical,retired.size+(hi-lo),?_,?_⟩
  · have unmarked (i : Nat) (_ : i < 2^h) (after : lo ≤ i) (before : i < hi) :
        retired.tree.read i = false := by simpa [contains,show i < count by omega] using free i after before
    rw [OrdinalMask.cardinality_markRange _ _ _ _ retired.canonical unmarked,
      Nat.min_eq_left (Nat.le_trans endBound room),retired.size_eq]
  · intro i edge span
    have outside : ¬ (lo ≤ i ∧ i < hi) := by omega
    rw [OrdinalMask.read_markRange _ _ _ _ _ span]
    simp [outside,retired.padding i edge span]

theorem contains_insertRange (retired : RetiredOrdinals count) (lo hi : Nat) (endBound : hi ≤ count)
    (free : ∀ i, lo ≤ i → i < hi → retired.contains i = false) (i : Nat) :
    (retired.insertRange lo hi endBound free).contains i = (decide (lo ≤ i ∧ i < hi) || retired.contains i) := by
  by_cases inside : i < count
  · simp only [contains,if_pos inside,insertRange]
    exact OrdinalMask.read_markRange _ _ _ _ _ (Nat.lt_of_lt_of_le inside (NamedBalancedFold.levels_bound count))
  · have outside : ¬ (lo ≤ i ∧ i < hi) := by omega
    simp [contains,inside,outside]

/-- The first nonempty live interval at or after `start`, as a half-open pair of original ordinals. -/
def liveInterval (retired : RetiredOrdinals count) (start : Nat) : Option (Nat × Nat) :=
  let lo := retired.tree.seek false start
  if lo < count then some (lo,min count (retired.tree.seek true lo)) else none

def liveIntervalVisits (retired : RetiredOrdinals count) (start : Nat) : Nat :=
  let lo := retired.tree.seek false start
  retired.tree.seekVisits false start + if lo < count then retired.tree.seekVisits true lo else 0

theorem liveIntervalVisits_le (retired : RetiredOrdinals count) (start : Nat) :
    retired.liveIntervalVisits start ≤ 8*(NamedBalancedFold.levels count)+2 := by
  have first := retired.tree.seekVisits_le false start retired.canonical
  have last := retired.tree.seekVisits_le true (retired.tree.seek false start) retired.canonical
  simp only [liveIntervalVisits]
  split <;> omega

theorem nodes_le (retired : RetiredOrdinals count) :
    retired.tree.nodes ≤ 1+2*(NamedBalancedFold.levels count)*retired.size := by
  rw [retired.size_eq]
  exact retired.tree.nodes_le_cardinality retired.canonical

theorem liveInterval_none (retired : RetiredOrdinals count) (start : Nat) :
    retired.liveInterval start = none ↔ ∀ i, start ≤ i → i < count → retired.contains i = true := by
  have room := NamedBalancedFold.levels_bound count
  have ⟨lower,_,hit,skipped⟩ := retired.tree.seek_first false start
  simp only [liveInterval]
  split
  · rename_i inside
    have exact := hit (by omega)
    have after : start ≤ retired.tree.seek false start := by omega
    simp only [Option.some_ne_none,false_iff]
    intro all
    have marked := all _ after inside
    simp [contains,inside,exact] at marked
  · rename_i outside
    simp only [true_iff]
    intro i after inside
    have wasSkipped := skipped i after (by omega)
    simpa [contains,inside] using wasSkipped

theorem liveInterval_some (retired : RetiredOrdinals count) (start lo hi : Nat)
    (found : retired.liveInterval start = some (lo,hi)) :
    start ≤ lo ∧ lo < hi ∧ hi ≤ count ∧
    (∀ i, start ≤ i → i < lo → retired.contains i = true) ∧
    (∀ i, lo ≤ i → i < hi → retired.contains i = false) ∧
    (hi < count → retired.contains hi = true) := by
  simp only [liveInterval] at found
  split at found
  · rename_i inside
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found).symm
    let lo := retired.tree.seek false start
    let hi := retired.tree.seek true lo
    have room := NamedBalancedFold.levels_bound count
    have ⟨lower,_,hit,skipped⟩ := retired.tree.seek_first false start
    have ⟨nextLower,_,nextHit,live⟩ := retired.tree.seek_first true lo
    have firstLive := hit (by omega)
    change lo < count at inside
    change min start _ ≤ lo at lower
    change min lo _ ≤ hi at nextLower
    change ∀ j, start ≤ j → j < lo → retired.tree.read j ≠ false at skipped
    change ∀ j, lo ≤ j → j < hi → retired.tree.read j ≠ true at live
    change hi < _ → retired.tree.read hi = true at nextHit
    have progresses : lo < hi := by
      by_cases positive : lo < hi
      · exact positive
      have equal : hi = lo := by omega
      have foundMark := nextHit (by omega)
      rw [equal] at foundMark
      exact Bool.noConfusion (firstLive.symm.trans foundMark)
    change start ≤ lo ∧ lo < min count hi ∧ min count hi ≤ count ∧
      (∀ i, start ≤ i → i < lo → retired.contains i = true) ∧
      (∀ i, lo ≤ i → i < min count hi → retired.contains i = false) ∧
      (min count hi < count → retired.contains (min count hi) = true)
    refine ⟨by omega,by omega,Nat.min_le_left ..,?_,?_,?_⟩
    · intro i after before
      simpa [contains,show i < count by omega] using skipped i after before
    · intro i after before
      simpa [contains,show i < count by omega] using live i after (by omega)
    · intro before
      have endFound : min count hi = hi := by omega
      rw [endFound]
      simpa [contains,show hi < count by omega] using nextHit (by omega)
  · contradiction

end RetiredOrdinals
end CVLab

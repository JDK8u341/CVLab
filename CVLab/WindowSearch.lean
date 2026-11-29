import CVLab.Overlap

namespace CVLab

universe u

variable {Symbol : Type u}

/-- Test each internal center and the two centers adjoining the ends. -/
def sweep (valid : Symbol → Symbol → Symbol → Prop) (blank : Symbol) :
    Symbol → Symbol → List Symbol → Prop
  | left, middle, [] => valid left middle blank ∧ valid middle blank blank
  | left, middle, right :: word => valid left middle right ∧ sweep valid blank middle right word

theorem sweep_iff_path_word (valid : Symbol → Symbol → Symbol → Prop) (blank left middle : Symbol)
    (word : List Symbol) :
    sweep valid blank left middle word ↔ validWord valid (left, middle) (word ++ [blank, blank]) (blank, blank) := by
  induction word generalizing left middle with
  | nil => simp [sweep, validWord]
  | cons right tail ih => simp [sweep, validWord, ih]

def windowWords (alphabet : List Symbol) (accept : Symbol → Symbol → Symbol → Bool) (blank : Symbol) :
    Nat → Symbol → Symbol → List (List Symbol)
  | 0, left, middle => if accept left middle blank && accept middle blank blank then [[]] else []
  | size + 1, left, middle => alphabet.flatMap fun right =>
      if accept left middle right then (windowWords alphabet accept blank size middle right).map (right :: ·)
      else []

theorem mem_windowWords (alphabet : List Symbol) (covers : ∀ s, s ∈ alphabet)
    (accept : Symbol → Symbol → Symbol → Bool) (blank : Symbol)
    (w : Nat) (left middle : Symbol) (word : List Symbol) :
    word ∈ windowWords alphabet accept blank w left middle ↔
      word.length = w ∧ sweep (fun l m r => accept l m r = true) blank left middle word := by
  induction w generalizing left middle word with
  | zero =>
    cases word <;> simp [windowWords, sweep, Bool.and_eq_true]
  | succ size ih =>
    cases word with
    | nil =>
      simp only [windowWords, List.mem_flatMap, List.length_nil, Nat.zero_ne_add_one, false_and, iff_false]
      rintro ⟨right, _, mem⟩
      split at mem <;> simp_all
    | cons right tail =>
      constructor
      · intro mem
        obtain ⟨symbol, _, branch⟩ := List.mem_flatMap.mp mem
        by_cases good : accept left middle symbol = true
        · rw [if_pos good] at branch
          obtain ⟨suffix, sub, eq⟩ := List.mem_map.mp branch
          injection eq with symbolEq suffixEq
          subst symbol
          subst suffix
          obtain ⟨length, legal⟩ := (ih middle right tail).mp sub
          exact ⟨congrArg Nat.succ length, good, legal⟩
        · simp [windowWords, good] at branch
      · rintro ⟨length, good, legal⟩
        apply List.mem_flatMap.mpr
        refine ⟨right, covers right, ?_⟩
        rw [if_pos good]
        exact List.mem_map.mpr ⟨tail, (ih middle right tail).mpr ⟨Nat.succ.inj length, legal⟩, rfl⟩

def symbolAt (blank : Symbol) (word : List Symbol) (i : Nat) : Symbol := word[i]?.getD blank

theorem sweep_iff_at (valid : Symbol → Symbol → Symbol → Prop) (blank left middle : Symbol)
    (word : List Symbol) :
    sweep valid blank left middle word ↔ ∀ i, i < word.length + 2 →
      valid (symbolAt blank (left :: middle :: word) i)
        (symbolAt blank (left :: middle :: word) (i + 1))
        (symbolAt blank (left :: middle :: word) (i + 2)) := by
  induction word generalizing left middle with
  | nil =>
    constructor
    · rintro ⟨first, second⟩ i bound
      have cases : i = 0 ∨ i = 1 := by simp at bound; omega
      rcases cases with rfl | rfl
      · exact first
      · exact second
    · intro all
      exact ⟨all 0 (by simp), all 1 (by simp)⟩
  | cons right tail ih =>
    constructor
    · rintro ⟨first, rest⟩ i bound
      cases i with
      | zero => exact first
      | succ j =>
        have small : j < tail.length + 2 := by simp at bound; omega
        exact (ih middle right).mp rest j small
    · intro all
      refine ⟨all 0 (by simp), (ih middle right).mpr ?_⟩
      intro j bound
      exact all (j + 1) (by simp; omega)

def paddedSymbol (blank : Symbol) (word : List Symbol) (x : Int) : Symbol :=
  if 0 ≤ x then symbolAt blank word x.toNat else blank

theorem paddedSymbol_outside (blank : Symbol) (word : List Symbol) (x : Int)
    (outside : x < 0 ∨ (word.length : Int) ≤ x) : paddedSymbol blank word x = blank := by
  unfold paddedSymbol
  split
  · have large : word.length ≤ x.toNat := by omega
    simp [symbolAt, List.getElem?_eq_none large]
  · rfl

theorem paddedSymbol_prepend (blank : Symbol) (word : List Symbol) (i : Nat) :
    paddedSymbol blank word ((i : Int) - 2) = symbolAt blank (blank :: blank :: word) i := by
  cases i with
  | zero => simp [paddedSymbol, symbolAt]
  | succ i =>
    cases i with
    | zero => simp [paddedSymbol, symbolAt]
    | succ j =>
      have point : ((j + 1 + 1 : Nat) : Int) - 2 = (j : Int) := by omega
      rw [point]
      simp [paddedSymbol, symbolAt]

theorem sweep_iff_padded (valid : Symbol → Symbol → Symbol → Prop) (blank : Symbol)
    (empty : valid blank blank blank) (word : List Symbol) :
    sweep valid blank blank blank word ↔ ∀ x : Int,
      valid (paddedSymbol blank word (x - 1)) (paddedSymbol blank word x)
        (paddedSymbol blank word (x + 1)) := by
  rw [sweep_iff_at]
  constructor
  · intro inside x
    by_cases boundary : -1 ≤ x ∧ x ≤ (word.length : Int)
    · let i := (x + 1).toNat
      have bound : i < word.length + 2 := by dsimp [i]; omega
      have first : ((i : Int) - 2) = x - 1 := by dsimp [i]; omega
      have second : ((i + 1 : Nat) : Int) - 2 = x := by dsimp [i]; omega
      have third : ((i + 2 : Nat) : Int) - 2 = x + 1 := by dsimp [i]; omega
      simpa only [← paddedSymbol_prepend, first, second, third] using inside i bound
    · rw [paddedSymbol_outside blank word (x - 1) (by omega),
        paddedSymbol_outside blank word x (by omega), paddedSymbol_outside blank word (x + 1) (by omega)]
      exact empty
  · intro all i _
    have left : (i : Int) - 1 - 1 = (i : Int) - 2 := by omega
    have middle : (i : Int) - 1 = ((i + 1 : Nat) : Int) - 2 := by omega
    have right : (i : Int) - 1 + 1 = ((i + 2 : Nat) : Int) - 2 := by omega
    have test := all ((i : Int) - 1)
    rw [left, right, middle] at test
    simpa only [paddedSymbol_prepend] using test

end CVLab

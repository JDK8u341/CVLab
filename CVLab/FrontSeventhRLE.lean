import CVLab.FrontSeventhJump
import CVLab.FrontSixthLocate

namespace CVLab.FrontSeventh

open PeriodicColumns
open FrontSixth.History.ActionRank.Horizon.AllAges.Dense

/-- An indexed, finite, single-row RLE. Pairs are **inclusive** live
    intervals measured from an arbitrary common origin. All gaps are dead.
    Use `checked` once before accepting untrusted data, not at every query. -/
structure RLE where
  origin : Int
  runs : Array (Nat × Nat)

namespace RLE

/-- A virtual cut after the last gap closes the search bracket. Extend
    it with unit steps only to satisfy the reusable locator's total API. -/
def cut (s : RLE) (i : Nat) : Nat :=
  if h : i < s.runs.size then s.runs[i].1
  else (s.runs.back?.getD (0,0)).2+2+(i-s.runs.size)

def last (s : RLE) (i : Nat) : Nat := (s.runs.getD i (0,0)).2

def lo (s : RLE) (i : Nat) : Int := s.origin+s.cut i
def hi (s : RLE) (i : Nat) : Int := s.origin+s.last i

def Valid (s : RLE) : Prop :=
  ∀ i, i < s.runs.size → s.cut i ≤ s.last i ∧ s.last i+1 < s.cut (i+1)

def checked (s : RLE) : Bool :=
  (List.range s.runs.size).all (fun i => decide (s.cut i ≤ s.last i ∧ s.last i+1 < s.cut (i+1)))

theorem checked_iff (s : RLE) : s.checked = true ↔ s.Valid := by
  simp only [checked,Valid,List.all_eq_true,List.mem_range,decide_eq_true_eq]

/-- Semantic definition; the fast reader never scans this list. -/
def row (s : RLE) (x : Int) : Bool :=
  (List.range s.runs.size).any (fun i => decide (s.lo i ≤ x ∧ x ≤ s.hi i))

theorem alive (s : RLE) (x : Int) : s.row x = true ↔
    ∃ i, i < s.runs.size ∧ s.lo i ≤ x ∧ x ≤ s.hi i := by
  simp only [row,List.any_eq_true,List.mem_range,decide_eq_true_eq]

private theorem rising (s : RLE) (valid : s.Valid) (i : Nat) : s.cut i < s.cut (i+1) := by
  by_cases validI : i < s.runs.size
  · have := valid i validI
    omega
  simp only [cut,dif_neg validI,dif_neg (by omega : ¬ i+1 < s.runs.size)]
  omega

private theorem strict (s : RLE) (valid : s.Valid) {i j : Nat} (lt : i < j) :
    s.cut i < s.cut j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := s.rising valid j
    by_cases eq : i = j
    · exact eq.symm ▸ this
    exact Nat.lt_trans (ih (by omega)) this

private theorem separated (s : RLE) (valid : s.Valid) {i j : Nat}
    (fit : i < s.runs.size) (lt : i < j) : s.hi i+1 < s.lo j := by
  have gap := (valid i fit).2
  have monotone : s.cut (i+1) ≤ s.cut j := by
    by_cases eq : i+1 = j
    · exact Nat.le_of_eq (congrArg s.cut eq)
    exact Nat.le_of_lt (s.strict valid (by omega))
  dsimp [hi,lo]
  omega

private def interval (s : RLE) (valid : s.Valid) (i : Nat) (fit : i < s.runs.size) :
    FrontPair.Run s.row where
  lo := s.lo i
  hi := s.hi i
  live x l r := (s.alive x).mpr ⟨i,fit,l,r⟩
  before := by
    apply Bool.eq_false_iff.mpr
    intro lit
    obtain ⟨j,ok,l,r⟩ := (s.alive _).mp lit
    rcases Nat.lt_trichotomy j i with lt|eq|gt
    · have := s.separated valid ok lt; omega
    · subst j; omega
    · have := s.strict valid gt; dsimp [lo] at *; omega
  after := by
    apply Bool.eq_false_iff.mpr
    intro lit
    obtain ⟨j,ok,l,r⟩ := (s.alive _).mp lit
    have ord : s.lo i ≤ s.hi i := by dsimp [lo,hi]; have := valid i fit; omega
    rcases Nat.lt_trichotomy j i with lt|eq|gt
    · have := s.separated valid ok lt; omega
    · subst j; omega
    · have := s.separated valid fit gt; omega

/-- One predecessor search. The right endpoint test rejects dead gaps. -/
def locate? (s : RLE) (x : Int) : Option Nat :=
  if s.lo 0 ≤ x ∧ x < s.lo s.runs.size then
    let i := Locate.find s.cut (s.runs.size-1) (x-s.origin).toNat
    if x ≤ s.hi i then some i else none
  else none

/-- Number of interior cut probes, not counting the two endpoints,
    the final membership test or the bit cost of integer arithmetic. -/
def steps (s : RLE) (x : Int) : Nat :=
  if s.lo 0 ≤ x ∧ x < s.lo s.runs.size then
    Locate.steps s.cut (s.runs.size-1) (x-s.origin).toNat
  else 0

theorem steps_le (s : RLE) (x : Int) : s.steps x ≤ s.runs.size.log2+1 := by
  unfold steps
  split
  · rename_i bounds
    have ne : s.runs.size ≠ 0 := by intro h; rw [h] at bounds; omega
    have le := Locate.steps_le s.cut (s.runs.size-1) (x-s.origin).toNat
    rwa [show s.runs.size-1+1 = s.runs.size by omega] at le
  · omega

theorem locate_iff (s : RLE) (valid : s.Valid) (x : Int) (i : Nat) :
    s.locate? x = some i ↔ i < s.runs.size ∧ s.lo i ≤ x ∧ x ≤ s.hi i := by
  unfold locate?
  split
  · rename_i bounds
    have ne : s.runs.size ≠ 0 := by intro h; rw [h] at bounds; omega
    have h : s.runs.size-1+1 = s.runs.size := by omega
    let j := Locate.find s.cut (s.runs.size-1) (x-s.origin).toNat
    dsimp only [lo] at bounds
    have hz := Locate.spec s.cut (s.runs.size-1) (x-s.origin).toNat
      (s.strict valid) (by omega) (by rw [h]; omega)
    have fit : j < s.runs.size := Nat.lt_of_le_of_lt hz.1 (by omega)
    have low : s.lo j ≤ x := by
      have h := hz.2.1
      change s.cut j ≤ _ at h
      dsimp [lo]
      omega
    have high : x < s.lo (j+1) := by
      have h := hz.2.2
      change _ < s.cut (j+1) at h
      dsimp [lo]
      omega
    change (if x ≤ s.hi j then some j else none) = some i ↔ _
    constructor
    · intro found
      split at found
      · rw [← Option.some.inj found]; exact ⟨fit,low,by assumption⟩
      · contradiction
    · rintro ⟨ok,l,r⟩
      have eq : i = j := by
        rcases Nat.lt_trichotomy i j with lt|eq|gt
        · have := s.separated valid ok lt; omega
        · exact eq
        · have mono : s.lo (j+1) ≤ s.lo i := by
            by_cases same : j+1 = i
            · rw [same]; exact Int.le_refl _
            have := s.strict valid (by omega : j+1 < i)
            dsimp [lo]
            omega
          omega
      rw [← eq,if_pos r]
  · rename_i outside
    constructor
    · intro h; contradiction
    · rintro ⟨fit,l,r⟩
      have end' := s.separated valid fit fit
      have begin' : s.lo 0 ≤ s.lo i := by
        by_cases zero : i = 0
        · rw [zero]; exact Int.le_refl _
        have := s.strict valid (by omega : 0 < i)
        dsimp [lo]
        omega
      omega

theorem locate_row (s : RLE) (valid : s.Valid) :
    (fun x => (s.locate? x).isSome) = s.row := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [s.alive,Option.isSome_iff_exists,s.locate_iff valid]

/-- A bounded early cone handles ages <77. Every later query performs
    just one predecessor search and at most one bit lookup. -/
def jump (s : RLE) (high : Bool) (t : Nat) (x : Int) : Bool :=
  if t < 77 then
    (seventhCone (planarRule high) (fun z => (s.locate? z).isSome) t x).seventh
  else match s.locate? x with
    | none => false
    | some i => Jump.fromRun high (s.lo i) (s.hi i) t x

theorem jump_exact (s : RLE) (valid : s.Valid) (high : Bool) (t : Nat) (x : Int) :
    s.jump high t x = evolve (planarRule high) t (rowSeed 0 s.row) (x,-(t : Int)+6) := by
  unfold jump
  split
  · rw [s.locate_row valid,seventhCone_planar _ (ruleChoice high) _ 0,Int.zero_sub]
  rw [← read_planar]
  cases found : s.locate? x with
  | none =>
    have empty : s.row x = false := by rw [← s.locate_row valid]; simp [found]
    exact (dark_if_hole high t (by omega) s.row x x (by omega) (by omega) empty).symm
  | some i =>
    obtain ⟨ok,l,r⟩ := (s.locate_iff valid x i).mp found
    exact Jump.fromRun_exact high (s.interval valid i ok) t x (by omega) ⟨l,r⟩

end RLE
end CVLab.FrontSeventh

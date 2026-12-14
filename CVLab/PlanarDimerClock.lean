import CVLab.PlanarDimer

namespace CVLab.PlanarDimer

open PeriodicColumns (Row residue translate_residue intervalResidues_full mem_intervalResidues)

/-- Probe both positions at radius i. A search through radii 0,...,t-1
    looks at row bits no farther than t from the center. -/
def probe (row : Line) (x : Int) (i : Nat) : Bool :=
  paired row (x-i) || paired row (x+i)

def search (row : Line) (x : Int) (i : Nat) : Nat → Nat
  | 0 => i
  | n+1 => if probe row x i then i else search row x (i+1) n

private theorem search_spec (row : Line) (x : Int) (i n : Nat) :
    let d := search row x i n
    i ≤ d ∧ d ≤ i+n ∧ (∀ j, i ≤ j → j < d → probe row x j = false) ∧
      (d < i+n → probe row x d = true) := by
  induction n generalizing i with
  | zero =>
    simp only [search]
    exact ⟨by omega,by omega,fun _ _ _ => False.elim (by omega),fun _ => False.elim (by omega)⟩
  | succ n ih =>
    simp only [search]
    split
    · exact ⟨by omega,by omega,fun _ _ _ => False.elim (by omega),fun _ => by assumption⟩
    · rename_i no
      obtain ⟨a,b,c,d⟩ := ih (i+1)
      refine ⟨by omega,by omega,?_,fun h => d (by omega)⟩
      intro j lo hi
      by_cases eq : j = i
      · subst j; exact Bool.eq_false_iff.mpr no
      · exact c j (by omega) hi

theorem search_delay (row : Line) (x : Int) (t : Nat) :
    Delay row x t (search row x 0 t) := by
  obtain ⟨_,le,clear,hit⟩ := search_spec row x 0 t
  refine ⟨by omega,?_,?_⟩
  intro z lo hi
  by_cases left : z < x
  · have same := clear (x-z).toNat (by omega) (by omega)
    rw [probe,show x-((x-z).toNat : Int) = z by omega] at same
    exact (Bool.or_eq_false_iff.mp same).1
  · have same := clear (z-x).toNat (by omega) (by omega)
    rw [probe,show x+((z-x).toNat : Int) = z by omega] at same
    exact (Bool.or_eq_false_iff.mp same).2
  · intro h
    simpa only [probe,Bool.or_eq_true] using hit (by omega)

theorem Delay.restrict {row : Line} {x : Int} {n d : Nat} (h : Delay row x n d)
    (t : Nat) (fit : t ≤ n ∨ d < n) : Delay row x t (min d t) := by
  refine ⟨by omega,fun z l r => h.clear z (by omega) (by omega),?_⟩
  intro lt
  rw [Nat.min_eq_left (by omega : d ≤ t)]
  exact h.hit (by omega)

theorem Delay.congr {row : Line} {x : Int} {t d : Nat} (h : Delay row x t d)
    {other : Line} (same : ∀ z : Int, x-t ≤ z → z ≤ x+t → row z = other z) :
    Delay other x t d := by
  have le := h.within
  have localPair (z : Int) (a : x-t < z) (b : z < x+t) : paired other z = paired row z := by
    rw [paired,paired,← same (z-1) (by omega) (by omega),← same z (by omega) (by omega),
      ← same (z+1) (by omega) (by omega)]
  refine ⟨le,?_,?_⟩
  · intro z l r
    rw [localPair z (by omega) (by omega)]
    exact h.clear z l r
  · intro lt
    rw [localPair _ (by omega) (by omega),localPair _ (by omega) (by omega)]
    exact h.hit lt

/-- Reusable at a fixed horizontal position. A missing delay means the
    second line is alternating forever, not "the first period ended". -/
structure Clock where
  initial : Bool
  start : Option Nat

def Clock.value (clock : Clock) (t : Nat) :=
  jump clock.initial t (min t (clock.start.getD t))

def repeatRow {p : Nat} (r : Row p) : Line := fun z => r (residue p z)

private theorem same_pair {p : Nat} (r : Row p) (x y : Int) (same : residue p x = residue p y) :
    paired (repeatRow r) x = paired (repeatRow r) y := by
  have step (z : Int) : residue p (x+z) = residue p (y+z) := by
    rw [← translate_residue,← translate_residue,same]
  simp only [paired,repeatRow,Int.sub_eq_add_neg,step,same]

/-- At most floor(period/2)+1 radius tests settle every future age. -/
def limit (p : Nat) := (p+1)/2+1

def prepare {p : Nat} (r : Row p) (x : Int) : Clock :=
  let d := search (repeatRow r) x 0 (limit p)
  ⟨repeatRow r x,if d < limit p then some d else none⟩

theorem prepare_delay {p : Nat} (r : Row p) (x : Int) (t : Nat) :
    Delay (repeatRow r) x t (min t ((prepare r x).start.getD t)) := by
  let count := limit p
  let d := search (repeatRow r) x 0 count
  have h : Delay (repeatRow r) x count d := search_delay _ _ _
  change Delay _ _ _ (min t ((if d < count then some d else none).getD t))
  split
  · rename_i lt
    change Delay _ _ _ (min t d)
    rw [Nat.min_comm]
    exact h.restrict t (Or.inr lt)
  · rename_i no
    have miss : d = count := by have := h.within; omega
    change Delay _ _ _ (min t t)
    rw [Nat.min_self]
    refine ⟨by omega,?_,fun e => False.elim (by omega)⟩
    intro z _ _
    have l : p+1 ≤ 2*count-1 := by dsimp [count,limit]; omega
    obtain ⟨y,a,b,c⟩ := (mem_intervalResidues p (x-count+1) (2*count-1) (residue p z)).mp
      (intervalResidues_full _ _ _ l _)
    rw [← same_pair r y z c]
    exact h.clear y (by omega) (by omega)
/-- Neither physical row needs to be globally periodic. Only the
    second row *inside* this cone must agree with the supplied word. -/
theorem prepare_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (initial : Config) (origin x : Int) (t : Nat) {p : Nat} (r : Row p)
    (empty : ∀ i j : Int, x-t ≤ i → i ≤ x+t → origin+1-2*t ≤ j → j < origin →
      initial (i,j) = false)
    (solid : ∀ z : Int, x-t ≤ z → z ≤ x+t → initial (z,origin) = true)
    (agrees : ∀ z : Int, x-t ≤ z → z ≤ x+t → repeatRow r z = initial (z,origin+1)) :
    evolve rule t initial (x,origin-t+1) = (prepare r x).value t := by
  have h : Delay (fun z => initial (z,origin+1)) x t (min t ((prepare r x).start.getD t)) :=
    (prepare_delay r x t).congr agrees
  rw [jump_exact rule supported initial origin x t _ empty solid h,Clock.value,
    ← agrees x (by omega) (by omega)]
  rfl

end CVLab.PlanarDimer

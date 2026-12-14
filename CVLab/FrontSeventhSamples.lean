import CVLab.FrontSeventhTail
import CVLab.MiddleRowInterface

namespace CVLab.FrontSeventh.Fiber

open PeriodicColumns
open Tail (Input seed)
open FrontStream (span)

def age (i : Nat) := 78+4*i

/-- Number of completely internal runs. One open and one dark sample follow. -/
def closed (L : Nat) := (L-144)/8

def width (L i : Nat) :=
  if i ≤ closed L then min (L-8) (143+8*i) else 0

theorem width_le (L i : Nat) : width L i ≤ L-8 := by
  unfold width
  split <;> omega

/-- A sample has one run ending at -9, then eight dead cells before the
    cut. The last (dark) control has a zero-length run. -/
def sample (L i : Nat) : Input :=
  [⟨false, L-8-width L i⟩, ⟨true, width L i⟩, ⟨false, 8⟩]

theorem sample_suffix (L i : Nat) : ∃ u : Input, sample L i = u ++ [⟨false,8⟩] :=
  ⟨[⟨false,L-8-width L i⟩,⟨true,width L i⟩],rfl⟩

theorem span_sample (L i : Nat) (wide : 9 ≤ L) :
    FrontStream.span (sample L i) = L := by
  have := width_le L i
  simp only [sample, FrontStream.span, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- The left context is chosen once from L alone. All right contexts
    are blank. In cut-relative coordinates this prior occupies
    [-151-8*closed L, -L-1], possibly the empty interval. -/
def prior (L : Nat) := liveInterval ((L : Int)-151-8*(closed L : Int)) (-1)

def row (L : Nat) (input : Input) :=
  seed (prior L) (fun _ => false) input

private theorem sample_at (L i : Nat) (wide : 9 ≤ L) (x : Int) :
    row L (sample L i) x = true ↔
      (x < -(L : Int) ∧ -151 - 8*(closed L : Int) ≤ x) ∨
      (-(width L i : Int)-8 ≤ x ∧ x ≤ -9) := by
  have w := width_le L i
  simp only [row, sample, seed, FrontPair.join, Tail.advance, List.foldl_cons, List.foldl_nil,
    prior, liveInterval]
  repeat' split
  all_goals simp <;> omega

/-- With the same prior for all samples, the open run continues through
    that prior. Closed runs have a separating dead cell at the left. -/
private theorem geometry (L i : Nat) (wide : 9 ≤ L) (order : i ≤ closed L) :
    let lo : Int := -151 - 8*(i : Int)
    let lit := fun x : Int =>
       (x < -(L : Int) ∧ -151 - 8*(closed L : Int) ≤ x) ∨
       (-(width L i : Int)-8 ≤ x ∧ x ≤ -9)
    (∀ x : Int, lo ≤ x → x ≤ -9 → lit x) ∧ ¬lit (lo-1) ∧ ¬lit (-8) := by
  simp only [width, if_pos order]
  unfold closed at *
  refine ⟨?_,?_,?_⟩
  · intro x l r; omega
  · omega
  · omega

/-- The actual measurement is one cell on the free plane, line seven
    at offset zero. All coordinates below are relative to the cut. -/
def observe (high : Bool) (L : Nat) (input : Input) (t : Nat) : Bool :=
  evolve (planarRule high) t (rowSeed 0 (row L input)) (-(t : Int), -(t : Int)+6)

/-- The entire late trace, not just the separating samples. -/
theorem sample_signal (high : Bool) (L j t : Nat) (wide : 9 ≤ L) (late : 77 ≤ t) :
    observe high L (sample L j) t =
      if j ≤ closed L then SeventhTerminal.pulse high (143+8*j) t else false := by
  unfold observe
  rw [← read_planar]
  by_cases run : j ≤ closed L
  · rw [if_pos run]
    let lo : Int := -151 - 8*(j : Int)
    have facts := geometry L j wide run
    have end' : lo+((143+8*j : Nat) : Int) = -8 := by dsimp [lo]; omega
    have live (x : Int) (l : lo ≤ x) (r : x < lo+((143+8*j : Nat) : Int)) :
        row L (sample L j) x = true :=
      (sample_at L j wide x).mpr (facts.1 x l (by omega))
    have left : row L (sample L j) (lo-1) = false :=
      Bool.eq_false_iff.mpr fun h => facts.2.1 ((sample_at L j wide _).mp h)
    have right : row L (sample L j) (lo+((143+8*j : Nat) : Int)) = false := by
      rw [end']
      exact Bool.eq_false_iff.mpr fun h => facts.2.2 ((sample_at L j wide _).mp h)
    have eq := edge_signal high t late (row L (sample L j)) lo (143+8*j) live left right
    rwa [show lo+((143+8*j : Nat) : Int)+8-t = -(t : Int) by omega] at eq
  · rw [if_neg run]
    apply dark_if_hole high t late _ _ (-9) (by omega) (by omega)
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := (sample_at L j wide _).mp h
    simp only [width, if_neg run] at bad
    omega

/-- An identity matrix and one dark column in the actual free plane.
    The prior is unchanged even for the all-dead input. -/
theorem sample_read (high : Bool) (L i j : Nat) (wide : 9 ≤ L)
    (test : i ≤ closed L) :
    observe high L (sample L j) (age i) = decide (i=j) := by
  rw [sample_signal high L j (age i) wide (by unfold age; omega)]
  split
  · unfold SeventhTerminal.pulse age
    apply Bool.eq_iff_iff.mpr
    cases high <;> simp <;> omega
  · exact (decide_eq_false (by omega)).symm

theorem separate (high : Bool) (L : Nat) (wide : 9 ≤ L)
    (a b : Fin (closed L + 2))
    (same : ∀ i ≤ closed L, observe high L (sample L a.val) (age i) =
      observe high L (sample L b.val) (age i)) : a = b := by
  have ne (u v : Fin (closed L + 2)) (lt : u.val < v.val)
      (eq : observe high L (sample L u.val) (age u.val) =
        observe high L (sample L v.val) (age u.val)) : False := by
    have fit : u.val ≤ closed L := by omega
    rw [sample_read high L u.val u.val wide fit,
      sample_read high L u.val v.val wide fit,
      decide_eq_true rfl, decide_eq_false (Nat.ne_of_lt lt)] at eq
    contradiction
  rcases Nat.lt_trichotomy a.val b.val with lt|eq|gt
  · exact False.elim (ne a b lt (same _ (by omega)))
  · exact Fin.ext eq
  · exact False.elim (ne b a gt (same _ (by omega)).symm)

/-- The certificate needs neither a decoder nor a claim about every input:
    preserving these comparisons on the displayed samples suffices. -/
theorem sample_lower (high : Bool) (L labels : Nat) (wide : 9 ≤ L)
    (save : Input → Fin labels)
    (sep : ∀ a b : Fin (closed L + 2), save (sample L a.val) = save (sample L b.val) →
      ∀ i ≤ closed L, observe high L (sample L a.val) (age i) =
        observe high L (sample L b.val) (age i)) :
    (L-144)/8 + 2 ≤ labels := by
  change closed L + 2 ≤ labels
  apply finCode_card_le (fun i => save (sample L i.val))
  exact fun a b eq => separate high L wide a b (sep a b eq)

/-- The canonical observations are allowed by the full task. -/
theorem trace (high : Bool) (L : Nat) (u v : Input) {k : Nat} {f : Input → Fin k}
    (ok : Tail.Suffices high L f) (a : span (Tail.pad u) = L)
    (b : span (Tail.pad v) = L) (eq : f (Tail.pad u) = f (Tail.pad v)) (i : Nat) :
    observe high L (Tail.pad u) (age i) = observe high L (Tail.pad v) (age i) := by
  have h := ok u v a b eq (prior L) (fun _ => false) (age i) 0 (by unfold age; omega)
  simpa only [Int.natCast_zero,Int.zero_sub,read_planar,observe,row] using h

theorem trace_samples (high : Bool) (L : Nat) (wide : 9 ≤ L)
    {k : Nat} {f : Input → Fin k} (ok : Tail.Suffices high L f)
    (a b : Fin (closed L + 2)) (eq : f (sample L a.val) = f (sample L b.val)) :
    a = b := by
  apply separate high L wide a b
  intro i _
  have la := span_sample L a.val wide
  have lb := span_sample L b.val wide
  obtain ⟨u,hu⟩ := sample_suffix L a.val
  obtain ⟨v,hv⟩ := sample_suffix L b.val
  rw [hu] at la
  rw [hv] at lb
  rw [hu,hv] at eq ⊢
  exact trace high L u v ok la lb eq i

/-- Matching bounds for unknown padded inputs of span L. This includes every
    past and future row, every nonnegative offset and every age at least 77. -/
theorem optimal (high : Bool) (L : Nat) (wide : 9 ≤ L) :
    Tail.Suffices high L (Tail.save L) ∧
      ∀ k (f : Input → Fin k), Tail.Suffices high L f → (L-144)/8 + 2 ≤ k := by
  refine ⟨Tail.sufficient high L,?_⟩
  intro k f ok
  change closed L + 2 ≤ k
  exact finCode_card_le (fun a => f (sample L a.val)) (trace_samples high L wide ok)

private theorem onto {n : Nat} (f : Fin n → Fin n)
    (inj : ∀ i j, f i = f j → i = j) (y : Fin n) : ∃ i, f i = y := by
  apply Classical.byContradiction
  intro miss
  have bad : n+1 ≤ n := by
    apply finCode_card_le (Fin.cases (motive := fun _ => Fin n) y f)
    intro i j
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp only [Fin.cases_zero,Fin.cases_succ]
    · exact id
    · exact fun h => False.elim (miss ⟨_,h.symm⟩)
    · exact fun h => False.elim (miss ⟨_,h⟩)
    · exact fun h => congrArg Fin.succ (inj _ _ h)
  omega

/-- The N+1 nonadaptive measurements form a complete test suite, not just
    witnesses on a specially chosen family. Matching them for one rule
    suffices for every allowed observation, even under the other rule. -/
theorem trace_iff (high : Bool) (L : Nat) (wide : 9 ≤ L) (u v : Input)
    (lu : span (Tail.pad u) = L) (lv : span (Tail.pad v) = L) :
    (∀ i ≤ closed L, observe high L (Tail.pad u) (age i) =
        observe high L (Tail.pad v) (age i)) ↔
      Tail.save L (Tail.pad u) = Tail.save L (Tail.pad v) := by
  have ok := Tail.sufficient high L
  constructor
  · intro h
    let f := fun j : Fin (closed L + 2) => Tail.save L (sample L j.val)
    have cover (z) := onto f (trace_samples high L wide ok) z
    have readback (p : Input) (len : span (Tail.pad p) = L)
        (a : Fin (closed L + 2)) (eq : f a = Tail.save L (Tail.pad p)) (i : Nat) :
        observe high L (sample L a.val) (age i) = observe high L (Tail.pad p) (age i) := by
      have la := span_sample L a.val wide
      unfold f at eq
      obtain ⟨w,hw⟩ := sample_suffix L a.val
      rw [hw] at la eq ⊢
      exact trace high L w p ok la len eq i
    obtain ⟨a,ha⟩ := cover (Tail.save L (Tail.pad u))
    obtain ⟨b,hb⟩ := cover (Tail.save L (Tail.pad v))
    have e := separate high L wide a b fun i fit =>
      (readback u lu a ha i).trans ((h i fit).trans (readback v lv b hb i).symm)
    exact ha.symm.trans ((congrArg f e).trans hb)
  · exact fun h i _ => trace high L u v ok lu lv h i

end CVLab.FrontSeventh.Fiber

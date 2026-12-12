import CVLab.FrontSixthResetIndex
import CVLab.FrontSixthResetDark
import CVLab.FrontSixthResetTable

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset

open FrontFifth.History (phaseOf baseAge)
open FrontFifth.History.ShortTail (Profile output)

/-- The suffix count is handled separately. A visible signal has a last
    four-age window, the elapsed length and a normalized seed length. -/
abbrev Stamp := Option (Fin 7 × Nat × Nat)

def stamp (h : Fin 7) (m : Nat) : Stamp := (index h m).map fun p => (h,p)

def shift (b : Nat) (s : Stamp) : Stamp :=
  s.bind fun p => if b ≤ p.2.1 then some (p.1,p.2.1-b,p.2.2) else none

def column (s : Stamp) (rule : Bool) (r : Fin 4) :=
  match s with
  | none => signal 0 15 rule r
  | some (h,i,a) => window h (8*i+a) rule r

theorem stamp_shift (h : Fin 7) (m b : Nat) : stamp h (m-8*b) = shift b (stamp h m) := by
  rw [stamp,index_shift,shift,stamp]
  cases index h m with
  | none => rfl
  | some p => by_cases lt : b ≤ p.1 <;> simp [lt]

theorem column_exact (h : Fin 7) (m : Nat) (rule : Bool) (r : Fin 4) :
    window h m rule r = column (stamp h m) rule r := by
  unfold stamp
  cases hit : index h m with
  | none => exact inactive h m (index_none.mp hit) rule r
  | some p =>
    obtain ⟨i,a⟩ := p
    obtain ⟨_,len,eq,_,_,_⟩ := index_at hit
    change window h m rule r = window h (8*i+a) rule r
    by_cases first : i = 0
    · have on : live h m := by
        apply Classical.byContradiction
        intro off
        rw [index_none.mpr off] at hit
        contradiction
      have same : m = start h m := by omega
      exact (congrArg (fun n => window h n rule r) same).trans
        ((merged h m on rule r).trans (congrArg (fun n => window h n rule r) (by omega)))
    · have bound := r.isLt
      rw [window,window,show 119+2*r.val-m = 119+2*r.val-(8*i+a) by
        unfold norm at eq
        split at eq <;> omega]

private theorem last_window (hit : index h m = some (i,a)) (rule : Bool) (r : Fin 4) :
    window h (m-8*i) rule r = window h a rule r := by
  rw [column_exact,stamp_shift,stamp,hit]
  simp only [shift,Option.map,Option.bind,if_pos (Nat.le_refl i),Nat.sub_self,column,
    Nat.mul_zero,Nat.zero_add]

private theorem dark_after (hit : index h m = some (i,a)) (lt : i < b)
    (rule : Bool) (r : Fin 4) : window h (m-8*b) rule r = signal 0 15 rule r := by
  rw [column_exact,stamp_shift,stamp,hit]
  simp only [shift,Option.map,Option.bind,if_neg (Nat.not_le_of_gt lt)]
  rfl

private theorem dark_all (hit : index h m = none) (b : Nat) (rule : Bool) (r : Fin 4) :
    window h (m-8*b) rule r = signal 0 15 rule r := by
  rw [column_exact,stamp_shift,stamp,hit]
  rfl

def peak (h : Fin 7) (m : Nat) := ((index h m).getD (0,0)).1

def batch (h j : Fin 7) (m n : Nat) := max (peak h m) (peak j n)

def measurement (h : Fin 7) (m b : Nat) := sample (window h (m-8*b))

/-- A finite measurement can be substituted once it separates the 36
    normalized last windows from one another and from the dark window. -/
structure Detector where
  read : (Bool → Fin 4 → Vector Response 7) → Nat
  dark : read (signal 0 15) = 0
  lit : ∀ h a, allowed h a → read (window h a) ≠ 0
  sep : ∀ h j a b, allowed h a → allowed j b →
    read (window h a) = read (window j b) → h = j ∧ a = b

namespace Detector

variable (test : Detector)

def measure (h : Fin 7) (m b : Nat) := test.read (window h (m-8*b))

theorem measured_last (hit : index h m = some (i,a)) :
    test.measure h m i = test.read (window h a) :=
  congrArg test.read (funext fun rule => funext (last_window hit rule))

theorem measured_dark (hit : index h m = none) (b : Nat) :
    test.measure h m b = 0 :=
  (congrArg test.read (funext fun rule => funext (dark_all hit b rule))).trans test.dark

theorem measured_past (hit : index h m = some (i,a)) (lt : i < b) :
    test.measure h m b = 0 :=
  (congrArg test.read (funext fun rule => funext (dark_after hit lt rule))).trans test.dark

theorem exact (h j : Fin 7) (m n : Nat)
    (same : test.measure h m (batch h j m n) = test.measure j n (batch h j m n)) :
    stamp h m = stamp j n := by
  unfold stamp
  unfold batch peak at same
  cases left : index h m with
  | none =>
    cases right : index j n with
    | none => rfl
    | some p =>
      obtain ⟨i,a⟩ := p
      simp only [left,right,Option.getD,Nat.max_eq_right (Nat.zero_le i),
        test.measured_dark left,test.measured_last right] at same
      exact False.elim (test.lit j a (index_at right).1 same.symm)
  | some p =>
    obtain ⟨i,a⟩ := p
    cases right : index j n with
    | none =>
      simp only [left,right,Option.getD,Nat.max_eq_left (Nat.zero_le i),
        test.measured_dark right,test.measured_last left] at same
      exact False.elim (test.lit h a (index_at left).1 same)
    | some p =>
      obtain ⟨k,d⟩ := p
      simp only [left,right,Option.getD] at same
      by_cases eq : i = k
      · subst k
        rw [Nat.max_self,test.measured_last left,test.measured_last right] at same
        obtain ⟨rfl,rfl⟩ := test.sep h j a d (index_at left).1 (index_at right).1 same
        rfl
      exfalso
      by_cases lt : k < i
      · rw [Nat.max_eq_left (by omega),test.measured_last left,test.measured_past right lt] at same
        exact test.lit h a (index_at left).1 same
      · rw [Nat.max_eq_right (by omega),test.measured_last right,test.measured_past left (by omega : i < k)] at same
        exact test.lit j d (index_at right).1 same.symm

end Detector

/-- Choose the later of the two final windows. Only eleven sixth-line
    bits in that window are needed, independent of the physical span. -/
theorem stamp_of_sample (h j : Fin 7) (m n : Nat)
    (same : measurement h m (batch h j m n) = measurement j n (batch h j m n)) :
    stamp h m = stamp j n :=
  Detector.exact ⟨sample,rfl,sample_lit,sample_sep⟩ h j m n same

theorem stamp_iff (h j : Fin 7) (m n : Nat) :
    stamp h m = stamp j n ↔
      ∀ b rule r, window h (m-8*b) rule r = window j (n-8*b) rule r := by
  constructor
  · intro equal b rule r
    rw [column_exact,column_exact,stamp_shift,stamp_shift,equal]
  intro same
  apply stamp_of_sample
  exact congrArg sample (funext fun rule => funext (same _ rule))

def trace (m : Nat) (s : Profile) (rule : Bool) (t : Nat) : Signature :=
  key rule (baseAge (phaseOf t)) (output s (2*t-1-m))

theorem trace_window (m : Nat) (s : Profile) (rule : Bool) (b : Nat) (r : Fin 4) :
    (trace m s rule (60+4*b+r.val)).2 = window s.1 (m-8*b) rule r := by
  have phase : phaseOf (60+4*b+r.val) = r := by
    apply Fin.ext
    change (60+4*b+r.val-28)%4 = r.val
    omega
  rw [trace,phase,profile_signal rule r _ s ⟨s.1,0⟩ rfl]
  unfold window signal
  rw [output_cap ⟨s.1,0⟩ _ (119+2*r.val-(m-8*b)) (by omega)]

/-- Only this normalized stamp and the exact suffix count remain observable
    when both the age and the rule can be chosen after encoding. -/
theorem trace_iff (m n : Nat) (s u : Profile) :
    (∀ rule t, 60 ≤ t → trace m s rule t = trace n u rule t) ↔
    s.2.val = u.2.val ∧ stamp s.1 m = stamp u.1 n := by
  rw [stamp_iff]
  constructor
  · intro same
    refine ⟨congrArg (fun sig : Signature => sig.1.val) (same false 60 (by decide)),?_⟩
    intro b rule r
    rw [← trace_window m s,← trace_window n u,same _ _ (by omega)]
  · rintro ⟨k,signals⟩ rule t late
    refine Prod.ext (Fin.ext k) ?_
    let r : Fin 4 := ⟨(t-60)%4,by omega⟩
    let b := (t-60)/4
    rw [show t = 60+4*b+r.val by dsimp [b,r]; omega,trace_window,trace_window]
    exact signals b rule r

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset

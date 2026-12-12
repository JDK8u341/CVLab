import CVLab.FrontSixthRelativeRuns
import CVLab.FrontSixthRelativeTip
import CVLab.FrontSixthDenseAlgebra

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative

/-- Equality of all observations made relative to the respective cuts.
    No assertion about displacement is made here. -/
def Equiv (a b : Word) := Same a.width a.form b.width b.form

theorem Equiv.refl (a : Word) : Equiv a a := fun _ _ _ => rfl

theorem Equiv.symm (e : Equiv a b) : Equiv b a := Same.symm e

theorem Equiv.trans (e : Equiv a b) (d : Equiv b c) : Equiv a c :=
  fun q late code => (e q late code).trans (d q late code)

theorem Equiv.apply (e : Equiv a b) (q : BlockProgram rule t) (late : 60 ≤ t)
    (code : CompactCode rule t) : a.apply q late code = b.apply q late code := e q late code

theorem Equiv.eqv (e : Equiv a b) (len : a.width = b.width) : a.Eqv b := ⟨len,e.apply⟩

theorem of_eqv (e : a.Eqv b) : Equiv a b := fun q late c => e.2 q late c

theorem physical (a b : Word) :
    Equiv a b ↔ ∀ rule t, 60 ≤ t → ∀ past future j,
      read rule t a.replay past future j = read rule t b.replay past future j := by
  constructor
  · intro same rule t late past future j
    let q := BlockProgram.prepare (t := t) (Compiled.prepare rule (FrontFifth.History.phaseOf t))
    rw [← a.decode_replay q late,← b.decode_replay q late,Word.decode,Word.decode,same.apply]
  · intro obs rule t q late code
    let dir := Directory.prepare q late
    have eq := (dir.encode_eq_iff a.replay b.replay).mpr (obs rule t late)
    change a.apply q late code = b.apply q late code
    rw [← a.apply_replay,← b.apply_replay,← dir.encode_exact,← dir.encode_exact,eq]

theorem inputs (a b : Input) :
    Equiv (encode a) (encode b) ↔ ∀ rule t, 60 ≤ t → ∀ past future j,
      read rule t a past future j = read rule t b past future j := by
  rw [physical]
  have rep (x : Input) (rule : Bool) (t : Nat) (late : 60 ≤ t) (past future : Int → Bool) (j : Nat) :
      read rule t (encode x).replay past future j = read rule t x past future j := by
    let q := BlockProgram.prepare (t := t) (Compiled.prepare rule (FrontFifth.History.phaseOf t))
    rw [← (encode x).decode_replay q late,decode_encode]
  constructor
  · intro same rule t late past future j
    rw [← rep a rule t late,← rep b rule t late,same rule t late]
  · intro same rule t late past future j
    rw [rep a rule t late,rep b rule t late,same rule t late]

theorem Equiv.append (e : Equiv a b) (d : Equiv c f) :
    Equiv (a.append c) (b.append f) := by
  intro rule t q late code
  change (a.append c).apply q late code = (b.append f).apply q late code
  rw [Word.apply_append,Word.apply_append,e.apply,d.apply]

theorem Equiv.power (e : Equiv a b) (n : Nat) : Equiv (a.power n) (b.power n) := by
  intro rule t q late code
  change (a.power n).apply q late code = (b.power n).apply q late code
  rw [Word.apply_power,Word.apply_power]
  induction n generalizing code with
  | zero => rfl
  | succ n ih =>
    rw [copies,copies,q.advance_append,q.advance_append,a.apply_replay,b.apply_replay,e.apply,ih]

theorem Equiv.window (e : Equiv a b) (q : BlockProgram rule t) (late : 60 ≤ t)
    (code : CompactCode rule t) (bits : List Bool) :
    a.window q late code bits = b.window q late code bits := by
  rw [Word.window,Word.window,e.apply]

/-- A direct, layout-independent classifier. In particular a constant
    terminal run must not be identified with a full live shift. -/
inductive Key where
  | shift (length : Nat)
  | suffix (length : Nat)
  | tip (leading : Nat) (h k : Nat)
  | reset (k : Nat) (tag : Reset.Stamp)
  deriving DecidableEq, Repr

def keyAt (w : Nat) : Form → Key
  | .run n => if n = w then .shift n else .suffix n
  | .tip m s => .tip m s.1.val s.2.val
  | .reset m s => .reset s.2.val (Reset.stamp s.1 m)

private theorem key_tip (ok : (Form.tip m s).Valid w) (valid : (Form.tip n u).Valid v)
    (same : Same w (.tip m s) v (.tip n u)) : m = n ∧ s = u := by
  obtain rfl := tip_width ok valid same
  have eq := tip_eq ok valid (same (rule := false) (t := probeAge w))
  subst u
  simp only [Form.Valid] at ok valid
  exact ⟨by omega,rfl⟩

private theorem key_reset (w v m n : Nat) (s u : FrontFifth.History.ShortTail.Profile) :
    Same w (.reset m s) v (.reset n u) ↔
      s.2.val = u.2.val ∧ Reset.stamp s.1 m = Reset.stamp u.1 n := by
  rw [← Reset.trace_iff]
  constructor
  · intro same rule t late
    exact (Dense.reset_at (width := w) late).mp (same (rule := rule) (t := t))
  · intro eq rule t q late code
    exact (Dense.reset_at (width := w) late).mpr (eq rule t late) q late code

theorem key_iff (ok : Form.Valid w f) (valid : Form.Valid v g) :
    keyAt w f = keyAt v g ↔ Same w f v g := by
  cases f <;> cases g
  · rename_i m n
    constructor
    · intro eq rule t q late code
      simp only [keyAt] at eq
      by_cases l : m = w <;> by_cases r : n = v <;> simp [l,r] at eq
      · subst m n
        subst v
        rfl
      · subst n
        simp only [Form.effect,if_neg l,if_neg r]
    · intro same
      obtain ⟨rfl,iff⟩ := same.run ok valid
      simp only [keyAt,iff]
  · exact iff_of_false (by simp only [keyAt]; split <;> simp) (fun s => s.run_tip ok valid)
  · exact iff_of_false (by simp only [keyAt]; split <;> simp) (fun s => s.run_reset ok valid)
  · exact iff_of_false (by simp only [keyAt]; split <;> simp) (fun s => Same.run_tip (Same.symm s) valid ok)
  · rename_i m s n u
    constructor
    · intro eq
      simp only [keyAt,Key.tip.injEq] at eq
      obtain ⟨rfl,elapsed,k⟩ := eq
      obtain ⟨h,i⟩ := s
      obtain ⟨j,l⟩ := u
      change h.val = j.val at elapsed
      obtain rfl := Fin.ext elapsed
      change i.val = l.val at k
      obtain rfl := Fin.ext k
      exact fun _ _ _ => rfl
    · intro same
      obtain ⟨rfl,rfl⟩ := key_tip ok valid same
      rfl
  · exact iff_of_false (by simp [keyAt]) (fun s => s.tip_reset ok valid)
  · exact iff_of_false (by simp only [keyAt]; split <;> simp) (fun s => Same.run_reset (Same.symm s) valid ok)
  · exact iff_of_false (by simp [keyAt]) (fun s => Same.tip_reset (Same.symm s) valid ok)
  · rw [key_reset,keyAt,keyAt,Key.reset.injEq]

def name (a : Word) := keyAt a.width a.form

theorem name_eq (a b : Word) : name a = name b ↔ Equiv a b := key_iff a.valid b.valid

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative

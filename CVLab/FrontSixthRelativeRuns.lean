import CVLab.FrontSixthTipClass

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative

open FrontFifth.History (phaseOf baseAge)
open FrontFifth.History.ShortTail (output)
open FrontFifth.History.Segment (bitBlocks)

/-- Compare actions at each word's own cut. The two physical widths
    need not agree. Both sides see the same incoming history. -/
def Same (w : Nat) (f : Form) (v : Nat) (g : Form) : Prop :=
  ∀ {rule t} (q : BlockProgram rule t) (late : 60 ≤ t) code,
    f.effect q late w code = g.effect q late v code

theorem Same.symm (same : Same w f v g) : Same v g w f :=
  fun q late code => (same q late code).symm

/-- The empty incoming history recovers the exact terminal live count
    at any age above both saturation thresholds. -/
theorem Same.last (same : Same w f v g) (ok : f.Valid w) (valid : g.Valid v) :
    f.last = g.last := by
  let t := 60+f.last+g.last
  let q := BlockProgram.prepare (t := t) (Compiled.prepare false (phaseOf t))
  have late : 60 ≤ t := by unfold t; omega
  have eq := funext (same q late)
  rw [← funext (Form.replay_effect q late f ok),← funext (Form.replay_effect q late g valid)] at eq
  have lengths := congrArg (q.liveLength late) eq
  rw [liveLength_advance,liveLength_advance,Form.replay_last,Form.replay_last] at lengths
  unfold t at lengths
  omega

/-- Below saturation a full run is neither a constant action nor a
    mixed segment. This includes an empty word and runs shorter than seven. -/
private theorem full_only (same : Same w (.run m) v g) (full : m = w) :
    g = .run v := by
  let t := 60+m
  let q := BlockProgram.prepare (t := t) (Compiled.prepare false (phaseOf t))
  have late : 60 ≤ t := by unfold t; omega
  let len : Fin (2*t) := ⟨m,by unfold t; omega⟩
  have sep := q.allLive_separated late
  have eq (c : CompactCode false t) : q.appendBlock late c true m = g.effect q late v c := by
    simpa only [Form.effect,if_pos full] using same q late c
  cases g with
  | run n =>
    by_cases whole : n = v
    · rw [whole]
    · simp only [Form.effect,if_neg whole] at eq
      exact False.elim (sep.2.1 len _ eq)
  | tip n s => exact False.elim (sep.2.2 len n (bitBlocks s.bits) eq)
  | reset n s =>
    exact False.elim (sep.2.1 len (.inr (q.catalog.index (output s (2*t-1-n)))) eq)

theorem Same.run (same : Same w (.run m) v (.run n)) (ok : (Form.run m).Valid w)
    (valid : (Form.run n).Valid v) : m = n ∧ (m = w ↔ n = v) :=
  ⟨same.last ok valid,fun h => Form.run.inj (full_only same h),
    fun h => Form.run.inj (full_only same.symm h)⟩

theorem Same.run_tip (same : Same w (.run m) v (.tip n s)) (ok : (Form.run m).Valid w)
    (valid : (Form.tip n s).Valid v) : False := by
  have eq : m = s.2.val := same.last ok valid
  have := s.1.isLt
  have := s.2.isLt
  unfold Form.Valid at ok
  cases full_only same (by omega)

theorem Same.run_reset (same : Same w (.run m) v (.reset n s)) (ok : (Form.run m).Valid w)
    (valid : (Form.reset n s).Valid v) : False := by
  have eq : m = s.2.val := same.last ok valid
  have := s.1.isLt
  have := s.2.isLt
  unfold Form.Valid at ok
  cases full_only same (by omega)

/-- Use the larger width to choose a single Life age. The two incoming
    histories are measured relative to the tip; every reset is already
    dark in both histories. -/
theorem Same.tip_reset (same : Same w (.tip m s) v (.reset n u)) (ok : (Form.tip m s).Valid w)
    (valid : (Form.reset n u).Valid v) : False := by
  let t := probeAge (max w v)
  let q := BlockProgram.prepare (t := t) (Compiled.prepare false (phaseOf t))
  obtain ⟨late,large⟩ := probeAge_large (max w v)
  have pos : 0 < w := by unfold Form.Valid at ok; omega
  have left : w+20 ≤ 2*t := by unfold t; omega
  have right : v+20 ≤ 2*t := by unfold t; omega
  have phase : phaseOf t = 2 := probeAge_phase _
  have hit (d : Nat) (small : d ≤ 6) : tipKey s d = key false (baseAge 2) (output u 15) := by
    have eq := same q late (probeCode w t d left pos small)
    rw [probe_tip q late ok,probe_reset q late valid right] at eq
    have keys := congrArg q.catalog.entry (Sum.inr.inj eq)
    rw [q.catalog.entry_index,q.catalog.entry_index,phase] at keys
    exact keys
  exact tipKey_not_blank s u (hit 0 (by decide)) (hit 6 (by decide))

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative

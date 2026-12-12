import CVLab.FrontSixthTipBits
import CVLab.FrontSixthAllAges

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

open FrontFifth.History (phaseOf baseAge SegmentForm)
open FrontFifth.History.ShortTail (Profile output)

/-- The exact action at one age under one rule. -/
def EqualAt (width : Nat) (f g : Form) (rule : Bool) (t : Nat) : Prop :=
  ∀ (q : BlockProgram rule t) (late : 60 ≤ t) (code : CompactCode rule t),
    f.effect q late width code = g.effect q late width code

theorem EqualAt.symm (eq : EqualAt width f g rule t) : EqualAt width g f rule t :=
  fun q late c => (eq q late c).symm

def probeAge (width : Nat) := 62+4*(width/8)

theorem probeAge_phase (width : Nat) : phaseOf (probeAge width) = 2 := by
  apply Fin.ext
  change (62+4*(width/8)-28)%4 = 2
  omega

theorem probeAge_large (width : Nat) : 60 ≤ probeAge width ∧ width+20 ≤ 2*probeAge width := by
  unfold probeAge
  omega

private theorem length_read (q : BlockProgram rule t) (late : 60 ≤ t) (f : Form)
    (ok : f.Valid width) (room : width ≤ 2*t) :
    q.liveLength late (f.effect q late width) = f.last := by
  have agree := funext (Form.replay_effect q late f ok)
  have bound := finalLive_le (f.replay width)
  rw [Form.replay_span f ok,Form.replay_last] at bound
  rw [← agree,liveLength_advance,Form.replay_last,Nat.min_eq_right (by omega)]

theorem EqualAt.last (ok : f.Valid width) (valid : g.Valid width)
    (eq : EqualAt width f g false (probeAge width)) : f.last = g.last := by
  let t := probeAge width
  let q := BlockProgram.prepare (t := t) (Compiled.prepare false (phaseOf t))
  obtain ⟨late,big⟩ := probeAge_large width
  have room : width ≤ 2*t := by unfold t; omega
  rw [← length_read q late f ok room,← length_read q late g valid room,funext (eq q late)]

/-- The long history ends with 2t-L-d live cells. At a tip, the
    leading run joins it and exposes exactly offset h+d. -/
def probeCode (width t d : Nat) (room : width+20 ≤ 2*t) (pos : 0 < width)
    (small : d ≤ 6) : CompactCode false t :=
  .inl ⟨2*t-8+1-width-d,by omega⟩

theorem probe_tip (q : BlockProgram false t) (late : 60 ≤ t)
    (ok : (Form.tip m s).Valid width) (room : width+20 ≤ 2*t) (d : Nat) (small : d ≤ 6) :
    (Form.tip m s).effect q late width (probeCode width t d room (by unfold Form.Valid at ok; omega) small) =
      .inr (q.catalog.index (output s (s.1.val+d))) := by
  let i : Fin (2*t-6) := ⟨2*t-8+1-width-d,by unfold Form.Valid at ok; omega⟩
  have short : s.bits.length ≤ 6 := by rw [s.bits_length]; exact Nat.le_of_lt_succ s.1.isLt
  have act := six_mixed_long_phase q late m s.bits short i
  rw [s.realized,show SegmentForm.center t m - i.val = s.1.val+d by
    dsimp only [i,SegmentForm.center]
    unfold Form.Valid at ok
    omega] at act
  exact act

theorem probe_reset (q : BlockProgram false t) (late : 60 ≤ t)
    (ok : (Form.reset m s).Valid width) (room : width+20 ≤ 2*t) (code : CompactCode false t) :
    (Form.reset m s).effect q late width code = .inr (q.catalog.index (output s 15)) := by
  unfold Form.Valid at ok
  rw [Form.effect,output_cap s _ 15 (by omega)]

theorem tip_eq (ok : (Form.tip m s).Valid width) (valid : (Form.tip n u).Valid width)
    (eq : EqualAt width (.tip m s) (.tip n u) false (probeAge width)) : s = u := by
  let q := BlockProgram.prepare (t := probeAge width) (Compiled.prepare false (phaseOf (probeAge width)))
  obtain ⟨late,room⟩ := probeAge_large width
  have pos : 0 < width := by unfold Form.Valid at ok; omega
  have same := eq q late (probeCode width _ 0 room pos (by decide))
  rw [probe_tip q late ok,probe_tip q late valid] at same
  have keys := congrArg q.catalog.entry (Sum.inr.inj same)
  rw [q.catalog.entry_index,q.catalog.entry_index,probeAge_phase] at keys
  exact tipKey_inj s u keys

theorem tip_ne_reset (ok : (Form.tip m s).Valid width) (valid : (Form.reset n u).Valid width) :
    ¬ EqualAt width (.tip m s) (.reset n u) false (probeAge width) := by
  intro eq
  let q := BlockProgram.prepare (t := probeAge width) (Compiled.prepare false (phaseOf (probeAge width)))
  obtain ⟨late,room⟩ := probeAge_large width
  have pos : 0 < width := by unfold Form.Valid at ok; omega
  have hit (d : Nat) (small : d ≤ 6) : tipKey s d = key false (baseAge 2) (output u 15) := by
    have same := eq q late (probeCode width _ d room pos small)
    rw [probe_tip q late ok,probe_reset q late valid room] at same
    have keys := congrArg q.catalog.entry (Sum.inr.inj same)
    rw [q.catalog.entry_index,q.catalog.entry_index,probeAge_phase] at keys
    exact keys
  exact tipKey_not_blank s u (hit 0 (by decide)) (hit 6 (by decide))

/-- For a common physical future the two histories actually produce
    the five verified bits at the stated Life age. -/
theorem probe_physical (q : BlockProgram false (probeAge width))
    (ok : (Form.tip m s).Valid width) (future : Int → Bool) :
    let late := (probeAge_large width).1
    let response := fun d (small : d ≤ 6) =>
      (Form.tip m s).effect q late width (probeCode width _ d (probeAge_large width).2
        (by unfold Form.Valid at ok; omega) small)
    tipBits q late future (response 0 (by decide)) (response 6 (by decide)) = tipPattern s.1 := by
  dsimp only
  rw [probe_tip q _ ok,probe_tip q _ ok]
  exact tipBits_tip q _ (probeAge_phase width) future s

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

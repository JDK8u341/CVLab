import CVLab.FrontSixthAgeTests
import CVLab.FrontSixthThreeBits

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Blind

open FrontFifth.History (phaseOf baseAge)
open FrontFifth.History.ShortTail (Profile output)

private def shape : Profile := ⟨6,0⟩

private def make (width m : Nat) (room : m+8 ≤ width) : Word :=
  let f := Form.reset m shape
  have ok : f.Valid width := by change 7 ≤ m+1+6 ∧ m+1+6 < width; omega
  ⟨width,⟨number f,number_bound _ ok⟩,by rw [unpack_number _ ok]; exact ok⟩

private theorem make_form (room : m+8 ≤ width) :
    (make width m room).form = .reset m shape :=
  unpack_number (width := width) (.reset m shape) (by change 7 ≤ m+1+6 ∧ m+1+6 < width; omega)

def dead (width : Nat) (room : 8 ≤ width) : Word := make width 0 room

def pulse (b width : Nat) (room : 8*b+119 ≤ width) : Word :=
  make width (8*b+111) (by omega)

/-- The only five rule-age combinations that can distinguish this
    pulse from the common dark word. -/
def hit (b : Nat) (rule : Bool) (t : Nat) : Prop :=
  t = 61+4*b ∨ t = 62+4*b ∨ (t = 63+4*b ∧ rule = false)

private def replay (d : Nat) (rule : Bool) (r : Fin 4) : Vector Response 7 :=
  (packedKey r (replayWidth rule r) (output shape d)).2

private theorem replay_exact (d : Nat) (rule : Bool) (r : Fin 4) :
    replay d rule r = Reset.signal 6 d rule r :=
  congrArg Prod.snd (packedKey_exact rule r _ (fun _ => rfl) _)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table (rule : Bool) (r : Fin 4) :
    let x := Reset.signal 6 15 rule r
    let y := Reset.window 6 111 rule r
    if r.val = 1 ∨ r.val = 2 ∨ (r.val = 3 ∧ rule = false) then
      x[0] ≠ y[0]
    else (x == y) = true := by
  simp only [Reset.window,← replay_exact]
  revert rule r
  decide +kernel

private theorem early (m : Nat) (large : 119 ≤ m) (rule : Bool) (r : Fin 4) :
    Reset.window 6 m rule r = Reset.signal 6 15 rule r := by
  have := r.isLt
  have small : 119+2*r.val-m ≤ 6 := by omega
  have eq : output shape (119+2*r.val-m) = output shape 0 := by
    have zero : 119+2*r.val-m-shape.1.val = 0 := by change 119+2*r.val-m-6 = 0; omega
    simp only [output,dif_pos (by omega : 119+2*r.val-m < 15),dif_pos (by decide : 0 < 15),
      zero,Nat.zero_sub]
  rw [← Reset.inactive 6 125 (by decide)]
  unfold Reset.window
  rw [show 119+2*r.val-125 = 0 by omega]
  exact congrArg (fun c => (key rule (baseAge r) c).2) eq

private theorem window (b i : Nat) (rule : Bool) (r : Fin 4) :
    let x := Reset.signal 6 15 rule r
    let y := Reset.window 6 (8*b+111-8*i) rule r
    (hit b rule (60+4*i+r.val) → x[0] ≠ y[0]) ∧
    (¬ hit b rule (60+4*i+r.val) → x = y) := by
  dsimp only
  have := r.isLt
  by_cases peak : i = b
  · subst i
    rw [show 8*b+111-8*b = 111 by omega]
    have check := table rule r
    dsimp only at check
    rw [hit,show (60+4*b+r.val = 61+4*b) ↔ (r.val = 1) by omega,
      show (60+4*b+r.val = 62+4*b) ↔ (r.val = 2) by omega,
      show (60+4*b+r.val = 63+4*b) ↔ (r.val = 3) by omega]
    split at check
    · rename_i lit
      exact ⟨fun _ => check,fun h => False.elim (h lit)⟩
    · rename_i off
      exact ⟨fun h => False.elim (off h),fun _ => beq_iff_eq.mp check⟩
  refine ⟨fun h => False.elim (by unfold hit at h; omega),fun _ => Eq.symm ?_⟩
  by_cases older : i < b
  · exact early _ (by omega) _ _
  · apply Reset.inactive
    intro live
    have enough : 111 ≤ 8*b+111-8*i := live.1
    omega

private theorem trace (b : Nat) (rule : Bool) (t : Nat) (late : 60 ≤ t) :
    let x := Reset.trace 0 shape rule t
    let y := Reset.trace (8*b+111) shape rule t
    (hit b rule t → x.2[0] ≠ y.2[0]) ∧ (¬ hit b rule t → x = y) := by
  let r : Fin 4 := ⟨(t-60)%4,by omega⟩
  let i := (t-60)/4
  have time : t = 60+4*i+r.val := by dsimp only [i,r]; omega
  rw [time]
  have both := window b i rule r
  dsimp only at both ⊢
  refine ⟨?_,fun miss => Prod.ext rfl ?_⟩
  all_goals
    rw [Reset.trace_window,Reset.trace_window,Nat.zero_sub,Reset.inactive _ 0 (by decide)]
  · exact both.1
  · exact both.2 miss

/-- Even querying the entire action will not reveal the pulse away
    from its five rule-age combinations. -/
theorem blind_of_miss (b width : Nat) (room : 8*b+119 ≤ width)
    (q : BlockProgram rule t) (late : 60 ≤ t) (miss : ¬ hit b rule t)
    (past future : Int → Bool) (offset : Nat) :
    (dead width (by omega)).decode q late past future offset =
      (pulse b width room).decode q late past future offset := by
  have eq := (Dense.reset_at (width := width) late).mpr ((trace b rule t late).2 miss)
  rw [Word.decode,Word.decode,Word.apply,Word.apply,dead,pulse,make_form,make_form]
  exact congrArg (fun c => q.catalog.decode late c future offset) (eq q late _)

theorem blind (b width : Nat) (room : 8*b+119 ≤ width)
    (q : BlockProgram rule t) (late : 60 ≤ t) (miss : (t-60)/4 ≠ b)
    (past future : Int → Bool) (offset : Nat) :
    (dead width (by omega)).decode q late past future offset =
      (pulse b width room).decode q late past future offset :=
  blind_of_miss b width room q late (by unfold hit; omega) past future offset

/-- At every hit even the single six-line reading at the cut suffices,
    for any externally supplied past and future. -/
theorem visible (b width : Nat) (room : 8*b+119 ≤ width)
    (q : BlockProgram rule t) (late : 60 ≤ t) (lit : hit b rule t)
    (past future : Int → Bool) :
    (dead width (by omega)).decode q late past future 0 ≠
      (pulse b width room).decode q late past future 0 := by
  rw [Word.decode,Word.decode,Word.apply,Word.apply,dead,pulse,make_form,make_form,
    Form.effect,Form.effect]
  exact fun eq => (trace b rule t late).1 lit
    ((key_read q late _ future 0).symm.trans (eq.trans (key_read q late _ future 0)))

private theorem cut_shape (m : Nat) (room : m+8 ≤ width) (b : Nat)
    (q : BlockProgram false (61+4*b)) (late : 60 ≤ 61+4*b) (past future : Int → Bool) :
    ((make width m room).decode q late past future 0).2 =
      (Reset.window 6 (m-8*b) false 1)[0].2 := by
  rw [Word.decode,Word.apply,make_form,Form.effect]
  have k := key_read q late (output shape (2*(61+4*b)-1-m)) future 0
  change q.catalog.decode late _ future 0 = _ at k
  rw [k]
  have time : 61+4*b = 60+4*b+(1 : Fin 4).val := by change 61+4*b = 60+4*b+1; omega
  have w := Reset.trace_window m shape false b 1
  rw [← time] at w
  exact congrArg (fun v : Vector Response 7 => v[0].2) w

theorem dead_bit (ok : 8 ≤ width) (b : Nat) (q : BlockProgram false (61+4*b))
    (late : 60 ≤ 61+4*b) (past future : Int → Bool) :
    ((dead width ok).decode q late past future 0).2 = false := by
  rw [dead,cut_shape,Nat.zero_sub,Reset.inactive 6 0 (by decide)]
  rfl

theorem pulse_bit (room : 8*b+119 ≤ width) (q : BlockProgram false (61+4*b))
    (late : 60 ≤ 61+4*b) (past future : Int → Bool) :
    ((pulse b width room).decode q late past future 0).2 = true := by
  rw [pulse,cut_shape,show 8*b+111-8*b = 111 by omega]
  have val := Reset.bit3_eq (Reset.window 6 111) 0
  rw [Reset.measured3 6 111 (by decide)] at val
  exact val.symm.trans (by decide)

theorem distinct (b width : Nat) (room : 8*b+119 ≤ width) :
    ¬ (dead width (by omega)).Eqv (pulse b width room) := by
  intro same
  let q := BlockProgram.prepare (t := 61+4*b) (Compiled.prepare false (phaseOf (61+4*b)))
  let blank := fun _ : Int => false
  exact visible b width room q (by omega) (.inl rfl) blank blank
    (((Word.eqv_iff _ _).mp same).2 _ _ q (by omega) blank blank 0)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Blind

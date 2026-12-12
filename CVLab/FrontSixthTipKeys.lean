import CVLab.FrontSixthProfileSignal

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

open FrontFifth.History (baseAge phaseOf ShortCode canonical)
open FrontFifth.History.ShortTail

def tipKey (s : Profile) (d : Nat) : Signature :=
  key false (baseAge 2) (output s (s.1.val+d))

abbrev FourBits := Bool × Bool × Bool × Bool

/-- The fifth and sixth lines at offsets zero and two. -/
def tipFirst (a : Signature) : FourBits :=
  (a.2[0].1.2,a.2[0].2,a.2[2].1.2,a.2[2].2)

/-- One more fifth-line bit at zero from the second incoming history. -/
def tipTest (a b : Signature) : FourBits × Bool :=
  (tipFirst a,b.2[0].1.2)

def tipPattern (h : Fin 7) : FourBits × Bool :=
  let table : Vector (FourBits × Bool) 7 := #v[
    ((false,false,false,true),false),
    ((false,false,true,false),false),
    ((false,true,true,false),false),
    ((true,false,false,true),false),
    ((true,false,false,false),false),
    ((false,true,false,false),false),
    ((false,false,false,false),true)]
  table[h.val]

private def replay (h : Fin 7) (d : Nat) : Signature :=
  packedKey 2 (replayWidth false 2) (output ⟨h,0⟩ (h.val+d))

private theorem tipSignal (s : Profile) (d : Nat) :
    (tipKey s d).2 = (replay s.1 d).2 := by
  rw [replay,packedKey_exact false 2 _ (fun _ => rfl)]
  exact profile_signal false 2 _ s ⟨s.1,0⟩ rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem replay_table (h : Fin 7) :
    tipTest (replay h 0) (replay h 6) = tipPattern h := by
  revert h
  decide +kernel

/-- Only the seven elapsed lengths require finite replay. -/
theorem tipTest_eq (s : Profile) :
    tipTest (tipKey s 0) (tipKey s 6) = tipPattern s.1 := by
  unfold tipTest tipFirst
  rw [tipSignal,tipSignal]
  exact replay_table s.1

theorem tipPattern_inj (h h' : Fin 7) :
    (tipPattern h).1 = (tipPattern h').1 → h = h' := by
  revert h h'
  decide +kernel

theorem tipPattern_nonzero (h : Fin 7) :
    tipPattern h ≠ ((false,false,false,false),false) := by
  revert h
  decide +kernel

theorem tipKey_inj (s u : Profile) (zero : tipKey s 0 = tipKey u 0) : s = u := by
  have elapsed : s.1 = u.1 := by
    apply tipPattern_inj
    rw [← tipTest_eq,← tipTest_eq,zero]
    rfl
  have count : s.2.val = u.2.val := congrArg (fun sig : Signature => sig.1.val) zero
  obtain ⟨h,k⟩ := s
  obtain ⟨h',k'⟩ := u
  change h = h' at elapsed
  subst h'
  change k.val = k'.val at count
  rw [Fin.ext count]

theorem tipTest_blank (u : Profile) :
    let dark := key false (baseAge 2) (output u 15)
    tipTest dark dark = ((false,false,false,false),false) := by
  dsimp only
  rw [← packedKey_exact false 2 (replayWidth false 2) (fun _ => rfl)]
  rfl

theorem tipKey_not_blank (s u : Profile)
    (zero : tipKey s 0 = key false (baseAge 2) (output u 15))
    (six : tipKey s 6 = key false (baseAge 2) (output u 15)) : False := by
  apply tipPattern_nonzero s.1
  rw [← tipTest_eq,zero,six]
  exact tipTest_blank u

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

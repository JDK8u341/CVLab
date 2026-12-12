import CVLab.FrontSixthAllAges

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

open PeriodicColumns
open FrontFifth.History (canonical)

/-- At offset zero the only new seed bit is the one at the cut. A short
    name uses the first catalog column. A long name already supplies the
    left endpoint, so there is no need to search a long seed interval. -/
def readCut (q : BlockProgram high t) (late : 60 ≤ t) (code : CompactCode high t)
    (bit : Bool) : Response :=
  match code with
  | .inr i => q.catalog.decode late (.inr i) (fun _ => bit) 0
  | .inl i =>
    let lo := -((i.val+7 : Nat) : Int)
    let hi : Int := if bit then 0 else -1
    let x := -(t : Int)
    if lo ≤ x-t+8 then
      ((FrontQuad.readRun lo hi t x,readFifthIsolated high lo hi t x),
        readSixthIsolated high lo hi t x)
    else (FrontFifth.blank,false)

private theorem congr_cut (high : Bool) (t : Nat) (a b : Int → Bool)
    (same : ∀ z, z ≤ 0 → a z = b z) : Obs high t (-(t : Int)) a = Obs high t (-(t : Int)) b :=
  Prod.ext (FrontFifth.agrees high t _ a b (fun z _ hi => same z (by omega)))
    (FrontSixth.read_agrees high t a b _ (fun z _ hi => same z (by omega)))

private theorem cut_interval (high : Bool) (t n : Nat) (future : Int → Bool) :
    Obs high t (-(t : Int)) (FrontPair.join (canonical n) future) =
      Obs high t (-(t : Int)) (liveInterval (-(n : Int)) (if future 0 then 0 else -1)) := by
  apply congr_cut
  intro z bound
  by_cases hz : z < 0
  · have le : z ≤ -1 := by omega
    cases future 0 <;> simp [FrontPair.join,hz,canonical,liveInterval,le,bound]
  · have : z = 0 := by omega
    subst z
    cases hb : future 0 <;> simp [FrontPair.join,liveInterval,hb]

theorem readCut_exact (q : BlockProgram high t) (late : 60 ≤ t) (code : CompactCode high t)
    (future : Int → Bool) : readCut q late code (future 0) = q.catalog.decode late code future 0 := by
  cases code with
  | inr i =>
    rw [readCut,q.catalog.expand_exact late,q.catalog.expand_exact late]
    simp only [Int.natCast_zero,Int.zero_sub]
    apply congr_cut
    intro z bound
    by_cases before : z < 0
    · simp [FrontPair.join,before]
    · simp [FrontPair.join,show z = 0 by omega]
  | inl i =>
    rw [readCut,q.catalog.expand_exact late]
    simp only [Int.natCast_zero,Int.zero_sub,Compiled.expand,FrontFifth.History.Code.representative]
    rw [cut_interval]
    let lo := -((i.val+7 : Nat) : Int)
    let hi : Int := if future 0 then 0 else -1
    let x := -(t : Int)
    have right : x ≤ hi := by dsimp [x,hi]; split <;> omega
    symm
    by_cases h : lo ≤ x-t+8
    · rw [if_pos h]
      let run : FrontPair.Run (liveInterval lo hi) :=
        ⟨lo,hi,fun _ l r => decide_eq_true ⟨l,r⟩,
          decide_eq_false (by omega),decide_eq_false (by omega)⟩
      have inside : lo ≤ x ∧ x ≤ hi := ⟨by omega,right⟩
      exact Prod.ext (FrontFifth.inRunLate high t x run inside (by omega))
        (FrontSixth.inRun_isolated high run t late x inside)
    · rw [if_neg h]
      have hole : liveInterval lo hi (x-t+8) = false := decide_eq_false (fun both => h both.1)
      exact Prod.ext (FrontFifth.dark_if_hole high t x (x-t+8) _ (by omega) (by omega) hole)
        (FrontSixth.dark_if_hole high t late _ x (x-t+8) (by omega) (by omega) hole)

def Word.cut (w : Word) (q : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (bit : Bool) : Response :=
  readCut q late (w.apply q late code) bit

theorem Word.cut_exact (w : Word) (q : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (future : Int → Bool) :
    w.cut q late code (future 0) = q.catalog.decode late (w.apply q late code) future 0 :=
  readCut_exact q late _ future

theorem cut_encode (q : BlockProgram high t) (late : 60 ≤ t) (input : Input)
    (past future : Int → Bool) :
    (encode input).cut q late (q.catalog.encode past) (future 0) =
      read high t input past future 0 := by
  rw [Word.cut_exact,← decode_encode q late input]
  rfl

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

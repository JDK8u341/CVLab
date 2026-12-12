import CVLab.FrontSixthTipKeys

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

open FrontFifth.History (phaseOf baseAge ShortCode canonical)
open FrontFifth.History.ShortTail (Profile output)

/-- The inactive part of a padded short signature is physically dark.
    At these early offsets even the left edge of the required central
    interval lies strictly before the canonical live suffix. -/
private theorem inactive (rule : Bool) (t : Nat) (late : 60 ≤ t)
    (c : ShortCode) (future : Int → Bool) (i : Fin 7) (off : ¬ i.val < 7-c.1.val) :
    History.decode rule t late (.inr c) future i.val = blank := by
  obtain ⟨count,run⟩ := c
  change ¬ i.val < 7-count.val at off
  have reduce : History.decode rule t late (.inr ⟨count,run⟩) future i.val =
      History.decode rule t late (.inr ⟨count,none⟩) future i.val := by
    simp only [History.decode,FrontFifth.History.decode,if_neg off]
  rw [reduce,representative_exact]
  let x := (i.val : Int)-t
  let z := x-t+8
  have ci := count.isLt
  have ii := i.isLt
  have before : z < -(count.val : Int) := by unfold z x; omega
  have rowDark : FrontPair.join (canonical count.val) future z = false := by
    rw [FrontPair.join,if_pos (by omega)]
    exact decide_eq_false (fun both => (Int.not_le.mpr before) both.1)
  exact Prod.ext (FrontFifth.dark_if_hole rule t x z _ (Int.le_refl _) (by unfold z; omega) rowDark)
    (FrontSixth.dark_if_hole rule t late _ x z (Int.le_refl _) (by unfold z; omega) rowDark)

/-- The entire seven-entry padded vector is physically observable at
    every age covered by the six-line scheme, with arbitrary future. -/
theorem key_read (q : BlockProgram rule t) (late : 60 ≤ t)
    (c : ShortCode) (future : Int → Bool) (i : Fin 7) :
    q.catalog.decode late (.inr (q.catalog.index c)) future i.val =
      (key rule (baseAge (phaseOf t)) c).2[i.val] := by
  change q.catalog.decode late (q.catalog.compress (.inr c)) future i.val = _
  rw [q.catalog.decode_compress,← key_reduce rule (t := t) (by omega)]
  by_cases active : i.val < 7-c.1.val
  · rw [key_at rule t c i.val active]
    obtain ⟨count,run⟩ := c
    change i.val < 7-count.val at active
    simp only [History.decode,FrontFifth.History.decode,if_pos active,signature,Vector.getElem_ofFn]
  · rw [inactive rule t late c future i active]
    simp only [key,Vector.getElem_ofFn,dif_neg active]

/-- Read five physical cells after two choices of the incoming history. -/
def tipBits (q : BlockProgram false t) (late : 60 ≤ t) (future : Int → Bool)
    (a b : CompactCode false t) : FourBits × Bool :=
  let x := q.catalog.decode late a future 0
  let y := q.catalog.decode late a future 2
  let z := q.catalog.decode late b future 0
  ((x.1.2,x.2,y.1.2,y.2),z.1.2)

theorem tipBits_eq (q : BlockProgram false t) (late : 60 ≤ t) (phase : phaseOf t = 2)
    (future : Int → Bool) (a b : ShortCode) :
    tipBits q late future (.inr (q.catalog.index a)) (.inr (q.catalog.index b)) =
      tipTest (key false (baseAge 2) a) (key false (baseAge 2) b) := by
  have x := key_read q late a future 0
  have y := key_read q late a future 2
  have z := key_read q late b future 0
  rw [← phase]
  change q.catalog.decode late (.inr (q.catalog.index a)) future 0 = _ at x
  change q.catalog.decode late (.inr (q.catalog.index a)) future 2 = _ at y
  change q.catalog.decode late (.inr (q.catalog.index b)) future 0 = _ at z
  unfold tipBits
  rw [x,y,z]
  rfl

theorem tipBits_tip (q : BlockProgram false t) (late : 60 ≤ t) (phase : phaseOf t = 2)
    (future : Int → Bool) (s : Profile) :
    tipBits q late future (.inr (q.catalog.index (output s (s.1.val+0))))
      (.inr (q.catalog.index (output s (s.1.val+6)))) = tipPattern s.1 := by
  rw [tipBits_eq q late phase]
  exact tipTest_eq s

theorem tipBits_blank (q : BlockProgram false t) (late : 60 ≤ t) (phase : phaseOf t = 2)
    (future : Int → Bool) (u : Profile) :
    let c := q.catalog.index (output u 15)
    tipBits q late future (.inr c) (.inr c) = ((false,false,false,false),false) := by
  dsimp only
  rw [tipBits_eq q late phase]
  exact tipTest_blank u

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

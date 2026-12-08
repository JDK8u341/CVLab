import CVLab.FrontSixthHistory

namespace CVLab.FrontSixth.History

open PeriodicColumns PeriodicColumns.PackedSixthStrip
open FrontFifth.History (EarlyRun blankFuture)

theorem signature_packed (high : Bool) (t : Nat) (lower : 28 ≤ t) (upper : t ≤ 31)
    (count : Fin 7) (left : Fin 15) (right : Fin (7-count.val)) (i : Fin (7-count.val)) :
    (signature high t (some (left,right)))[i.val] =
      let board := paddedReplay high 96 (2*t-7+right.val-left.val) 10 t
      let column := board.read (10+t+i.val-left.val)
      (FrontFifth.readColumn column.outer,column.sixth) := by
  let lo : Int := (left.val : Int)-2*(t : Int)
  let hi : Int := (right.val : Int)-8
  let x : Int := (i.val : Int)-t
  have leftBound := left.isLt
  have rightBound := right.isLt
  have offsetBound := i.isLt
  let width := 2*t-7+right.val-left.val
  let col : Fin 96 := ⟨10+t+i.val-left.val,by omega⟩
  have inside : lo ≤ x ∧ x ≤ hi := by dsimp [lo,hi,x]; omega
  have widthBound : 10+width+10 ≤ 96 := by dsimp [width]; omega
  have finish : lo-10+(10 : Nat)+width-1 = hi := by dsimp [width,lo,hi]; omega
  have start : lo-10+(10 : Nat) = lo := by omega
  have whereAt : lo-10+(col.val : Int) = x := by dsimp [col,lo,x]; omega
  have exactAt := paddedReplay_exact high (lo-10) 96 width 10 t (by omega) widthBound col
  rw [finish,start,whereAt] at exactAt
  simp only [signature,Vector.getElem_ofFn,FrontFifth.History.readRun,earlyBit]
  change ((if lo ≤ x ∧ x ≤ hi then _ else _),(if lo ≤ x ∧ x ≤ hi then _ else _)) =
    (FrontFifth.readColumn ((paddedReplay high 96 width 10 t).read col.val).outer,
      ((paddedReplay high 96 width 10 t).read col.val).sixth)
  rw [if_pos inside,if_pos inside,exactAt]
  apply Prod.ext
  · change (FrontQuad.readRun lo hi t x,readFifthIsolated high lo hi t x) =
      FrontFifth.readColumn ((sixthReplay (planarRule high) (liveInterval lo hi) t).1.column x)
    rw [sixth_prefix,← FrontFifth.History.isolated_read high t lo hi x inside (by omega),
      ← fifthCone_exact,FrontFifth.readColumn_exact]
  · exact readSixthIsolated_exact high lo hi t x (by omega)

private def pulseAge (high : Bool) : Nat := if high then 28 else 29

private def pulseRight (high : Bool) : Fin (7-(0 : Fin 7).val) :=
  if high then ⟨3,by decide⟩ else ⟨2,by decide⟩

private def pulseRun (high : Bool) : EarlyRun (0 : Fin 7) :=
  some (0,pulseRight high)

private def pulseColumn (high : Bool) (i : Nat) : SixthColumn :=
  let t := pulseAge high
  (paddedReplay high 96 (2*t-7+(pulseRight high).val) 10 t).read (10+t+i)

private theorem pulse_packed (high : Bool) (i : Fin 7) :
    FrontFifth.readColumn (pulseColumn high i.val).outer = FrontFifth.blank := by
  revert high i
  decide +kernel

private theorem pulse_sixth (high : Bool) : (pulseColumn high 0).sixth = true := by
  cases high <;> decide +kernel

private theorem pulse_base (high : Bool) (i : Fin 7) :
    (signature high (pulseAge high) (pulseRun high))[i.val] =
      (FrontFifth.readColumn (pulseColumn high i.val).outer,(pulseColumn high i.val).sixth) := by
  have lo : 28 ≤ pulseAge high := by cases high <;> decide
  have hi : pulseAge high ≤ 31 := by cases high <;> decide
  exact signature_packed high _ lo hi 0 0 (pulseRight high) i

private def pulseCode (high : Bool) (t : Nat) : Code t := .inr ⟨0,pulseRun high⟩
private def blankCode (t : Nat) : Code t := .inr ⟨0,none⟩

private theorem early_short_representative (high : Bool) {t : Nat} (late : 60 ≤ t)
    (count : Fin 7) (run : EarlyRun count) (i : Fin (7-count.val)) :
    early high t (FrontFifth.History.Code.representative t (.inr ⟨count,run⟩)) i.val =
      (signature high t run)[i.val] := by
  unfold early
  rw [← representative_exact high late (.inr ⟨count,run⟩) blankFuture i.val]
  simp only [decode,FrontFifth.History.decode,if_pos i.isLt,signature,Vector.getElem_ofFn]
  cases run <;> rfl

/-- Each rule has arbitrarily late physical histories whose five-line
    continuation agrees and whose sixth line distinguishes them. -/
theorem pulse_histories (high : Bool) (k : Nat) (late : 60 ≤ 4*k+pulseAge high) :
    let t := 4*k+pulseAge high
    let a := (pulseCode high t).representative t
    let b := (blankCode t).representative t
    FrontFifth.History.Equivalent high t a b ∧ ¬ Equivalent high t a b := by
  let t := 4*k+pulseAge high
  let a := pulseCode high t
  let b := blankCode t
  have fitsA := a.representative_fits (by omega : 12 ≤ t)
  have fitsB := b.representative_fits (by omega : 12 ≤ t)
  have base : 28+(t-28)%4 = pulseAge high := by cases high <;> dsimp [t,pulseAge] <;> omega
  have reads (i : Fin 7) :
      early high t (a.representative t) i.val =
        (FrontFifth.readColumn (pulseColumn high i.val).outer,(pulseColumn high i.val).sixth) := by
    have eq : early high t (a.representative t) i.val = (signature high t (pulseRun high))[i.val] :=
      early_short_representative high late 0 (pulseRun high) i
    rw [eq,signature_reduce high (t := t) (by omega),base]
    exact pulse_base high i
  have blankReads (i : Fin 7) : early high t (b.representative t) i.val = (FrontFifth.blank,false) := by
    simpa only [signature,Vector.getElem_ofFn,FrontFifth.History.readRun,earlyBit] using
      early_short_representative high late 0 none i
  constructor
  · apply (FrontFifth.History.equivalent_iff high (by omega) fitsA fitsB).mpr
    refine ⟨rfl,fun i within => ?_⟩
    let j : Fin 7 := ⟨i,within⟩
    exact (congrArg Prod.fst (reads j)).trans ((pulse_packed high j).trans (congrArg Prod.fst (blankReads j)).symm)
  · intro same
    have bit := congrArg Prod.snd (same blankFuture 0)
    change (early high t (a.representative t) 0).2 = (early high t (b.representative t) 0).2 at bit
    have aLit : (early high t (a.representative t) 0).2 = true :=
      (congrArg Prod.snd (reads (0 : Fin 7))).trans (pulse_sixth high)
    have bDark : (early high t (b.representative t) 0).2 = false :=
      congrArg Prod.snd (blankReads (0 : Fin 7))
    rw [aLit,bDark] at bit
    contradiction

theorem sixth_strictly_refines (high : Bool) (k : Nat)
    (late : 60 ≤ 4*k+(if high then 28 else 29)) :
    let t := 4*k+(if high then 28 else 29)
    ∃ a b : Int → Bool, FrontFifth.History.Equivalent high t a b ∧ ¬ Equivalent high t a b :=
  ⟨_,_,pulse_histories high k late⟩

private def boundaryAge (high : Bool) : Nat := if high then 30 else 31

private def boundaryRight (high : Bool) : Fin 7 := if high then 2 else 0

private def boundaryRun (high : Bool) : EarlyRun (0 : Fin 7) :=
  some (8,boundaryRight high)

private theorem boundary_bit (high : Bool) :
    ((signature high (boundaryAge high) (boundaryRun high))[0]'(by decide)).2 = true := by
  have lo : 28 ≤ boundaryAge high := by cases high <;> decide
  have hi : boundaryAge high ≤ 31 := by cases high <;> decide
  have eval := congrArg Prod.snd (signature_packed high _ lo hi 0 8 (boundaryRight high) ⟨0,by decide⟩)
  refine eval.trans ?_
  cases high <;> decide +kernel

/-- Seven columns are insufficient for either rule, at arbitrarily large ages. -/
theorem seven_margin_fails (high : Bool) (k : Nat) :
    let t := 4*k+(if high then 30 else 31)
    ∃ (row : Int → Bool) (x z : Int),
      x-(t : Int)+7 ≤ z ∧ z ≤ x+t-7 ∧ row z = false ∧ FrontSixth.read high t row x = true := by
  let t := 4*k+boundaryAge high
  let lo := 8-2*(t : Int)
  let hi := (boundaryRight high).val-(8 : Int)
  let x := -(t : Int)
  have late : 28 ≤ t := by cases high <;> dsimp [t,boundaryAge] <;> omega
  have base : 28+(t-28)%4 = boundaryAge high := by cases high <;> dsimp [t,boundaryAge] <;> omega
  have reduced : ((signature high t (boundaryRun high))[0]'(by decide)).2 = true := by
    rw [signature_reduce high late,base]
    exact boundary_bit high
  have rBound := (boundaryRight high).isLt
  have inside : lo ≤ x ∧ x ≤ hi := by dsimp [lo,hi,x]; omega
  have sixth : earlyBit high t 0 (boundaryRun high) = true := by
    simpa only [signature,Vector.getElem_ofFn] using reduced
  have coord : (0 : Nat) - (t : Int) = x := by dsimp [x]; omega
  simp only [earlyBit,boundaryRun,coord] at sixth
  change (if lo ≤ x ∧ x ≤ hi then readSixthIsolated high lo hi t x else false) = true at sixth
  rw [if_pos inside,readSixthIsolated_exact high lo hi t x (by omega)] at sixth
  refine ⟨liveInterval lo hi,x,lo-1,?_,?_,decide_eq_false (by omega),sixth⟩
  · change x-(t : Int)+7 ≤ lo-1
    dsimp [x,lo]
    omega
  · change lo-1 ≤ x+t-7
    dsimp [x,lo]
    omega

end CVLab.FrontSixth.History

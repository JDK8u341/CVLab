import CVLab.FrontSixthActionNormal

namespace CVLab.FrontSixth.History

open FrontFifth.History
open FrontFifth.History.Segment (compile)
open PeriodicColumns (liveInterval)

private def witnessDead (high : Bool) (phase : Fin 4) : Nat :=
  if !high && phase.val == 3 then 6 else 1

private def witnessLeft (high : Bool) (phase : Fin 4) : Nat :=
  if high then (#v[9,11,7,9] : Vector Nat 4)[phase.val]
  else (#v[9,11,7,1] : Vector Nat 4)[phase.val]

private theorem witnessDead_bounds (high : Bool) (phase : Fin 4) :
    0 < witnessDead high phase ∧ witnessDead high phase ≤ 7 := by
  revert high phase
  decide +kernel

private theorem witnessLeft_bounds (high : Bool) (phase : Fin 4) :
    witnessLeft high phase+1 < 15 := by
  revert high phase
  decide +kernel

private def witnessRun (high : Bool) (phase : Fin 4) (shorter : Bool) : EarlyRun (0 : Fin 7) :=
  some (⟨witnessLeft high phase+(if shorter then 1 else 0),by
    have := witnessLeft_bounds high phase
    split <;> omega⟩,
    ⟨7-witnessDead high phase,by have := witnessDead_bounds high phase; omega⟩)

private def witnessSignature (high : Bool) (phase : Fin 4) (shorter : Bool) : Signature :=
  packedKey phase (replayWidth high phase) ⟨0,witnessRun high phase shorter⟩

private theorem witnessSignature_exact (high : Bool) (t : Nat) (late : 28 ≤ t)
    (shorter : Bool) :
    witnessSignature high (phaseOf t) shorter = key high t ⟨0,witnessRun high (phaseOf t) shorter⟩ := by
  rw [witnessSignature,packedKey_exact _ _ _ (fun _ => rfl),key_reduce high late]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem witnessSignature_refines (high : Bool) (phase : Fin 4) :
    (witnessSignature high phase false).2.map Prod.fst =
      (witnessSignature high phase true).2.map Prod.fst ∧
    (witnessSignature high phase false).2 ≠ (witnessSignature high phase true).2 := by
  have phases : ∀ p : Fin 4, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by decide +kernel
  rcases phases phase with rfl | rfl | rfl | rfl <;> cases high <;> decide +kernel

private theorem witnessRow_refines (high : Bool) (t : Nat) (late : 60 ≤ t) :
    let a := Code.representative t (.inr ⟨0,witnessRun high (phaseOf t) false⟩)
    let b := Code.representative t (.inr ⟨0,witnessRun high (phaseOf t) true⟩)
    FrontFifth.History.Equivalent high t a b ∧ ¬ Equivalent high t a b := by
  let left := witnessRun high (phaseOf t) false
  let right := witnessRun high (phaseOf t) true
  let a : Code t := .inr ⟨0,left⟩
  let b : Code t := .inr ⟨0,right⟩
  change FrontFifth.History.Equivalent high t (a.representative t) (b.representative t) ∧
    ¬ Equivalent high t (a.representative t) (b.representative t)
  obtain ⟨same,diff⟩ := witnessSignature_refines high (phaseOf t)
  rw [witnessSignature_exact high t (by omega),witnessSignature_exact high t (by omega)] at same diff
  have fitA := a.representative_fits (by omega : 12 ≤ t)
  have fitB := b.representative_fits (by omega : 12 ≤ t)
  have readLeft (i : Fin 7) :
      early high t (a.representative t) i.val = (key high t ⟨0,left⟩).2[i.val] := by
    rw [key_at _ _ _ _ i.isLt]
    exact early_short_representative high late 0 left i
  have readRight (i : Fin 7) :
      early high t (b.representative t) i.val = (key high t ⟨0,right⟩).2[i.val] := by
    rw [key_at _ _ _ _ i.isLt]
    exact early_short_representative high late 0 right i
  constructor
  · apply (FrontFifth.History.equivalent_iff high (by omega) fitA fitB).mpr
    refine ⟨rfl,fun i within => ?_⟩
    let j : Fin 7 := ⟨i,within⟩
    change (early high t (a.representative t) j.val).1 = (early high t (b.representative t) j.val).1
    rw [readLeft j,readRight j]
    have atIndex := congrArg (fun v : Vector FrontFifth.Response 7 => v[j.val]) same
    simpa only [Vector.getElem_map] using atIndex
  · intro equal
    apply diff
    apply Vector.ext
    intro i within
    let j : Fin 7 := ⟨i,within⟩
    change (key high t ⟨0,left⟩).2[j.val] = (key high t ⟨0,right⟩).2[j.val]
    rw [← readLeft j,← readRight j]
    exact equal blankFuture j.val

private def witnessIndex (high : Bool) (t : Nat) (late : 60 ≤ t) (shorter : Bool) :
    OrdinalAction.Long t :=
  ⟨2*t-7-witnessDead high (phaseOf t)-witnessLeft high (phaseOf t)-(if shorter then 1 else 0),by omega⟩

private theorem witnessRow_afterDead (high : Bool) (t : Nat) (late : 60 ≤ t) (shorter : Bool) :
    afterSegment (Code.representative t (.inl (witnessIndex high t late shorter)))
        (fun _ => false) (witnessDead high (phaseOf t)) =
      (Code.representative t (.inr ⟨0,witnessRun high (phaseOf t) shorter⟩)) := by
  let d := witnessDead high (phaseOf t)
  let l := witnessLeft high (phaseOf t)+(if shorter then 1 else 0)
  have db := witnessDead_bounds high (phaseOf t)
  have lb := witnessLeft_bounds high (phaseOf t)
  have width : (witnessIndex high t late shorter).val+7+d+l = 2*t := by
    dsimp [witnessIndex,d,l]
    split <;> omega
  have castWidth := congrArg (fun n : Nat => (n : Int)) width
  simp only [Int.natCast_add,Int.natCast_mul] at castWidth
  have tag : ((7-d : Nat) : Int) = 7-(d : Int) := by
    exact Int.ofNat_sub db.2
  funext x
  change (if (d : Int)+x < 0 then canonical ((witnessIndex high t late shorter).val+7) ((d : Int)+x)
    else false) = (liveInterval ((l : Int)-2*(t : Int)) (((7-d : Nat) : Int)-8) x || canonical 0 x)
  rw [tag]
  have empty : canonical 0 x = false := decide_eq_false (by omega)
  rw [empty,Bool.or_false]
  by_cases past : (d : Int)+x < 0
  · rw [if_pos past]
    change decide (-(↑((witnessIndex high t late shorter).val+7) : Int) ≤ (d : Int)+x ∧ (d : Int)+x ≤ -1) =
      decide ((l : Int)-2*(t : Int) ≤ x ∧ x ≤ 7-(d : Int)-8)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Int.natCast_add]
    omega
  · rw [if_neg past]
    change false = decide ((l : Int)-2*(t : Int) ≤ x ∧ x ≤ 7-(d : Int)-8)
    exact (decide_eq_false (by omega)).symm

/-- For either rule and every late phase, a short dead block has a real
    long-input breakpoint that disappears under projection to five lines. -/
theorem strict_breakpoint (six : BlockProgram high t)
    (five : FrontFifth.History.BlockProgram high t) (late : 60 ≤ t) :
    ∃ (d : Nat) (i : OrdinalAction.Long t), 1 ≤ d ∧ d ≤ 7 ∧
      let summary := compile [⟨false,d⟩]
      ChangePoints.changed (fun j => (six.prepareAction late summary).key.run (.inl j)) i = true ∧
      ChangePoints.changed (fun j => (ActionNormal.compileSummary five (by omega) summary).run (.inl j)) i = false := by
  let d := witnessDead high (phaseOf t)
  let i := witnessIndex high t late false
  let j := witnessIndex high t late true
  have db := witnessDead_bounds high (phaseOf t)
  have lb := witnessLeft_bounds high (phaseOf t)
  have index : i.val ≠ 0 := by dsimp [i,witnessIndex,d]; omega
  have before : ChangePoints.prev i = j := by
    apply Fin.ext
    dsimp [ChangePoints.prev,i,j,witnessIndex,d]
  refine ⟨d,i,db.1,db.2,?_⟩
  let summary := compile [⟨false,d⟩]
  change ChangePoints.changed (fun n => (six.prepareAction late summary).key.run (.inl n)) i = true ∧
    ChangePoints.changed (fun n => (ActionNormal.compileSummary five (by omega) summary).run (.inl n)) i = false
  have lookupSix (shorter : Bool) :
      (six.prepareAction late summary).key.run (.inl (witnessIndex high t late shorter)) =
        six.catalog.encode (Code.representative t (.inr ⟨0,witnessRun high (phaseOf t) shorter⟩)) := by
    rw [six.prepareAction_exact,six.applySummary_compile]
    change six.appendBlock late (.inl (witnessIndex high t late shorter)) false d = _
    have label := six.encode_witness late (.inl (witnessIndex high t late shorter))
    change six.catalog.encode (Code.representative t (.inl (witnessIndex high t late shorter))) = _ at label
    rw [← label,six.appendBlock_encode,witnessRow_afterDead high t late shorter]
  have lookupFive (shorter : Bool) :
      (ActionNormal.compileSummary five (by omega) summary).run (.inl (witnessIndex high t late shorter)) =
        five.catalog.encode (Code.representative t (.inr ⟨0,witnessRun high (phaseOf t) shorter⟩)) := by
    have projected := six.prepareAction_forget five late (.inl (witnessIndex high t late shorter)) summary
    rw [lookupSix,six.catalog.forget_encode five.catalog late] at projected
    exact projected.symm
  obtain ⟨same,diff⟩ := witnessRow_refines high t late
  have merged := (five.catalog.encode_eq_iff (by omega) _ _).mpr same
  have splitCodes : six.catalog.encode (Code.representative t (.inr ⟨0,witnessRun high (phaseOf t) false⟩)) ≠
      six.catalog.encode (Code.representative t (.inr ⟨0,witnessRun high (phaseOf t) true⟩)) :=
    fun eq => diff ((six.catalog.encode_eq_iff late _ _).mp eq)
  simp only [ChangePoints.changed,if_neg index,before,i,j,lookupSix,lookupFive,decide_eq_true_eq]
  exact ⟨splitCodes,decide_eq_false (fun different => different merged)⟩

end CVLab.FrontSixth.History

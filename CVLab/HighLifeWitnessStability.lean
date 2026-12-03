import CVLab.HighLifeBoundaryCache

namespace CVLab.HighLifeRowBlocks.Clause

theorem Assembly.choose_congr (a : Assembly l r k) {left newLeft : Summary l} {right newRight : Summary r}
    (sameLeft : left.Same newLeft) (sameRight : right.Same newRight)
    (v : Fin k → Bool) (legal : (a.join left right).Accepts v) :
    (summarize (a.constraints left right) id).choose a.keep v =
      (summarize (a.constraints newLeft newRight) id).choose a.keep v := by
  let old := a.constraints left right
  let new := a.constraints newLeft newRight
  have same (bag : Fin a.size → Bool) : old.all (eval bag) = true ↔ new.all (eval bag) = true := by
    simp only [old,new,a.constraints_exact,sameLeft,sameRight]
  have newLegal : (a.join newLeft newRight).Accepts v := by
    have sameJoin : (a.join left right).Accepts v ↔ (a.join newLeft newRight).Accepts v := by
      simp only [a.join_exact,sameLeft,sameRight]
    exact sameJoin.mp legal
  have oldFit := choose_extends old a.keep v legal
  have newFit := choose_extends new a.keep v newLegal
  funext i
  apply Bool.eq_iff_iff.mpr
  exact ⟨choose_dominated old _ _ _ ((same _).mpr newFit.1) (fun p hit => (newFit.2 p).trans hit) i,
    choose_dominated new _ _ _ ((same _).mp oldFit.1) (fun p hit => (oldFit.2 p).trans hit) i⟩

/-- A semantically unchanged child boundary preserves bag bits and reads through the other child. -/
theorem WitnessView.join_left_stable (a : Assembly l r k) (before after : WitnessView n l) (sibling : WitnessView n r)
    (same : before.summary.Same after.summary) (v : Fin k → Bool)
    (legal : (WitnessView.join a before sibling).summary.Accepts v) :
    (∀ i, (WitnessView.join a before sibling).query v (.bag i) = (WitnessView.join a after sibling).query v (.bag i)) ∧
    ∀ p, (WitnessView.join a before sibling).query v (.right p) = (WitnessView.join a after sibling).query v (.right p) := by
  rw [WitnessView.join_summary] at legal
  have choice := a.choose_congr same (Summary.Same.refl sibling.summary) v legal
  exact ⟨fun i => by simp only [WitnessView.join,choice],fun p => by simp only [WitnessView.join,choice]⟩

theorem WitnessView.join_right_stable (a : Assembly l r k) (sibling : WitnessView n l) (before after : WitnessView n r)
    (same : before.summary.Same after.summary) (v : Fin k → Bool)
    (legal : (WitnessView.join a sibling before).summary.Accepts v) :
    (∀ i, (WitnessView.join a sibling before).query v (.bag i) = (WitnessView.join a sibling after).query v (.bag i)) ∧
    ∀ p, (WitnessView.join a sibling before).query v (.left p) = (WitnessView.join a sibling after).query v (.left p) := by
  rw [WitnessView.join_summary] at legal
  have choice := a.choose_congr (Summary.Same.refl sibling.summary) same v legal
  exact ⟨fun i => by simp only [WitnessView.join,choice],fun p => by simp only [WitnessView.join,choice]⟩

private theorem WitnessView.sample_bag (a : Assembly l r k) (left : WitnessView n l) (right : WitnessView n r)
    (v : Fin k → Bool) (i : Fin a.size) :
    ((WitnessView.join a left right).query v (.bag i.val)).getD false =
      (summarize (a.constraints left.summary right.summary) id).choose a.keep v i := by
  let chosen := (summarize (a.constraints left.summary right.summary) id).choose a.keep v
  change (if h : i.val < a.size then some (chosen ⟨i.val,h⟩) else none).getD false = chosen i
  rw [dif_pos i.isLt]
  rfl

/-- Reuse the old bag transfer and sibling for one legal boundary. The child is the only new view. -/
def WitnessView.reuseLeft (a : Assembly l r k) (old : WitnessView n k) (child : WitnessView n l)
    (v : Fin k → Bool) : Address n → Option Bool :=
  let incoming := Vector.ofFn fun i => (old.query v (.bag (a.leftSlot i).val)).getD false
  fun p => match p with
    | .left tail => child.query incoming.get tail
    | p => old.query v p

theorem WitnessView.reuseLeft_exact (a : Assembly l r k) (before after : WitnessView n l) (sibling : WitnessView n r)
    (same : before.summary.Same after.summary) (v : Fin k → Bool)
    (legal : (WitnessView.join a before sibling).summary.Accepts v) :
    WitnessView.reuseLeft a (WitnessView.join a before sibling) after v =
      (WitnessView.join a after sibling).query v := by
  have stable := WitnessView.join_left_stable a before after sibling same v legal
  rw [WitnessView.join_summary] at legal
  have choice := a.choose_congr same (Summary.Same.refl sibling.summary) v legal
  funext p
  cases p with
  | bag i => exact stable.1 i
  | leaf _ => rfl
  | right p => exact stable.2 p
  | left p =>
    change after.query (Vector.ofFn _).get p = after.query (Vector.ofFn _).get p
    congr 3
    funext i
    simp only [Vector.get,Vector.getElem_ofFn,Function.comp_apply,WitnessView.sample_bag,choice]
    rfl

end CVLab.HighLifeRowBlocks.Clause

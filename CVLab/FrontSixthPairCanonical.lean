import CVLab.FrontSixthPairJoint

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

open Universal (compile distance forget locate)
open FrontStream (span)
open Dense

/-- Once the first width is fixed, choose the least possible second
    width. This also covers rigid inputs and omitted variables. -/
theorem Plan.second_least (p : Plan) (hit : p.solve? a b target = some (x,y))
    (other : p.Feasible a b target u v) (tie : distance x = distance u) :
    distance y ≤ distance v := by
  obtain ⟨_,i,j,eq,rfl,rfl⟩ := p.indices hit
  obtain ⟨_,right,len⟩ := other
  have f := p.formula a b i (distance v - locate b)
  rw [← (atIndex_ok a i).2,tie,inverse right,len] at f
  have le := NonnegativePair.second_least (v := distance v - locate b) eq (by omega)
  rw [(atIndex_ok _ _).2]
  have lo := Universal.locate_le v
  rw [right] at lo
  unfold width free
  split <;> omega

theorem joint_second_least (hit : joint? rs a b = some (u,v)) (other : Joint rs a b u' v')
    (tie : span u = span u') : span v ≤ span v' := by
  obtain ⟨⟨x,y⟩,solution,h⟩ := Option.map_eq_some'.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rw [replay_span] at tie ⊢
  have width : distance x = distance (Layout.compile u') := tie.trans (Layout.compile_span u').symm
  have le := Plan.second_least _ solution ((joint_feasible rs _ _ _ _).mp other) width
  exact Nat.le_trans le (Nat.le_of_eq (Layout.compile_span _))

theorem joint_replay (hit : joint? rs a b = some (u,v)) :
    replay (Layout.compile u) = u ∧ replay (Layout.compile v) = v := by
  obtain ⟨⟨x,y⟩,_,h⟩ := Option.map_eq_some'.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rw [replay_compile,replay_compile]
  exact ⟨rfl,rfl⟩

private theorem replay_eq (x y : Input) (act : compile x = compile y) (len : span x = span y)
    (left : replay (Layout.compile x) = x) (right : replay (Layout.compile y) = y) : x = y := by
  have code : Layout.compile x = Layout.compile y := by
    apply Universal.joint_injective
    · rw [Universal.forget_compile,Universal.forget_compile,act]
    · rw [distance,distance,Layout.compile_span,Layout.compile_span,len]
  exact left.symm.trans ((congrArg replay code).trans right)

/-- The chosen pair is determined by the joint solution set. Reordering
    or replacing constraints preserves the exact returned blocks whenever
    the same width pairs and actions remain feasible. -/
theorem joint_congr {rs ss : List Request} {a b : Nat}
    (same : ∀ u v, Joint rs a b u v ↔ Joint ss a b u v) :
    joint? rs a b = joint? ss a b := by
  have success : (joint? rs a b).isSome ↔ (joint? ss a b).isSome := by
    simp only [joint_exact,same]
  cases left : joint? rs a b with
  | none =>
    cases right : joint? ss a b with
    | none => rfl
    | some _ => simp [left,right] at success
  | some xy =>
    obtain ⟨x,y⟩ := xy
    obtain ⟨⟨u,v⟩,right⟩ := Option.isSome_iff_exists.mp (success.mp (by rw [left]; rfl))
    have lhs := (joint_sound left).1
    have rhs := (joint_sound right).1
    have xok := (same x y).mp lhs
    have uok := (same u v).mpr rhs
    have first := Nat.le_antisymm (joint_least left uok) (joint_least right xok)
    have second := Nat.le_antisymm (joint_second_least left uok first)
      (joint_second_least right xok first.symm)
    have hx := replay_eq x u (lhs.1.trans rhs.1.symm) first
      (joint_replay left).1 (joint_replay right).1
    have hy := replay_eq y v (lhs.2.1.trans rhs.2.1.symm) second
      (joint_replay left).2 (joint_replay right).2
    rw [right,hx,hy]

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

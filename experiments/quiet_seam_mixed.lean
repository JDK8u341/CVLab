import CVLab.QuietColumnCutLater
import CVLab.QuietSeamMixedCollapse
import CVLab.QuietSeamMixedGrammar
import CVLab.QuietSeamMixedObstruction

open CVLab CVLab.CausalColumnSeam CVLab.CausalColumnSeam.SecondCut

private def blank : Int → Bool := fun _ => false

private inductive Outer : Nat → Type
  | block : Outer 3

private inductive Inner : Nat → Type
  | center : Inner 1

private def parent : MixedForm Outer 7 :=
  .both (.place 1 (by decide) (.hole .block)) (.place 3 (by decide) (.hole .block))

private def replacement : ∀ {n}, Outer n → MixedForm Inner n
  | _, .block =>
    let ask : QuietProbe.Observation 3 := ⟨1,1,false,by decide,by decide⟩
    ⟨.both (.observe ask) (.place 1 (by decide) (.hole .center)),.place 1 (by decide) (.hole .center)⟩

private def bindings (live : Bool) : ∀ {n}, Inner n → MixedBank n
  | _, .center => ⟨[⟨0,0,false,by decide,by decide⟩],[⟨0,0,live,by decide,by decide⟩]⟩

example (live high : Bool) :
    (parent.substitute replacement).solves (bindings live) high (-4) blank =
      parent.solves (fun name => (replacement name).compile (bindings live)) high (-4) blank :=
  parent.solves_substitute replacement (bindings live) high (-4) blank

#guard (parent.substitute replacement).solves (bindings false) false (-4) blank == true
#guard (parent.substitute replacement).solves (bindings false) true (-4) blank == true
#guard (parent.substitute replacement).solves (bindings true) false (-4) blank == false
#guard (parent.substitute replacement).solves (bindings true) true (-4) blank == false

private def filled (before : SecondCut.Row) : Int → SecondCut.Row := placeRows 0 2
  (fun i => ([0,before,0,2,3,2] : List SecondCut.Row)[i]?.getD 0)

example (high : Bool) : firstPhysical deadAtFirst high 0 blank (filled 0) :=
  (pinned_dead_observations high (filled 0) rfl).1.mpr (by decide)

example (high : Bool) : physical deadAtSecond high 0 blank (filled 3) :=
  (pinned_dead_observations high (filled 3) rfl).2.mpr rfl

example (high : Bool) (rows : Int → SecondCut.Row)
    (pinned : boundary (sampledRows 0 rows) 2 = (0,2,3,2)) :
    ¬ (firstPhysical deadAtFirst high 0 blank rows ∧ physical deadAtSecond high 0 blank rows) := by
  intro both
  have obstruction := pinned_dead_observations high rows pinned
  exact obstruction.1.mp both.1 (obstruction.2.mp both.2)

#print axioms CutClear.later
#print axioms CutClear.subfront
#print axioms scanJoint_exact
#print axioms executeJoint_append
#print axioms executeJoint_join
#print axioms MixedBank.accepts_supported
#print axioms MixedBank.accepts_exact
#print axioms MixedForm.substitute_assoc
#print axioms MixedForm.solves_exact
#print axioms mixed_eq_first_of_cover
#print axioms combine_ranks_through_one_row
#print axioms mixed_rank_pairs
#print axioms pinned_dead_observations
#print axioms three_maximal_pairs

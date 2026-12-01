import CVLab.ExteriorCutGrammar
import CVLab.ExteriorCutThreeWay
import CVLab.ExteriorCutFourWay

open CVLab CVLab.CausalColumnSeam CVLab.CausalColumnSeam.ExteriorCut

private def blank : Int → Bool := fun _ => false

private inductive Outer : Nat → Type
  | block : Outer 3

private inductive Inner : Nat → Type
  | center : Inner 1

private def parent : Form Outer 2 5 := .place 1 (by decide) (.hole .block)

private def replacement : ∀ {n}, Outer n → Form Inner 2 n
  | _, .block => .both (.observe 0 ⟨1,1,false,by decide,by decide⟩) (.place 1 (by decide) (.hole .center))

private def bindings (live : Bool) : ∀ {n}, Inner n → Requests 2 n
  | _, .center => fun stage =>
    if stage = 0 then [] else [⟨0,0,stage == 1 && live,by decide,by decide⟩]

example (high live : Bool) :
    (parent.substitute replacement).solves (bindings live) threeTime high (-4) blank 1 =
      parent.solves (fun name => ((replacement name).compile (bindings live) threeTime).requests) threeTime high (-4) blank 1 :=
  parent.solves_substitute replacement (bindings live) threeTime high (-4) blank 1

#guard (parent.substitute replacement).solves (bindings false) threeTime false (-4) blank 1 == true
#guard (parent.substitute replacement).solves (bindings false) threeTime true (-4) blank 1 == true
#guard (parent.substitute replacement).solves (bindings true) threeTime false (-4) blank 1 == false
#guard (parent.substitute replacement).solves (bindings true) threeTime true (-4) blank 1 == false
#guard (parent.substitute replacement).verify (bindings false) threeTime true (-4) blank (fun _ => (0 : Row 1)) == true
#guard (parent.substitute replacement).verify (bindings true) threeTime true (-4) blank (fun _ => (0 : Row 1)) == false

private def sixCuts : Bank 5 5 1 := ⟨id,fun _ => [⟨0,0,false,by decide,by decide⟩]⟩

#guard sixCuts.accepts true (-8) blank 0 == true

example (high : Bool) : ¬ (∃ rows, threePinned rows ∧ ∀ stage, threePhysical high rows stage) :=
  (three_way_obstruction high).2.2.2

#print axioms Patch.evolveInterior_sample
#print axioms Patch.updateCount_bound
#print axioms evaluate_exact
#print axioms cleared_independent
#print axioms physical_earlier_iff
#print axioms ConditionalRanks.scan_exact
#print axioms ConditionalRanks.execute_merge
#print axioms ConditionalRanks.hasScore_exact
#print axioms Bank.accepts_complete
#print axioms Form.substitute_assoc
#print axioms Form.verify_exact
#print axioms Form.solves_exact
#print axioms three_way_obstruction
#print axioms combine_three_through_two
#print axioms four_way_obstruction

import CVLab.CausalStrip
import CVLab.CausalSeparatorExamples

namespace CVLab.CausalStrip

def consecutivePins (time span : Nat) : List Observation :=
  (List.range span).map fun (x : Nat) => ((time,((x : Int),0)),true)

private theorem consecutive_band (span : Nat) :
    ∀ pin ∈ consecutivePins 1 span, inStrip 0 1 1 pin.1 := by
  intro pin member
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp member
  change (1 : Nat) ≤ 1 ∧ (0 : Int) ≤ 0 ∧ (0 : Int) < 1
  decide

/-- A single live line below the observed strip supplies the three
    neighbors for every consecutive birth. -/
theorem consecutive_births (r : Rule) (birth : r false 3 = true) (span : Nat) :
    solve r 0 1 1 (consecutivePins 1 span) = true := by
  apply (solve_correct r 0 1 1 _ (consecutive_band span)).mpr
  refine ⟨fun p => p.2 == -1,?_⟩
  intro pin member
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp member
  exact birth

theorem conflicting_row (r : Rule) (span atX : Nat) (inside : atX < span) :
    solve r 0 1 1 (((1,((atX : Int),0)),false)::consecutivePins 1 span) = false := by
  let denial : Observation := ((1,((atX : Int),0)),false)
  let birth : Observation := ((1,((atX : Int),0)),true)
  have narrow : ∀ pin ∈ denial::consecutivePins 1 span, inStrip 0 1 1 pin.1 := by
    intro pin listed
    rcases List.mem_cons.mp listed with rfl | inLine
    · change (1 : Nat) ≤ 1 ∧ (0 : Int) ≤ 0 ∧ (0 : Int) < 1
      decide
    · exact consecutive_band span pin inLine
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨initial,outputs⟩ := (solve_correct r 0 1 1 _ narrow).mp accepted
  have yes := outputs birth (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨atX,List.mem_range.mpr inside,rfl⟩))
  have no := outputs denial List.mem_cons_self
  exact Bool.noConfusion (no.symm.trans yes)

/-- The same six-neighbor certificate separates the two rules through
    the indexed strip solver. -/
theorem sixNeighbor_rule_difference :
    solve life (-1) 3 1 CausalSeparator.birthPins = false ∧
      solve highLife (-1) 3 1 CausalSeparator.birthPins = true := by
  have narrow (pin : Observation) (listed : pin ∈ CausalSeparator.birthPins) : inStrip (-1) 3 1 pin.1 := by
    have all : CausalSeparator.birthPins.all (fun p => decide
        (p.1.1 ≤ 1 ∧ -1 ≤ p.1.2.2 ∧ p.1.2.2 < (-1 : Int)+3)) = true := by decide +kernel
    unfold inStrip
    exact of_decide_eq_true (List.all_eq_true.mp all pin listed)
  have equivalent (rule : Rule) :
      solve rule (-1) 3 1 CausalSeparator.birthPins = (CausalSeparator.fromPins CausalSeparator.birthPins).solve rule := by
    apply Bool.eq_iff_iff.mpr
    rw [solve_correct rule _ _ _ _ narrow,CausalSeparator.solve_fromPins]
  rw [equivalent life,equivalent highLife]
  exact CausalSeparator.sixNeighbor_query

end CVLab.CausalStrip

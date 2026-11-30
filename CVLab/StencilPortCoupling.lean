import CVLab.StencilStackPorts

namespace CVLab.StencilCompletion

def singleWindowEnds (high : Bool) (bottom top : Row5) : Bool :=
  (List.finRange 32).any fun below =>
    (List.finRange 32).any fun middle =>
      (List.finRange 32).any fun above => rowConstraints high bottom below middle above top

private theorem rowWord_of_length_three (rows : List Row5) (len : rows.length = 3) :
    ∃ a b c, rows = [a,b,c] := by
  rcases rows with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩
  all_goals simp only [List.length_nil,List.length_cons] at len
  any_goals omega
  exact ⟨a,b,c,rfl⟩

theorem singleWindowEnds_exact (high : Bool) (bottom top : Row5) :
    singleWindowEnds high bottom top = true ↔
      ∃ below above, Nonempty (RowFragment high (bottom,below) (above,top) [2,2,0]) := by
  simp only [singleWindowEnds,List.any_eq_true,mem_finRange,true_and,rowConstraints,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨below,middle,above,⟨first,second⟩,third⟩
    exact ⟨below,above,⟨⟨[middle,above,top],by simp only [playRows,first,second,third]⟩⟩⟩
  · rintro ⟨below,above,⟨fr⟩⟩
    obtain ⟨mid,last,ceiling,filling⟩ := rowWord_of_length_three fr.fill fr.fill_length
    have run := fr.checked
    rw [filling] at run
    change ([middleRow high bottom below mid,middleRow high below mid last,middleRow high mid last ceiling],
      (last,ceiling)) = ([2,2,0],(above,top)) at run
    have port := Prod.mk.inj (congrArg Prod.snd run)
    change last = above ∧ ceiling = top at port
    obtain ⟨topRow,endRow⟩ := port
    subst last
    subst ceiling
    have values := congrArg Prod.fst run
    simp only [List.cons.injEq,and_true] at values
    exact ⟨below,mid,above,⟨values.1,values.2.1⟩,values.2.2⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem lifeCouplingCheck : singleWindowEnds false 14 2 = false := by
  decide +kernel

/-- Individual port completeness does not allow both pins to be chosen
    independently. A single Life window already has this obstruction. -/
theorem life_coupled_outer_rows :
    ¬∃ below above, Nonempty (RowFragment false (14,below) (above,2) [2,2,0]) := by
  rw [← singleWindowEnds_exact,lifeCouplingCheck]
  decide

theorem highLife_outer_pair_witness :
    Nonempty (RowFragment true (14,0) (3,2) [2,2,0]) :=
  ⟨⟨[15,3,2],by decide +kernel⟩⟩

end CVLab.StencilCompletion

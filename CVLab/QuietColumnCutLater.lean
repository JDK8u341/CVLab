import CVLab.QuietColumnCut
import CVLab.Stack

namespace CVLab.CausalColumnSeam

theorem CutClear.advance (rule : Rule) (quiet : rule false 0 = false) (state : Config)
    (column : Int) (tail : Nat) (y : Int) (clear : CutClear state column (tail+1) y) :
    CutClear (step rule state) (column+1) tail y := by
  intro x row along before below above
  have vacant : step rule state (x,row) = step rule emptyConfig (x,row) := by
    apply step_local
    rintro ⟨a,b⟩ nearby
    exact clear a b (by omega) (by omega) (by omega) (by omega)
  rw [vacant,step_empty rule quiet]
  rfl

/-- A clearance certificate remains valid as the cut moves along the
    same maximum-speed ray and the remaining cone shrinks. -/
theorem CutClear.later (rule : Rule) (quiet : rule false 0 = false) (state : Config)
    (column : Int) (advance tail : Nat) (y : Int) (clear : CutClear state column (tail+advance) y) :
    CutClear (evolve rule advance state) (column+(advance : Int)) tail y := by
  induction advance generalizing tail with
  | zero => simpa only [Nat.add_zero,Int.natCast_zero,Int.add_zero,evolve] using clear
  | succ elapsed next =>
    have before : CutClear state column (tail+1+elapsed) y := by
      simpa only [show tail+1+elapsed = tail+(elapsed+1) by omega] using clear
    have staged := next (tail+1) before
    have advanced := staged.advance rule quiet _ _ _ _
    have place : column+((elapsed+1 : Nat) : Int) = column+(elapsed : Int)+1 := by omega
    simpa only [evolve,place] using advanced

def clearBy (rule : Rule) (seed : Config) (time stage : Nat) (y : Int) : Prop :=
  CutClear (evolve rule stage seed) (stage : Int) (time-stage) y

theorem clearBy_later (rule : Rule) (quiet : rule false 0 = false) (seed : Config)
    (time early late : Nat) (y : Int) (order : early ≤ late) (withinTime : late ≤ time)
    (earlier : clearBy rule seed time early y) : clearBy rule seed time late y := by
  have span : time-late+(late-early) = time-early := by omega
  have past : CutClear (evolve rule early seed) (early : Int) ((time-late)+(late-early)) y := by
    rw [span]
    exact earlier
  have full := past.later rule quiet _ _ _ _ _
  have newTime : early+(late-early) = late := by omega
  have newCol : (early : Int)+((late-early : Nat) : Int) = (late : Int) := by omega
  rw [← evolve_add,newTime,newCol] at full
  exact full

theorem clearBy_exists_iff_latest (rule : Rule) (quiet : rule false 0 = false) (seed : Config)
    (time first last : Nat) (y : Int) (order : first ≤ last) (withinTime : last ≤ time) :
    (∃ stage, first ≤ stage ∧ stage ≤ last ∧ clearBy rule seed time stage y) ↔ clearBy rule seed time last y := by
  exact ⟨fun ⟨stage,_,earlier,clear⟩ => clearBy_later rule quiet seed time stage last y earlier withinTime clear,
    fun clear => ⟨last,order,Nat.le_refl _,clear⟩⟩

/-- Every point of an intermediate front inside the cone is the
    conjunction of its own interval on the earlier cleared column. -/
theorem CutClear.subfront (rule : Rule) (supported : rule = life ∨ rule = highLife) (state : Config)
    (column : Int) (tail elapsed : Nat) (y row : Int) (clear : CutClear state column tail y)
    (lo : y-(tail : Int)+(elapsed : Int) ≤ row) (hi : row ≤ y+(tail : Int)-(elapsed : Int)) :
    evolve rule elapsed state (column+(elapsed : Int),row) = true ↔
    ∀ j, row-(elapsed : Int) ≤ j → j ≤ row+(elapsed : Int) → state (column,j) = true := by
  apply cut_clear_exact rule supported
  intro x j past close lower upper
  exact clear x j past (by omega) (by omega) (by omega)

end CVLab.CausalColumnSeam

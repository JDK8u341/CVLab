import CVLab.QuietSeamSecondBank
import CVLab.QuietSeamBankGrammar

namespace CVLab.CausalColumnSeam.SecondCut

open QuietProbe (BankForm)

theorem physical_place (q : QuietProbe.Observation width) (offset : Nat) (fits : offset+width ≤ span)
    (high : Bool) (origin : Int) (line : Int → Bool) (rows : Int → Row) :
    physical (q.place offset fits) high origin line rows ↔ physical q high (origin+(offset : Int)) line rows := by
  have center : origin+((offset+q.center : Nat) : Int) = origin+(offset : Int)+(q.center : Int) := by omega
  simp only [physical,QuietProbe.Observation.inCone,QuietProbe.Observation.place,center]

def solveForm (form : BankForm Slot span) (bindings : ∀ {n}, Slot n → List (QuietProbe.Observation n))
    (high : Bool) (origin : Int) (line : Int → Bool) : Bool := solveBank high origin line (form.compile bindings)

theorem solveForm_exact (form : BankForm Slot span) (bindings : ∀ {n}, Slot n → List (QuietProbe.Observation n))
    (high : Bool) (origin : Int) (line : Int → Bool) :
    solveForm form bindings high origin line = true ↔
      ∃ rows : Int → Row, form.HoldsWith bindings (fun q atY => physical q high atY line rows) origin := by
  rw [solveForm,solveBank_exact]
  exact exists_congr (fun rows => form.compile_with bindings (fun q atY => physical q high atY line rows)
    (fun q off fits atY => physical_place q off fits high atY line rows) origin)

theorem solveForm_substitute (form : BankForm Slot span) (replace : ∀ {n}, Slot n → BankForm Next n)
    (bindings : ∀ {n}, Next n → List (QuietProbe.Observation n)) (high : Bool) (origin : Int) (line : Int → Bool) :
    solveForm (form.substitute replace) bindings high origin line =
      solveForm form (fun name => (replace name).compile bindings) high origin line := by
  simp only [solveForm,BankForm.compile_substitute]

end CVLab.CausalColumnSeam.SecondCut

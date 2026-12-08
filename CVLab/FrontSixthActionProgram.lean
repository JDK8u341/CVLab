import CVLab.FrontFifthActionProgram
import CVLab.FrontSixthActionNormal

namespace CVLab.FrontSixth.History.ActionProgram

open SharedProgram
open FrontFifth.History

abbrev Op (high : Bool) (t : Nat) := OrdinalActionProgram.Op (CompactCode high t)

def reader (program : BlockProgram high t) (late : 60 ≤ t) :
    OrdinalActionProgram.Reader (shortCount high (phaseOf t)) t Response where
  ordinal := program.ordinal late
  decode := program.catalog.decode late
  observe := Obs high t
  exact := program.catalog.exact late

abbrev double (high : Bool) (t : Nat) (e : Nat) :
    Program (Op high t) (.action :: Γ) .action :=
  OrdinalActionProgram.double (CompactCode high t) e

/-- The executable graph evaluates each node once. Its reference semantics
    interprets actions as input block lists and histories as physical rows. -/
theorem eval_closed (program : BlockProgram high t) (late : 60 ≤ t)
    (graph : Program (Op high t) [] .response) :
    graph.eval (OrdinalActionProgram.interpret (reader program late)) .nil =
      graph.eval (OrdinalActionProgram.physical (fun code => (program.witness code).representative t)
        (Obs high t)) .nil :=
  OrdinalActionProgram.eval_closed (reader program late) graph

end CVLab.FrontSixth.History.ActionProgram

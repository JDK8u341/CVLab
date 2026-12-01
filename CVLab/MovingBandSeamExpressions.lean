import CVLab.SharedProgram
import CVLab.MovingBandSeamChain

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand.SeamChain.Expressions

open SharedProgram

inductive Kind where
  | layout | selected | window

def Value (width : Nat) (rule : Rule) : Kind → Type
  | .layout => Checked rule width
  | .selected => Int × MovingBand width
  | .window => List Bool

/-- A readout parameter is a generation and a column in the moving frame. -/
abbrev Read := Nat × Nat

inductive Op (width : Nat) (rule : Rule) : List Kind → Kind → Type
  | literal (layout : Checked rule width) : Op width rule [] .layout
  | select (row : Int) : Op width rule [.layout] .selected
  | read (queries : List Read) : Op width rule [.selected] .window

def interpret : Interpreter (Op width rule) (Value width rule)
  | _,_,.literal layout,.nil => layout
  | _,_,.select row,.cons layout .nil => (row,layout.val.donorAt row)
  | _,_,.read queries,.cons (row,donor) .nil =>
    queries.map fun (time,col) => queryDonor donor rule time row col

abbrev Expr (width : Nat) (rule : Rule) := Program (Op width rule)

def encode (valid : Checked rule width) : Expr width rule [] .layout :=
  .node (.literal valid) .nil (.ret .here)

def value (state : Expr width rule [] .layout) : Checked rule width :=
  Program.eval (Value := Value width rule) interpret .nil state

def decode (column : Int) (state : Expr width rule [] .layout) : Config :=
  (value state).val.decode column

def readRow (row : Int) (queries : List Read) : Expr width rule [.layout] .window :=
  .node (.select row) (.cons .here .nil)
    (.node (.read queries) (.cons .here .nil) (.ret .here))

theorem readRow_exact (supported : rule = life ∨ rule = highLife)
    (state : Expr width rule [] .layout) (column row : Int) (queries : List Read) :
    (state.bind (readRow row queries)).eval interpret .nil =
      queries.map (fun (time,col) =>
        evolve rule time (decode column state) (column+(time : Int)+(col : Int),row)) := by
  rw [Program.eval_bind]
  let layout := value state
  change queries.map (fun (time,col) => layout.val.query rule time row col) = _
  apply List.map_congr_left
  intro query _
  exact layout.val.query_physical rule supported layout.property column row query.1 query.2

def selections : Op width rule inputs output → Nat
  | .select _ => 1
  | _ => 0

theorem readRow_selections (state : Expr width rule [] .layout) (row : Int) (queries : List Read) :
    (state.bind (readRow row queries)).instructionCost selections =
      state.instructionCost selections+1 :=
  Program.bind_instructionCost state (readRow row queries) selections

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand.SeamChain.Expressions

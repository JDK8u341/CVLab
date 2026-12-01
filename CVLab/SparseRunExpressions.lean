import CVLab.SharedProgram
import CVLab.SparseRunSearch

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse.SparseInterval.Runs
namespace Expressions

open SharedProgram

abbrev Layout := { plan : Plan // plan.Separated }

inductive Kind where
  | layout | observation | pair

def Value : Kind → Type
  | .layout => Layout
  | .observation => Observation
  | .pair => Observation × Observation

inductive Op : List Kind → Kind → Type
  | literal (layout : Layout) : Op [] .layout
  | read (probe : Probe) : Op [.layout] .observation
  | pair : Op [.observation,.observation] .pair

def interpret : Interpreter Op Value
  | _,_,.literal layout,.nil => layout
  | _,_,.read probe,.cons layout .nil => layout.val.observe probe
  | _,_,.pair,.cons left (.cons right .nil) => (left,right)

abbrev Expr := Program Op

def encode (layout : Layout) : Expr [] .layout :=
  .node (.literal layout) .nil (.ret .here)

def value (expr : Expr [] .layout) : Layout := Program.eval (Value := Value) interpret .nil expr

def decode (column : Int) (expr : Expr [] .layout) : Config :=
  installs column (value expr).val.seed

theorem decode_encode (column : Int) (layout : Layout) :
    decode column (encode layout) = installs column layout.val.seed := rfl

def admit (probes : List Probe) : Option (Expr [] .layout) :=
  match found : solve probes with
  | none => none
  | some plan => some (encode ⟨plan,(solve_replays probes plan found false 0).1⟩)

theorem admit_complete (high : Bool) (column : Int) (probes : List Probe) :
    (admit probes).isSome = true ↔ PhysicalFits high column probes := by
  rw [← solve_physical high column probes]
  unfold admit
  split <;> simp_all

theorem admit_replays (high : Bool) (column : Int) (probes : List Probe)
    (expr : Expr [] .layout) (admitted : admit probes = some expr) :
    ∀ probe ∈ probes,
      probe.accepts.test (seen (physicalTracks high (decode column expr) column probe.time) probe.row) = true := by
  unfold admit at admitted
  split at admitted
  · contradiction
  · rename_i plan found
    cases Option.some.inj admitted
    exact (solve_replays probes plan found high column).2

def samplePair (first second : Probe) : Expr [.layout] .pair :=
  .node (.read first) (.cons .here .nil)
    (.node (.read second) (.cons (.there .here) .nil)
      (.node .pair (.cons (.there .here) (.cons .here .nil)) (.ret .here)))

theorem samplePair_exact (high : Bool) (column : Int) (expr : Expr [] .layout) (first second : Probe) :
    (expr.bind (samplePair first second)).eval interpret .nil =
      (seen (physicalTracks high (decode column expr) column first.time) first.row,
       seen (physicalTracks high (decode column expr) column second.time) second.row) := by
  rw [Program.eval_bind]
  change ((value expr).val.observe first,(value expr).val.observe second) = _
  exact Prod.ext ((value expr).val.observe_physical (value expr).property first high column)
    ((value expr).val.observe_physical (value expr).property second high column)

end Expressions
end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse.SparseInterval.Runs

import CVLab.SharedProgram
import CVLab.SparseRunIndex

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse.SparseInterval.Runs
namespace Expressions

open SharedProgram

abbrev Layout := { plan : Plan // plan.Separated }

inductive Kind where
  | layout | index | row | observation | pair | window

def Value : Kind → Type
  | .layout => Layout
  | .index => LayoutIndex
  | .row => LocatedRow
  | .observation => Observation
  | .pair => Observation × Observation
  | .window => List Observation

inductive Op : List Kind → Kind → Type
  | literal (layout : Layout) : Op [] .layout
  | read (probe : Probe) : Op [.layout] .observation
  | pair : Op [.observation,.observation] .pair
  | prepare : Op [.layout] .index
  | locate (row : Int) : Op [.index] .row
  | sample (probe : Probe) : Op [.index] .observation
  | sampleWindow (probes : List Probe) : Op [.index] .window
  | sampleTimes (times : List Nat) : Op [.row] .window

def interpret : Interpreter Op Value
  | _,_,.literal layout,.nil => layout
  | _,_,.read probe,.cons layout .nil => layout.val.observe probe
  | _,_,.pair,.cons left (.cons right .nil) => (left,right)
  | _,_,.prepare,.cons layout .nil => layout.val.index layout.property
  | _,_,.locate row,.cons index .nil => index.locate row
  | _,_,.sample probe,.cons index .nil => index.observe probe
  | _,_,.sampleWindow probes,.cons index .nil => probes.map index.observe
  | _,_,.sampleTimes times,.cons row .nil => times.map row.read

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

def prepare : Expr (.layout::Γ) .index :=
  .node .prepare (.cons .here .nil) (.ret .here)

private def indexPair (first second : Probe) : Expr (.index::Γ) .pair :=
  .node (.sample first) (.cons .here .nil)
    (.node (.sample second) (.cons (.there .here) .nil)
      (.node .pair (.cons (.there .here) (.cons .here .nil)) (.ret .here)))

def indexedPair (first second : Probe) : Expr [.layout] .pair :=
  prepare.bind (indexPair first second)

def indexedWindow (probes : List Probe) : Expr [.layout] .window :=
  .node .prepare (.cons .here .nil)
    (.node (.sampleWindow probes) (.cons .here .nil) (.ret .here))

def indexedTimes (row : Int) (times : List Nat) : Expr [.layout] .window :=
  .node .prepare (.cons .here .nil)
    (.node (.locate row) (.cons .here .nil)
      (.node (.sampleTimes times) (.cons .here .nil) (.ret .here)))

def indexBuilds : Op inputs output → Nat
  | .prepare => 1
  | _ => 0

def rowLookups : Op inputs output → Nat
  | .locate _ => 1
  | .sample _ => 1
  | .sampleWindow probes => probes.length
  | _ => 0

theorem indexedPair_cost (expr : Expr [] .layout) (first second : Probe) :
    (expr.bind (indexedPair first second)).instructionCost indexBuilds = expr.instructionCost indexBuilds+1 ∧
    (expr.bind (indexedPair first second)).instructionCost rowLookups = expr.instructionCost rowLookups+2 := by
  simp only [Program.bind_instructionCost]
  exact ⟨rfl,rfl⟩

theorem indexedWindow_cost (expr : Expr [] .layout) (probes : List Probe) :
    (expr.bind (indexedWindow probes)).instructionCost indexBuilds = expr.instructionCost indexBuilds+1 ∧
    (expr.bind (indexedWindow probes)).instructionCost rowLookups = expr.instructionCost rowLookups+probes.length := by
  simp only [Program.bind_instructionCost]
  exact ⟨rfl,by simp [indexedWindow,Program.instructionCost,rowLookups]⟩

theorem indexedTimes_cost (expr : Expr [] .layout) (row : Int) (times : List Nat) :
    (expr.bind (indexedTimes row times)).instructionCost indexBuilds = expr.instructionCost indexBuilds+1 ∧
    (expr.bind (indexedTimes row times)).instructionCost rowLookups = expr.instructionCost rowLookups+1 := by
  simp only [Program.bind_instructionCost]
  exact ⟨rfl,rfl⟩

theorem indexedPair_rewrite (expr : Expr [] .layout) (first second : Probe) :
    (expr.bind (indexedPair first second)).eval interpret .nil =
      (expr.bind (samplePair first second)).eval interpret .nil := by
  simp only [Program.eval_bind]
  let layout := value expr
  change (layout.val.index layout.property |>.observe first,layout.val.index layout.property |>.observe second) =
    (layout.val.observe first,layout.val.observe second)
  rw [Plan.index_observe,Plan.index_observe]

theorem indexedWindow_exact (high : Bool) (column : Int) (expr : Expr [] .layout) (probes : List Probe) :
    (expr.bind (indexedWindow probes)).eval interpret .nil =
      probes.map (fun probe =>
        seen (physicalTracks high (decode column expr) column probe.time) probe.row) := by
  rw [Program.eval_bind]
  let layout := value expr
  change probes.map (layout.val.index layout.property).observe = _
  apply List.map_congr_left
  intro probe _
  exact layout.val.index_physical layout.property probe high column

theorem indexedTimes_exact (high : Bool) (column : Int) (expr : Expr [] .layout) (row : Int) (times : List Nat) :
    (expr.bind (indexedTimes row times)).eval interpret .nil =
      times.map (fun time => seen (physicalTracks high (decode column expr) column time) row) := by
  rw [Program.eval_bind]
  let layout := value expr
  change times.map ((layout.val.index layout.property).locate row).read = _
  apply List.map_congr_left
  intro time _
  exact layout.val.index_physical layout.property ⟨time,row,⟨false,false,false,false⟩⟩ high column

end Expressions
end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse.SparseInterval.Runs

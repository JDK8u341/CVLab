import CVLab.SharedProgram
import CVLab.SparseIntervalInverse
import CVLab.OneColumnTimeSchedule

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse.SparseInterval
namespace Expressions

open SharedProgram

inductive Kind where
  | endpoints | observation | pair

def Value : Kind → Type
  | .endpoints => Int × Int
  | .observation => Observation
  | .pair => Observation × Observation

inductive Op : List Kind → Kind → Type
  | literal (lo hi : Int) : Op [] .endpoints
  | read (time : Nat) (row : Int) : Op [.endpoints] .observation
  | pair : Op [.observation,.observation] .pair

def interpret : Interpreter Op Value
  | _,_,.literal lo hi,.nil => (lo,hi)
  | _,_,.read time row,.cons (lo,hi) .nil => seen (phasePredict time lo hi) row
  | _,_,.pair,.cons first (.cons second .nil) => (first,second)

abbrev Expr := Program Op

def encode (ends : Int × Int) : Expr [] .endpoints :=
  .node (.literal ends.1 ends.2) .nil (.ret .here)

def endpoints (expr : Expr [] .endpoints) : Int × Int :=
  expr.eval interpret .nil

theorem endpoints_encode (ends : Int × Int) :
    endpoints (encode ends) = ends := rfl

def decode (column : Int) (expr : Expr [] .endpoints) : Config :=
  let ends := endpoints expr
  installs column (interval ends.1 ends.2)

theorem decode_encode (column : Int) (ends : Int × Int) :
    decode column (encode ends) = installs column (interval ends.1 ends.2) := rfl

/-- Solve while admitting a program. Evaluation of an admitted program never runs
    a search, and every reference to the solution uses the same endpoint value. -/
def admit (probes : List Probe) : Option (Expr [] .endpoints) :=
  (solveAny probes).map encode

theorem admit_sound (probes : List Probe) (expr : Expr [] .endpoints)
    (admitted : admit probes = some expr) :
    score probes (endpoints expr) = true := by
  obtain ⟨ends,found,rfl⟩ := Option.map_eq_some'.mp admitted
  exact (solve_sound (domain probes) probes ends found).2

theorem admit_complete (probes : List Probe) :
    (admit probes).isSome = true ↔ ∃ ends : Int × Int, score probes ends = true := by
  rw [← solveAny_exists]
  unfold admit
  cases solveAny probes <;> rfl

theorem read_exact (high : Bool) (column : Int) (expr : Expr [] .endpoints) (probe : Probe) :
    probe.read (endpoints expr) =
      seen (physicalTracks high (decode column expr) column probe.time) probe.row := by
  unfold decode Probe.read
  rw [TimeSchedule.installs_score,phasePredict_exact]
  rfl

theorem admit_replays (high : Bool) (column : Int) (probes : List Probe) (expr : Expr [] .endpoints)
    (admitted : admit probes = some expr) (probe : Probe) (listed : probe ∈ probes) :
    probe.accepts.test (seen (physicalTracks high (decode column expr) column probe.time) probe.row) = true := by
  rw [← read_exact]
  exact List.all_eq_true.mp (admit_sound probes expr admitted) probe listed

def samplePair (first second : Probe) : Expr [.endpoints] .pair :=
  .node (.read first.time first.row) (.cons .here .nil)
    (.node (.read second.time second.row) (.cons (.there .here) .nil)
      (.node .pair (.cons (.there .here) (.cons .here .nil)) (.ret .here)))

theorem samplePair_exact (high : Bool) (column : Int) (expr : Expr [] .endpoints) (first second : Probe) :
    (expr.bind (samplePair first second)).eval interpret .nil =
      (seen (physicalTracks high (decode column expr) column first.time) first.row,
       seen (physicalTracks high (decode column expr) column second.time) second.row) := by
  rw [Program.eval_bind,← read_exact high column expr first,← read_exact high column expr second]
  rfl

end Expressions
end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse.SparseInterval

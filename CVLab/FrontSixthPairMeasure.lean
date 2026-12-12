import CVLab.FrontSixthRelativeMultiplicity

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

open SharedProgram
open FrontFifth.History.OrdinalActionProgram (Kind)
open Graph (Value)
open NaturalGraph (runWidth runPlaced runRelative)
open Multiplicity (mapEnv lookup_map)
open Universal (distance)

variable {Γ : List Kind}

structure Plan where
  constant : Nat
  left : Nat
  right : Nat
  deriving Repr, DecidableEq

def Plan.atWidth (p : Plan) (u v : Nat) := p.constant + p.left*u + p.right*v

theorem Plan.atWidth_add (p : Plan) (u v i j : Nat) :
    p.atWidth (u+i) (v+j) = p.atWidth u v + p.left*i + p.right*j := by
  simp only [atWidth,Nat.mul_add]
  omega

private def fixed (n : Nat) : Plan := ⟨n,0,0⟩

private def add (x y : Plan) : Plan :=
  ⟨x.constant+y.constant,x.left+y.left,x.right+y.right⟩

/-- The first reference has weight (1,0), the second (0,1). Reusing a
    predecessor adds its weights once per operand, even for equal operands. -/
def measure (graph : Program (ActionProgram.Op high t) (.action :: .action :: Γ) .action)
    (widths : Env (Value Nat) Γ) : Plan :=
  graph.eval (Value := Value Plan) (s := .action) (Graph.project (fun _ n => fixed n) add)
    (.cons (s := .action) (Plan.mk 0 1 0)
      (.cons (s := .action) (Plan.mk 0 0 1) (mapEnv fixed widths)))

theorem width_eq (graph : Program (ActionProgram.Op high t) (.action :: .action :: Γ) .action)
    (widths : Env (Value Nat) Γ) (u v : Nat) :
    runWidth graph (.cons u (.cons v widths)) = (measure graph widths).atWidth u v := by
  refine Graph.simulate (fun n p => n = p.atWidth u v) (fun _ n => n) Nat.add
    (fun _ n => fixed n) add ?_ ?_ graph (.cons u (.cons v widths))
    (.cons (s := .action) (Plan.mk 0 1 0)
      (.cons (s := .action) (Plan.mk 0 0 1) (mapEnv fixed widths))) ?_
  · intro _ n
    simp [Plan.atWidth,fixed]
  · intro x y a b left right
    change x+y = (add a b).atWidth u v
    rw [left,right]
    simp only [Plan.atWidth,add,Nat.add_mul]
    omega
  · intro k r
    cases k with
    | action =>
      cases r with
      | here => simp [Graph.related,Env.lookup,Plan.atWidth]
      | there r =>
        cases r with
        | here => simp [Graph.related,Env.lookup,Plan.atWidth]
        | there r =>
          change widths.lookup r = ((mapEnv fixed widths).lookup r).atWidth u v
          rw [lookup_map]
          simp [Plan.atWidth,fixed]
    | history | response => trivial

theorem span_eq (graph : Program (ActionProgram.Op high t) (.action :: .action :: Γ) .action)
    (inputs : Env (Value Input) Γ) (a b : Input) :
    FrontStream.span (Graph.expand graph (.cons a (.cons b inputs))) =
      (measure graph (mapEnv FrontStream.span inputs)).atWidth
        (FrontStream.span a) (FrontStream.span b) := by
  rw [← width_eq]
  exact (NaturalGraph.runWidth_exact graph _ _ (lookup_map FrontStream.span
    (.cons (s := .action) a (.cons (s := .action) b inputs)))).symm

/-- The fixed tail environment holds layout codes. -/
def plan (graph : Program (ActionProgram.Op high t) (.action :: .action :: Γ) .action)
    (codes : Env (Value Nat) Γ) := measure graph (mapEnv distance codes)

theorem plan_eq (graph : Program (ActionProgram.Op high t) (.action :: .action :: Γ) .action)
    (codes : Env (Value Nat) Γ) (x y : Nat) :
    distance (runPlaced graph (.cons x (.cons y codes))) =
      (plan graph codes).atWidth (distance x) (distance y) := by
  rw [Multiplicity.placed_width]
  exact width_eq graph _ _ _

theorem relative_eq (graph : Program (ActionProgram.Op high t) (.action :: .action :: Γ) .action)
    (codes : Env (Value Nat) Γ) (x y : Nat) :
    Universal.forget (runPlaced graph (.cons x (.cons y codes))) =
      runRelative graph (.cons (Universal.forget x)
        (.cons (Universal.forget y) (mapEnv Universal.forget codes))) :=
  (NaturalGraph.run_forget graph (.cons x (.cons y codes)) _ (lookup_map Universal.forget
    (.cons (s := .action) x (.cons (s := .action) y codes)))).symm

/-- A pair of input witnesses determines the placement of the common
    relative result. No distinctness of the two relative codes is needed. -/
theorem lift_output (graph : Program (ActionProgram.Op high t) (.action :: .action :: Γ) .action)
    (codes : Env (Value Nat) Γ) (first : Universal.forget x = a) (second : Universal.forget y = b)
    (length : (plan graph codes).atWidth (distance x) (distance y) = target) :
    Universal.lift? (runRelative graph (.cons a (.cons b (mapEnv Universal.forget codes)))) target =
      some (runPlaced graph (.cons x (.cons y codes))) := by
  rw [Universal.lift_some,relative_eq,first,second,plan_eq,length]
  exact ⟨rfl,rfl⟩

theorem lift_plan (graph : Program (ActionProgram.Op high t) (.action :: .action :: Γ) .action)
    (codes : Env (Value Nat) Γ) (first : Universal.lift? a u = some x)
    (second : Universal.lift? b v = some y) :
    Universal.lift? (runRelative graph (.cons a (.cons b (mapEnv Universal.forget codes))))
      ((plan graph codes).atWidth u v) = some (runPlaced graph (.cons x (.cons y codes))) := by
  obtain ⟨ax,ux⟩ := (Universal.lift_some _ _ _).mp first
  obtain ⟨by',vy⟩ := (Universal.lift_some _ _ _).mp second
  exact lift_output _ _ ax by' (by rw [ux,vy])

/-- Intentionally identifying both references gives a one-input graph
    with exactly the same instructions. -/
def diagonal : Renaming (.action :: .action :: Γ) (.action :: Γ) :=
  Renaming.attach .here (fun r => r)

theorem diagonal_width (graph : Program (ActionProgram.Op high t) (.action :: .action :: Γ) .action)
    (widths : Env (Value Nat) Γ) (w : Nat) :
    runWidth (graph.rename diagonal) (.cons w widths) = runWidth graph (.cons w (.cons w widths)) := by
  unfold runWidth
  apply Program.eval_rename
  intro k r
  cases r <;> rfl

/-- Once the slots are identified, their two multiplicities add. The
    equality of the assigned widths alone does not change the graph. -/
theorem diagonal_measure (graph : Program (ActionProgram.Op high t) (.action :: .action :: Γ) .action)
    (widths : Env (Value Nat) Γ) :
    Multiplicity.measure (graph.rename diagonal) widths =
      ⟨(measure graph widths).constant,(measure graph widths).left+(measure graph widths).right⟩ := by
  have zero := diagonal_width graph widths 0
  have one := diagonal_width graph widths 1
  rw [Multiplicity.width_eq,width_eq] at zero one
  cases val : Multiplicity.measure (graph.rename diagonal) widths with
  | mk c k =>
    simp only [val,Multiplicity.Affine.atWidth,Plan.atWidth,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
      at zero one
    simp only [Multiplicity.Affine.mk.injEq]
    omega

theorem weights_le (graph : Program (ActionProgram.Op high t) (.action :: .action :: Γ) .action)
    (widths : Env (Value Nat) Γ) :
    (measure graph widths).left + (measure graph widths).right ≤ 2^graph.nodes := by
  have bound := Multiplicity.uses_le (graph.rename diagonal) widths
  rw [diagonal_measure,Program.rename_nodes] at bound
  exact bound

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

import CVLab.FrontSeventhAction
import CVLab.FrontSeventhBlocks

namespace CVLab.FrontSeventh

open FrontStream (span)
open Tail (Input seed)
open PeriodicColumns (rowSeed planarRule)

/-- The executable tree has no input-size, span or multiplicity restrictions.
    Its interpretation always places the cut immediately after the input. -/
inductive Recipe where
  | atom (blocks : Input)
  | append (left right : Recipe)
  | times (body : Recipe) (count : Nat)

namespace Recipe

/-- Semantics only. Never evaluated by the compiler or point reader. -/
def expand : Recipe → Input
  | .atom u => u
  | .append l r => l.expand ++ r.expand
  | .times body n => Action.copies body.expand n

/-- The compiler keeps at most six runs per result, including the root. -/
def compile : Recipe → Input
  | .atom u => Window.compress u
  | .append l r => Action.join l.compile r.compile
  | .times body n => Action.power body.compile n

theorem compile_exact (recipe : Recipe) : Equivalent recipe.expand recipe.compile := by
  induction recipe with
  | atom u => exact Window.compress_exact u
  | append l r a b => exact Action.join_exact a b
  | times body n h =>
    exact (Action.copies_congr h n).trans (Action.power_exact body.compile n)

theorem compile_size (recipe : Recipe) : recipe.compile.length ≤ 6 := by
  cases recipe with
  | atom u => exact Window.compress_size u
  | append l r => exact Action.join_size _ _
  | times body n => exact (Action.power_size body.compile n).2

theorem compile_span (recipe : Recipe) : span recipe.compile = span recipe.expand :=
  recipe.compile_exact.1.symm

/-- Blank exterior point query at a nonnegative offset on the seventh line.
    The age proof is erased. This reader never calls `expand`. -/
def jump (recipe : Recipe) (high : Bool) (t off : Nat) (_late : 77 ≤ t) : Bool :=
  Blocks.jump high recipe.compile t ((off : Int)-t)

/-- Final end-to-end result in ordinary, unbounded two-dimensional dynamics. -/
theorem jump_exact (recipe : Recipe) (high : Bool) (t off : Nat) (late : 77 ≤ t) :
    recipe.jump high t off late =
      evolve (planarRule high) t
        (rowSeed 0 (seed (fun _ => false) (fun _ => false) recipe.expand))
        ((off : Int)-t, -(t : Int)+6) := by
  rw [jump,Blocks.jump_exact,← recipe.compile_exact.2 _ _ high t off late,read_planar]

end Recipe
end CVLab.FrontSeventh

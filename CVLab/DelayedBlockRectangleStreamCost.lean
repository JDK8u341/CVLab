import CVLab.DelayedBlockRectangleStream

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Stream

open OnlineUnionFold

def Axis.runCount (a : Axis n) := a.val.runs.length

private theorem merge_subadd (a b : Axis n) : (a.merge b).runCount ≤ a.runCount + b.runCount :=
  unionRuns_length_le a.val b.val

/-- The accepted references, used only to state bounds for the streaming implementation. -/
def hits (input : Axis l) (tiles : List (Tile l r)) : List (Axis r) :=
  tiles.filterMap (Tile.selection input)

theorem project_stack (input : Axis l) (tiles : List (Tile l r)) (s : Stack (Axis r)) :
    tiles.foldl (acceptTile input) s = (hits input tiles).foldl (push Axis.merge) s :=
  fold_select Axis.merge (Tile.selection input) tiles s

/-- Follow the same decisions and binary merges as the evaluator, charging each
    merge by the two argument masses. This instrument is outside the decoder. -/
def projectCharge (input : Axis l) (mass : Axis r → Nat) (s : Stack (Axis r)) : List (Tile l r) → Nat
  | [] => finishCharge Axis.merge mass s
  | t :: ts =>
    match t.selection input with
    | none => projectCharge input mass s ts
    | some x => pushCharge Axis.merge mass s x + projectCharge input mass (push Axis.merge s x) ts

theorem projectCharge_eq (input : Axis l) (mass : Axis r → Nat) (tiles : List (Tile l r)) (s : Stack (Axis r)) :
    projectCharge input mass s tiles = totalCharge Axis.merge mass s (hits input tiles) := by
  induction tiles generalizing s with
  | nil => rfl
  | cons t ts ih => cases h : t.selection input <;> simp [projectCharge,h,hits,List.filterMap_cons,totalCharge,ih]

theorem project_merge_charge (input : Axis l) (tiles : List (Tile l r)) :
    projectCharge input Axis.runCount [] tiles ≤
      ((hits input tiles).length.log2+1)*((hits input tiles).map Axis.runCount).sum := by
  rw [projectCharge_eq]
  exact charge_bound Axis.merge Axis.runCount merge_subadd _

/-- The constant unit mass counts the two operands of every binary merge,
    even when one or both axes have no runs. -/
theorem project_merge_count (input : Axis l) (tiles : List (Tile l r)) :
    projectCharge input (fun _ => 1) [] tiles = 2*((hits input tiles).length-1) := by
  rw [projectCharge_eq,merge_count_exact]

/-- Apply to any prefix of an input stream, before finalization. -/
theorem project_live (input : Axis l) (tiles : List (Tile l r)) :
    (tiles.foldl (acceptTile input) []).length ≤ (hits input tiles).length.log2+1 ∧
    live Axis.runCount (tiles.foldl (acceptTile input) []) ≤ ((hits input tiles).map Axis.runCount).sum := by
  rw [project_stack]
  constructor
  · have trimmed := trimmed_fold Axis.merge (hits input tiles) [] (by trivial)
    simpa [count_fold,count] using stack_length _ trimmed
  · simpa [live] using live_bound Axis.merge Axis.runCount merge_subadd (hits input tiles) []

theorem project_scan_bound (input : Axis l) (tiles : List (Tile l r)) :
    (tiles.map (fun t => scanOverlapCost input.val t.left.val)).sum ≤
      (tiles.map (fun t => input.runCount+t.left.runCount-1)).sum := by
  induction tiles with
  | nil => exact Nat.le_refl 0
  | cons t ts ih => exact Nat.add_le_add (scanOverlapCost_le input.val t.left.val) ih

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Stream

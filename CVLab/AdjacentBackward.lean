import CVLab.TwoAdjacentTiles
import CVLab.FourSlotStencil

namespace CVLab

open BoundaryMachine

private def lowRaw (state : Fin 512) : Fin 8 := ⟨state.val % 8, Nat.mod_lt _ (by decide)⟩

private theorem lowRaw_eq (state : Fin 512) : lowRaw state = chainRawToWest state :=
  (by decide +kernel : ∀ state : Fin 512, lowRaw state = chainRawToWest state) state

private def restoreRight (upper : Fin 64) (low : Fin 8) : Fin 512 :=
  ⟨8 * upper.val + low.val, by have := upper.isLt; have := low.isLt; omega⟩

private theorem restoreRight_correct (state : Fin 512) :
    restoreRight ⟨state.val / 8, by have := state.isLt; omega⟩ (lowRaw state) = state := by
  apply Fin.ext
  change 8 * (state.val / 8) + state.val % 8 = state.val
  omega

private def rightTargets (blocked : List AdjacentTileState) (left : Fin 512) : List (Fin 512) :=
  blocked.filterMap fun pair => if pair.1 = left then some pair.2 else none

private theorem same_target (blocked : List AdjacentTileState) (a b : Fin 512) :
    b ∈ rightTargets blocked a ↔ (a,b) ∈ blocked := by
  simp only [rightTargets, List.mem_filterMap]
  constructor
  · rintro ⟨⟨left, right⟩, present, found⟩
    by_cases same : left = a
    · simp [same] at found
      rwa [← same, ← found]
    · simp [same] at found
  · intro present
    exact ⟨(a,b), present, by simp⟩

private def backwardRow (rule : Rule) (blocked : List AdjacentTileState) (left : Fin 512) (u : Fin 2) (raw : Fin 8) : Bool :=
  let right := rightTargets blocked (chainStencilAdvance rule u 0 raw left)
  if right.isEmpty then true else
    (List.finRange 64).all fun upper =>
      let state := restoreRight upper raw
      (List.finRange 2).all fun v =>
        decide (chainStencilAdvance rule v (chainToEast left) 0 state ∈ right → (left,state) ∈ blocked)

/-- A reverse closure check first joins on the raw seam bits, avoiding full-board predecessor enumeration. -/
def verifyAdjacentBackwardOn (rule : Rule) (blocked : List AdjacentTileState) (leftStates : List (Fin 512)) : Bool :=
  leftStates.all fun left => (List.finRange 2).all fun u => (List.finRange 8).all (backwardRow rule blocked left u)

def verifyAdjacentBackward (rule : Rule) (blocked : List AdjacentTileState) : Bool :=
  verifyAdjacentBackwardOn rule blocked (List.finRange 512)

def adjacentLeftBlock (block : Fin 32) : List (Fin 512) :=
  (List.finRange 16).map fun low => ⟨16 * block.val + low.val, by have := block.isLt; have := low.isLt; omega⟩

theorem verifyAdjacentBackward_blocks (rule : Rule) (blocked : List AdjacentTileState)
    (checked : ∀ block : Fin 32, verifyAdjacentBackwardOn rule blocked (adjacentLeftBlock block) = true) :
    verifyAdjacentBackward rule blocked = true := by
  apply List.all_eq_true.mpr
  intro left _
  let block : Fin 32 := ⟨left.val / 16, by have := left.isLt; omega⟩
  let low : Fin 16 := ⟨left.val % 16, Nat.mod_lt _ (by decide)⟩
  have contains : left ∈ adjacentLeftBlock block := by
    apply List.mem_map.mpr
    refine ⟨low, mem_finRange low, Fin.ext ?_⟩
    change 16 * (left.val / 16) + left.val % 16 = left.val
    omega
  exact List.all_eq_true.mp (checked block) left contains

theorem verifiedAdjacentBackward (rule : Rule) (blocked : List AdjacentTileState)
    (checked : verifyAdjacentBackward rule blocked = true) (state : AdjacentTileState) (command : Fin 4)
    (hit : (twoAdjacentTiles rule).advance command state ∈ blocked) : state ∈ blocked := by
  let left := state.1
  let right := state.2
  let u := adjacentLeftDrive command
  let v := adjacentRightDrive command
  let raw := lowRaw right
  let targetLeft := chainStencilAdvance rule u 0 raw left
  let targets := rightTargets blocked targetLeft
  have row := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked left (mem_finRange left))
    u (mem_finRange u)) raw (mem_finRange raw)
  have tested : chainStencilAdvance rule v (chainToEast left) 0 right ∈ targets := by
    apply (same_target blocked targetLeft _).mpr
    simpa only [targetLeft, raw, lowRaw_eq, chainStencilAdvance_correct] using hit
  have notEmpty : ¬ targets.isEmpty := by
    intro empty
    have isNil := List.isEmpty_iff.mp empty
    rw [isNil] at tested
    exact List.not_mem_nil tested
  change (if targets.isEmpty then true else _) = true at row
  rw [if_neg notEmpty] at row
  let upper : Fin 64 := ⟨right.val / 8, by have := right.isLt; omega⟩
  have allowed := List.all_eq_true.mp (List.all_eq_true.mp row upper (mem_finRange upper)) v (mem_finRange v)
  have restore : restoreRight upper raw = right := restoreRight_correct right
  simp only [restore, decide_eq_true_eq] at allowed
  exact allowed tested

theorem verifiedAdjacentUnreachable (rule : Rule) (blocked : List AdjacentTileState)
    (checked : verifyAdjacentBackward rule blocked = true)
    (seedsOutside : ∀ s ∈ adjacentTileSeeds, s ∉ blocked) {state : AdjacentTileState} (inBlocked : state ∈ blocked) :
    ¬ (twoAdjacentTiles rule).ReachFrom adjacentTileSeeds state := by
  intro reached
  exact (reachFrom_invariant (twoAdjacentTiles rule) adjacentTileSeeds (· ∉ blocked) seedsOutside
    (fun s clear u enters => clear (verifiedAdjacentBackward rule blocked checked s u enters)) reached) inBlocked

end CVLab

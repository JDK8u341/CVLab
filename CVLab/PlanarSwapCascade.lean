import CVLab.PlanarGuardedSwap
import CVLab.CausalCircuitEmbedding

namespace CVLab

/-- Additional initial guards outside the swap footprint can prepare
    its output neighborhoods for a specific physical consumer. -/
def swapConsumerGuards : BinaryGate → List Point
  | .and => [(-4,-1),(-4,1),(-3,-4),(-2,-5),(-2,3),(-1,-4),(0,3),(1,-4),(2,-5),(2,-4)]
  | .xor => [(-3,-3),(-2,-4),(-2,-3),(-2,3),(0,-4),(0,3),(3,-4),(4,-4),(4,4),(5,1),(5,2),(5,3)]

def swapConsumerOutput : BinaryGate → Point
  | .and => (0,-1)
  | .xor => (1,0)

def swapCascadeSeed (gate : BinaryGate) (a b : Bool) : Config :=
  fun point => (swapConsumerGuards gate).contains point || guardedSwapSeed a b point

def setSwapExits (background : Config) (left right : Bool) : Config :=
  fun site => if site = (-1,0) then left else if site = (2,0) then right else background site

private theorem guards_disjoint (gate : BinaryGate) (point : Point)
    (near : within 2 (-1,0) point ∨ within 2 (2,0) point) : (swapConsumerGuards gate).contains point = false := by
  apply Bool.eq_false_iff.mpr
  intro attached
  have member := List.contains_iff_mem.mp attached
  have all : (swapConsumerGuards gate).all (fun point => decide (¬ within 2 (-1,0) point ∧ ¬ within 2 (2,0) point)) = true := by
    cases gate <;> decide +kernel
  have outside := of_decide_eq_true (List.all_eq_true.mp all point member)
  exact near.elim outside.1 outside.2

theorem swapCascade_twoTicks (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (gate : BinaryGate) (a b : Bool) :
    evolve rule 2 (swapCascadeSeed gate a b) (-1,0) = b ∧
      evolve rule 2 (swapCascadeSeed gate a b) (2,0) = a := by
  have swaps := guardedSwap_twoTicks rule supported a b
  have agrees (point : Point) (near : within 2 (-1,0) point ∨ within 2 (2,0) point) :
      swapCascadeSeed gate a b point = guardedSwapSeed a b point := by
    simp only [swapCascadeSeed,guards_disjoint gate point near,Bool.false_or]
  exact ⟨(evolve_local rule 2 (fun p near => agrees p (Or.inl near))).trans swaps.1,
    (evolve_local rule 2 (fun p near => agrees p (Or.inr near))).trans swaps.2⟩

private theorem replacing_exits_congr {radius : Nat} {center : Point} {first second : Config} (left right : Bool)
    (equiv : agreeWithin radius center first second) :
    agreeWithin radius center (setSwapExits first left right) (setSwapExits second left right) := by
  intro point near
  unfold setSwapExits
  split
  · rfl
  · split
    · rfl
    · exact equiv point near

private def cascadeReplay (rule : Rule) (gate : BinaryGate) (a b left right : Bool) : Bool :=
  let center := swapConsumerOutput gate
  let cut := directConeConfig rule center 2 2 (swapCascadeSeed gate a b)
  directConeConfig rule center 0 2 (setSwapExits cut left right) center

private theorem cascadeReplay_sound (rule : Rule) (gate : BinaryGate) (a b left right : Bool) :
    cascadeReplay rule gate a b left right = evolve rule 2
      (setSwapExits (evolve rule 2 (swapCascadeSeed gate a b)) left right) (swapConsumerOutput gate) := by
  let center := swapConsumerOutput gate
  let input := swapCascadeSeed gate a b
  let edited := setSwapExits (directConeConfig rule center 2 2 input) left right
  have after := directConeConfig_sound rule center 0 2 edited center (by omega)
  have before := replacing_exits_congr left right (directConeConfig_sound rule center 2 2 input)
  exact after.trans (evolve_local rule 2 before)

set_option maxHeartbeats 8000000 in
/-- The consumer computes its gate on the time-two physical exit cells.
    All four arbitrary replacements of those cells work for every choice
    of original input bits, while the rest of the cut stays as evolved. -/
theorem swapCascade_consumer (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (gate : BinaryGate) (a b left right : Bool) :
    evolve rule 2 (setSwapExits (evolve rule 2 (swapCascadeSeed gate a b)) left right) (swapConsumerOutput gate) =
      gate.eval left right := by
  rw [← cascadeReplay_sound]
  rcases supported with rfl | rfl <;> cases gate <;> cases a <;> cases b <;> cases left <;> cases right <;> decide +kernel

private theorem replacing_exits_unchanged (cut : Config) : setSwapExits cut (cut (-1,0)) (cut (2,0)) = cut := by
  funext point
  unfold setSwapExits
  split
  · rename_i same
    rw [same]
  · split
    · rename_i same
      rw [same]
    · rfl

/-- Connect the verified swap to its consumer with no intervention during
    evolution. The only original inputs are the two adjacent bits. -/
theorem swapCascade_fourTicks (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (gate : BinaryGate) (a b : Bool) :
    evolve rule 4 (swapCascadeSeed gate a b) (swapConsumerOutput gate) = gate.eval b a := by
  let input := swapCascadeSeed gate a b
  let cut := evolve rule 2 input
  have values := swapCascade_twoTicks rule supported gate a b
  change cut (-1,0) = b ∧ cut (2,0) = a at values
  have consumer := swapCascade_consumer rule supported gate a b (cut (-1,0)) (cut (2,0))
  change evolve rule 2 (setSwapExits cut (cut (-1,0)) (cut (2,0))) _ = _ at consumer
  rw [replacing_exits_unchanged] at consumer
  rw [values.1,values.2] at consumer
  change evolve rule 2 (evolve rule 2 input) _ = _ at consumer
  exact (congrFun (evolve_add rule 2 2 input) _).trans consumer

end CVLab

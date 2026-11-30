import CVLab.CornerInterfaceResults
import CVLab.ReachableFeedback

namespace CVLab

/-- One externally set cell drives the eight owned cells at each update. -/
def drivenCorner (rule : Rule) (driver : Point) : BoundaryMachine (Fin 256) (Fin 2) (Fin 32) :=
  patchMachine rule { cornerBoard with inlet := [driver] }

/-- At most three central live cells, with both side slots initially dead. -/
def drivenSeeds : List (Fin 256) :=
  ((List.finRange 64).filter fun state => decide (((List.range 6).filter state.val.testBit).length ≤ 3)).map
    fun state => ⟨state.val, by have := state.isLt; omega⟩

private def cornerCoreBits (state : Fin 256) : Fin 64 :=
  ⟨state.val % 64, Nat.mod_lt _ (by decide)⟩

def cornerSideBits (state : Fin 256) : Fin 4 :=
  ⟨state.val / 64, by have := state.isLt; omega⟩

def cornerLocalCode (state : Fin 256) : Fin 184 :=
  ⟨(LifeCornerOpen.code2 (cornerCoreBits state)).val + 46 * (cornerSideBits state).val, by
    have central := (LifeCornerOpen.code2 (cornerCoreBits state)).isLt
    have sides := (cornerSideBits state).isLt
    omega⟩

private def productCore (state : Fin 184) : Fin 46 := ⟨state.val % 46, Nat.mod_lt _ (by decide)⟩

private def productSides (state : Fin 184) : Fin 4 := ⟨state.val / 46, by have := state.isLt; omega⟩

private def productOutput (rule : Rule) (representative : Fin 46 → Fin 64) (state : Fin 184) : Fin 8 :=
  (openCorner rule).emit (representative (productCore state))

/-- Three-slot update with the driver at `(3,3)`. Only the right single-cell slot can read it. -/
def drivenProduct (rule : Rule) (representative : Fin 46 → Fin 64) : BoundaryMachine (Fin 184) (Fin 2) (Fin 32) where
  emit state :=
    let core := productOutput rule representative state
    let sides := productSides state
    ⟨core.val + 8 * sides.val, by have := core.isLt; have := sides.isLt; omega⟩
  advance command state :=
    let core := productOutput rule representative state
    let sides := productSides state
    let right := sides.val.testBit 0
    let top := sides.val.testBit 1
    let newRight := rule right (bit (core.val.testBit 1) + bit (core.val.testBit 2) + bit top + bit (command.val.testBit 0))
    let newTop := rule top (bit (core.val.testBit 0) + bit (core.val.testBit 2) + bit right)
    let next := LifeCornerOpen.code2 ((openCorner rule).advance sides (representative (productCore state)))
    ⟨next.val + 46 * (bit newRight + 2 * bit newTop), by
      have bound := next.isLt
      have range : ∀ a b : Bool, bit a + 2 * bit b ≤ 3 := by decide
      have limited := range newRight newTop
      omega⟩

set_option maxRecDepth 30000 in
private theorem adjacentDriver_checked : (drivenSeeds.all fun seed => decide (
    ∀ u : Fin 2, (drivenCorner life (2,3)).advance u seed = (drivenCorner highLife (2,3)).advance u seed ∧
      ∀ v : Fin 2, (drivenCorner life (2,3)).run seed [u,v] = (drivenCorner highLife (2,3)).run seed [u,v])) = true :=
  by decide +kernel

/-- Moving the driver one cell toward the corner makes the rules observable at the earliest word of length three. -/
theorem adjacentDriver_minimal_rule_difference :
    (∀ seed ∈ drivenSeeds, ∀ commands, commands.length < 3 →
      (drivenCorner life (2,3)).run seed commands = (drivenCorner highLife (2,3)).run seed commands) ∧
    (22 : Fin 256) ∈ drivenSeeds ∧
    (drivenCorner life (2,3)).emit ((drivenCorner life (2,3)).run 22 [0,1,1]) = 27 ∧
    (drivenCorner highLife (2,3)).emit ((drivenCorner highLife (2,3)).run 22 [0,1,1]) = 31 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro seed present commands short
  have agreement := of_decide_eq_true (List.all_eq_true.mp adjacentDriver_checked seed present)
  rcases commands with _ | ⟨u, _ | ⟨v, _ | tail⟩⟩
  · rfl
  · exact (agreement u).1
  · exact (agreement u).2 v
  · simp only [List.length_cons] at short
    omega

end CVLab

import CVLab.CellQueryPlan
import CVLab.DelayedBlockRectanglePhaseProbes

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.ThreeProbe

/-- The common clock of a lane configuration up to its settled phase. -/
def phase (t : Nat) : Fin 3 := ⟨min t 2,by omega⟩

/-- Local offset whose only dark phase on an active lane is the given one. -/
def miss (j : Fin 3) : Point :=
  if j = 0 then (1,1) else if j = 1 then (0,2) else (1,2)

private theorem miss_shape (t : Nat) (j : Fin 3) :
    finitePattern (laneCells t) (miss j) = decide (j ≠ phase t) := by
  rcases t with _ | (_ | t)
  · revert j; decide
  · revert j; decide
  · have cap : phase (t+2) = 2 := by apply Fin.ext; dsimp [phase]; omega
    rw [cap]
    change finitePattern (laneCells 2) (miss j) = decide (j ≠ 2)
    revert j; decide

theorem read_miss {high : Bool} (atlas : Atlas high) (a : Slice n) (t : Nat) (i : Fin n) (j : Fin 3) :
    renderRule atlas a t (lanePoint high i (miss j)) = (decide (j ≠ phase t) && member a i) := by
  have small : 1 ≤ (miss j).2 ∧ (miss j).2 ≤ 2 := by revert j; decide
  have coords : (lanePoint high i (miss j)).1 = (miss j).1 ∧
      (lanePoint high i (miss j)).2 / (3 * (dy high : Int)) = (i.val : Int) ∧
      (lanePoint high i (miss j)).2 % (3 * (dy high : Int)) = (miss j).2 := by
    cases high <;> dsimp [lanePoint,add,IndexedStrips.Tight2.translation,dy] <;> omega
  rw [← readLane_exact, readLane, readNamed_owner]
  simpa [pointOwner,coords.1,coords.2.1,coords.2.2,i.isLt] using
    (show (finitePattern (laneCells t) (miss j) && member a i) = _ from
      congrArg (· && member a i) (miss_shape t j))

private def bits3 (a b c : Bool) (i : Fin 3) : Bool := if i = 0 then a else if i = 1 then b else c

/-- A local probe names one of the three input identities and one local offset.
    Replacing identities by ambient positions does not change its dependencies. -/
private abbrev Local (A : Type) := CellQueryPlan.Plan A (Fin 3 × Fin 3)

private def observe (bits : Fin 3 → Bool) (clock : Fin 3) (q : Fin 3 × Fin 3) : Bool :=
  decide (q.2 ≠ clock) && bits q.1

private def fill (seen : Fin 3 → Bool) (clock : Fin 3) : Local ((Fin 3 → Bool) × Fin 3) :=
  .ask (clock,clock+1) fun answer =>
    .done ((fun i => if i = clock then answer else seen i),clock)

private def classify (a b c : Bool) : Local ((Fin 3 → Bool) × Fin 3) :=
  let seen := bits3 a b c
  match a,b,c with
  | false,false,false =>
    .ask (0,1) fun yes => if yes then .done (bits3 true false false,0)
      else .ask (1,2) fun other => if other then .done (bits3 false true false,1)
        else .done (bits3 false false true,2)
  | true,true,false => fill seen 2
  | true,false,true => fill seen 1
  | false,true,true => fill seen 0
  | _,_,_ =>
    let i : Fin 3 := if a then 0 else if b then 1 else 2
    .ask (i,i+1) fun answer => fill seen (if answer then i+2 else i+1)

/-- The three preliminary probes have different blind phases. Any active
    observation identifies a lane on which to discriminate the possible clocks. -/
private def initial : Local ((Fin 3 → Bool) × Fin 3) :=
  .ask (0,0) fun a => .ask (1,1) fun b => .ask (2,2) fun c => classify a b c

private def atKnown (clock : Fin 3) : Local (Fin 3 → Bool) :=
  .ask (0,clock+1) fun a => .ask (1,clock+1) fun b =>
    .ask (2,clock+1) fun c => .done (bits3 a b c)

private theorem tabulate3 (bits : Fin 3 → Bool) : bits3 (bits 0) (bits 1) (bits 2) = bits := by
  funext i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases cases with rfl|rfl|rfl <;> rfl

private theorem local_correct (bits : Fin 3 → Bool) (clock : Fin 3) (on : ∃ i, bits i = true) :
    CellQueryPlan.run (observe bits clock) initial = (bits,clock) := by
  have check : ∀ (a b c : Bool) (clock : Fin 3), (a || b || c) = true →
      (∀ i, (CellQueryPlan.run (observe (bits3 a b c) clock) initial).1 i = bits3 a b c i) ∧
        (CellQueryPlan.run (observe (bits3 a b c) clock) initial).2 = clock := by decide +kernel
  have h := check (bits 0) (bits 1) (bits 2) clock
  rw [tabulate3] at h
  obtain ⟨i,yes⟩ := on
  have cases : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have any : (bits 0 || bits 1 || bits 2) = true := by
    rcases cases i with rfl|rfl|rfl <;> simp [yes]
  exact Prod.ext (funext (h any).1) (h any).2

private theorem known_correct (bits : Fin 3 → Bool) (clock : Fin 3) :
    CellQueryPlan.run (observe bits clock) (atKnown clock) = bits := by
  have check : ∀ (a b c : Bool) (clock i : Fin 3),
      CellQueryPlan.run (observe (bits3 a b c) clock) (atKnown clock) i = bits3 a b c i := by decide +kernel
  simpa only [tabulate3] using funext (check (bits 0) (bits 1) (bits 2) clock)

private def place (high : Bool) (ι : Fin 3 → Fin n) (p : Local A) : CellQueryPlan.Plan A :=
  CellQueryPlan.rename (fun q => lanePoint high (ι q.1) (miss q.2)) p

private theorem place_run {high : Bool} (atlas : Atlas high) (a : Slice n) (t : Nat) (ι : Fin 3 → Fin n)
    (p : Local A) : CellQueryPlan.run (renderRule atlas a t) (place high ι p) =
      CellQueryPlan.run (observe (fun i => member a (ι i)) (phase t)) p := by
  rw [place,CellQueryPlan.run_rename]
  exact congrArg (fun read => CellQueryPlan.run read p) (funext fun q => read_miss atlas a t (ι q.1) q.2)

/-- Search three named lanes under a nonempty promise. A repeated name keeps
    its identity throughout the protocol. -/
def three (high : Bool) (ι : Fin 3 → Fin n) : CellQueryPlan.Plan ((Fin 3 → Bool) × Fin 3) :=
  place high ι initial

theorem three_depth (high : Bool) (ι : Fin 3 → Fin n) : (three high ι).depth ≤ 5 := by
  rw [three,place,CellQueryPlan.Plan.depth,CellQueryPlan.depth_rename]
  decide +kernel

theorem three_exact {high : Bool} (atlas : Atlas high) (a : Slice n) (t : Nat) (ι : Fin 3 → Fin n)
    (on : ∃ i, member a (ι i) = true) : CellQueryPlan.run (renderRule atlas a t) (three high ι) =
      ((fun i => member a (ι i)),phase t) := by
  rw [three,place_run]
  exact local_correct _ _ on

/-- If the common phase is known, each of the three lanes needs only one query. -/
def known (high : Bool) (ι : Fin 3 → Fin n) (clock : Fin 3) : CellQueryPlan.Plan (Fin 3 → Bool) :=
  place high ι (atKnown clock)

theorem known_depth (high : Bool) (ι : Fin 3 → Fin n) (clock : Fin 3) : (known high ι clock).depth = 3 := by
  rw [known,place,CellQueryPlan.Plan.depth,CellQueryPlan.depth_rename]
  rfl

theorem known_exact {high : Bool} (atlas : Atlas high) (a : Slice n) (t : Nat) (ι : Fin 3 → Fin n) :
    CellQueryPlan.run (renderRule atlas a t) (known high ι (phase t)) = (fun i => member a (ι i)) := by
  rw [known,place_run]
  exact known_correct _ _

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.ThreeProbe

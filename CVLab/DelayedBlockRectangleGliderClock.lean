import CVLab.RectangleGliderTimeShift
import CVLab.MovingClockCapacity

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider

/-- A semantic promise on the relation, allowing empty rectangles and redundant syntax. -/
def RelationNonempty (c : Cover l r) : Prop := ∃ u v, entry c u v = true

private theorem supportedRule (high : Bool) : rule high = life ∨ rule high = highLife := by
  cases high <;> simp [rule,PlanarRaster.rasterRule]

/-- Zero alignment and finite nonnegative slot names place the initial pattern
    entirely in the closed right half-plane. -/
theorem seed_bounded (c : Cover l r) (p : Point) (live : (grid c).decode 0 p = true) : 0 ≤ p.1 := by
  let lane := laneAt p
  let row := (longitudinal p - (7*lane+2*0+phaseStart 0))/8
  let offset := sub p (7*lane+(0+4*row),0+4*row)
  change (slot c lane row && finitePattern glider0 offset) = true at live
  obtain ⟨occupied,shape⟩ := Bool.and_eq_true_iff.mp live
  have fit : (0 ≤ lane ∧ 0 ≤ row) := by
    unfold slot at occupied
    split at occupied
    · rename_i inside
      exact ⟨inside.1,inside.2.2.1⟩
    · contradiction
  have left : 0 ≤ offset.1 := of_decide_eq_true (List.all_eq_true.mp
    (by decide : glider0.all (fun q => decide (0 ≤ q.1)) = true) offset (List.contains_iff_mem.mp shape))
  dsimp only [offset,sub] at left
  omega

theorem seed_lit (c : Cover l r) (active : RelationNonempty c) : ∃ p, (grid c).decode 0 p = true := by
  obtain ⟨u,v,on⟩ := active
  refine ⟨(grid c).readSite u.val v.val,?_⟩
  rw [DiagonalGliderGrid.read]
  exact (slot_fin c u v).trans on

theorem seed_four (high : Bool) (c : Cover l r) :
    evolve (rule high) 4 ((grid c).decode 0) = shift (1,1) ((grid c).decode 0) :=
  ((grid c).fourTicks _ (supportedRule high)).trans ((grid c).move_decode 1 0)

/-- A fixed, nonempty packed relation distinguishes every pair of absolute clocks. -/
theorem clock_injective (high : Bool) (c : Cover l r) (active : RelationNonempty c) {s t : Nat}
    (same : evolve (rule high) s ((grid c).decode 0) = evolve (rule high) t ((grid c).decode 0)) : s = t :=
  MovingClockCapacity.time_injective _ _ 4 (1,1) (seed_four high c) (by decide) 0
    (seed_bounded c) (seed_lit c active) same

theorem read_time_injective (c : Cover l r) (active : RelationNonempty c) {s t : Nat}
    (same : (prepare c s).read = (prepare c t).read) : s = t := by
  rw [read_exact (rule false) (supportedRule false),read_exact (rule false) (supportedRule false)] at same
  exact clock_injective false c active same

/-- Labels include the elapsed clock. At a finite horizon the matching decoder
    is the prepared glider view, which queries at most one rectangle-matrix entry per point. -/
theorem clock_budget_iff (c : Cover l r) (active : RelationNonempty c) (horizon labels : Nat) :
    (∃ (encode : Fin horizon → Fin labels) (answer : Fin labels → Config),
      ∀ t, answer (encode t) = (prepare c t.val).read) ↔ horizon ≤ labels :=
  MovingClockCapacity.clock_budget_iff (fun t => (prepare c t).read) (read_time_injective c active) horizon labels

theorem no_finite_clock_code (c : Cover l r) (active : RelationNonempty c) (labels : Nat) :
    ¬ ∃ (encode : Nat → Fin labels) (answer : Fin labels → Config),
      ∀ t, answer (encode t) = (prepare c t).read :=
  MovingClockCapacity.no_finite_clock_code _ (read_time_injective c active) labels

/-- Four full periods translate gliders by one longitudinal slot. Covers with
    horizontally identical lanes and a one-row reindexing then collide. -/
theorem rowShift_sixteen (high : Bool) (c d : Cover l r)
    (reindex : ∀ lane row, slot d lane (row+1) = slot c lane row) :
    evolve (rule high) 16 ((grid c).decode 0) = (grid d).decode 0 := by
  have same := (plane_eq_iff_slot_shift c d 16 0 rfl).mpr (fun lane row => (reindex lane row).symm)
  simpa only [read_exact (rule high) (supportedRule high)] using same

/-- A single glider in either row of a one-lane, two-row relation. -/
def oneSlot (row : Fin 2) : Cover 1 2 := ofArcs [(0,row)]

private theorem oneSlot_read (target : Fin 2) (lane row : Int) :
    slot (oneSlot target) lane row = true ↔ lane = 0 ∧ row = (target.val : Int) := by
  unfold slot
  split
  next fits =>
    rw [oneSlot,← ofArcs_certified]
    simp only [List.mem_singleton,Prod.mk.injEq,Fin.ext_iff,Fin.val_zero]
    omega
  next outside =>
    simp only [Bool.false_eq_true, false_iff]
    have range := target.isLt
    omega

theorem oneSlot_collision (high : Bool) :
    evolve (rule high) 16 ((grid (oneSlot 0)).decode 0) = (grid (oneSlot 1)).decode 0 := by
  apply rowShift_sixteen
  intro lane row
  apply Bool.eq_iff_iff.mpr
  rw [oneSlot_read,oneSlot_read]
  change (lane = 0 ∧ row+1 = 1) ↔ lane = 0 ∧ row = 0
  omega

theorem oneSlot_read_collision : (prepare (oneSlot 0) 16).read = (prepare (oneSlot 1) 0).read := by
  rw [read_exact (rule false) (supportedRule false),read_exact (rule false) (supportedRule false)]
  exact oneSlot_collision false

theorem different_relations_same_plane (high : Bool) :
    ∃ c d : Cover 1 2, RelationNonempty c ∧ RelationNonempty d ∧ entry c 0 0 ≠ entry d 0 0 ∧
      evolve (rule high) 16 ((grid c).decode 0) = (grid d).decode 0 :=
  ⟨oneSlot 0,oneSlot 1,⟨0,0,by decide⟩,⟨0,1,by decide⟩,by decide,oneSlot_collision high⟩

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider

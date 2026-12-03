import CVLab.DelayedBlockRectangleStream
import CVLab.DiagonalGliderLanes

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider

/-- Evaluate the relation DAG once, keeping its normalized rectangle axes. -/
def compile (e : Expr [] (.relation l r)) : Cover l r :=
  Stream.rawCover (e.eval (Value := Stream.Packed) Stream.evaluate .nil)

theorem compile_entry (e : Expr [] (.relation l r)) (u : Fin l) (v : Fin r) :
    entry (compile e) u v = entry (e.eval (Value := Value) interpret .nil) u v :=
  (Stream.eval_agree e .nil .nil (fun ref => nomatch ref)) u v

/-- Extend the finite matrix by zero on all other integer slots. -/
def slot (c : Cover l r) (lane row : Int) : Bool :=
  if h : 0 ≤ lane ∧ lane.toNat < l ∧ 0 ≤ row ∧ row.toNat < r then
    entry c ⟨lane.toNat,h.2.1⟩ ⟨row.toNat,h.2.2.2⟩
  else false

theorem slot_fin (c : Cover l r) (u : Fin l) (v : Fin r) :
    slot c u.val v.val = entry c u v := by
  simp [slot,u.isLt,v.isLt]

theorem slot_outside (c : Cover l r) (lane row : Int)
    (out : lane < 0 ∨ (l : Int) ≤ lane ∨ row < 0 ∨ (r : Int) ≤ row) : slot c lane row = false := by
  simp only [slot]
  split <;> (first | rfl | omega)

theorem slot_congr (a b : Cover l r) (agree : ∀ u v, entry a u v = entry b u v) :
    slot a = slot b := by
  funext lane row
  unfold slot
  split <;> (first | apply agree | rfl)

def grid (c : Cover l r) : DiagonalGliderGrid := ⟨fun _ => 0,slot c⟩

theorem compile_grid (e : Expr [] (.relation l r)) :
    grid (compile e) = grid (e.eval (Value := Value) interpret .nil) :=
  congrArg (DiagonalGliderGrid.mk fun _ => 0) (slot_congr _ _ (compile_entry e))

structure View (l r : Nat) where
  cover : Cover l r
  drift : Int
  phase : Fin 4

def prepare (c : Cover l r) (time : Nat) : View l r :=
  ⟨c,↑(time/4),⟨time%4,Nat.mod_lt _ (by decide)⟩⟩

def View.read (v : View l r) (p : Point) : Bool :=
  let key := DiagonalGliderGrid.phaseKey (fun _ => 0) v.phase (sub p (v.drift,v.drift))
  key.elim false (fun ij => slot v.cover ij.1 ij.2)

theorem read_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (c : Cover l r) (time : Nat) :
    (prepare c time).read = evolve rule time ((grid c).decode 0) := by
  funext p
  exact DiagonalGliderGrid.observationKey_exact rule supported (grid c) (time,p)

theorem read_advance (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (c : Cover l r) (time steps : Nat) :
    (prepare c (time+steps)).read = evolve rule steps (prepare c time).read := by
  rw [read_exact rule supported,read_exact rule supported,evolve_add]

/-- Every prepared relation carries a four-step diagonal translation at
    every starting time. This also holds for the empty relation. -/
theorem read_four (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (c : Cover l r) (time : Nat) :
    evolve rule 4 (prepare c time).read = shift (1,1) (prepare c time).read := by
  have atFour : evolve rule 4 ((grid c).decode 0) = shift (1,1) ((grid c).decode 0) :=
    DiagonalGliderGrid.translation_atTime rule supported 4 (grid c)
  rw [read_exact rule supported,← evolve_add,Nat.add_comm,evolve_add,atFour,evolve_shift]

/-- All four glider phases share the local offset (2,2). -/
def marker (time : Nat) (lane row : Int) : Point :=
  let d : Int := ↑(time / 4)
  (7*lane+4*row+2+d,4*row+2+d)

private theorem phase_center (phase : Fin 4) : finitePattern (pulsePhase phase) (2,2) = true := by
  exact (by decide +kernel : ∀ k : Fin 4, finitePattern (pulsePhase k) (2,2) = true) phase

theorem marker_key (t : Nat) (lane row : Int) :
    DiagonalGliderGrid.observationKey (fun _ => 0) (t,marker t lane row) = some (lane,row) := by
  let phase : Fin 4 := ⟨t%4,Nat.mod_lt _ (by decide)⟩
  let p : Point := (7*lane+4*row+2,4*row+2)
  have shifted : sub (marker t lane row) ((t/4 : Nat),(t/4 : Nat)) = p := by
    apply Prod.ext <;> simp only [sub,marker,p,Prod.fst,Prod.snd] <;> omega
  change DiagonalGliderGrid.phaseKey (fun _ => 0) phase
    (sub (marker t lane row) ((t/4 : Nat),(t/4 : Nat))) = _
  rw [shifted]
  have la : laneAt p = lane := by dsimp [laneAt,transverse,p]; omega
  have start : phaseStart phase = 1 ∨ phaseStart phase = 2 := by
    unfold phaseStart; split <;> simp
  have ro : (longitudinal p - (7*lane+2*0+phaseStart phase))/8 = row := by
    dsimp [longitudinal,p]; omega
  unfold DiagonalGliderGrid.phaseKey
  dsimp only
  rw [la]
  let rowAt := (longitudinal p - (7*lane+2*0+phaseStart phase))/8
  change (if finitePattern (pulsePhase phase) (sub p (7*lane+(0+4*rowAt),0+4*rowAt)) then some (lane,rowAt) else none) = _
  dsimp only [rowAt]
  rw [ro]
  have delta : sub p (7*lane+(0+4*row),0+4*row) = (2,2) := by
    apply Prod.ext <;> dsimp [p,sub] <;> omega
  simp only [delta,phase_center,if_true]

theorem marker_slot (c : Cover l r) (t : Nat) (lane row : Int) :
    (prepare c t).read (marker t lane row) = slot c lane row := by
  change (DiagonalGliderGrid.observationKey (fun _ => 0) (t,marker t lane row)).elim false _ = _
  rw [marker_key]
  rfl

theorem marker_exact (e : Expr [] (.relation l r)) (time : Nat) (u : Fin l) (v : Fin r) :
    (prepare (compile e) time).read (marker time u.val v.val) =
      entry (e.eval (Value := Value) interpret .nil) u v := by
  rw [marker_slot,slot_fin,compile_entry]

/-- Keep the evaluated rectangle cover and the clock arithmetic outside the point loop. -/
@[noinline] def View.window (v : View l r) (points : List Point) := points.map v.read

def window (e : Expr [] (.relation l r)) (t : Nat) (points : List Point) :=
  (prepare (compile e) t).window points

theorem window_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (e : Expr [] (.relation l r)) (time : Nat) (points : List Point) :
    window e time points = points.map (evolve rule time ((grid (e.eval (Value := Value) interpret .nil)).decode 0)) := by
  rw [window,View.window,read_exact rule supported,compile_grid]

/-- At a common clock the plane retains every bit of the relation. -/
theorem plane_eq_iff (a b : Cover l r) (t : Nat) :
    (prepare a t).read = (prepare b t).read ↔ ∀ u v, entry a u v = entry b u v := by
  constructor
  · intro same u v
    have bit := congrFun same (marker t u.val v.val)
    simpa only [marker_slot,slot_fin] using bit
  · intro same
    have eq := slot_congr a b same
    funext p
    simp only [prepare,View.read,eq]

/-- Evaluate a Boolean condition on observations at different times against
    the same persistent relation entries. An integer slot outside the matrix
    is answered by the zero extension. -/
@[noinline] def coverCondition (c : Cover l r) (test : BooleanPolynomial (Nat × Point)) : Bool :=
  (DiagonalGliderGrid.compileCondition (fun _ => 0) test).eval (fun ij => slot c ij.1 ij.2)

theorem coverCondition_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (e : Expr [] (.relation l r)) (test : BooleanPolynomial (Nat × Point)) :
    coverCondition (compile e) test = test.eval (fun probe =>
      evolve rule probe.1 ((grid (e.eval (Value := Value) interpret .nil)).decode 0) probe.2) := by
  rw [← compile_grid e]
  exact DiagonalGliderGrid.compileCondition_exact rule supported (grid (compile e)) test

theorem same_key_read (c : Cover l r) (x y : Nat × Point)
    (same : DiagonalGliderGrid.observationKey (fun _ => 0) x = DiagonalGliderGrid.observationKey (fun _ => 0) y) :
    (prepare c x.1).read x.2 = (prepare c y.1).read y.2 :=
  congrArg (fun key : Option (Int × Int) => key.elim false (fun ij => slot c ij.1 ij.2)) same

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider

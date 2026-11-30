import CVLab.GliderRoutedCollision

namespace CVLab

namespace GliderCollisionCascade

/-- The third carrier starts clear of both inputs. Its phase and position
    match the re-emitted pulse in the second collision. -/
def thirdSeed : List Point := [(-6,1),(-5,2),(-5,3),(-4,1),(-4,2)]

def seed (a b c : Bool) : List Point :=
  (if a then glider0 else []) ++ (if b then CollisionRay.incomingSecond else []) ++ (if c then thirdSeed else [])

def initial (a b c : Bool) : Config := finitePattern (seed a b c)

def thirdAtCut : List Point := [(-5,2),(-4,3),(-4,4),(-3,2),(-3,3)]

private def cut (a b c : Bool) : List Point :=
  (GliderRoutedCollision.route a b).elim [] CollisionRay.exitCells ++ (if c then thirdAtCut else [])

private def vacant : Trace := fun _ => false

@[nospecialize] private def simulate (rule : Rule) (time : Nat) (cells : List Point) : List Point :=
  (runPlanarPatch rule vacant time 0 (Std.TreeSet.ofList cells)).toList

private theorem simulate_exact {rule : Rule} (quiet : rule false 0 = false) (time : Nat) (cells : List Point) :
    evolve rule time (finitePattern cells) = finitePattern (simulate rule time cells) := by
  have valid (t : Nat) : layer vacant (t+1) = step rule (layer vacant t) := (step_empty rule quiet).symm
  have init : finitePattern cells = applyPlanarPatch (layer vacant 0) (Std.TreeSet.ofList cells) := by
    funext point
    apply Bool.eq_iff_iff.mpr
    simp [vacant,layer,applyPlanarPatch,finitePattern,Std.TreeSet.mem_ofList,List.contains_iff_mem]
  rw [init,runPlanarPatch_exact rule vacant valid]
  funext point
  simp only [simulate,applyPlanarPatch,vacant,layer,finitePattern,Bool.false_xor,Std.TreeSet.contains_toList]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem firstCertificate (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b c : Bool) :
    (simulate rule 4 (seed a b c)).Perm (cut a b c) := by
  rcases supported with rfl | rfl <;> cases a <;> cases b <;> cases c <;> decide +kernel

private theorem cut_config (a b c : Bool) :
    finitePattern (cut a b c) = configOr
      ((GliderRoutedCollision.route a b).elim emptyConfig (fun ray => finitePattern ray.exitCells))
      (fun p => c && finitePattern thirdAtCut p) := by
  funext point
  apply Bool.eq_iff_iff.mpr
  cases chosen : GliderRoutedCollision.route a b <;> cases c <;>
    simp [chosen,cut,finitePattern,List.contains_iff_mem,configOr,emptyConfig]

/-- At the four-tick physical cut the first routed output is intact, and
    the third optional carrier reaches the recorded phase on the same plane. -/
theorem firstCut (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b c : Bool) :
    evolve rule 4 (initial a b c) = configOr
      ((GliderRoutedCollision.route a b).elim emptyConfig (fun ray => finitePattern ray.exitCells))
      (fun p => c && finitePattern thirdAtCut p) := by
  have quiet : rule false 0 = false := by rcases supported with rfl | rfl <;> decide
  rw [initial,simulate_exact quiet,← cut_config]
  funext point
  apply Bool.eq_iff_iff.mpr
  simp only [finitePattern,List.contains_iff_mem]
  exact (firstCertificate rule supported a b c).mem_iff

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 25000 in
private theorem markerCertificate (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b c : Bool) :
    (simulate rule 5 (cut a b c)).contains (1,1) = (a && b && c) := by
  rcases supported with rfl | rfl <;> cases a <;> cases b <;> cases c <;> decide +kernel

/-- The first collision and its physical continuation produce a cubic
    observation at nine ticks, with three independent initial slots. -/
theorem marker_and (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b c : Bool) :
    evolve rule 9 (initial a b c) (1,1) = (a && b && c) := by
  have quiet : rule false 0 = false := by rcases supported with rfl | rfl <;> decide
  change evolve rule (4+5) (initial a b c) (1,1) = _
  rw [evolve_add,firstCut rule supported,← cut_config,simulate_exact quiet]
  exact markerCertificate rule supported a b c

theorem marker_requires_three (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ¬ SlotDegree (Index := Fin 3) 2 (fun inputs : Fin 3 → Bool =>
      evolve rule 9 (initial (inputs 0) (inputs 1) (inputs 2)) (1,1)) := by
  have same : (fun inputs : Fin 3 → Bool => evolve rule 9 (initial (inputs 0) (inputs 1) (inputs 2)) (1,1)) =
      (fun inputs => ([0,1,2] : List (Fin 3)).all inputs) := by
    funext bits
    rw [marker_and rule supported]
    simp [Bool.and_assoc]
  rw [same]
  exact slotDegree_all_lower [0,1,2] (by decide) 2 (by decide)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private theorem cleanCertificate (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    (simulate rule 5 (cut true true true)).Perm (glider3.map (add (-1,-1))) := by
  rcases supported with rfl | rfl <;> decide +kernel

/-- All three active inputs yield one recognized output carrier and no
    other live cells, so this branch can immediately return to algebraic motion. -/
theorem cleanExit (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    evolve rule 9 (initial true true true) = shift (-1,-1) (finitePattern glider3) := by
  have quiet : rule false 0 = false := by rcases supported with rfl | rfl <;> decide
  change evolve rule (4+5) (initial true true true) = _
  rw [evolve_add,firstCut rule supported,← cut_config,simulate_exact quiet]
  have shiftCells : shift (-1,-1) (finitePattern glider3) = finitePattern (glider3.map (add (-1,-1))) := by
    rw [← translate_finitePattern]
    apply congrArg finitePattern
    apply List.map_congr_left
    intro p _
    apply Prod.ext <;> simp [add,Int.add_comm]
  rw [shiftCells]
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [finitePattern,List.contains_iff_mem]
  exact (cleanCertificate rule supported).mem_iff

theorem cleanExit_cycles (rule : Rule) (supported : rule = life ∨ rule = highLife) (cycles : Nat) :
    evolve rule (9+4*cycles) (initial true true true) =
      shift ((cycles : Int)-1,(cycles : Int)-1) (finitePattern glider3) := by
  have period : evolve rule 4 (finitePattern glider3) = shift (1,1) (finitePattern glider3) := by
    obtain ⟨a,b,c,d⟩ := shared_glider_steps supported
    simp [evolve,step_shift,a,b,c,d]
  induction cycles with
  | zero => exact cleanExit rule supported
  | succ time ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,evolve_add,ih,evolve_shift,period,← shift_add]
    have next : add ((time : Int)-1,(time : Int)-1) (1,1) =
        (((time+1 : Nat) : Int)-1,((time+1 : Nat) : Int)-1) := by
      apply Prod.ext <;> simp [add,Int.natCast_succ] <;> omega
    rw [next]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 25000 in
/-- In Life, the two unselected carriers can later interact and write over
    the moving marker. The nine-tick contract retains those rays. -/
theorem life_late_marker :
    evolve life 21 (initial false true true) (4,4) = true := by
  change evolve life (4+17) (initial false true true) (4,4) = true
  rw [evolve_add,firstCut life (Or.inl rfl),← cut_config,simulate_exact (by decide : life false 0 = false)]
  decide +kernel

end GliderCollisionCascade

end CVLab

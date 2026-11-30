import CVLab.SparsePlanarPerturbation
import CVLab.PlanarCutLowerBounds
import CVLab.AffinePorts

namespace CVLab

/-- Output slots have three distinct directions. A collision can redirect
    the two input pulses to a third one. -/
inductive CollisionRay
  | first
  | second
  | redirected
  deriving DecidableEq, Repr

namespace CollisionRay

def incomingSecond : List Point := [(3,-1),(3,0),(3,1),(4,1),(5,0)]

def exitCells : CollisionRay → List Point
  | .first => glider0.map (add (1,1))
  | .second => incomingSecond.map (add (-1,1))
  | .redirected => [(-1,2),(0,1),(0,2),(1,1),(1,3)]

def direction : CollisionRay → Point
  | .first => (1,1)
  | .second => (-1,1)
  | .redirected => (-1,-1)

def marker : CollisionRay → Point
  | .first => (3,3)
  | .second => (2,0)
  | .redirected => (-1,2)

def displacement (ray : CollisionRay) (cycles : Nat) : Point :=
  ((cycles : Int)*ray.direction.1,(cycles : Int)*ray.direction.2)

def carrier (ray : CollisionRay) (cycles : Nat) : Config :=
  shift (ray.displacement cycles) (finitePattern ray.exitCells)

def readSite (ray : CollisionRay) (cycles : Nat) : Point := add (ray.displacement cycles) ray.marker

private def mirrorX (p : Point) : Point := (-p.1,p.2)
private def halfTurn (p : Point) : Point := (-p.1,-p.2)

private theorem finite_oriented (transform : Point → Point) (invert : ∀ site, transform (transform site) = site)
    (cells : List Point) :
    finitePattern (cells.map transform) = finitePattern cells ∘ transform := by
  funext site
  apply Bool.eq_iff_iff.mpr
  simp only [finitePattern,Function.comp_apply,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨original,active,rfl⟩
    rwa [invert]
  · intro active
    exact ⟨transform site,active,invert site⟩

private theorem orient_period (rule : Rule) (transform : Point → Point) (invert : ∀ site, transform (transform site) = site)
    (addition : ∀ p d, transform (add p d) = add (transform p) (transform d))
    (difference : ∀ p d, transform (sub p d) = sub (transform p) (transform d))
    (mooreInvariant : (moore.map transform).Perm moore)
    (cells : List Point) (period : evolve rule 4 (finitePattern cells) = shift (1,1) (finitePattern cells)) :
    evolve rule 4 (finitePattern (cells.map transform)) = shift (transform (1,1)) (finitePattern (cells.map transform)) := by
  rw [finite_oriented transform invert,evolve_reindex rule transform addition mooreInvariant,period]
  funext site
  simp [shift,Function.comp_apply,difference,invert]

private theorem phase_periods (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    evolve rule 4 (finitePattern glider0) = shift (1,1) (finitePattern glider0) ∧
    evolve rule 4 (finitePattern glider2) = shift (1,1) (finitePattern glider2) ∧
    evolve rule 4 (finitePattern glider3) = shift (1,1) (finitePattern glider3) := by
  obtain ⟨p,q,r,s⟩ := shared_glider_steps supported
  simp [evolve,p,q,r,s,step_shift]

private theorem second_period (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    evolve rule 4 (finitePattern incomingSecond) = shift (-1,1) (finitePattern incomingSecond) := by
  have rearranged : finitePattern incomingSecond = shift (5,-2) (finitePattern (glider2.map mirrorX)) := by
    rw [← translate_finitePattern]
    have same : incomingSecond.Perm ((glider2.map mirrorX).map fun p => add p (5,-2)) := by decide +kernel
    funext site
    apply Bool.eq_iff_iff.mpr
    simp only [finitePattern,List.contains_iff_mem]
    exact same.mem_iff
  have base := orient_period rule mirrorX (fun p => by cases p; simp [mirrorX])
    (fun p d => by simp [mirrorX,add,Int.neg_add]) (fun p d => by simp [mirrorX,sub]; omega)
    (by decide +kernel) glider2 (phase_periods rule supported).2.1
  rw [rearranged,evolve_shift,base,← shift_add,← shift_add]
  rfl

private theorem redirected_period (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    evolve rule 4 (finitePattern (exitCells .redirected)) = shift (-1,-1) (finitePattern (exitCells .redirected)) := by
  have rearranged : finitePattern (exitCells .redirected) = shift (2,4) (finitePattern (glider3.map halfTurn)) := by
    rw [← translate_finitePattern]
    have same : (exitCells .redirected).Perm ((glider3.map halfTurn).map fun p => add p (2,4)) := by decide +kernel
    funext site
    apply Bool.eq_iff_iff.mpr
    simp only [finitePattern,List.contains_iff_mem]
    exact same.mem_iff
  have base := orient_period rule halfTurn (fun p => by cases p; simp [halfTurn])
    (fun p d => by simp [halfTurn,add,Int.neg_add]) (fun p d => by apply Prod.ext <;> simp [halfTurn,sub] <;> omega)
    (by decide +kernel) glider3 (phase_periods rule supported).2.2
  rw [rearranged,evolve_shift,base,← shift_add,← shift_add]
  rfl

private theorem mappedShift (cells : List Point) (d : Point) :
    finitePattern (cells.map (add d)) = shift d (finitePattern cells) := by
  rw [← translate_finitePattern]
  apply congrArg finitePattern
  apply List.map_congr_left
  intro site _
  apply Prod.ext <;> simp [add,Int.add_comm]

private theorem exit_period (rule : Rule) (supported : rule = life ∨ rule = highLife) (ray : CollisionRay) :
    evolve rule 4 (finitePattern ray.exitCells) = shift ray.direction (finitePattern ray.exitCells) := by
  cases ray
  · simp only [exitCells,mappedShift,evolve_shift,(phase_periods rule supported).1,direction]
  · simp only [exitCells,mappedShift,evolve_shift,second_period rule supported,direction]
  · exact redirected_period rule supported

private theorem extendPeriod (rule : Rule) (supported : rule = life ∨ rule = highLife) (ray : CollisionRay) (cycles : Nat) :
    evolve rule (4*cycles) (finitePattern ray.exitCells) = ray.carrier cycles := by
  induction cycles with
  | zero => funext site; simp [carrier,displacement,shift,sub,evolve]
  | succ n ih =>
    rw [Nat.mul_succ,evolve_add,ih,carrier,evolve_shift,exit_period rule supported,← shift_add,carrier]
    have adjust : add (ray.displacement n) ray.direction = ray.displacement (n+1) := by
      cases ray <;> apply Prod.ext <;> simp [displacement,direction,add,Int.natCast_succ] <;> omega
    rw [adjust]

private def markerRegion (ray : CollisionRay) (site : Point) : Prop :=
  match ray with
  | .first => 1 ≤ site.1 ∧ 1 ≤ site.2
  | .second => 2 ≤ site.1 ∧ site.2 ≤ 2
  | .redirected => site.1 ≤ 1

private instance markerRegion_decidable (ray : CollisionRay) (site : Point) :
    Decidable (markerRegion ray site) := by
  cases ray <;> unfold markerRegion <;> infer_instance

private theorem marker_bounds (ray : CollisionRay) (site : Point) (alive : site ∈ ray.exitCells) :
    markerRegion ray site := by
  have check (ray : CollisionRay) : ray.exitCells.all (fun p => decide (markerRegion ray p)) = true := by
    cases ray <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (check ray) _ alive)

theorem readCarrier (chosen probe : CollisionRay) (cycles : Nat) :
    chosen.carrier cycles (probe.readSite cycles) = decide (chosen = probe) := by
  by_cases same : chosen = probe
  · subst probe
    have offset : sub (chosen.readSite cycles) (chosen.displacement cycles) = chosen.marker := by
      apply Prod.ext <;> simp [readSite,sub,add] <;> omega
    simp only [carrier,shift,offset,decide_true]
    cases chosen <;> decide +kernel
  · simp only [same,decide_false]
    apply Bool.eq_false_iff.mpr
    intro sees
    have occupies : sub (probe.readSite cycles) (chosen.displacement cycles) ∈ chosen.exitCells :=
      List.contains_iff_mem.mp sees
    have bound := marker_bounds chosen _ occupies
    cases chosen <;> cases probe <;>
      simp [readSite,displacement,marker,direction,add,sub,markerRegion] at same bound ⊢ <;> omega

end CollisionRay

namespace GliderRoutedCollision

open CollisionRay

def initial (first second : Bool) : Config :=
  configOr (fun p => first && finitePattern glider0 p) (fun p => second && finitePattern incomingSecond p)

def route (first second : Bool) : Option CollisionRay :=
  if first then (if second then some .redirected else some .first)
  else (if second then some .second else none)

private def vacant : Trace := fun _ => false
private def both : PlanarPatch := Std.TreeSet.ofList (glider0 ++ incomingSecond)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private theorem bothAfter (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    (runPlanarPatch rule vacant 4 0 both).toList =
      (Std.TreeSet.ofList (CollisionRay.exitCells .redirected)).toList := by
  rcases supported with rfl | rfl <;> decide +kernel

private theorem empty_fixed (rule : Rule) (supported : rule = life ∨ rule = highLife) (time : Nat) :
    evolve rule time emptyConfig = emptyConfig := by
  have quiet : rule false 0 = false := by rcases supported with rfl | rfl <;> decide
  induction time with
  | zero => rfl
  | succ time ih => rw [evolve,ih,step_empty rule quiet]

private theorem mixedFour (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    evolve rule 4 (initial true true) = finitePattern (CollisionRay.exitCells .redirected) := by
  have quiet : rule false 0 = false := by rcases supported with rfl | rfl <;> decide
  have valid (time : Nat) : layer vacant (time+1) = step rule (layer vacant time) := (step_empty rule quiet).symm
  have source : initial true true = applyPlanarPatch (layer vacant 0) both := by
    funext site
    apply Bool.eq_iff_iff.mpr
    simp [initial,applyPlanarPatch,layer,vacant,both,configOr,finitePattern,Std.TreeSet.contains_toList,
      List.contains_iff_mem,List.mem_append,Std.TreeSet.mem_ofList]
  rw [source,runPlanarPatch_exact rule vacant valid]
  funext site
  unfold applyPlanarPatch
  rw [← Std.TreeSet.contains_toList,bothAfter rule supported,Std.TreeSet.contains_toList]
  apply Bool.eq_iff_iff.mpr
  simp [layer,vacant,finitePattern,Std.TreeSet.mem_ofList,List.contains_iff_mem]

private theorem four (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b : Bool) :
    evolve rule 4 (initial a b) = (route a b).elim emptyConfig (fun ray => finitePattern ray.exitCells) := by
  cases a <;> cases b
  · exact empty_fixed rule supported 4
  · have source : initial false true = finitePattern incomingSecond := by funext p; simp [initial,configOr]
    rw [source,CollisionRay.second_period rule supported]
    exact (CollisionRay.mappedShift incomingSecond (-1,1)).symm
  · have source : initial true false = finitePattern glider0 := by funext p; simp [initial,configOr]
    rw [source,(CollisionRay.phase_periods rule supported).1]
    exact (CollisionRay.mappedShift glider0 (1,1)).symm
  · exact mixedFour rule supported

/-- The four local input cases export no glider, one unchanged-direction
    glider, or one redirected glider. Each exported carrier is exact
    on the whole plane for all later complete periods. -/
theorem wholePlane (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b : Bool) (delay : Nat) :
    evolve rule (4+4*delay) (initial a b) = (route a b).elim emptyConfig (fun ray => ray.carrier delay) := by
  rw [evolve_add,four rule supported]
  cases route a b with
  | none => exact empty_fixed rule supported _
  | some ray => exact CollisionRay.extendPeriod rule supported ray delay

/-- Between the translating periods, only the remainder phase of the
    selected five-cell output needs to be evaluated. -/
theorem after (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b : Bool) (later : Nat) :
    evolve rule (4+later) (initial a b) = (route a b).elim emptyConfig (fun ray =>
      shift (ray.displacement (later/4)) (evolve rule (later%4) (finitePattern ray.exitCells))) := by
  have elapsed : 4+later = (4+4*(later/4))+later%4 := by omega
  rw [elapsed,evolve_add,wholePlane rule supported]
  cases route a b with
  | none => exact empty_fixed rule supported _
  | some ray => exact evolve_shift rule (later%4) (finitePattern ray.exitCells) (ray.displacement (later/4))

/-- The three typed output markers carry their correlated truth values,
    with a fixed footprint drifting according to each output type. -/
theorem readPorts (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b : Bool) (delay : Nat)
    (port : CollisionRay) :
    evolve rule (4+4*delay) (initial a b) (port.readSite delay) = decide (route a b = some port) := by
  rw [wholePlane rule supported]
  cases route a b with
  | none => rfl
  | some ray => simpa only [Option.elim_some,Option.some.injEq] using readCarrier ray port delay

def oneRay (selected : Option CollisionRay) : CollisionRay → Bool :=
  fun port => decide (selected = some port)

def PhysicalOutputs (rule : Rule) (delay : Nat) (outputs : CollisionRay → Bool) : Prop :=
  ∃ a b, ∀ port, evolve rule (4+4*delay) (initial a b) (port.readSite delay) = outputs port

/-- The exact interface is the zero vector together with the three
    single-ray vectors, at every stroboscopic output cut. -/
theorem output_relation (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (delay : Nat) (outputs : CollisionRay → Bool) :
    PhysicalOutputs rule delay outputs ↔ ∃ choice, outputs = oneRay choice := by
  constructor
  · rintro ⟨a,b,physical⟩
    exact ⟨route a b,funext fun port => (physical port).symm.trans (readPorts rule supported a b delay port)⟩
  · rintro ⟨choice,rfl⟩
    have comesFrom : ∃ a b, route a b = choice := by
      cases choice with
      | none => exact ⟨false,false,rfl⟩
      | some ray =>
        cases ray
        · exact ⟨true,false,rfl⟩
        · exact ⟨false,true,rfl⟩
        · exact ⟨true,true,rfl⟩
    obtain ⟨a,b,rfl⟩ := comesFrom
    exact ⟨a,b,readPorts rule supported a b delay⟩

/-- Arbitrarily many hidden affine parameters still cannot express the
    exact outgoing relation. Affine closure would allow two rays at once. -/
theorem noAffineOutputInterface (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (delay names : Nat) (ports : CollisionRay → AffinePort names) :
    ¬ ∀ outputs, PhysicalOutputs rule delay outputs ↔
      ∃ env : Fin names → Bool, ∀ port, (ports port).eval env = outputs port := by
  intro exact
  have reads (choice : Option CollisionRay) :
      ∃ env : Fin names → Bool, ∀ port, (ports port).eval env = oneRay choice port :=
    (exact _).mp ((output_relation rule supported delay _).mpr ⟨choice,rfl⟩)
  obtain ⟨zero,asZero⟩ := reads none
  obtain ⟨one,asOne⟩ := reads (some .first)
  obtain ⟨two,asTwo⟩ := reads (some .second)
  let mixed := fieldXor (fieldXor one two) zero
  let double : CollisionRay → Bool := fun ray => ray != .redirected
  have readsDouble (ray : CollisionRay) : (ports ray).eval mixed = double ray := by
    have cancel : ∀ a b c : Bool, Bool.xor (Bool.xor (Bool.xor a b) c) c = Bool.xor a b := by decide
    have adds := (ports ray).eval_preserves_pairs mixed zero one two (fun name => cancel _ _ _)
    rw [asZero,asOne,asTwo] at adds
    cases ray <;> simpa [oneRay,double] using adds
  obtain ⟨choice,impossible⟩ := (output_relation rule supported delay double).mp
    ((exact _).mpr ⟨mixed,readsDouble⟩)
  have onFirst := congrFun impossible CollisionRay.first
  have onSecond := congrFun impossible CollisionRay.second
  cases choice with
  | none => simp [double,oneRay] at onFirst
  | some ray => cases ray <;> simp [double,oneRay] at onFirst onSecond

end GliderRoutedCollision

end CVLab

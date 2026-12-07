import CVLab.PeriodicColumnDegree
import CVLab.ElasticEndpointParity

namespace CVLab.PeriodicColumns

namespace HighLifeStripeOscillator

/-- Read one level and horizontal residue of an oriented block. -/
def row (phase : Bool) (level : Fin 4) (label : Bool) (lane : Fin 2) : Bool :=
  let chosen := (lane == 1) == label
  match level.val with
  | 0 => false
  | 1 => if phase then true else chosen
  | 2 => if phase then chosen else !chosen
  | _ => if phase then !chosen else true

/-- Each block has a shared Boolean orientation. Different blocks have
arbitrary labels, and the row numbered zero is an empty separating row. -/
def plane (phase : Bool) (labels : Int → Bool) : Config :=
  place (p := 1) (fun y => row phase (residue 3 y) (labels (y/4)))

private def nearbyLabel (level : Fin 4) (dy : Int) (prev here next : Bool) : Bool :=
  if (level.val : Int)+dy < 0 then prev
  else if 4 ≤ (level.val : Int)+dy then next else here

private theorem quotient_near (y dy : Int) (labels : Int → Bool) (near : -1 ≤ dy ∧ dy ≤ 1) :
    labels ((y+dy)/4) = nearbyLabel (residue 3 y) dy (labels (y/4-1)) (labels (y/4)) (labels (y/4+1)) := by
  unfold nearbyLabel
  have value : ((residue 3 y).val : Int) = y%4 := residue_value 3 y
  rw [value]
  split
  · rw [show (y+dy)/4 = y/4-1 by omega]
  · split
    · rw [show (y+dy)/4 = y/4+1 by omega]
    · rw [show (y+dy)/4 = y/4 by omega]

private theorem gate (phase : Bool) (level : Fin 4) (lane : Fin 2) (prev here next : Bool) :
    gateTwo true (fun j =>
      let d := smallTwo[j]
      row phase (translate 3 level d.2) (nearbyLabel level d.2 prev here next) (translate 1 lane d.1)) =
    row (!phase) level here lane := by
  revert phase level lane prev here next
  decide +kernel

theorem step_plane (phase : Bool) (labels : Int → Bool) :
    step highLife (plane phase labels) = plane (!phase) labels := by
  change step (planarRule true) (plane phase labels) = _
  rw [plane,← tick_exact (encoding true)]
  funext ⟨x,y⟩
  let i := residue 1 x
  change readOut true y i (fun q => row phase (residue 3 q.1) (labels (q.1/4)) q.2) = _
  rw [readOut_two]
  have input : (fun j : Fin 6 =>
      let d := smallTwo[j]
      row phase (residue 3 (y+d.2)) (labels ((y+d.2)/4)) (translate 1 i d.1)) =
      (fun j =>
        let d := smallTwo[j]
        row phase (translate 3 (residue 3 y) d.2)
          (nearbyLabel (residue 3 y) d.2 (labels (y/4-1)) (labels (y/4)) (labels (y/4+1)))
          (translate 1 i d.1)) := by
    funext j
    have near : -1 ≤ (smallTwo[j]).2 ∧ (smallTwo[j]).2 ≤ 1 :=
      (by decide +kernel : ∀ k : Fin 6, -1 ≤ (smallTwo[k]).2 ∧ (smallTwo[k]).2 ≤ 1) j
    dsimp only
    rw [translate_residue,translate_residue,quotient_near _ _ labels near]
  change gateTwo true (fun j =>
    let d := smallTwo[j]
    row phase (residue 3 (y+d.2)) (labels ((y+d.2)/4)) (translate 1 i d.1)) = _
  rw [input,gate]
  rfl

theorem evolve_plane (phase : Bool) (labels : Int → Bool) (t : Nat) :
    evolve highLife t (plane phase labels) = plane (Bool.xor phase (t%2 == 1)) labels := by
  induction t with
  | zero => simp [evolve]
  | succ t ih =>
    rw [evolve,ih,step_plane]
    cases earlier : t%2 == 1
    · have odd : (t+1)%2 = 1 := by simp only [beq_eq_false_iff_ne] at earlier; omega
      simp [odd]
    · have even : (t+1)%2 = 0 := by simp only [beq_iff_eq] at earlier; omega
      simp [even]

theorem residue_level (j : Int) (level : Fin 4) :
    residue 3 (4*j+level.val) = level := by
  apply Fin.ext
  have value := residue_value 3 (4*j+level.val)
  have bound := level.isLt
  omega

theorem read_label (phase : Bool) (labels : Int → Bool) (j : Int) :
    plane phase labels (1,4*j+(if phase then 2 else 1)) = labels j := by
  cases phase
  · change row false (residue 3 (4*j+1)) (labels ((4*j+1)/4)) (residue 1 1) = _
    rw [show residue 3 (4*j+1) = 1 from residue_level j 1,show (4*j+1)/4 = j by omega]
    cases labels j <;> rfl
  · change row true (residue 3 (4*j+2)) (labels ((4*j+2)/4)) (residue 1 1) = _
    rw [show residue 3 (4*j+2) = 2 from residue_level j 2,show (4*j+2)/4 = j by omega]
    cases labels j <;> rfl

theorem read_phase (phase : Bool) (labels : Int → Bool) :
    (plane phase labels (0,1) && plane phase labels (1,1)) = phase := by
  change (row phase 1 (labels 0) 0 && row phase 1 (labels 0) 1) = _
  cases phase <;> cases labels 0 <;> rfl

theorem horizontal_period (phase : Bool) (labels : Int → Bool) :
    Periodic 1 (plane phase labels) ∧ ¬ Periodic 0 (plane phase labels) := by
  refine ⟨place_periodic _,fun uniform => ?_⟩
  have same := uniform 0 (if phase then 2 else 1)
  cases phase
  · change row false 1 (labels 0) 1 = row false 1 (labels 0) 0 at same
    cases bit : labels 0 <;> rw [bit] at same <;> contradiction
  · change row true 2 (labels 0) 1 = row true 2 (labels 0) 0 at same
    cases bit : labels 0 <;> rw [bit] at same <;> contradiction

theorem plane_injective (first second : Bool) (a b : Int → Bool)
    (same : plane first a = plane second b) : first = second ∧ a = b := by
  have phase : first = second := by rw [← read_phase first a,same,read_phase]
  refine ⟨phase,?_⟩
  subst second
  funext j
  rw [← read_label first a j,same,read_label]

theorem minimal_time_period (phase : Bool) (labels : Int → Bool) (t : Nat) :
    evolve highLife t (plane phase labels) = plane phase labels ↔ t%2 = 0 := by
  rw [evolve_plane]
  constructor
  · intro same
    have phases := (plane_injective _ _ _ _ same).1
    cases phase <;> cases bit : t%2 == 1 <;> simp [bit] at phases
    all_goals simp only [beq_eq_false_iff_ne] at bit; omega
  · intro even
    simp [even]

/-- A closed oscillator with finitely many orientation transitions.
Time uses one phase bit and all local reads share the orientation index. -/
structure Program where
  phase : Bool
  background : Bool
  edges : PersistentEndpointParity.ElasticSigned

def Program.empty (background : Bool) : Program := ⟨false,background,.empty⟩

def Program.label (program : Program) (j : Int) : Bool :=
  Bool.xor program.background (program.edges.before (j+1))

def Program.decode (program : Program) : Config := plane program.phase program.label

def Program.advance (program : Program) (t : Nat) : Program :=
  {program with phase := Bool.xor program.phase (t%2 == 1)}

def Program.toggle (program : Program) (edge : Int) : Program × Nat :=
  let (next,work) := program.edges.toggle edge
  ({program with edges := next},work)

theorem Program.advance_exact (program : Program) (t : Nat) :
    (program.advance t).decode = evolve highLife t program.decode :=
  (evolve_plane program.phase program.label t).symm

theorem Program.advance_add (program : Program) (a b : Nat) :
    ((program.advance a).advance b).decode = (program.advance (a+b)).decode := by
  rw [advance_exact,advance_exact,advance_exact,evolve_add]

theorem Program.toggle_label (program : Program) (edge j : Int) :
    (program.toggle edge).1.label j = Bool.xor (program.label j) (decide (edge ≤ j)) := by
  change Bool.xor program.background ((program.edges.toggle edge).1.before (j+1)) =
    Bool.xor (program.label j) (decide (edge ≤ j))
  have same : decide (edge < j+1) = decide (edge ≤ j) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  rw [PersistentEndpointParity.ElasticSigned.toggle_before,
    same,← Bool.xor_assoc]
  rfl

theorem Program.toggle_cancel (program : Program) (edge : Int) :
    ((program.toggle edge).1.toggle edge).1.decode = program.decode := by
  have labels : ((program.toggle edge).1.toggle edge).1.label = program.label := by
    funext j
    rw [toggle_label,toggle_label,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  change plane program.phase _ = plane program.phase _
  rw [labels]

theorem Program.toggle_work (program : Program) (edge : Int) :
    (program.toggle edge).2 ≤ max 1 (program.edges.side edge).tree.height :=
  program.edges.toggle_work_height edge

theorem Program.advance_toggle (program : Program) (t : Nat) (edge : Int) :
    ((program.advance t).toggle edge).1 = (program.toggle edge).1.advance t := rfl

theorem Program.read_label (program : Program) (j : Int) :
    program.decode (1,4*j+(if program.phase then 2 else 1)) = program.label j :=
  HighLifeStripeOscillator.read_label program.phase program.label j

end HighLifeStripeOscillator

end CVLab.PeriodicColumns

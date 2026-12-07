import CVLab.PeriodTwoOscillator
import CVLab.Locality
import CVLab.PlanarCutLowerBounds

namespace CVLab.PeriodicColumns.HighLifeStripeOscillator

private def rowStep (below center above : Row 1) (lane : Fin 2) : Bool :=
  gateTwo true (fun j =>
    let d := smallTwo[j]
    let source := if d.2 = -1 then below else if d.2 = 0 then center else above
    source (translate 1 lane d.1))

private theorem tick_rowStep (rows : Signal 1) (y : Int) (lane : Fin 2) :
    tick (encoding true) rows y lane = rowStep (rows (y-1)) (rows y) (rows (y+1)) lane := by
  change readOut true y lane (fun q => rows q.1 q.2) = _
  rw [readOut_two,rowStep]
  congr 1
  funext j
  have level : (smallTwo[j]).2 = -1 ∨ (smallTwo[j]).2 = 0 ∨ (smallTwo[j]).2 = 1 :=
    (by decide +kernel : ∀ k : Fin 6, (smallTwo[k]).2 = -1 ∨ (smallTwo[k]).2 = 0 ∨ (smallTwo[k]).2 = 1) j
  change rows (y+(smallTwo[j]).2) (translate 1 lane (smallTwo[j]).1) = _
  dsimp only
  rcases level with h|h|h <;> rw [h] <;> simp [Int.sub_eq_add_neg]

private def phasedRows (phases labels : Int → Bool) : Signal 1 :=
  fun y => row (phases (y/4)) (residue 3 y) (labels (y/4))

/-- An oriented oscillator block now carries a local phase as well as
an orientation. Both are queried by block address. -/
def phasedPlane (phases labels : Int → Bool) : Config := place (phasedRows phases labels)

private theorem phasedRows_zero (phases labels : Int → Bool) (y : Int) (zero : y%4 = 0) :
    phasedRows phases labels y = fun _ => false := by
  have exactY : y = 4*(y/4)+((0 : Fin 4).val : Int) := by omega
  have residueZero : residue 3 y = 0 :=
    (congrArg (residue 3) exactY).trans (residue_level _ 0)
  funext lane
  rw [phasedRows,residueZero]
  rfl

private theorem phasedRows_at (phases labels : Int → Bool) (j : Int) (level : Fin 4) :
    phasedRows phases labels (4*j+level.val) = row (phases j) level (labels j) := by
  have small := level.isLt
  unfold phasedRows
  rw [residue_level,show (4*j+(level.val : Int))/4 = j by omega]

/-- A guard row is born on both lanes on a phase-zero to phase-one
seam, or on a phase-one to phase-zero seam with agreeing orientations. -/
def ignites (left right a b : Bool) : Bool :=
  (left != right) && (!left || (a == b))

private theorem guard_gate (left right a b : Bool) (lane : Fin 2) :
    rowStep (row left 3 a) (fun _ => false) (row right 1 b) lane =
      ignites left right a b := by
  revert left right a b lane
  decide +kernel

theorem phased_step_guard (phases labels : Int → Bool) (j x : Int) :
    step highLife (phasedPlane phases labels) (x,4*j) =
      ignites (phases (j-1)) (phases j) (labels (j-1)) (labels j) := by
  change step (planarRule true) (place (phasedRows phases labels)) (x,4*j) = _
  rw [← tick_exact (encoding true)]
  change tick (encoding true) (phasedRows phases labels) (4*j) (residue 1 x) = _
  rw [tick_rowStep,phasedRows_zero _ _ (4*j) (by omega),
    show 4*j-1 = 4*(j-1)+((3 : Fin 4).val : Int) by omega,
    show 4*j+1 = 4*j+((1 : Fin 4).val : Int) by rfl,
    phasedRows_at,phasedRows_at,guard_gate]

theorem phased_step_interior (phases labels : Int → Bool) (x y : Int) (interior : y%4 ≠ 0) :
    step highLife (phasedPlane phases labels) (x,y) =
      phasedPlane (fun j => !(phases j)) labels (x,y) := by
  have compatible : agreeWithin 1 (x,y) (phasedPlane phases labels) (plane (phases (y/4)) labels) := by
    intro q bounds
    obtain ⟨_,_,lower,upper⟩ := bounds
    change y-1 ≤ q.2 at lower
    change q.2 ≤ y+1 at upper
    change phasedRows phases labels q.2 (residue 1 q.1) =
      phasedRows (fun _ => phases (y/4)) labels q.2 (residue 1 q.1)
    by_cases guard : q.2%4 = 0
    · rw [phasedRows_zero _ _ _ guard,phasedRows_zero _ _ _ guard]
    · have withinBlock : q.2/4 = y/4 := by omega
      simp only [phasedRows,withinBlock]
  rw [step_local highLife compatible,step_plane]
  rfl

/-- An exact one-step reader for a collection of independently phased blocks. -/
def phaseStep (phases labels : Int → Bool) (p : Point) : Bool :=
  let j := p.2/4
  if p.2%4 = 0 then ignites (phases (j-1)) (phases j) (labels (j-1)) (labels j)
  else phasedPlane (fun k => !(phases k)) labels p

theorem phaseStep_exact (phases labels : Int → Bool) :
    phaseStep phases labels = step highLife (phasedPlane phases labels) := by
  funext ⟨x,y⟩
  unfold phaseStep
  dsimp only
  split
  · rename_i guard
    have observed := phased_step_guard phases labels (y/4) x
    rw [show 4*(y/4) = y by omega] at observed
    exact observed.symm
  · exact (phased_step_interior phases labels x y (by assumption)).symm

private def cutPhase (left : Bool) (j : Int) : Bool :=
  if j < 0 then left else !left

/-- A single phase seam at row zero. Labels on both sides are arbitrary. -/
def cut (left : Bool) (labels : Int → Bool) : Config := phasedPlane (cutPhase left) labels

theorem step_cut (left : Bool) (labels : Int → Bool) (x y : Int) :
    step highLife (cut left labels) (x,y) =
      if y = 0 then ignites left (!left) (labels (-1)) (labels 0)
      else cut (!left) labels (x,y) := by
  by_cases boundary : y%4 = 0
  · have level : y = 4*(y/4) := by omega
    have updated := phased_step_guard (cutPhase left) labels (y/4) x
    rw [← level] at updated
    rw [cut,updated]
    by_cases seam : y = 0
    · rw [if_pos seam,seam]
      rfl
    · rw [if_neg seam]
      change _ = phasedRows (cutPhase (!left)) labels y (residue 1 x)
      rw [phasedRows_zero _ _ _ boundary]
      rcases (show y < 0 ∨ 0 < y by omega) with below|above
      · simp [cutPhase,show y/4-1 < 0 by omega,show y/4 < 0 by omega,ignites]
      · simp [cutPhase,show ¬ y/4-1 < 0 by omega,show ¬ y/4 < 0 by omega,ignites]
  · rw [if_neg (show y ≠ 0 by omega),cut,phased_step_interior _ _ _ _ boundary]
    change row (!(cutPhase left (y/4))) _ _ _ = row (cutPhase (!left) (y/4)) _ _ _
    by_cases side : y/4 < 0 <;> simp [cutPhase,side]

theorem step_cut_delayed (labels : Int → Bool) (different : labels (-1) ≠ labels 0) :
    step highLife (cut true labels) = cut false labels := by
  funext ⟨x,y⟩
  rw [step_cut]
  by_cases seam : y = 0
  · rw [if_pos seam,seam]
    change ignites true false (labels (-1)) (labels 0) =
      phasedRows (cutPhase false) labels 0 (residue 1 x)
    rw [phasedRows_zero _ _ _ (by decide)]
    simp [ignites,different]
  · simp [seam]

private def injectedRows (labels : Int → Bool) : Signal 1 :=
  fun y => if y = 0 then fun _ => true else phasedRows (cutPhase true) labels y

private theorem step_cut_injected (labels : Int → Bool) :
    step highLife (cut false labels) = place (injectedRows labels) := by
  funext ⟨x,y⟩
  rw [step_cut]
  change (if y = 0 then ignites false true (labels (-1)) (labels 0)
    else phasedRows (cutPhase true) labels y (residue 1 x)) =
    injectedRows labels y (residue 1 x)
  by_cases seam : y = 0 <;> simp [injectedRows,ignites,seam]

private theorem injected_outside_right (labels : Int → Bool) (n : Nat) (x y : Int) (outside : (n : Int) < y) :
    evolve highLife n (place (injectedRows labels)) (x,y) =
      plane (n%2 == 1) labels (x,y) := by
  have agrees : agreeWithin n (x,y) (place (injectedRows labels)) (plane false labels) := by
    intro ⟨u,v⟩ bounds
    have lower : y-(n : Int) ≤ v := bounds.2.2.1
    have positive : 0 < v := by omega
    have block : ¬ v/4 < 0 := by omega
    change injectedRows labels v (residue 1 u) = row false (residue 3 v) (labels (v/4)) (residue 1 u)
    simp [injectedRows,show v ≠ 0 by omega,phasedRows,cutPhase,block]
  rw [evolve_local highLife n agrees,evolve_plane,Bool.false_xor]

private def pulseRow (level : Nat) (label : Bool) : Row 1 :=
  match level with
  | 1 => row false 2 label
  | 2 => fun _ => false
  | _ => fun _ => true

/-- Read the outward edge after the separator first lights. The
offset from the separator is also the elapsed time since ignition. -/
def rightFront (labels : Int → Bool) (n : Nat) (x : Int) : Bool :=
  pulseRow (n%4) (labels ((n : Int)/4)) (residue 1 x)

private theorem pulse_gate (k : Fin 4) (here next : Bool) (lane : Fin 2) :
    let first := if k.val = 3 then next else here
    let second := if 2 ≤ k.val then next else here
    let phase := k.val%2 == 1
    rowStep (pulseRow k.val here) (row phase (translate 3 k 1) first) (row phase (translate 3 k 2) second) lane =
      pulseRow (translate 3 k 1).val first lane := by
  revert k here next lane
  decide +kernel

private theorem pulse_step (labels : Int → Bool) (n : Nat) :
    rowStep (pulseRow (n%4) (labels ((n : Int)/4)))
      (phasedRows (fun _ => n%2 == 1) labels ((n : Int)+1))
      (phasedRows (fun _ => n%2 == 1) labels ((n : Int)+2)) =
      pulseRow ((n+1)%4) (labels (((n+1 : Nat) : Int)/4)) := by
  let k := residue 3 n
  have val : (k.val : Int) = (n : Int)%4 := residue_value 3 n
  have timePhase : (n%2 == 1) = (k.val%2 == 1) := by
    rw [show n%2 = k.val%2 by omega]
  have atK : n%4 = k.val := by omega
  have nextK : (n+1)%4 = (translate 3 k 1).val := by
    have atNext := residue_value 3 ((n : Int)+1)
    rw [← translate_residue] at atNext
    change ((translate 3 k 1).val : Int) = ((n : Int)+1)%4 at atNext
    omega
  have firstLabel : labels (((n : Int)+1)/4) =
      (if k.val = 3 then labels ((n : Int)/4+1) else labels ((n : Int)/4)) := by
    split
    · rw [show ((n : Int)+1)/4 = (n : Int)/4+1 by omega]
    · rw [show ((n : Int)+1)/4 = (n : Int)/4 by omega]
  have secondLabel : labels (((n : Int)+2)/4) =
      (if 2 ≤ k.val then labels ((n : Int)/4+1) else labels ((n : Int)/4)) := by
    split
    · rw [show ((n : Int)+2)/4 = (n : Int)/4+1 by omega]
    · rw [show ((n : Int)+2)/4 = (n : Int)/4 by omega]
  simp only [phasedRows,Int.natCast_add,Int.natCast_one,← translate_residue,
    timePhase,nextK,atK,firstLabel,secondLabel]
  exact funext (pulse_gate k _ _)

private theorem sample_injected (labels : Int → Bool) (n : Nat) (y : Int) (lane : Fin 2) :
    evolve highLife n (place (injectedRows labels)) (lane.val,y) =
      replay (encoding true) n (injectedRows labels) y lane := by
  change evolve (planarRule true) n _ _ = _
  rw [← replay_exact (encoding true)]
  change replay (encoding true) n (injectedRows labels) y (residue 1 lane.val) = _
  rw [residue_repr]

private theorem replay_outside_right (labels : Int → Bool) (n : Nat) (y : Int) (outside : (n : Int) < y) :
    replay (encoding true) n (injectedRows labels) y =
      phasedRows (fun _ => n%2 == 1) labels y := by
  funext lane
  rw [← sample_injected,injected_outside_right _ _ _ _ outside]
  change phasedRows (fun _ => n%2 == 1) labels y (residue 1 lane.val) = _
  rw [residue_repr]

private theorem replay_right_front (labels : Int → Bool) (n : Nat) :
    replay (encoding true) n (injectedRows labels) n =
      pulseRow (n%4) (labels ((n : Int)/4)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext lane
    rw [replay,tick_rowStep]
    simp only [Int.natCast_succ,show (n : Int)+1-1 = n by omega,
      show (n : Int)+1+1 = (n : Int)+2 by omega]
    rw [ih,replay_outside_right _ _ _ (by omega),replay_outside_right _ _ _ (by omega)]
    exact congrFun (pulse_step labels n) lane

theorem cut_right_front (labels : Int → Bool) (n : Nat) (x : Int) :
    evolve highLife (1+n) (cut false labels) (x,n) = rightFront labels n x := by
  rw [evolve_add]
  change evolve highLife n (step highLife (cut false labels)) (x,n) = _
  rw [step_cut_injected]
  change evolve (planarRule true) n (place (injectedRows labels)) (x,n) = _
  rw [← replay_exact (encoding true)]
  exact congrFun (replay_right_front labels n) (residue 1 x)

theorem cut_outside_right (labels : Int → Bool) (n : Nat) (x y : Int) (outside : (n : Int) < y) :
    evolve highLife (1+n) (cut false labels) (x,y) = plane (n%2 == 1) labels (x,y) := by
  rw [evolve_add]
  change evolve highLife n (step highLife (cut false labels)) (x,y) = _
  rw [step_cut_injected,injected_outside_right labels n x y outside]

/-- A sender chooses whether the separator is fully occupied at the
start of the signal. All other rows agree with the reverse phase cut. -/
def signal (send : Bool) (labels : Int → Bool) : Config :=
  if send then place (injectedRows labels) else cut true labels

theorem signal_ignition (labels : Int → Bool) :
    step highLife (cut false labels) = signal true labels :=
  step_cut_injected labels

theorem signal_delayed_ignition (labels : Int → Bool) (different : labels (-1) ≠ labels 0) :
    evolve highLife 2 (cut true labels) = signal true labels := by
  change step highLife (step highLife (cut true labels)) = _
  rw [step_cut_delayed labels different,signal_ignition]

theorem signal_same_off_guard (send : Bool) (labels : Int → Bool) (x y : Int) (outside : y ≠ 0) :
    signal send labels (x,y) = cut true labels (x,y) := by
  cases send <;> simp [signal,injectedRows,cut,phasedPlane,place,outside]

/-- Within a right-going certificate, the launch row carries the bit
and all later initial rows are those of the phase-zero oscillator. -/
theorem signal_initial_right (send : Bool) (labels : Int → Bool) (x y : Int) (nonneg : 0 ≤ y) :
    signal send labels (x,y) = if y = 0 then send else plane false labels (x,y) := by
  by_cases guard : y = 0
  · subst y
    cases send <;> rfl
  · rw [if_neg guard,signal_same_off_guard send labels x y guard]
    have block : ¬ y/4 < 0 := by omega
    change phasedRows (cutPhase true) labels y (residue 1 x) = phasedRows (fun _ => false) labels y (residue 1 x)
    simp [phasedRows,cutPhase,block]

private theorem evolve_quiet_right (labels : Int → Bool) (n : Nat) (x y : Int) (outside : (n : Int) ≤ y) :
    evolve highLife n (signal false labels) (x,y) = plane (n%2 == 1) labels (x,y) := by
  have agrees : agreeWithin n (x,y) (signal false labels) (plane false labels) := by
    intro ⟨u,v⟩ bounds
    have lower : y-(n : Int) ≤ v := bounds.2.2.1
    have block : ¬ v/4 < 0 := by omega
    change phasedRows (cutPhase true) labels v (residue 1 u) = phasedRows (fun _ => false) labels v (residue 1 u)
    simp [phasedRows,cutPhase,block]
  rw [evolve_local highLife n agrees,evolve_plane,Bool.false_xor]

/-- The positive light-cone edge can be decoded without replay, with
one label query and a fixed number of residue operations. -/
def readSignalRight (send : Bool) (labels : Int → Bool) (n : Nat) (x : Int) : Bool :=
  if send then rightFront labels n x else plane (n%2 == 1) labels (x,n)

theorem readSignalRight_exact (send : Bool) (labels : Int → Bool) (n : Nat) (x : Int) :
    evolve highLife n (signal send labels) (x,n) = readSignalRight send labels n x := by
  cases send
  · exact evolve_quiet_right labels n x n (by omega)
  · rw [← signal_ignition]
    have observed := cut_right_front labels n x
    rw [evolve_add] at observed
    exact observed

theorem signal_outside_right (send : Bool) (labels : Int → Bool) (n : Nat) (x y : Int) (outside : (n : Int) < y) :
    evolve highLife n (signal send labels) (x,y) = plane (n%2 == 1) labels (x,y) := by
  cases send
  · exact evolve_quiet_right labels n x y (by omega)
  · exact injected_outside_right labels n x y outside

/-- The observed horizontal residue at an edge of the given phase and label. -/
def receiveLane (level : Nat) (label : Bool) : Fin 2 :=
  if level = 0 then 0 else if level = 2 then (if label then 0 else 1) else (if label then 1 else 0)

private theorem receive_gate (k : Fin 4) (label send : Bool) :
    (if send then pulseRow k.val label (receiveLane k.val label)
    else row (k.val%2 == 1) k label (receiveLane k.val label)) =
    Bool.xor send (k.val == 1 || k.val == 2) := by
  revert k label send
  decide +kernel

/-- The address choice and the predicted future cell share a single
read of the receiver block label. -/
def readReceiverCell (send : Bool) (labels : Int → Bool) (n : Nat) : Bool :=
  let k := residue 3 n
  let label := labels ((n : Int)/4)
  let lane := receiveLane k.val label
  if send then pulseRow k.val label lane else row (k.val%2 == 1) k label lane

theorem readReceiverCell_exact (send : Bool) (labels : Int → Bool) (n : Nat) :
    readSignalRight send labels n (receiveLane (n%4) (labels ((n : Int)/4))).val =
      readReceiverCell send labels n := by
  let k := residue 3 n
  have val : (k.val : Int) = (n : Int)%4 := residue_value 3 n
  have atK : n%4 = k.val := by omega
  have phase : n%2 = k.val%2 := by omega
  change (if send then pulseRow (n%4) (labels ((n : Int)/4))
      (residue 1 (receiveLane (n%4) (labels ((n : Int)/4))).val)
    else row (n%2 == 1) k (labels ((n : Int)/4))
      (residue 1 (receiveLane (n%4) (labels ((n : Int)/4))).val)) = _
  rw [residue_repr,atK,phase]
  rfl

/-- A receiver on the positive light-cone edge can recover the sender
bit using only its own block's label and the time residue. -/
def receiveRight (send : Bool) (labels : Int → Bool) (n : Nat) : Bool :=
  let level := n%4
  Bool.xor (readReceiverCell send labels n) (level == 1 || level == 2)

theorem receiveRight_exact (send : Bool) (labels : Int → Bool) (n : Nat) :
    receiveRight send labels n = send := by
  let k := residue 3 n
  have val : (k.val : Int) = (n : Int)%4 := residue_value 3 n
  have atK : n%4 = k.val := by omega
  change Bool.xor (if send then pulseRow k.val (labels ((n : Int)/4))
      (receiveLane k.val (labels ((n : Int)/4)))
    else row (k.val%2 == 1) k (labels ((n : Int)/4)) (receiveLane k.val (labels ((n : Int)/4))))
    (n%4 == 1 || n%4 == 2) = send
  rw [atK,receive_gate,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem receiveRight_physical (send : Bool) (labels : Int → Bool) (n : Nat) :
    let level := n%4
    let lane := receiveLane level (labels ((n : Int)/4))
    Bool.xor (evolve highLife n (signal send labels) (lane.val,n)) (level == 1 || level == 2) = send := by
  dsimp only
  rw [readSignalRight_exact,readReceiverCell_exact]
  exact receiveRight_exact send labels n

private def flipY (p : Point) : Point := (p.1,-p.2)

def flipLabels (labels : Int → Bool) (j : Int) : Bool := !(labels (-j-1))

private theorem flip_row (phase label : Bool) (level : Fin 4) (lane : Fin 2) :
    row phase (residue 3 (-(level.val : Int))) label lane = row (!phase) level (!label) lane := by
  revert phase label level lane
  decide +kernel

private theorem cut_reflect (left : Bool) (labels : Int → Bool) :
    cut left labels ∘ flipY = cut left (flipLabels labels) := by
  funext ⟨x,y⟩
  change phasedRows (cutPhase left) labels (-y) (residue 1 x) =
    phasedRows (cutPhase left) (flipLabels labels) y (residue 1 x)
  by_cases boundary : y%4 = 0
  · rw [phasedRows_zero _ _ (-y) (by omega),phasedRows_zero _ _ y boundary]
  · have block : (-y)/4 = -(y/4)-1 := by omega
    have residueNeg : residue 3 (-y) = residue 3 (-((residue 3 y).val : Int)) := by
      apply Fin.ext
      have a := residue_value 3 (-y)
      have b := residue_value 3 (-((residue 3 y).val : Int))
      have level := residue_value 3 y
      omega
    have side : cutPhase left (-(y/4)-1) = !(cutPhase left (y/4)) := by
      by_cases negative : y/4 < 0
      · simp [cutPhase,negative,show ¬ -(y/4)-1 < 0 by omega]
      · simp [cutPhase,negative,show -(y/4)-1 < 0 by omega]
    rw [phasedRows,phasedRows,block,residueNeg,side,flip_row,Bool.not_not,flipLabels]

private theorem signal_reflect (send : Bool) (labels : Int → Bool) :
    signal send labels ∘ flipY = signal send (flipLabels labels) := by
  funext ⟨x,y⟩
  by_cases guard : y = 0
  · subst y
    cases send
    · exact congrFun (cut_reflect true labels) (x,0)
    · rfl
  · change signal send labels (x,-y) = _
    rw [signal_same_off_guard _ _ _ _ (by omega),signal_same_off_guard _ _ _ _ guard]
    exact congrFun (cut_reflect true labels) (x,y)

theorem signal_evolve_reflect (send : Bool) (labels : Int → Bool) (n : Nat) (x y : Int) :
    evolve highLife n (signal send labels) (x,-y) =
      evolve highLife n (signal send (flipLabels labels)) (x,y) := by
  rw [← signal_reflect,evolve_reindex highLife flipY (by intro p d; simp [flipY,add,Int.neg_add])
    (by decide +kernel)]
  rfl

def readSignalLeft (send : Bool) (labels : Int → Bool) (n : Nat) (x : Int) : Bool :=
  readSignalRight send (flipLabels labels) n x

theorem readSignalLeft_exact (send : Bool) (labels : Int → Bool) (n : Nat) (x : Int) :
    evolve highLife n (signal send labels) (x,-(n : Int)) = readSignalLeft send labels n x := by
  rw [signal_evolve_reflect,readSignalRight_exact]
  rfl

theorem signal_outside_left (send : Bool) (labels : Int → Bool) (n : Nat) (x y : Int) (outside : y < -(n : Int)) :
    evolve highLife n (signal send labels) (x,y) = plane (n%2 == 1) (flipLabels labels) (x,-y) := by
  have edge := signal_evolve_reflect send labels n x (-y)
  rw [Int.neg_neg] at edge
  rw [edge,signal_outside_right _ _ _ _ _ (by omega)]

def receiveLeft (send : Bool) (labels : Int → Bool) (n : Nat) : Bool :=
  receiveRight send (flipLabels labels) n

theorem receiveLeft_exact (send : Bool) (labels : Int → Bool) (n : Nat) :
    receiveLeft send labels n = send := by
  exact receiveRight_exact send (flipLabels labels) n

theorem receiveLeft_physical (send : Bool) (labels : Int → Bool) (n : Nat) :
    let level := n%4
    let lane := receiveLane level (flipLabels labels ((n : Int)/4))
    Bool.xor (evolve highLife n (signal send labels) (lane.val,-(n : Int))) (level == 1 || level == 2) = send := by
  simpa only [signal_evolve_reflect] using receiveRight_physical send (flipLabels labels) n

end CVLab.PeriodicColumns.HighLifeStripeOscillator

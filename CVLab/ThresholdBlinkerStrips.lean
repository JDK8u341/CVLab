import CVLab.IndexedRectangles
import CVLab.PackedPlanarReplay
import CVLab.MovingBandDelayedProbe
import CVLab.ThresholdCutNetwork

namespace CVLab.ThresholdBlinkerStrips

open IndexedStrips
open IndependentGliderQueries (Thresholds)
open ThresholdCuts ThresholdSeamClosure
open ThresholdSeamClosure.EndpointSignatures (Legal)

variable {m : Nat} {widths : Fin m → Nat}

/-- A width-three column of oscillator slots, with two blank rows and columns between footprints. -/
def shape (time : Nat) (p : Point) : Bool :=
  if time % 2 = 0 then decide (-1 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0)
  else decide (p.1 = 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1)

private def horizontal : List Point := [(-1,0),(0,0),(1,0)]
private def vertical : List Point := [(0,-1),(0,0),(0,1)]

private theorem shape_cells (time : Nat) :
    shape time = finitePattern (if time % 2 = 0 then horizontal else vertical) := by
  funext p
  obtain ⟨x,y⟩ := p
  apply Bool.eq_iff_iff.mpr
  by_cases even : time % 2 = 0 <;>
    simp [shape,even,finitePattern,horizontal,vertical,List.contains_iff_mem,Prod.mk.injEq] <;> omega

private theorem phase_step (high : Bool) (time : Nat) :
    step (PlanarRaster.rasterRule high) (shape time) = shape (time+1) := by
  let orbit := CausalColumnSeam.ExteriorCut.MovingBand.DelayedProbe.small_orbits high
  have h : horizontal = CausalColumnSeam.ExteriorCut.MovingBand.DelayedProbe.lower.map (fun p => add p (-1,2)) := by
    decide +kernel
  have v : vertical = CausalColumnSeam.ExteriorCut.MovingBand.DelayedProbe.lowerNext.map (fun p => add p (-1,2)) := by
    decide +kernel
  have centerH : finitePattern horizontal =
      shift (-1,2) (finitePattern CausalColumnSeam.ExteriorCut.MovingBand.DelayedProbe.lower) := by
    rw [h,translate_finitePattern]
  have centerV : finitePattern vertical =
      shift (-1,2) (finitePattern CausalColumnSeam.ExteriorCut.MovingBand.DelayedProbe.lowerNext) := by
    rw [v,translate_finitePattern]
  rw [shape_cells,shape_cells]
  by_cases even : time % 2 = 0
  · rw [if_pos even,if_neg (by omega),centerH,centerV,step_shift]
    exact congrArg (shift (-1,2)) orbit.1
  · rw [if_neg even,if_pos (by omega),centerH,centerV,step_shift]
    exact congrArg (shift (-1,2)) orbit.2.1

private theorem shape_bound (time : Nat) (p : Point) (lit : shape time p = true) :
    InStrip 3 (-1) p ∧ InStrip 3 (-1) (swapAxes p) := by
  unfold shape at lit
  unfold InStrip swapAxes
  split at lit <;> simp only [decide_eq_true_eq] at lit <;> dsimp <;> omega

private def frame (occupied : Bool) (time : Nat) : Config :=
  if occupied then shape time else emptyConfig

private theorem frame_evolve (high occupied : Bool) (time : Nat) :
    evolve (PlanarRaster.rasterRule high) time (frame occupied 0) = frame occupied time := by
  have quiet : PlanarRaster.rasterRule high false 0 = false := by cases high <;> decide
  induction time with
  | zero => rfl
  | succ time ih =>
    rw [evolve,ih]
    cases occupied
    · exact step_empty _ quiet
    · exact phase_step high time

abbrev Name (widths : Fin m → Nat) := Σ lane : Fin m, Fin (widths lane)

/-- Euclidean division gives the lane, the row slot, and the point relative to the oscillator center. -/
private def address (p : Point) : Int × Int × Point :=
  let i := slot 3 (-1) p.1
  let j := slot 3 (-1) p.2
  (i,j,(p.1-stride 3*i,p.2-stride 3*j))

private def nameAt (widths : Fin m → Nat) (i j : Int) : Option (Name widths) :=
  if lane : 0 ≤ i ∧ i.toNat < m then
    let id : Fin m := ⟨i.toNat,lane.2⟩
    if row : 0 ≤ j ∧ j.toNat < widths id then some ⟨id,⟨j.toNat,row.2⟩⟩ else none
  else none

/-- An arbitrary plane sample is either dark or reads one named threshold bit. -/
def key (widths : Fin m → Nat) (time : Nat) (p : Point) : Option (Name widths) :=
  let loc := address p
  if shape time loc.2.2 then nameAt widths loc.1 loc.2.1 else none

def bit (values : Fin m → Nat) (name : Name widths) : Bool :=
  decide (values name.1 ≤ name.2.val)

def readUsing (widths : Fin m → Nat) (values : Fin m → Nat) (time : Nat) : Config :=
  fun p => ((key widths time p).map (bit values)).getD false

def read (t : Thresholds widths) (time : Nat) : Config := readUsing widths (fun lane => (t lane).val) time

private def occupied (t : Thresholds widths) (i j : Int) : Bool :=
  ((nameAt widths i j).map (bit (fun lane => (t lane).val))).getD false

private theorem read_rectangles (t : Thresholds widths) (time : Nat) :
    read t time = rectangles 3 3 (-1) (-1) (fun j i => frame (occupied t i j) time) := by
  funext p
  rw [rectangles_read]
  change ((key widths time p).map (bit fun lane => (t lane).val)).getD false =
    frame (occupied t (address p).1 (address p).2.1) time (address p).2.2
  simp only [key,frame,occupied]
  cases named : nameAt widths (address p).1 (address p).2.1 with
  | none => simp [named,emptyConfig]
  | some n =>
    cases lit : shape time (address p).2.2 <;>
      cases b : bit (fun lane => (t lane).val) n <;> simp [named,lit,b,emptyConfig]

theorem read_exact (high : Bool) (t : Thresholds widths) (time : Nat) :
    read t time = evolve (PlanarRaster.rasterRule high) time (read t 0) := by
  have quiet : PlanarRaster.rasterRule high false 0 = false := by cases high <;> decide
  have bounded (j i : Int) (clock : Nat) (p : Point)
      (lit : evolve (PlanarRaster.rasterRule high) clock (frame (occupied t i j) 0) p = true) :
      InStrip 3 (-1) p ∧ InStrip 3 (-1) (swapAxes p) := by
    rw [frame_evolve] at lit
    unfold frame at lit
    split at lit
    · exact shape_bound clock p lit
    · cases lit
  rw [read_rectangles t time,read_rectangles t 0]
  rw [evolve_rectangles _ quiet 3 3 (fun _ => -1) (fun _ => -1) _ bounded time]
  apply congrArg (rectangles 3 3 (-1) (-1))
  funext j i
  exact (frame_evolve high (occupied t i j) time).symm

theorem read_advance (high : Bool) (t : Thresholds widths) (time ticks : Nat) :
    read t (time+ticks) = evolve (PlanarRaster.rasterRule high) ticks (read t time) := by
  rw [read_exact high t (time+ticks),read_exact high t time,evolve_add]

theorem read_period (t : Thresholds widths) (time : Nat) : read t (time+2) = read t time := by
  have same : shape (time+2) = shape time := by
    funext p
    unfold shape
    rw [show (time+2)%2 = time%2 by omega]
  funext p
  simp only [read,readUsing,key,same]

/-- Choose the rotating tip. Different times still refer to the same input bit. -/
def marker (time : Nat) (name : Name widths) : Point :=
  if time % 2 = 0 then (5*(name.1.val : Int)+1,5*(name.2.val : Int))
  else (5*(name.1.val : Int),5*(name.2.val : Int)+1)

private theorem address_marker (time : Nat) (name : Name widths) :
    address (marker time name) =
      ((name.1.val : Int),(name.2.val : Int),if time % 2 = 0 then (1,0) else (0,1)) := by
  have index (i : Nat) (offset : Int) (lo : -1 ≤ offset) (hi : offset ≤ 1) :
      slot 3 (-1) (5*(i : Int)+offset) = (i : Int) := by
    change (5*(i : Int)+offset-(-1)+1)/5 = (i : Int)
    omega
  by_cases even : time % 2 = 0
  · simp only [marker,even,if_true,address]
    rw [index _ 1 (by decide) (by decide),show slot 3 (-1) (5*(name.2.val : Int)) = (name.2.val : Int) by
      simpa using index name.2.val 0 (by decide) (by decide)]
    simp [stride]
    omega
  · simp only [marker,even,if_false,address]
    rw [show slot 3 (-1) (5*(name.1.val : Int)) = (name.1.val : Int) by
      simpa using index name.1.val 0 (by decide) (by decide),index _ 1 (by decide) (by decide)]
    simp [stride]
    omega

theorem key_marker (time : Nat) (name : Name widths) : key widths time (marker time name) = some name := by
  rw [key,address_marker]
  have h (j : Fin m) (i : Fin (widths j)) : nameAt widths (j.val : Int) (i.val : Int) = some ⟨j,i⟩ := by
    have lane : (0 : Int) ≤ ↑j.val ∧ (j.val : Int).toNat < m := by simp [j.isLt]
    have id : (⟨(j.val : Int).toNat,lane.2⟩ : Fin m) = j := Fin.ext (by simp)
    unfold nameAt
    rw [dif_pos lane]
    simp only [id]
    have row : (0 : Int) ≤ ↑i.val ∧ (i.val : Int).toNat < widths j := by simp [i.isLt]
    rw [dif_pos row]
    congr 1
  obtain ⟨lane,row⟩ := name
  by_cases even : time % 2 = 0 <;> simp [shape,even,h]

theorem marker_read (t : Thresholds widths) (time : Nat) (name : Name widths) :
    read t time (marker time name) = bit (fun lane => (t lane).val) name := by
  simp [read,readUsing,key_marker]

theorem returns_two (high : Bool) (t : Thresholds widths) :
    returns (PlanarRaster.rasterRule high) 2 (0,0) (read t 0) := by
  rw [returns,← read_exact high t 2,show (2 : Nat) = 0+2 from rfl,read_period]
  funext p
  simp [shift,sub]

theorem no_return_one (high : Bool) (t : Thresholds widths) (name : Name widths)
    (present : (t name.1).val ≤ name.2.val) :
    evolve (PlanarRaster.rasterRule high) 1 (read t 0) ≠ read t 0 := by
  intro same
  rw [← read_exact high t 1] at same
  have lit : read t 0 (marker 0 name) = true := by simp [marker_read,bit,present]
  have dark : read t 1 (marker 0 name) = false := by
    simp [read,readUsing,key,address_marker,shape]
  rw [same,lit] at dark
  contradiction

/-- The same named marker can be recovered at every phase without conflating different slots. -/
theorem read_injective (time : Nat) {t u : Thresholds widths} (same : read t time = read u time) : t = u := by
  funext lane
  apply Fin.ext
  by_cases eq : (t lane).val = (u lane).val
  · exact eq
  · let row : Fin (widths lane) := ⟨min (t lane).val (u lane).val,by
      have a := (t lane).isLt
      have b := (u lane).isLt
      omega⟩
    have sample := congrFun same (marker time ⟨lane,row⟩)
    rw [marker_read,marker_read] at sample
    have agreement := Bool.eq_iff_iff.mp sample
    simp only [bit,decide_eq_true_eq,row] at agreement
    omega

/-- A physical implication may compare tips sampled at independently chosen clocks. -/
structure Link (widths : Fin m → Nat) where
  source : Name widths
  target : Name widths
  fromTime : Nat
  toTime : Nat

def Link.seam (link : Link widths) : Seam widths :=
  ⟨link.source.1,link.source.2,link.target.1,link.target.2⟩

theorem Link.seam_exact (link : Link widths) (high : Bool) (t : Thresholds widths) :
    link.seam.fits (fun lane => (t lane).val) ↔
      (evolve (PlanarRaster.rasterRule high) link.fromTime (read t 0) (marker link.fromTime link.source) = true →
       evolve (PlanarRaster.rasterRule high) link.toTime (read t 0) (marker link.toTime link.target) = true) := by
  rw [← read_exact high t link.fromTime,← read_exact high t link.toTime,marker_read,marker_read]
  simp [Link.seam,Seam.fits,bit]

/-- A soft goal scores its weight when the requested raw physical cell has the desired value. -/
structure Goal where
  time : Nat
  point : Point
  desired : Bool
  weight : Nat

def Goal.score (goal : Goal) (configs : Nat → Config) : Nat :=
  if configs goal.time goal.point = goal.desired then goal.weight else 0

def score (goals : List Goal) (configs : Nat → Config) : Nat :=
  (goals.map (fun goal => goal.score configs)).sum

private def Goal.prize (goal : Goal) (name : Name widths) : Prize widths :=
  if goal.desired then ⟨name.1,0,name.2.val+1,by have := name.2.isLt; omega,by omega,goal.weight⟩
  else ⟨name.1,name.2.val+1,widths name.1+1,by omega,by have := name.2.isLt; omega,goal.weight⟩

/-- Drop impossible goals, accumulate the fixed reward of always-dark goals, and keep at most one
    interval for each remaining observation. -/
def compileGoals (widths : Fin m → Nat) : List Goal → Nat × List (Prize widths)
  | [] => (0,[])
  | goal::rest =>
    let result := compileGoals widths rest
    match key widths goal.time goal.point with
    | none => ((if goal.desired then 0 else goal.weight)+result.1,result.2)
    | some name => (result.1,goal.prize name::result.2)

theorem compileGoals_size (widths : Fin m → Nat) (goals : List Goal) :
    (compileGoals widths goals).2.length ≤ goals.length := by
  induction goals with
  | nil => exact Nat.le_refl _
  | cons goal rest ih =>
    cases found : key widths goal.time goal.point <;> simp [compileGoals,found] <;> omega

private theorem goal_prize (goal : Goal) (t : Thresholds widths) (name : Name widths)
    (found : key widths goal.time goal.point = some name) :
    (goal.prize name).earned t = goal.score (read t) := by
  have bound := (t name.1).isLt
  unfold Goal.score Goal.prize
  cases want : goal.desired with
  | true =>
    have same : ((t name.1).val < name.2.val+1) ↔ (t name.1).val ≤ name.2.val := by omega
    simp [want,Prize.earned,read,readUsing,found,bit,same]
  | false =>
    have same : (name.2.val+1 ≤ (t name.1).val) ↔ name.2.val < (t name.1).val := by omega
    simp [want,Prize.earned,read,readUsing,found,bit,same,bound,decide_eq_false_iff_not]

theorem compileGoals_exact (goals : List Goal) (t : Thresholds widths) :
    score goals (read t) = (compileGoals widths goals).1 + reward (compileGoals widths goals).2 t := by
  induction goals with
  | nil => rfl
  | cons goal rest ih =>
    change goal.score (read t) + score rest (read t) = _
    rw [ih]
    cases keyAt : key widths goal.time goal.point with
    | none => cases want : goal.desired <;> simp [compileGoals,keyAt,Goal.score,read,readUsing,want,Nat.add_assoc]
    | some name =>
      simp only [compileGoals,keyAt,reward,List.map_cons,List.sum_cons]
      rw [goal_prize goal t name keyAt]
      omega

theorem physicalScore_exact (high : Bool) (goals : List Goal) (t : Thresholds widths) :
    score goals (fun time => evolve (PlanarRaster.rasterRule high) time (read t 0)) =
      (compileGoals widths goals).1 + reward (compileGoals widths goals).2 t := by
  have orbit : (fun time => evolve (PlanarRaster.rasterRule high) time (read t 0)) = read t :=
    funext fun time => (read_exact high t time).symm
  rw [orbit,compileGoals_exact]

/-- Retain the compiled objective and addresses so branches can update the cut directly. -/
structure Checkpoint (goals : List Goal) (runs : List (SeamRun widths)) where
  bonus : Nat
  bonus_eq : bonus = (compileGoals widths goals).1
  fixed : List (Seam widths)
  fixed_eq : fixed = reserveSeams (SeamRun.support runs)
  prizes : List (Prize widths)
  prizes_eq : prizes = (compileGoals widths goals).2
  core : RepeatedSeamCheckpoint fixed prizes runs

/-- Names are reserved once per nonempty input run, regardless of its multiplicity. -/
def prepare (goals : List Goal) (runs : List (SeamRun widths)) : Checkpoint goals runs := by
  let fixed := reserveSeams (SeamRun.support runs)
  let compiled := compileGoals widths goals
  let prizes := compiled.2
  have retained : RetainsSeams fixed prizes (SeamRun.expand runs) := by
    intro e member
    exact reserveSeams_retains (SeamRun.support runs) prizes e ((SeamRun.mem_expand runs e).mp member)
  exact ⟨compiled.1,rfl,fixed,rfl,prizes,rfl,(prepareRepeated fixed prizes runs).get
    ((prepareRepeated_isSome ..).mpr retained)⟩

theorem prepare_active (goals : List Goal) (runs : List (SeamRun widths)) :
    (prepare goals runs).core.activeSeams = SeamRun.expand runs := by
  apply RepeatedSeamCheckpoint.prepare_active
  simp [prepare]

namespace Checkpoint

variable {goals : List Goal} {runs : List (SeamRun widths)}

def value (state : Checkpoint goals runs) : Nat :=
  state.bonus + state.core.value

def retireRange (state : Checkpoint goals runs) (lo hi : Nat) : Option (Checkpoint goals runs) :=
  (state.core.retireRange lo hi).map fun next => { state with core := next }

theorem retireRange_isSome (state : Checkpoint goals runs) (lo hi : Nat) :
    (state.retireRange lo hi).isSome = true ↔ lo < hi ∧ state.core.baseCount+hi ≤ state.core.count ∧
      ∀ i, lo ≤ i → i < hi → state.core.seamLive i = true := by
  rw [retireRange,Option.isSome_map',RepeatedSeamCheckpoint.retireRange_isSome]

theorem retireRange_matches (state next : Checkpoint goals runs) (lo length : Nat)
    (done : state.retireRange lo (lo+length) = some next) :
    ∃ serial, RepeatedSeamCheckpoint.RetiresInOrder lo length state.core serial ∧
      next.core.activeSeams = serial.activeSeams ∧ next.value = state.bonus+serial.value := by
  obtain ⟨core,success,rfl⟩ := Option.map_eq_some'.mp done
  obtain ⟨serial,edits,same,valueEq⟩ := state.core.retireRange_matches core lo length success
  exact ⟨serial,edits,same,congrArg (state.bonus+·) valueEq⟩

/-- Read a single cell from the cut-backed threshold without materializing the lattice or threshold vector. -/
def cellAt (state : Checkpoint goals runs) (time : Nat) : Config := readUsing widths state.core.thresholdAt time

theorem cellAt_read (state : Checkpoint goals runs) (time : Nat) :
    cellAt state time = read state.core.threshold.val time := rfl

theorem cellAt_exact (state : Checkpoint goals runs) (high : Bool) (time : Nat) :
    cellAt state time = evolve (PlanarRaster.rasterRule high) time (cellAt state 0) := by
  rw [cellAt_read,cellAt_read,read_exact high state.core.threshold.val time]

theorem cellAt_advance (state : Checkpoint goals runs) (high : Bool) (time ticks : Nat) :
    cellAt state (time+ticks) = evolve (PlanarRaster.rasterRule high) ticks (cellAt state time) := by
  rw [cellAt_exact state high (time+ticks),cellAt_exact state high time,evolve_add]

theorem respects (state : Checkpoint goals runs) (link : Link widths) (used : link.seam ∈ state.core.activeSeams) :
    cellAt state link.fromTime (marker link.fromTime link.source) = true →
      cellAt state link.toTime (marker link.toTime link.target) = true := by
  have kept := state.core.threshold.property.1
  have canon : Legal (reserveSeams (SeamRun.support runs)++state.core.activeSeams) state.core.threshold.val :=
    (congrArg (fun fixed => Legal (fixed++state.core.activeSeams) state.core.threshold.val) state.fixed_eq).mp kept
  have legal := (reserveSeams_legal ..).mp canon
  have fit := legal link.seam used
  rw [cellAt_read,cellAt_read,marker_read,marker_read]
  simpa [Link.seam,Seam.fits,bit] using fit

theorem score_exact (state : Checkpoint goals runs) : score goals (cellAt state) = value state := by
  have orbit : cellAt state = read state.core.threshold.val := funext (cellAt_read state)
  rw [orbit,compileGoals_exact,← state.prizes_eq,state.core.threshold.property.2,value,state.bonus_eq]

/-- Maximal over all seeds in the threshold strip class satisfying the same active seams. -/
theorem greatest (state : Checkpoint goals runs) (high : Bool) (t : Thresholds widths)
    (legal : Legal state.core.activeSeams t) :
    score goals (fun time => evolve (PlanarRaster.rasterRule high) time (read t 0)) ≤ value state := by
  rw [physicalScore_exact,value,state.bonus_eq,← state.prizes_eq,RepeatedSeamCheckpoint.value_exact]
  apply Nat.add_le_add_left
  rw [Optimum.value_exact]
  apply (solve _ _).greatest t
  exact (congrArg (fun fixed => Legal (fixed++state.core.activeSeams) t) state.fixed_eq).mpr
    ((reserveSeams_legal ..).mpr legal)

theorem greatest_physical (state : Checkpoint goals runs) (high : Bool) (t : Thresholds widths)
    (legal : ∀ e ∈ state.core.activeSeams, ∀ s₁ s₂,
      evolve (PlanarRaster.rasterRule high) s₁ (read t 0) (marker s₁ ⟨e.src,e.trigger⟩) = true →
      evolve (PlanarRaster.rasterRule high) s₂ (read t 0) (marker s₂ ⟨e.dst,e.target⟩) = true) :
    score goals (fun time => evolve (PlanarRaster.rasterRule high) time (read t 0)) ≤ value state := by
  apply greatest state high t
  intro e used
  exact (Link.seam_exact ⟨⟨e.src,e.trigger⟩,⟨e.dst,e.target⟩,0,0⟩ high t).mpr (legal e used 0 0)

end Checkpoint
end CVLab.ThresholdBlinkerStrips

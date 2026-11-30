import CVLab.PlaneLinearObstruction
import CVLab.SignedInterfaces
import CVLab.BooleanPolynomial

namespace CVLab

def transverse (p : Point) : Int := p.1-p.2

def laneAt (p : Point) : Int := (transverse p + 2) / 7

def FitsLanes (family : Int → Config) : Prop :=
  ∀ lane site, family lane site = true → 7*lane-2 ≤ transverse site ∧ transverse site ≤ 7*lane+1

def laneOverlay (family : Int → Config) : Config := fun p => family (laneAt p) p

theorem lane_unique (family : Int → Config) (fits : FitsLanes family) (lane : Int) (site : Point)
    (alive : family lane site = true) : laneAt site = lane := by
  have range := fits lane site alive
  unfold laneAt
  omega

private def lowCorner (p : Point) : Point := (p.1-1,p.2+1)
private def highCorner (p : Point) : Point := (p.1+1,p.2-1)

private theorem two_lanes_at_corners (family : Int → Config) (fits : FitsLanes family) {center low high : Point}
    {i j : Int} (order : i < j) (first : within 1 center low) (second : within 1 center high)
    (lowAlive : family i low = true) (highAlive : family j high = true) :
    low = lowCorner center ∧ high = highCorner center := by
  have lowStrip := fits i low lowAlive
  have highStrip := fits j high highAlive
  unfold transverse at lowStrip highStrip
  constructor <;> apply Prod.ext <;> simp only [lowCorner,highCorner,Prod.fst,Prod.snd] <;> omega

private theorem step_false_on_corners (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (grid : Config) (center : Point)
    (corners : ∀ site, within 1 center site → grid site = true → site = lowCorner center ∨ site = highCorner center) :
    step rule grid center = false := by
  have dead : grid center = false := by
    apply Bool.eq_false_iff.mpr
    intro alive
    rcases corners center (by omega) alive with low | high
    · have first := congrArg Prod.fst low
      simp [lowCorner] at first
      omega
    · have first := congrArg Prod.fst high
      simp [highCorner] at first
      omega
  have size : neighborCount grid center ≤ 2 := by
    let around := moore.filter (fun offset => grid (add center offset))
    let ends : List Point := [(-1,1),(1,-1)]
    change around.length ≤ ends.length
    apply nodup_length_of_subset
    · exact List.Pairwise.filter _ (by decide : moore.Nodup)
    · intro offset member
      obtain ⟨near,alive⟩ := List.mem_filter.mp member
      have delta := moore_bounds near
      have inSquare : within 1 center (add center offset) := by simp only [add]; omega
      rcases corners _ inSquare alive with left | right
      · have a := congrArg Prod.fst left
        have b := congrArg Prod.snd left
        simp only [add,lowCorner,Prod.fst,Prod.snd] at a b
        have equal : offset = (-1,1) := Prod.ext (by omega) (by omega)
        simp [ends,equal]
      · have a := congrArg Prod.fst right
        have b := congrArg Prod.snd right
        simp only [add,highCorner,Prod.fst,Prod.snd] at a b
        have equal : offset = (1,-1) := Prod.ext (by omega) (by omega)
        simp [ends,equal]
  have quiet : ∀ n : Fin 3, rule false n.val = false := by
    rcases supported with rfl | rfl <;> decide +kernel
  exact (show rule (grid center) (neighborCount grid center) = false by
    rw [dead]
    exact quiet ⟨neighborCount grid center,by omega⟩)

private theorem step_ownedStencil (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (family : Int → Config) (owner nextOwner : Point → Int)
    (before : ∀ lane site, family lane site = true → owner site = lane)
    (after : ∀ lane site, step rule (family lane) site = true → nextOwner site = lane)
    (center : Point) (lane : Int)
    (only : ∀ site, within 1 center site → family (owner site) site = true → owner site = lane) :
    step rule (fun site => family (owner site) site) center = step rule (family (nextOwner center)) center := by
  have reads (index : Int) (site : Point) (alive : family index site = true) : family (owner site) site = true := by
    rw [before index site alive]
    exact alive
  have agrees : agreeWithin 1 center (fun site => family (owner site) site) (family lane) := by
    intro site near
    change family (owner site) site = family lane site
    cases live : family (owner site) site
    · exact (Bool.eq_false_iff.mpr (fun has => Bool.noConfusion (live.symm.trans (reads lane site has)))).symm
    · rw [← only site near live,live]
  have quietOther (other : Int) (different : other ≠ lane) : step rule (family other) center = false := by
    apply step_false_on_corners rule supported
    intro site near alive
    exact False.elim (different ((before other site alive).symm.trans (only site near (reads other site alive))))
  rw [step_local rule agrees]
  by_cases matchLane : nextOwner center = lane
  · rw [matchLane]
  · have no : step rule (family lane) center = false :=
      Bool.eq_false_iff.mpr (fun live => matchLane (after lane center live))
    rw [no,quietOther _ matchLane]

/-- A gap of four in transverse coordinate between two live bands can
    only let a Moore square see their opposite corners, which stay dead. -/
theorem step_laneOverlay (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (family : Int → Config) (fits : FitsLanes family) (nextFits : FitsLanes (fun i => step rule (family i))) :
    step rule (laneOverlay family) = laneOverlay (fun i => step rule (family i)) := by
  classical
  funext center
  have reads (lane : Int) (site : Point) (alive : family lane site = true) : laneOverlay family site = true := by
    unfold laneOverlay
    rw [lane_unique family fits lane site alive]
    exact alive
  by_cases single : ∃ lane, ∀ site, within 1 center site → laneOverlay family site = true → laneAt site = lane
  · obtain ⟨lane,only⟩ := single
    exact step_ownedStencil rule supported family laneAt laneAt
      (lane_unique family fits) (lane_unique _ nextFits) center lane (fun site near alive => only site near (reads _ site alive))
  · have witness (lane : Int) : ∃ site, within 1 center site ∧ laneOverlay family site = true ∧ laneAt site ≠ lane := by
      apply Classical.byContradiction
      intro absent
      apply single
      exact ⟨lane,fun site near alive => Classical.byContradiction (fun diff => absent ⟨site,near,alive,diff⟩)⟩
    obtain ⟨a,aNear,aAlive,_⟩ := witness 0
    obtain ⟨b,bNear,bAlive,distinct⟩ := witness (laneAt a)
    have ordered : ∃ low high, within 1 center low ∧ within 1 center high ∧
        laneOverlay family low = true ∧ laneOverlay family high = true ∧ laneAt low < laneAt high := by
      rcases Int.lt_trichotomy (laneAt a) (laneAt b) with below | same | above
      · exact ⟨a,b,aNear,bNear,aAlive,bAlive,below⟩
      · exact False.elim (distinct same.symm)
      · exact ⟨b,a,bNear,aNear,bAlive,aAlive,above⟩
    obtain ⟨low,high,closeLow,closeHigh,lowAlive,highAlive,order⟩ := ordered
    have corners (site : Point) (near : within 1 center site) (alive : laneOverlay family site = true) :
        site = lowCorner center ∨ site = highCorner center := by
      by_cases goesHigh : laneAt low < laneAt site
      · exact Or.inr (two_lanes_at_corners family fits goesHigh closeLow near lowAlive alive).2
      · have goesLow : laneAt site < laneAt high := by omega
        exact Or.inl (two_lanes_at_corners family fits goesLow near closeHigh alive highAlive).1
    change step rule (laneOverlay family) center = step rule (family (laneAt center)) center
    rw [step_false_on_corners rule supported _ _ corners,step_false_on_corners rule supported]
    intro site near alive
    exact corners site near (reads _ site alive)

def pulsePhase : Fin 4 → List Point
  | 0 => glider0
  | 1 => glider1
  | 2 => glider2
  | _ => glider3

private theorem pulsePhase_band (phase : Fin 4) (site : Point) (alive : finitePattern (pulsePhase phase) site = true) :
    -2 ≤ transverse site ∧ transverse site ≤ 1 := by
  have check : ∀ phase : Fin 4,
      (pulsePhase phase).all (fun p => decide (-2 ≤ transverse p ∧ transverse p ≤ 1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (check phase) site (List.contains_iff_mem.mp alive))

theorem synchronizedAtTime {State : Type} (rule : Rule) (decode : State → Fin 4 → Config)
    (move : State → Int → State)
    (cycles : ∀ count (state : State), evolve rule (4*count) (decode state 0) = decode (move state count) 0)
    (steps : ∀ state, step rule (decode state 0) = decode state 1 ∧
      step rule (decode state 1) = decode state 2 ∧ step rule (decode state 2) = decode state 3)
    (time : Nat) (state : State) :
    evolve rule time (decode state 0) = decode (move state (time/4)) ⟨time%4,Nat.mod_lt _ (by decide)⟩ := by
  have elapsed : time = 4*(time/4)+time%4 := by omega
  conv => lhs; rw [elapsed,evolve_add,cycles]
  let moved := move state (time/4)
  have phaseValue (phase : Fin 4) : evolve rule phase.val (decode moved 0) = decode moved phase := by
    obtain ⟨amount,bound⟩ := phase
    obtain ⟨one,two,three⟩ := steps moved
    have values : amount = 0 ∨ amount = 1 ∨ amount = 2 ∨ amount = 3 := by omega
    rcases values with rfl | rfl | rfl | rfl
    · rfl
    · exact one
    · simpa only [evolve,one] using two
    · simpa only [evolve,one,two] using three
  exact phaseValue ⟨time%4,Nat.mod_lt _ (by decide)⟩

/-- One optional glider at an arbitrary longitudinal position on each
    diagonal lane; all gliders have the same initial phase. -/
structure DiagonalGliderTrain where
  position : Int → Int
  data : Int → Bool

namespace DiagonalGliderTrain

private def origin (train : DiagonalGliderTrain) (lane : Int) : Point :=
  (7*lane+train.position lane,train.position lane)

private def lanePattern (train : DiagonalGliderTrain) (phase : Fin 4) (lane : Int) : Config :=
  fun site => train.data lane && shift (train.origin lane) (finitePattern (pulsePhase phase)) site

private theorem fits (train : DiagonalGliderTrain) (phase : Fin 4) : FitsLanes (train.lanePattern phase) := by
  intro lane site alive
  have signal := (Bool.and_eq_true_iff.mp alive).2
  have band := pulsePhase_band phase (sub site (train.origin lane)) signal
  simp only [transverse,sub,origin,Prod.fst,Prod.snd] at band ⊢
  omega

def decode (train : DiagonalGliderTrain) (phase : Fin 4) : Config := laneOverlay (train.lanePattern phase)

def move (train : DiagonalGliderTrain) (distance : Int) : DiagonalGliderTrain :=
  {train with position := fun lane => train.position lane + distance}

private theorem lane_step (rule : Rule) (quiet : rule false 0 = false)
    (train next : DiagonalGliderTrain) (phase target : Fin 4) (d : Point)
    (base : step rule (finitePattern (pulsePhase phase)) = shift d (finitePattern (pulsePhase target)))
    (positions : ∀ lane, next.origin lane = add (train.origin lane) d) (sameData : next.data = train.data) :
    ∀ lane, step rule (train.lanePattern phase lane) = next.lanePattern target lane := by
  intro lane
  have readBit : next.data lane = train.data lane := congrFun sameData lane
  cases carries : train.data lane
  · have none : train.lanePattern phase lane = emptyConfig := by
      funext site
      simp [lanePattern,carries,emptyConfig]
    rw [none,step_empty rule quiet]
    funext site
    simp [lanePattern,emptyConfig,readBit,carries]
  · have atPhase : train.lanePattern phase lane = shift (train.origin lane) (finitePattern (pulsePhase phase)) := by
      funext site
      simp [lanePattern,carries]
    have nextPhase : next.lanePattern target lane = shift (next.origin lane) (finitePattern (pulsePhase target)) := by
      funext site
      simp [lanePattern,readBit,carries]
    rw [atPhase,nextPhase,step_shift,base,positions]
    exact (shift_add _ _ _).symm

private theorem origin_same (train : DiagonalGliderTrain) (lane : Int) :
    train.origin lane = add (train.origin lane) (0,0) := by simp [add]

private theorem origin_advance (train : DiagonalGliderTrain) (lane : Int) :
    (train.move 1).origin lane = add (train.origin lane) (1,1) := by
  simp [origin,move,add,Int.add_assoc]

private theorem step_phases (rule : Rule) (supported : rule = life ∨ rule = highLife) (train : DiagonalGliderTrain) :
    step rule (train.decode 0) = train.decode 1 ∧
    step rule (train.decode 1) = train.decode 2 ∧
    step rule (train.decode 2) = train.decode 3 ∧
    step rule (train.decode 3) = (train.move 1).decode 0 := by
  obtain ⟨one,two,three,four⟩ := shared_glider_steps supported
  have quiet : rule false 0 = false := by rcases supported with rfl | rfl <;> decide
  have identity (input : Config) : shift (0,0) input = input := by funext p; simp [shift,sub]
  have fromPhase (phase target : Fin 4) (next : DiagonalGliderTrain) (d : Point)
      (base : step rule (finitePattern (pulsePhase phase)) = shift d (finitePattern (pulsePhase target)))
      (positions : ∀ lane, next.origin lane = add (train.origin lane) d) (sameData : next.data = train.data) :
      step rule (train.decode phase) = next.decode target := by
    have each := lane_step rule quiet train next phase target d base positions sameData
    have fields : (fun lane => step rule (train.lanePattern phase lane)) = next.lanePattern target := funext each
    have adjusted : FitsLanes (fun lane => step rule (train.lanePattern phase lane)) := fields ▸ next.fits target
    unfold decode
    rw [step_laneOverlay rule supported _ (train.fits phase) adjusted,fields]
  exact ⟨fromPhase 0 1 train (0,0) (by rw [identity]; exact one) train.origin_same rfl,
    fromPhase 1 2 train (0,0) (by rw [identity]; exact two) train.origin_same rfl,
    fromPhase 2 3 train (0,0) (by rw [identity]; exact three) train.origin_same rfl,
    fromPhase 3 0 (train.move 1) (1,1) four train.origin_advance rfl⟩

theorem fourTicks (rule : Rule) (supported : rule = life ∨ rule = highLife) (train : DiagonalGliderTrain) :
    evolve rule 4 (train.decode 0) = (train.move 1).decode 0 := by
  obtain ⟨one,two,three,four⟩ := step_phases rule supported train
  simp only [evolve,one,two,three,four]

theorem move_add (train : DiagonalGliderTrain) (first second : Int) :
    (train.move first).move second = train.move (first+second) := by
  simp [move,Int.add_assoc]

/-- Exact symbolic evolution at any number of complete cycles. The only
    update of the data structure is addition to the positions. -/
theorem cycles (rule : Rule) (supported : rule = life ∨ rule = highLife) (periods : Nat) (train : DiagonalGliderTrain) :
    evolve rule (4*periods) (train.decode 0) = (train.move periods).decode 0 := by
  induction periods with
  | zero => simp [evolve,move]
  | succ n ih =>
    rw [Nat.mul_succ,evolve_add,ih,fourTicks rule supported,move_add]
    rfl

/-- A common clock phase and one translation give an exact symbolic
    representation at every generation, for arbitrarily many lanes. -/
theorem atTime (rule : Rule) (supported : rule = life ∨ rule = highLife) (time : Nat) (train : DiagonalGliderTrain) :
    evolve rule time (train.decode 0) =
      (train.move (time / 4)).decode ⟨time % 4,Nat.mod_lt _ (by decide)⟩ :=
  synchronizedAtTime rule decode move (fun t state => cycles rule supported t state)
    (fun state => ⟨(step_phases rule supported state).1,(step_phases rule supported state).2.1,
      (step_phases rule supported state).2.2.1⟩) time train

def readSite (train : DiagonalGliderTrain) (lane : Int) : Point := add (train.origin lane) (1,0)

theorem read (train : DiagonalGliderTrain) (lane : Int) : train.decode 0 (train.readSite lane) = train.data lane := by
  let site := train.readSite lane
  have same : laneAt site = lane := by
    simp only [site,readSite,laneAt,transverse,origin,add,Prod.fst,Prod.snd]
    omega
  have localSite : sub site (train.origin lane) = (1,0) := by
    apply Prod.ext <;> simp [site,readSite,add,sub] <;> omega
  change train.decode 0 site = train.data lane
  simp only [decode,laneOverlay,same,lanePattern,shift,localSite]
  have active : finitePattern (pulsePhase 0) (1,0) = true := by decide +kernel
  rw [active,Bool.and_true]

theorem readAfterCycles (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (periods : Nat) (train : DiagonalGliderTrain) (lane : Int) :
    evolve rule (4*periods) (train.decode 0) ((train.move periods).readSite lane) = train.data lane := by
  rw [cycles rule supported]
  exact (train.move periods).read lane

theorem independentData (position : Int → Int) :
    ∀ {first second : Int → Bool},
      (DiagonalGliderTrain.mk position first).decode 0 = (DiagonalGliderTrain.mk position second).decode 0 →
      first = second := by
  intro first second same
  funext lane
  let one : DiagonalGliderTrain := ⟨position,first⟩
  let two : DiagonalGliderTrain := ⟨position,second⟩
  have atSite := congrFun same (one.readSite lane)
  exact (one.read lane).symm.trans (atSite.trans (two.read lane))

theorem decode_xor (position : Int → Int) (first second : Int → Bool) (phase : Fin 4) :
    (DiagonalGliderTrain.mk position (fieldXor first second)).decode phase =
      fieldXor ((DiagonalGliderTrain.mk position first).decode phase)
        ((DiagonalGliderTrain.mk position second).decode phase) := by
  funext site
  simp only [decode,laneOverlay,lanePattern,origin,fieldXor]
  exact (by decide : ∀ a b c : Bool, (Bool.xor a b && c) = Bool.xor (a && c) (b && c)) _ _ _

/-- With a fixed lane geometry, the exact dynamics preserves XOR of
    independent data bits, even though the unrestricted plane does not. -/
theorem dataEvolution_xor (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (time : Nat) (position : Int → Int) (first second : Int → Bool) :
    evolve rule time (fieldXor ((DiagonalGliderTrain.mk position first).decode 0)
      ((DiagonalGliderTrain.mk position second).decode 0)) =
      fieldXor (evolve rule time ((DiagonalGliderTrain.mk position first).decode 0))
        (evolve rule time ((DiagonalGliderTrain.mk position second).decode 0)) := by
  rw [← decode_xor]
  simp only [atTime rule supported,move]
  exact decode_xor _ _ _ _

end DiagonalGliderTrain

/-- Decreasing the spacing of two bands by one permits mixed births. -/
theorem diagonal_spacing_six_interacts (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let left := finitePattern glider0
    let right := shift (2,-4) left
    step rule (configOr left right) (2,-1) = true ∧ step rule left (2,-1) = false ∧
      step rule right (2,-1) = false := by
  rcases supported with rfl | rfl <;> decide +kernel

def phaseStart (phase : Fin 4) : Int := if phase.val < 2 then 1 else 2
def longitudinal (p : Point) : Int := p.1+p.2

theorem pulsePhase_long (phase : Fin 4) (site : Point)
    (alive : finitePattern (pulsePhase phase) site = true) :
    phaseStart phase ≤ longitudinal site ∧ longitudinal site ≤ phaseStart phase+3 := by
  have all : ∀ phase : Fin 4, (pulsePhase phase).all
      (fun p => decide (phaseStart phase ≤ longitudinal p ∧ longitudinal p ≤ phaseStart phase+3)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (all phase) site (List.contains_iff_mem.mp alive))

/-- An arbitrary two-dimensional array of optional gliders. Each lane has
    arbitrary longitudinal alignment, with consecutive positions four
    diagonal steps apart. All slots may be filled independently. -/
structure DiagonalGliderGrid where
  alignment : Int → Int
  data : Int → Int → Bool

namespace DiagonalGliderGrid

private def rowTrain (grid : DiagonalGliderGrid) (row : Int) : DiagonalGliderTrain :=
  ⟨fun lane => grid.alignment lane+4*row,fun lane => grid.data lane row⟩

private def rowAt (grid : DiagonalGliderGrid) (phase : Fin 4) (lane : Int) (site : Point) : Int :=
  (longitudinal site - (7*lane+2*grid.alignment lane+phaseStart phase))/8

private theorem row_band (grid : DiagonalGliderGrid) (phase : Fin 4) (lane row : Int) (site : Point)
    (alive : (grid.rowTrain row).lanePattern phase lane site = true) :
    7*lane+2*grid.alignment lane+phaseStart phase+8*row ≤ longitudinal site ∧
      longitudinal site ≤ 7*lane+2*grid.alignment lane+phaseStart phase+8*row+3 := by
  have signal := (Bool.and_eq_true_iff.mp alive).2
  have band := pulsePhase_long phase (sub site ((grid.rowTrain row).origin lane)) signal
  simp only [longitudinal,sub,DiagonalGliderTrain.origin,rowTrain,Prod.fst,Prod.snd] at band ⊢
  omega

private theorem uniqueRow (grid : DiagonalGliderGrid) (phase : Fin 4) (lane row : Int) (site : Point)
    (alive : (grid.rowTrain row).lanePattern phase lane site = true) : grid.rowAt phase lane site = row := by
  have band := grid.row_band phase lane row site alive
  unfold rowAt
  omega

def laneFamily (grid : DiagonalGliderGrid) (phase : Fin 4) (lane : Int) : Config :=
  fun site => (grid.rowTrain (grid.rowAt phase lane site)).lanePattern phase lane site

theorem fitsLanes (grid : DiagonalGliderGrid) (phase : Fin 4) : FitsLanes (grid.laneFamily phase) := by
  intro lane site alive
  exact ((grid.rowTrain (grid.rowAt phase lane site)).fits phase) lane site alive

/-- The footprint of a single physical slot, including its payload bit. -/
def slotPattern (grid : DiagonalGliderGrid) (phase : Fin 4) (lane row : Int) : Config :=
  (grid.rowTrain row).lanePattern phase lane

theorem slotPattern_apply (grid : DiagonalGliderGrid) (phase : Fin 4) (lane row : Int) (site : Point) :
    grid.slotPattern phase lane row site = (grid.data lane row &&
      shift (7*lane+(grid.alignment lane+4*row),grid.alignment lane+4*row) (finitePattern (pulsePhase phase)) site) := rfl

theorem laneFamily_live (grid : DiagonalGliderGrid) (phase : Fin 4) (lane : Int) (site : Point)
    (active : grid.laneFamily phase lane site = true) :
    ∃ row, grid.data lane row = true ∧
      (7*lane+2*grid.alignment lane+phaseStart phase+8*row ≤ longitudinal site ∧
        longitudinal site ≤ 7*lane+2*grid.alignment lane+phaseStart phase+8*row+3) := by
  let row := grid.rowAt phase lane site
  exact ⟨row,(Bool.and_eq_true_iff.mp active).1,grid.row_band phase lane row site active⟩

theorem laneFamily_or (left right : DiagonalGliderGrid) (same : left.alignment = right.alignment)
    (phase : Fin 4) (lane : Int) :
    ({left with data := fun i j => left.data i j || right.data i j} : DiagonalGliderGrid).laneFamily phase lane =
      configOr (left.laneFamily phase lane) (right.laneFamily phase lane) := by
  cases left
  cases right
  cases same
  funext site
  simp only [laneFamily,rowAt,rowTrain,DiagonalGliderTrain.lanePattern,DiagonalGliderTrain.origin,configOr]
  exact (by decide : ∀ a b c : Bool, ((a || b) && c) = ((a && c) || (b && c))) _ _ _

theorem laneFamily_only (grid : DiagonalGliderGrid) (phase : Fin 4) (lane row : Int) :
    ({grid with data := fun i j => (j == row) && grid.data i j} : DiagonalGliderGrid).laneFamily phase lane =
      grid.slotPattern phase lane row := by
  funext site
  let chosen := grid.rowAt phase lane site
  change (((chosen == row) && grid.data lane chosen) &&
    shift (7*lane+(grid.alignment lane+4*chosen),grid.alignment lane+4*chosen) (finitePattern (pulsePhase phase)) site) =
      grid.slotPattern phase lane row site
  by_cases same : chosen = row
  · simp [same,slotPattern_apply]
  · have dead : grid.slotPattern phase lane row site = false := by
      apply Bool.eq_false_iff.mpr
      exact fun alive => same (grid.uniqueRow phase lane row site alive)
    rw [beq_eq_false_iff_ne.mpr same, Bool.false_and,Bool.false_and,dead]

def decode (grid : DiagonalGliderGrid) (phase : Fin 4) : Config := laneOverlay (grid.laneFamily phase)

def move (grid : DiagonalGliderGrid) (amount : Int) : DiagonalGliderGrid :=
  {grid with alignment := fun lane => grid.alignment lane+amount}

private theorem step_lanes_from_rows (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (grid next : DiagonalGliderGrid) (phase target : Fin 4)
    (transfers : ∀ row lane, step rule ((grid.rowTrain row).lanePattern phase lane) =
      (next.rowTrain row).lanePattern target lane) :
    ∀ lane, step rule (grid.laneFamily phase lane) = next.laneFamily target lane := by
  classical
  intro lane
  funext center
  let family (row : Int) := (grid.rowTrain row).lanePattern phase lane
  let owner := grid.rowAt phase lane
  let nextOwner := next.rowAt target lane
  have after (row : Int) (site : Point) (alive : step rule (family row) site = true) : nextOwner site = row := by
    exact next.uniqueRow target lane row site (by simpa only [family,transfers] using alive)
  have one : ∃ row, ∀ site, within 1 center site → family (owner site) site = true → owner site = row := by
    by_cases seen : ∃ site, within 1 center site ∧ family (owner site) site = true
    · obtain ⟨first,near,alive⟩ := seen
      refine ⟨owner first,?_⟩
      intro site close knows
      have firstBand := grid.row_band phase lane (owner first) first alive
      have secondBand := grid.row_band phase lane (owner site) site knows
      unfold longitudinal at firstBand secondBand
      omega
    · exact ⟨0,fun site near alive => False.elim (seen ⟨site,near,alive⟩)⟩
  obtain ⟨row,only⟩ := one
  have localStep := step_ownedStencil rule supported family owner nextOwner (grid.uniqueRow phase lane)
    after center row only
  exact localStep.trans (congrFun (transfers (nextOwner center) lane) center)

theorem lanePhases (rule : Rule) (supported : rule = life ∨ rule = highLife) (grid : DiagonalGliderGrid) :
    (∀ lane, step rule (grid.laneFamily 0 lane) = grid.laneFamily 1 lane) ∧
    (∀ lane, step rule (grid.laneFamily 1 lane) = grid.laneFamily 2 lane) ∧
    (∀ lane, step rule (grid.laneFamily 2 lane) = grid.laneFamily 3 lane) ∧
    ∀ lane, step rule (grid.laneFamily 3 lane) = (grid.move 1).laneFamily 0 lane := by
  obtain ⟨one,two,three,four⟩ := shared_glider_steps supported
  have quiet : rule false 0 = false := by rcases supported with rfl | rfl <;> decide
  have identity (input : Config) : shift (0,0) input = input := by funext p; simp [shift,sub]
  have intermediate (phase target : Fin 4)
      (stepFor : step rule (finitePattern (pulsePhase phase)) = finitePattern (pulsePhase target)) :
      ∀ lane, step rule (grid.laneFamily phase lane) = grid.laneFamily target lane := by
    apply step_lanes_from_rows rule supported
    intro row
    exact DiagonalGliderTrain.lane_step rule quiet _ _ phase target (0,0) (by rw [identity,stepFor])
      (grid.rowTrain row).origin_same rfl
  refine ⟨intermediate 0 1 one,intermediate 1 2 two,intermediate 2 3 three,?_⟩
  apply step_lanes_from_rows rule supported
  intro row
  apply DiagonalGliderTrain.lane_step rule quiet _ _ 3 0 (1,1) four
  · intro lane
    simp [DiagonalGliderTrain.origin,rowTrain,move,add]
    omega
  · rfl

private theorem step_phases (rule : Rule) (supported : rule = life ∨ rule = highLife) (grid : DiagonalGliderGrid) :
    step rule (grid.decode 0) = grid.decode 1 ∧
    step rule (grid.decode 1) = grid.decode 2 ∧
    step rule (grid.decode 2) = grid.decode 3 ∧
    step rule (grid.decode 3) = (grid.move 1).decode 0 := by
  have across (phase target : Fin 4) (next : DiagonalGliderGrid)
      (steps : ∀ lane, step rule (grid.laneFamily phase lane) = next.laneFamily target lane) :
      step rule (grid.decode phase) = next.decode target := by
    have lifted := funext steps
    have bound : FitsLanes (fun lane => step rule (grid.laneFamily phase lane)) := lifted ▸ next.fitsLanes target
    unfold decode
    rw [step_laneOverlay rule supported _ (grid.fitsLanes phase) bound,lifted]
  obtain ⟨one,two,three,four⟩ := grid.lanePhases rule supported
  exact ⟨across 0 1 grid one,across 1 2 grid two,across 2 3 grid three,across 3 0 (grid.move 1) four⟩

theorem fourTicks (rule : Rule) (supported : rule = life ∨ rule = highLife) (grid : DiagonalGliderGrid) :
    evolve rule 4 (grid.decode 0) = (grid.move 1).decode 0 := by
  obtain ⟨one,two,three,four⟩ := step_phases rule supported grid
  simp only [evolve,one,two,three,four]

theorem move_add (grid : DiagonalGliderGrid) (first second : Int) :
    (grid.move first).move second = grid.move (first+second) := by
  simp [move,Int.add_assoc]

theorem cycles (rule : Rule) (supported : rule = life ∨ rule = highLife) (periods : Nat) (grid : DiagonalGliderGrid) :
    evolve rule (4*periods) (grid.decode 0) = (grid.move periods).decode 0 := by
  induction periods with
  | zero => simp [evolve,move]
  | succ n ih => rw [Nat.mul_succ,evolve_add,ih,fourTicks rule supported,move_add]; rfl

/-- Evolve any bit array with a phase remainder and a diagonal
    translation. The symbolic state needs no construction of a grid. -/
theorem atTime (rule : Rule) (supported : rule = life ∨ rule = highLife) (time : Nat) (grid : DiagonalGliderGrid) :
    evolve rule time (grid.decode 0) =
      (grid.move (time/4)).decode ⟨time%4,Nat.mod_lt _ (by decide)⟩ :=
  synchronizedAtTime rule decode move (fun t state => cycles rule supported t state)
    (fun state => ⟨(step_phases rule supported state).1,(step_phases rule supported state).2.1,
      (step_phases rule supported state).2.2.1⟩) time grid

theorem move_decode (grid : DiagonalGliderGrid) (amount : Int) (phase : Fin 4) :
    (grid.move amount).decode phase = shift (amount,amount) (grid.decode phase) := by
  funext site
  have sameLane : laneAt (sub site (amount,amount)) = laneAt site := by
    unfold laneAt
    congr 1
    simp only [transverse,sub,Prod.fst,Prod.snd]
    omega
  let lane := laneAt site
  have sameRow : (grid.move amount).rowAt phase lane site = grid.rowAt phase lane (sub site (amount,amount)) := by
    unfold rowAt
    congr 1
    simp only [move,longitudinal,sub,Prod.fst,Prod.snd]
    omega
  let row := grid.rowAt phase lane (sub site (amount,amount))
  have sameOffset :
      sub site (((grid.move amount).rowTrain row).origin lane) =
        sub (sub site (amount,amount)) ((grid.rowTrain row).origin lane) := by
    apply Prod.ext <;> simp only [move,rowTrain,DiagonalGliderTrain.origin,sub,Prod.fst,Prod.snd] <;> omega
  simp only [shift,decode,laneOverlay,laneFamily,sameLane]
  change ((grid.move amount).rowTrain ((grid.move amount).rowAt phase lane site)).lanePattern phase lane site =
    (grid.rowTrain row).lanePattern phase lane (sub site (amount,amount))
  rw [sameRow]
  change (grid.data lane row && finitePattern (pulsePhase phase)
      (sub site (((grid.move amount).rowTrain row).origin lane))) = (grid.data lane row &&
      finitePattern (pulsePhase phase) (sub (sub site (amount,amount)) ((grid.rowTrain row).origin lane)))
  rw [sameOffset]

theorem translation_atTime (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (time : Nat) (grid : DiagonalGliderGrid) :
    evolve rule time (grid.decode 0) =
      shift (↑(time/4),↑(time/4)) (grid.decode ⟨time%4,Nat.mod_lt _ (by decide)⟩) := by
  rw [atTime rule supported,move_decode]
  have count : (time : Int)/4 = (↑(time/4) : Int) := by omega
  rw [count]

def readSite (grid : DiagonalGliderGrid) (lane row : Int) : Point := (grid.rowTrain row).readSite lane

theorem read (grid : DiagonalGliderGrid) (lane row : Int) : grid.decode 0 (grid.readSite lane row) = grid.data lane row := by
  let site := grid.readSite lane row
  have along : grid.rowAt 0 lane site = row := by
    simp only [site,readSite,DiagonalGliderTrain.readSite,rowAt,longitudinal,DiagonalGliderTrain.origin,
      rowTrain,phaseStart,add,Prod.fst,Prod.snd]
    change (7*lane+(grid.alignment lane+4*row)+1+(grid.alignment lane+4*row+0) -
      (7*lane+2*grid.alignment lane+1))/8 = row
    omega
  have across : laneAt site = lane := by
    simp only [site,readSite,DiagonalGliderTrain.readSite,laneAt,transverse,DiagonalGliderTrain.origin,
      rowTrain,add,Prod.fst,Prod.snd]
    omega
  change grid.decode 0 site = grid.data lane row
  simp only [decode,laneOverlay,across,laneFamily,along]
  have laneRead := (grid.rowTrain row).read lane
  change (grid.rowTrain row).decode 0 site = _ at laneRead
  simpa only [DiagonalGliderTrain.decode,laneOverlay,across] using laneRead

theorem readAfterCycles (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (periods : Nat) (grid : DiagonalGliderGrid) (lane row : Int) :
    evolve rule (4*periods) (grid.decode 0) ((grid.move periods).readSite lane row) = grid.data lane row := by
  rw [cycles rule supported]
  exact (grid.move periods).read lane row

theorem independentData (alignment : Int → Int) :
    ∀ {first second : Int → Int → Bool},
      (DiagonalGliderGrid.mk alignment first).decode 0 = (DiagonalGliderGrid.mk alignment second).decode 0 →
      first = second := by
  intro first second same
  funext lane row
  let one : DiagonalGliderGrid := ⟨alignment,first⟩
  let two : DiagonalGliderGrid := ⟨alignment,second⟩
  have atSite := congrFun same (one.readSite lane row)
  exact (one.read lane row).symm.trans (atSite.trans (two.read lane row))

theorem decode_xor (alignment : Int → Int) (first second : Int → Int → Bool) (phase : Fin 4) :
    (DiagonalGliderGrid.mk alignment (fun lane => fieldXor (first lane) (second lane))).decode phase =
      fieldXor ((DiagonalGliderGrid.mk alignment first).decode phase)
        ((DiagonalGliderGrid.mk alignment second).decode phase) := by
  funext site
  simp only [decode,laneOverlay,laneFamily,rowAt,rowTrain,DiagonalGliderTrain.lanePattern,
    DiagonalGliderTrain.origin,fieldXor]
  exact (by decide : ∀ a b c : Bool, (Bool.xor a b && c) = Bool.xor (a && c) (b && c)) _ _ _

theorem dataEvolution_xor (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (time : Nat) (alignment : Int → Int) (first second : Int → Int → Bool) :
    evolve rule time (fieldXor ((DiagonalGliderGrid.mk alignment first).decode 0)
      ((DiagonalGliderGrid.mk alignment second).decode 0)) =
      fieldXor (evolve rule time ((DiagonalGliderGrid.mk alignment first).decode 0))
        (evolve rule time ((DiagonalGliderGrid.mk alignment second).decode 0)) := by
  rw [← decode_xor]
  simp only [atTime rule supported,move]
  exact decode_xor _ _ _ _

def phaseKey (alignment : Int → Int) (phase : Fin 4) (site : Point) : Option (Int × Int) :=
  let geometry : DiagonalGliderGrid := ⟨alignment,fun _ _ => false⟩
  let lane := laneAt site
  let row := geometry.rowAt phase lane site
  if finitePattern (pulsePhase phase) (sub site ((geometry.rowTrain row).origin lane))
    then some (lane,row) else none

theorem phaseKey_lane (alignment : Int → Int) (phase : Fin 4) (site : Point) (name : Int × Int)
    (key : phaseKey alignment phase site = some name) : name.1 = laneAt site := by
  dsimp only [phaseKey] at key
  split at key
  · exact congrArg Prod.fst (Option.some.inj key).symm
  · contradiction

/-- At any time the readout either is dead or reads one persistent
    payload bit. Queries on different slices use the same slot names. -/
def observationKey (alignment : Int → Int) (probe : Nat × Point) : Option (Int × Int) :=
  let time := probe.1
  let cycles : Int := ↑(time / 4)
  let phase : Fin 4 := ⟨time % 4,Nat.mod_lt _ (by decide)⟩
  phaseKey alignment phase (sub probe.2 (cycles,cycles))

theorem phaseKey_exact (grid : DiagonalGliderGrid) (phase : Fin 4) (site : Point) :
    (phaseKey grid.alignment phase site).elim false (fun name => grid.data name.1 name.2) = grid.decode phase site := by
  simp only [phaseKey,decode,laneOverlay,laneFamily,DiagonalGliderTrain.lanePattern,DiagonalGliderTrain.origin,
    rowAt,rowTrain,shift]
  split
  · rename_i inShape
    simp [inShape]
  · rename_i notInShape
    simp [Bool.eq_false_iff.mpr notInShape]

theorem observationKey_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (grid : DiagonalGliderGrid) (probe : Nat × Point) :
    (observationKey grid.alignment probe).elim false (fun name => grid.data name.1 name.2) =
      evolve rule probe.1 (grid.decode 0) probe.2 := by
  rw [translation_atTime rule supported]
  exact phaseKey_exact grid _ _

def observationInterface (alignment : Int → Int) : SignedInterface (Int × Int) (Nat × Point) :=
  fun probe => (observationKey alignment probe).elim (.const false) (fun name => .lit name false)

theorem observationInterface_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (grid : DiagonalGliderGrid) (probe : Nat × Point) :
    (observationInterface grid.alignment probe).eval (fun name => grid.data name.1 name.2) =
      evolve rule probe.1 (grid.decode 0) probe.2 := by
  rw [← observationKey_exact rule supported grid probe]
  unfold observationInterface
  cases observationKey grid.alignment probe <;> simp [SignedPort.eval]

/-- Synthesis of arbitrary typed observations on the encoded sector is
    exactly realizability of the signed interface with shared name aliases. -/
theorem observations_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {Port : Type} (alignment : Int → Int) (probes : Port → Nat × Point) (values : Port → Bool) :
    (∃ bits : Int → Int → Bool, ∀ port,
      evolve rule (probes port).1 ((DiagonalGliderGrid.mk alignment bits).decode 0) (probes port).2 = values port) ↔
      SignedInterface.realizable (observationInterface alignment ∘ probes) values := by
  constructor
  · rintro ⟨bits,agree⟩
    refine ⟨fun name => bits name.1 name.2,fun port => ?_⟩
    exact ((observationInterface_exact rule supported ⟨alignment,bits⟩ (probes port)).trans (agree port)).symm
  · rintro ⟨bits,agree⟩
    refine ⟨fun lane row => bits (lane,row),fun port => ?_⟩
    exact ((agree port).trans (observationInterface_exact rule supported
      ⟨alignment,fun lane row => bits (lane,row)⟩ (probes port))).symm

private def variableFor (alignment : Int → Int) (probe : Nat × Point) : BooleanPolynomial (Int × Int) :=
  (observationKey alignment probe).elim (.const false) BooleanPolynomial.var

def compileCondition (alignment : Int → Int) (condition : BooleanPolynomial (Nat × Point)) :
    BooleanPolynomial (Int × Int) :=
  condition.subst (variableFor alignment)

theorem compileCondition_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (grid : DiagonalGliderGrid) (condition : BooleanPolynomial (Nat × Point)) :
    (compileCondition grid.alignment condition).eval (fun name => grid.data name.1 name.2) =
      condition.eval (fun probe => evolve rule probe.1 (grid.decode 0) probe.2) := by
  rw [compileCondition,BooleanPolynomial.eval_subst]
  apply BooleanPolynomial.eval_congr
  intro probe _
  rw [← observationKey_exact rule supported grid probe]
  unfold variableFor
  cases observationKey grid.alignment probe <;> rfl

theorem compileCondition_variables_le (alignment : Int → Int) (condition : BooleanPolynomial (Nat × Point)) :
    (compileCondition alignment condition).variables.length ≤ condition.variables.length := by
  induction condition with
  | const value => simp [compileCondition,BooleanPolynomial.subst,BooleanPolynomial.variables]
  | var probe =>
    unfold compileCondition
    change (variableFor alignment probe).variables.length ≤ 1
    unfold variableFor
    cases observationKey alignment probe <;> simp [BooleanPolynomial.variables]
  | add left right ihl ihr | mul left right ihl ihr =>
    simp only [compileCondition,BooleanPolynomial.subst,BooleanPolynomial.variables,List.length_append] at ihl ihr ⊢
    omega

end DiagonalGliderGrid

/-- A spacing of three diagonal steps permits a mixed birth within one lane. -/
theorem diagonal_spacing_three_longitudinal_interacts (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let left := finitePattern glider0
    let right := shift (3,3) left
    step rule (configOr left right) (3,2) = true ∧ step rule left (3,2) = false ∧
      step rule right (3,2) = false := by
  rcases supported with rfl | rfl <;> decide +kernel

end CVLab

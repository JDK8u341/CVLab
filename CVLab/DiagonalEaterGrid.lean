import CVLab.GliderAbsorption

namespace CVLab

def BooleanPolynomial.degreeBound : BooleanPolynomial Variable → Nat
  | .const _ => 0
  | .var _ => 1
  | .add a b => max a.degreeBound b.degreeBound
  | .mul a b => a.degreeBound+b.degreeBound

/-- Each lane may have a fixed eater at its alignment anchor. On such a
    lane only the slots at or behind the initial contact point are used. -/
structure DiagonalEaterGrid where
  alignment : Int → Int
  payload : Int → Int → Bool
  enabled : Int → Bool

namespace DiagonalEaterGrid

private def anchor (grid : DiagonalEaterGrid) (lane : Int) : Point :=
  (7*lane+grid.alignment lane,grid.alignment lane)

private def arrivalRow (clock : Nat) : Int := (-(clock : Int))/4

def atContact (clock : Nat) (row : Int) : Prop := 4*row+(clock : Int) = 0

private theorem contact_iff (clock : Nat) (row : Int) :
    atContact clock row ↔ atContact clock (arrivalRow clock) ∧ row = arrivalRow clock := by
  unfold atContact arrivalRow
  omega

private def arrival (grid : DiagonalEaterGrid) (clock : Nat) (lane : Int) : Bool :=
  decide (4*arrivalRow clock+(clock : Int) = 0) && grid.payload lane (arrivalRow clock)

private def carriers (grid : DiagonalEaterGrid) (clock : Nat) (limit : Int) : DiagonalGliderGrid :=
  ⟨fun lane => grid.alignment lane+clock,fun lane row =>
    if grid.enabled lane then grid.payload lane row && decide (4*row+(clock : Int) ≤ limit)
    else grid.payload lane row⟩

private def device (grid : DiagonalEaterGrid) (clock : Nat) (phase : Fin 4) (lane : Int) : Config :=
  if grid.enabled lane then shift (grid.anchor lane) (eaterLocal (grid.arrival clock lane) phase)
  else emptyConfig

private def staticDevice (grid : DiagonalEaterGrid) (lane : Int) : Config :=
  if grid.enabled lane then shift (grid.anchor lane) (finitePattern diagonalEater) else emptyConfig

private def laneFamily (grid : DiagonalEaterGrid) (clock : Nat) (phase : Fin 4) (lane : Int) : Config :=
  configOr ((grid.carriers clock (-1)).laneFamily phase lane) (grid.device clock phase lane)

def decode (grid : DiagonalEaterGrid) (clock : Nat) (phase : Fin 4) : Config :=
  laneOverlay (grid.laneFamily clock phase)

private theorem device_fits (grid : DiagonalEaterGrid) (clock : Nat) (phase : Fin 4) :
    FitsLanes (grid.device clock phase) := by
  intro lane site active
  unfold device at active
  split at active
  · have band := (eaterLocal_bounds (grid.arrival clock lane) phase (sub site (grid.anchor lane)) active).1
    simp only [anchor,transverse,sub,Prod.fst,Prod.snd] at band ⊢
    omega
  · contradiction

private theorem fits (grid : DiagonalEaterGrid) (clock : Nat) (phase : Fin 4) :
    FitsLanes (grid.laneFamily clock phase) := by
  intro lane site active
  rcases Bool.or_eq_true_iff.mp active with carrier | eater
  · exact (grid.carriers clock (-1)).fitsLanes phase lane site carrier
  · exact grid.device_fits clock phase lane site eater

private theorem device_phases (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (grid : DiagonalEaterGrid) (clock : Nat) (lane : Int) :
    step rule (grid.device clock 0 lane) = grid.device clock 1 lane ∧
    step rule (grid.device clock 1 lane) = grid.device clock 2 lane ∧
    step rule (grid.device clock 2 lane) = grid.device clock 3 lane ∧
    step rule (grid.device clock 3 lane) = grid.staticDevice lane := by
  obtain ⟨a,b,c,d⟩ := eaterLocal_phases rule supported (grid.arrival clock lane)
  have quiet : rule false 0 = false := by rcases supported with rfl | rfl <;> decide
  cases equipped : grid.enabled lane <;> simp [device,staticDevice,equipped,step_shift,a,b,c,d,step_empty rule quiet]

private def deviceClearance (clock : Nat) (phase : Fin 4) : Int :=
  if 4*arrivalRow clock+(clock : Int) = 0 then phaseStart phase else 7

private theorem carrier_upper (grid : DiagonalEaterGrid) (clock : Nat) (phase : Fin 4) (lane : Int)
    (equipped : grid.enabled lane = true) (site : Point)
    (alive : (grid.carriers clock (-1)).laneFamily phase lane site = true) :
    longitudinal site ≤ 7*lane+2*grid.alignment lane+deviceClearance clock phase-4 := by
  obtain ⟨row,bit,_,upper⟩ := (grid.carriers clock (-1)).laneFamily_live phase lane site alive
  simp only [carriers,equipped,if_true,Bool.and_eq_true_iff,decide_eq_true_eq] at bit
  simp only [carriers] at upper
  have phaseMax : phaseStart phase ≤ 2 := by unfold phaseStart; split <;> omega
  unfold deviceClearance
  split <;> omega

private theorem device_lower (grid : DiagonalEaterGrid) (clock : Nat) (phase : Fin 4) (lane : Int)
    (equipped : grid.enabled lane = true) (site : Point) (alive : grid.device clock phase lane site = true) :
    7*lane+2*grid.alignment lane+deviceClearance clock phase ≤ longitudinal site := by
  simp only [device,equipped,if_true,shift] at alive
  have lower := (eaterLocal_bounds _ phase (sub site (grid.anchor lane)) alive).2
  simp only [longitudinal,sub,anchor,Prod.fst,Prod.snd] at lower ⊢
  have phaseMax : phaseStart phase ≤ 2 := by unfold phaseStart; split <;> omega
  unfold deviceClearance
  split
  · split at lower <;> omega
  · rename_i noContact
    have off : grid.arrival clock lane = false := by simp [arrival,noContact]
    simp only [off,Bool.false_eq_true,if_false] at lower
    omega

private theorem laneStep_separates (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (grid : DiagonalEaterGrid) (clock : Nat) (phase : Fin 4) (lane : Int) :
    step rule (grid.laneFamily clock phase lane) =
      configOr (step rule ((grid.carriers clock (-1)).laneFamily phase lane))
        (step rule (grid.device clock phase lane)) := by
  by_cases equipped : grid.enabled lane = true
  · exact step_configOr_longitudinal rule supported (by omega) _ _
      (grid.carrier_upper clock phase lane equipped) (grid.device_lower clock phase lane equipped)
  · have dead := Bool.eq_false_iff.mpr equipped
    have quiet : rule false 0 = false := by rcases supported with rfl | rfl <;> decide
    have identity (input : Config) : configOr input emptyConfig = input := by funext p; simp [configOr,emptyConfig]
    simp [laneFamily,device,dead,identity,step_empty rule quiet]

private theorem carriedAcrossClock (grid : DiagonalEaterGrid) (clock : Nat) :
    (grid.carriers clock (-1)).move 1 = grid.carriers (clock+1) 0 := by
  have aligns : (fun lane => grid.alignment lane+(clock : Int)+1) =
      (fun lane => grid.alignment lane+((clock+1 : Nat) : Int)) := by
    funext lane
    simp [Int.natCast_succ,Int.add_assoc]
  have threshold (row : Int) : decide (4*row+(clock : Int) ≤ -1) = decide (4*row+((clock+1 : Nat) : Int) ≤ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Int.natCast_succ]
    omega
  simp [DiagonalGliderGrid.move,carriers,aligns,threshold]

private theorem laneZero (grid : DiagonalEaterGrid) (clock : Nat) (lane : Int) :
    grid.laneFamily clock 0 lane = configOr ((grid.carriers clock 0).laneFamily 0 lane) (grid.staticDevice lane) := by
  let incoming : DiagonalGliderGrid := ⟨(grid.carriers clock 0).alignment,
    fun i row => grid.enabled i && grid.payload i row && decide (4*row+(clock : Int)=0)⟩
  let rest := grid.carriers clock (-1)
  have splitData : ({rest with data := fun i j => rest.data i j || incoming.data i j} : DiagonalGliderGrid) =
      grid.carriers clock 0 := by
    have bits (i j : Int) : (rest.data i j || incoming.data i j) = (grid.carriers clock 0).data i j := by
      cases equipped : grid.enabled i
      · simp [rest,carriers,incoming,equipped]
      · simp only [rest,carriers,incoming,equipped,if_true,Bool.true_and]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_eq]
        constructor
        · rintro (⟨bit,negative⟩ | ⟨bit,zero⟩) <;> exact ⟨bit,by omega⟩
        · rintro ⟨bit,nonpositive⟩
          by_cases zero : 4*j+(clock : Int)=0
          · exact Or.inr ⟨bit,zero⟩
          · exact Or.inl ⟨bit,by omega⟩
    change DiagonalGliderGrid.mk _ _ = DiagonalGliderGrid.mk _ _
    rw [show (fun i j => rest.data i j || incoming.data i j) = (grid.carriers clock 0).data by exact funext (fun i => funext (bits i))]
    rfl
  have restrictIncoming : ({incoming with data := fun i j => (j == arrivalRow clock) && incoming.data i j} :
      DiagonalGliderGrid) = incoming := by
    have values (i j : Int) : ((j == arrivalRow clock) && incoming.data i j) = incoming.data i j := by
      cases has : incoming.data i j
      · simp only [has,Bool.and_false]
      · have active : (grid.enabled i && grid.payload i j && decide (4*j+(clock : Int)=0)) = true := has
        have bound : 4*j+(clock : Int)=0 := of_decide_eq_true ((Bool.and_eq_true_iff.mp active).2)
        have row := ((contact_iff clock j).mp bound).2
        simp only [row,beq_self_eq_true,Bool.true_and]
    change DiagonalGliderGrid.mk incoming.alignment _ = incoming
    rw [show (fun i j => (j == arrivalRow clock) && incoming.data i j) = incoming.data by
      exact funext (fun i => funext (values i))]
  have peeled : incoming.laneFamily 0 lane = incoming.slotPattern 0 lane (arrivalRow clock) := by
    have single := incoming.laneFamily_only 0 lane (arrivalRow clock)
    rw [restrictIncoming] at single
    exact single
  have raw := DiagonalGliderGrid.laneFamily_or rest incoming rfl 0 lane
  rw [splitData,peeled] at raw
  have compatible : grid.device clock 0 lane = configOr (incoming.slotPattern 0 lane (arrivalRow clock)) (grid.staticDevice lane) := by
    funext site
    cases equip : grid.enabled lane
    · simp [device,staticDevice,incoming,DiagonalGliderGrid.slotPattern_apply,equip,emptyConfig,configOr]
    · by_cases contact : atContact clock (arrivalRow clock)
      · have atDevice : 4*arrivalRow clock+(clock : Int) = 0 := contact
        have samePlace : (7*lane+((incoming.alignment lane)+4*arrivalRow clock),
            incoming.alignment lane+4*arrivalRow clock) = grid.anchor lane := by
          apply Prod.ext <;> simp only [anchor,incoming,carriers,Prod.fst,Prod.snd] <;> omega
        simp only [device,staticDevice,equip,if_true,arrival,atDevice,decide_true,Bool.true_and,
          DiagonalGliderGrid.slotPattern_apply,samePlace,incoming,eaterLocal_zero,configOr,shift,Bool.and_true,pulsePhase]
      · have noContact : (4*arrivalRow clock+(clock : Int) = 0) = False := propext ⟨contact,False.elim⟩
        simp [device,staticDevice,equip,arrival,noContact,DiagonalGliderGrid.slotPattern_apply,
          incoming,configOr,eaterLocal]
  rw [laneFamily,compatible,raw]
  funext site
  simp only [configOr,Bool.or_assoc,rest]

private theorem step_phases (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (grid : DiagonalEaterGrid) (clock : Nat) :
    step rule (grid.decode clock 0) = grid.decode clock 1 ∧
    step rule (grid.decode clock 1) = grid.decode clock 2 ∧
    step rule (grid.decode clock 2) = grid.decode clock 3 ∧
    step rule (grid.decode clock 3) = grid.decode (clock+1) 0 := by
  let signals := grid.carriers clock (-1)
  have across (phase target : Fin 4) (next : Nat)
      (steps : ∀ lane, step rule (grid.laneFamily clock phase lane) = grid.laneFamily next target lane) :
      step rule (grid.decode clock phase) = grid.decode next target := by
    have lift := funext steps
    have bounded : FitsLanes (fun i => step rule (grid.laneFamily clock phase i)) := lift ▸ grid.fits next target
    simp only [decode,step_laneOverlay rule supported _ (grid.fits clock phase) bounded,lift]
  obtain ⟨one,two,three,four⟩ := signals.lanePhases rule supported
  have join (phase target : Fin 4) (lane : Int)
      (moving : step rule (signals.laneFamily phase lane) = signals.laneFamily target lane)
      (collision : step rule (grid.device clock phase lane) = grid.device clock target lane) :
      step rule (grid.laneFamily clock phase lane) = grid.laneFamily clock target lane := by
    rw [grid.laneStep_separates rule supported]
    change configOr (step rule (signals.laneFamily phase lane)) _ = _
    rw [moving,collision]
    rfl
  refine ⟨across 0 1 clock (fun i => join 0 1 i (one i) (grid.device_phases rule supported clock i).1),
    across 1 2 clock (fun i => join 1 2 i (two i) (grid.device_phases rule supported clock i).2.1),
    across 2 3 clock (fun i => join 2 3 i (three i) (grid.device_phases rule supported clock i).2.2.1),
    across 3 0 (clock+1) ?_⟩
  intro lane
  rw [grid.laneStep_separates rule supported,grid.laneZero]
  change configOr (step rule (signals.laneFamily 3 lane)) _ = _
  rw [four lane, (grid.device_phases rule supported clock lane).2.2.2]
  change configOr (((grid.carriers clock (-1)).move 1).laneFamily 0 lane) _ = _
  rw [grid.carriedAcrossClock]

theorem fourTicks (rule : Rule) (supported : rule = life ∨ rule = highLife) (grid : DiagonalEaterGrid) (clock : Nat) :
    evolve rule 4 (grid.decode clock 0) = grid.decode (clock+1) 0 := by
  obtain ⟨one,two,three,four⟩ := grid.step_phases rule supported clock
  simp only [evolve,one,two,three,four]

theorem cycles (rule : Rule) (supported : rule = life ∨ rule = highLife) (grid : DiagonalEaterGrid) (clock count : Nat) :
    evolve rule (4*count) (grid.decode clock 0) = grid.decode (clock+count) 0 := by
  induction count with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,evolve_add,ih,grid.fourTicks rule supported]; rfl

/-- An unbounded family of absorptions is represented by one numeric
    clock, with the same finite collision patch reused in each lane. -/
theorem atTime (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (grid : DiagonalEaterGrid) (time : Nat) :
    evolve rule time (grid.decode 0 0) = grid.decode (time/4) ⟨time%4,Nat.mod_lt _ (by decide)⟩ := by
  let advance (clock : Nat) (count : Int) : Nat := clock+count.toNat
  have byCycles (count clock : Nat) :
      evolve rule (4*count) (grid.decode clock 0) = grid.decode (advance clock count) 0 := by
    simpa [advance] using grid.cycles rule supported clock count
  have exactTime := synchronizedAtTime rule grid.decode advance byCycles
    (fun clock => ⟨(grid.step_phases rule supported clock).1,(grid.step_phases rule supported clock).2.1,
      (grid.step_phases rule supported clock).2.2.1⟩) time 0
  simpa [advance] using exactTime

def contactSensor (grid : DiagonalEaterGrid) (lane : Int) : Point := add (grid.anchor lane) (3,3)

/-- At every scheduled meeting, a birth at the contact sensor is the
    AND of the payload and the eater's presence, independently of all
    other slots and lanes. -/
theorem contactSensor_and (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (grid : DiagonalEaterGrid) (clock : Nat) (lane row : Int) (contact : atContact clock row) :
    evolve rule (4*clock+1) (grid.decode 0 0) (grid.contactSensor lane) =
      (grid.enabled lane && grid.payload lane row) := by
  let site := grid.contactSensor lane
  have clockDiv : (4*clock+1)/4 = clock := by omega
  have remainder : (4*clock+1)%4 = 1 := by omega
  have phase : (⟨(4*clock+1)%4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = 1 := Fin.ext remainder
  rw [grid.atTime rule supported,clockDiv,phase]
  have laneIndex : laneAt site = lane := by
    simp only [site,contactSensor,anchor,laneAt,transverse,add,Prod.fst,Prod.snd]
    omega
  change grid.laneFamily clock 1 (laneAt site) site = _
  rw [laneIndex]
  have offset : sub site (grid.anchor lane) = (3,3) := by
    apply Prod.ext <;> simp only [site,contactSensor,sub,add,Prod.fst,Prod.snd] <;> omega
  have rear : (grid.carriers clock (-1)).laneFamily 1 lane site = false := by
    apply Bool.eq_false_iff.mpr
    intro alive
    obtain ⟨other,_,low,high⟩ := (grid.carriers clock (-1)).laneFamily_live 1 lane site alive
    have when : 4*row+(clock : Int) = 0 := contact
    have measured : longitudinal site = 7*lane+2*grid.alignment lane+6 := by
      simp only [site,contactSensor,anchor,add,longitudinal,Prod.fst,Prod.snd]
      omega
    have start : phaseStart 1 = 1 := rfl
    simp only [carriers,start,measured] at low high
    omega
  have localRead : ∀ b : Bool, eaterLocal b 1 (3,3) = b := by decide +kernel
  have here := (contact_iff clock row).mp contact
  have guard : 4*arrivalRow clock+(clock : Int) = 0 := here.1
  have arrivalBit : grid.arrival clock lane = grid.payload lane row := by
    simp only [arrival,guard,decide_true,Bool.true_and,here.2]
  cases equipped : grid.enabled lane
  · simp [laneFamily,configOr,rear,device,equipped,emptyConfig]
  · simp [laneFamily,configOr,rear,device,equipped,shift,offset,localRead,arrivalBit]

private def kept (grid : DiagonalEaterGrid) (clock : Nat) (name : Int × Int) : Bool :=
  !grid.enabled name.1 || decide (4*name.2+(clock : Int) ≤ -1)

private def carrierKey (grid : DiagonalEaterGrid) (clock : Nat) (phase : Fin 4) (site : Point) : Option (Int × Int) :=
  (DiagonalGliderGrid.phaseKey (grid.carriers clock (-1)).alignment phase site).filter (grid.kept clock)

private theorem carrierKey_exact (grid : DiagonalEaterGrid) (clock : Nat) (phase : Fin 4) (site : Point) :
    (grid.carrierKey clock phase site).elim false (fun key => grid.payload key.1 key.2) =
      (grid.carriers clock (-1)).laneFamily phase (laneAt site) site := by
  change _ = (grid.carriers clock (-1)).decode phase site
  rw [← DiagonalGliderGrid.phaseKey_exact]
  unfold carrierKey
  cases source : DiagonalGliderGrid.phaseKey (grid.carriers clock (-1)).alignment phase site with
  | none => rfl
  | some key =>
    cases enabled : grid.enabled key.1 <;>
      by_cases below : 4*key.2+(clock : Int) ≤ -1 <;> simp [kept,carriers,enabled,Option.filter,below]

private def twoCasesPort {Name : Type} (name : Name) (low high : Bool) : SignedPort Name :=
  if low == high then .const low else .lit name low

private theorem twoCasesPort_exact {Name : Type} (name : Name) (read : Name → Bool) (low high : Bool) :
    (twoCasesPort name low high).eval read = (if read name then high else low) := by
  cases selected : read name <;> cases low <;> cases high <;> simp [twoCasesPort,SignedPort.eval,selected]

private def devicePort (grid : DiagonalEaterGrid) (clock : Nat) (phase : Fin 4) (site : Point) :
    SignedPort (Int × Int) :=
  let lane := laneAt site
  let offset := sub site (grid.anchor lane)
  if grid.enabled lane then
    let low := eaterLocal false phase offset
    if 4*arrivalRow clock+(clock : Int) = 0 then
      twoCasesPort (lane,arrivalRow clock) low (eaterLocal true phase offset)
    else .const low
  else .const false

private theorem devicePort_exact (grid : DiagonalEaterGrid) (clock : Nat) (phase : Fin 4) (site : Point) :
    (grid.devicePort clock phase site).eval (fun name => grid.payload name.1 name.2) =
      grid.device clock phase (laneAt site) site := by
  cases equip : grid.enabled (laneAt site)
  · simp [devicePort,device,equip,SignedPort.eval,emptyConfig]
  · by_cases contact : 4*arrivalRow clock+(clock : Int) = 0
    · simp only [devicePort,equip,if_true,contact,twoCasesPort_exact,device,shift,arrival,decide_true,Bool.true_and]
      cases grid.payload (laneAt site) (arrivalRow clock) <;> rfl
    · simp [devicePort,device,equip,contact,SignedPort.eval,shift,arrival]

private theorem carrierKey_excludes_device (grid : DiagonalEaterGrid) (clock : Nat) (phase : Fin 4) (site : Point)
    (name : Int × Int) (present : grid.carrierKey clock phase site = some name) :
    grid.device clock phase (laneAt site) site = false := by
  let lane := laneAt site
  let filled : DiagonalEaterGrid := {grid with payload := fun _ _ => true}
  have sameKey : filled.carrierKey clock phase site = grid.carrierKey clock phase site := rfl
  have carrier := filled.carrierKey_exact clock phase site
  rw [sameKey,present] at carrier
  have carried : (filled.carriers clock (-1)).laneFamily phase lane site = true := carrier.symm
  cases equipped : grid.enabled lane
  · simp [device,lane,equipped,emptyConfig]
  · apply Bool.eq_false_iff.mpr
    intro active
    have higher := grid.device_lower clock phase lane equipped site active
    have lower := filled.carrier_upper clock phase lane equipped site carried
    change longitudinal site ≤ 7*lane+2*grid.alignment lane+deviceClearance clock phase-4 at lower
    omega

/-- For fixed receiver geometry each cell is dead, live, or a signed
    readout of exactly one payload. No earlier collisions are replayed. -/
def readPort (grid : DiagonalEaterGrid) (clock : Nat) (phase : Fin 4) (site : Point) : SignedPort (Int × Int) :=
  match grid.carrierKey clock phase site with
  | none => grid.devicePort clock phase site
  | some name => .lit name false

theorem readPort_exact (grid : DiagonalEaterGrid) (clock : Nat) (phase : Fin 4) (site : Point) :
    (grid.readPort clock phase site).eval (fun name => grid.payload name.1 name.2) = grid.decode clock phase site := by
  have carrier := grid.carrierKey_exact clock phase site
  unfold readPort
  change _ = configOr ((grid.carriers clock (-1)).laneFamily phase (laneAt site))
    (grid.device clock phase (laneAt site)) site
  cases choice : grid.carrierKey clock phase site with
  | none =>
    rw [choice] at carrier
    simp only [grid.devicePort_exact,configOr,← carrier,Option.elim_none,Bool.false_or]
  | some name =>
    rw [choice] at carrier
    simp only [SignedPort.eval,Bool.xor_false,configOr,← carrier,Option.elim_some,
      grid.carrierKey_excludes_device clock phase site name choice,Bool.or_false]

/-- All probes, including those inside an absorption, keep their original
    shared payload names in an exact signed seam interface. -/
def observationInterface (alignment : Int → Int) (enabled : Int → Bool) :
    SignedInterface (Int × Int) (Nat × Point) :=
  fun probe => (DiagonalEaterGrid.mk alignment (fun _ _ => false) enabled).readPort (probe.1/4)
    ⟨probe.1%4,Nat.mod_lt _ (by decide)⟩ probe.2

theorem observationInterface_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (grid : DiagonalEaterGrid) (probe : Nat × Point) :
    (observationInterface grid.alignment grid.enabled probe).eval (fun name => grid.payload name.1 name.2) =
      evolve rule probe.1 (grid.decode 0 0) probe.2 := by
  rw [grid.atTime rule supported]
  exact grid.readPort_exact _ _ _

theorem observationInterface_congr (alignment : Int → Int) {first second : Int → Bool}
    (probe : Nat × Point) (same : first (laneAt probe.2) = second (laneAt probe.2)) :
    observationInterface alignment first probe = observationInterface alignment second probe := by
  let left : DiagonalEaterGrid := ⟨alignment,fun _ _ => false,first⟩
  let right : DiagonalEaterGrid := ⟨alignment,fun _ _ => false,second⟩
  let clock := probe.1/4
  let phase : Fin 4 := ⟨probe.1%4,Nat.mod_lt _ (by decide)⟩
  let site := probe.2
  have atSite : first (laneAt site) = second (laneAt site) := same
  have deviceSame : left.devicePort clock phase site = right.devicePort clock phase site := by
    simp only [devicePort,left,right,anchor,atSite]
  have carrierSame : left.carrierKey clock phase site = right.carrierKey clock phase site := by
    let moved : Int → Int := fun lane => alignment lane+clock
    change (DiagonalGliderGrid.phaseKey moved phase site).filter (left.kept clock) =
      (DiagonalGliderGrid.phaseKey moved phase site).filter (right.kept clock)
    cases key : DiagonalGliderGrid.phaseKey moved phase site with
    | none => rfl
    | some name =>
      have lane := DiagonalGliderGrid.phaseKey_lane moved phase site name key
      simp only [Option.filter,kept,left,right,lane,atSite]
  change left.readPort clock phase site = right.readPort clock phase site
  unfold readPort
  rw [carrierSame,deviceSame]

private def polynomialOfPort (port : SignedPort (Int × Int)) : BooleanPolynomial (Sum Int (Int × Int)) :=
  match port with
  | .const value => .const value
  | .lit name flip => .add (.var (.inr name)) (.const flip)

private theorem polynomialOfPort_exact (port : SignedPort (Int × Int)) (read : Sum Int (Int × Int) → Bool) :
    (polynomialOfPort port).eval read = port.eval (fun name => read (.inr name)) := by
  cases port <;> rfl

/-- With receiver placement also variable, the cell is the unequipped
    value plus the receiver bit times the difference of the two signed
    possibilities. This is a quadratic expression in physical slots. -/
def observationPolynomial (alignment : Int → Int) (probe : Nat × Point) :
    BooleanPolynomial (Sum Int (Int × Int)) :=
  let clear := polynomialOfPort (observationInterface alignment (fun _ => false) probe)
  let armed := polynomialOfPort (observationInterface alignment (fun _ => true) probe)
  .add clear (.mul (.var (.inl (laneAt probe.2))) (.add clear armed))

theorem observationPolynomial_degree (alignment : Int → Int) (probe : Nat × Point) :
    (observationPolynomial alignment probe).degreeBound ≤ 2 := by
  have term (port : SignedPort (Int × Int)) : (polynomialOfPort port).degreeBound ≤ 1 := by
    cases port <;> simp [polynomialOfPort,BooleanPolynomial.degreeBound]
  have no := term (observationInterface alignment (fun _ => false) probe)
  have yes := term (observationInterface alignment (fun _ => true) probe)
  simp only [observationPolynomial,BooleanPolynomial.degreeBound,Nat.max_le]
  omega

theorem observationPolynomial_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (grid : DiagonalEaterGrid) (probe : Nat × Point) :
    (observationPolynomial grid.alignment probe).eval
      (Sum.elim grid.enabled (fun name => grid.payload name.1 name.2)) =
        evolve rule probe.1 (grid.decode 0 0) probe.2 := by
  rw [← observationInterface_exact rule supported grid probe]
  have select : ∀ a b control : Bool, Bool.xor a (control && Bool.xor a b) = (if control then b else a) := by decide
  simp only [observationPolynomial,BooleanPolynomial.eval,polynomialOfPort_exact,Sum.elim_inl,Sum.elim_inr,select]
  cases present : grid.enabled (laneAt probe.2)
  · have same := observationInterface_congr grid.alignment probe (first := grid.enabled)
      (second := fun _ => false) present
    rw [same,if_neg (by decide)]
  · have same := observationInterface_congr grid.alignment probe (first := grid.enabled)
      (second := fun _ => true) present
    rw [same,if_pos rfl]

private def contactAssignment (grid : DiagonalEaterGrid) (lane row : Int) (bits : Fin 2 → Bool) : DiagonalEaterGrid :=
  {grid with
    enabled := fun i => if i = lane then bits 0 else grid.enabled i
    payload := fun i j => if (i,j) = (lane,row) then bits 1 else grid.payload i j}

theorem contactSensor_degree_two (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (grid : DiagonalEaterGrid) (clock : Nat) (lane row : Int) (contact : atContact clock row) :
    let output := fun bits : Fin 2 → Bool => evolve rule (4*clock+1)
      ((grid.contactAssignment lane row bits).decode 0 0) (grid.contactSensor lane)
    SlotDegree 2 output ∧ ¬ SlotDegree 1 output := by
  have models (bits : Fin 2 → Bool) :
      evolve rule (4*clock+1) ((grid.contactAssignment lane row bits).decode 0 0)
        (grid.contactSensor lane) = [0,1].all bits := by
    let input := grid.contactAssignment lane row bits
    change evolve rule (4*clock+1) (input.decode 0 0) (input.contactSensor lane) = _
    rw [input.contactSensor_and rule supported clock lane row contact]
    simp [input,contactAssignment]
  change SlotDegree 2 _ ∧ ¬ SlotDegree 1 _
  rw [funext models]
  exact ⟨slotDegree_of_complete_support [0,1] (by decide) _,slotDegree_all_lower [0,1] (by decide) 1 (by decide)⟩

end DiagonalEaterGrid

end CVLab

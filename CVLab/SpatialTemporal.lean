import CVLab.SpatialEndpoint
import CVLab.HistoryTimeline

namespace CVLab

open BoundaryMachine

namespace BoundaryMachine

/-- A fixed-duration run is equivalent to a list of consecutive states with the same endpoints. -/
theorem run_eq_iff_timeline (machine : BoundaryMachine State Input Output) {steps : Nat}
    (start finish : State) (commands : Fin steps → Input) :
    machine.run start (List.ofFn commands) = finish ↔
      ∃ states : Fin (steps + 1) → State, states 0 = start ∧
        (∀ t, machine.advance (commands t) (states t.castSucc) = states t.succ) ∧
        states (Fin.last steps) = finish := by
  induction steps generalizing start with
  | zero =>
    constructor
    · intro eq
      exact ⟨fun _ => start, rfl, fun t => Fin.elim0 t, eq⟩
    · rintro ⟨states, startEq, _, endEq⟩
      exact startEq.symm.trans endEq
  | succ n ih =>
    rw [List.ofFn_succ, run, ih]
    constructor
    · rintro ⟨tail, initial, transitions, final⟩
      let states : Fin (n + 2) → State := Fin.cases start tail
      refine ⟨states, rfl, ?_, final⟩
      intro t
      exact Fin.cases initial.symm (fun j => transitions j) t
    · rintro ⟨states, initial, transitions, final⟩
      refine ⟨fun t => states t.succ, ?_, fun t => transitions t.succ, final⟩
      have first := (transitions 0).symm
      change states ((0 : Fin (n + 1)).succ) = machine.advance (commands 0) (states 0) at first
      rwa [initial] at first

end BoundaryMachine

/-- Eastbound and westbound messages are typed separately at each pre-transition time. -/
abbrev SpatialSeamHistory (steps : Nat) := Fin steps → Fin 4 × Fin 6

def spatialSeamAt {copies : Nat} (states : Fin copies → Fin 512) (port : Fin (copies + 1)) : Fin 4 × Fin 6 :=
  (if openWest : 0 < port.val then chainToEast (states ⟨port.val - 1, by have := port.isLt; omega⟩) else 0,
   if openEast : port.val < copies then seedWestMessage (states ⟨port.val, openEast⟩) else 0)

private theorem seam_sendEast {copies : Nat} (states : Fin copies → Fin 512) (tile : Fin copies) :
    (spatialSeamAt states tile.succ).1 = chainToEast (states tile) := by
  simp [spatialSeamAt, Fin.val_succ]

private theorem seam_sendWest {copies : Nat} (states : Fin copies → Fin 512) (tile : Fin copies) :
    (spatialSeamAt states tile.castSucc).2 = seedWestMessage (states tile) := by
  change (if inside : tile.val < copies then seedWestMessage (states ⟨tile.val, inside⟩) else 0) = _
  rw [dif_pos tile.isLt]

private theorem seam_readWest {copies : Nat} (states : Fin copies → Fin 512) (tile : Fin copies) :
    (spatialSeamAt states tile.castSucc).1 = chainPrevious 0 (chainToEast ∘ states) tile := by
  rfl

private theorem seam_readEast {copies : Nat} (states : Fin copies → Fin 512) (tile : Fin copies) :
    (spatialSeamAt states tile.succ).2 = chainNext 0 (seedWestMessage ∘ states) tile := by
  rfl

theorem placedFourSlot_step_with_ports {copies : Nat} (rule : Rule) (states : Fin copies → Fin 512)
    (commands : Fin copies → Fin 2) (tile : Fin copies) :
    (placedFourSlotMachine copies 3 rule).advance commands states tile =
      chainAdvance rule (commands tile) (spatialSeamAt states tile.castSucc).1
        (spatialSeamAt states tile.succ).2 (states tile) := by
  rw [fourSlotChain_physical, seam_readWest, seam_readEast]
  rfl

def SpatialTileEndpoint {steps : Nat} (rule : Rule) (seeded : Fin 512 → Prop)
    (commandAllowed : Fin steps → Fin 2 → Prop) (west east : SpatialSeamHistory steps) (visible : Fin 128) : Prop :=
  ∃ states : Fin (steps + 1) → Fin 512, seeded (states 0) ∧
    (fourSlotSource rule).emit (states (Fin.last steps)) = visible ∧
    ∃ drives : Fin steps → Fin 2, ∀ t,
      commandAllowed t (drives t) ∧
      chainAdvance rule (drives t) (west t).1 (east t).2 (states t.castSucc) = states t.succ ∧
      (east t).1 = chainToEast (states t.castSucc) ∧ (west t).2 = seedWestMessage (states t.castSucc)

def PlanarEndpointAt {copies steps : Nat} (rule : Rule) (seeds : Fin copies → Fin 512 → Prop)
    (allowed : Fin steps → Fin copies → Fin 2 → Prop) (snapshot : Fin copies → Fin 128) : Prop :=
  ∃ states : Fin copies → Fin 512, (∀ i, seeds i (states i)) ∧
    ∃ drives : Fin steps → Fin copies → Fin 2, (∀ t i, allowed t i (drives t i)) ∧
      let machine := placedFourSlotMachine copies 3 rule
      machine.emit (machine.run states (List.ofFn drives)) = snapshot

private theorem spatialSeamHistory_determined {copies steps : Nat}
    (states : Fin (steps + 1) → Fin copies → Fin 512) (ports : Fin (copies + 1) → SpatialSeamHistory steps)
    (exterior : ∀ t, (ports 0 t).1 = 0 ∧ (ports (Fin.last copies) t).2 = 0)
    (outputs : ∀ i t, (ports i.succ t).1 = chainToEast (states t.castSucc i) ∧
      (ports i.castSucc t).2 = seedWestMessage (states t.castSucc i))
    (j : Fin (copies + 1)) (t : Fin steps) :
    ports j t = spatialSeamAt (states t.castSucc) j := by
  apply Prod.ext
  · by_cases positive : 0 < j.val
    · let i : Fin copies := ⟨j.val - 1, by have := j.isLt; omega⟩
      have atPort : i.succ = j := Fin.ext (by simp only [Fin.val_succ, i]; omega)
      rw [← atPort, seam_sendEast]
      exact (outputs i t).1
    · have atPort : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [atPort]
      exact (exterior t).1
  · by_cases inside : j.val < copies
    · let i : Fin copies := ⟨j.val, inside⟩
      have atPort : i.castSucc = j := Fin.ext rfl
      rw [← atPort, seam_sendWest]
      exact (outputs i t).2
    · have atPort : j = Fin.last copies := Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
      rw [atPort]
      simpa only [spatialSeamAt, Fin.val_last, Nat.lt_irrefl, dif_neg] using (exterior t).2

/-- Complete endpoint-only recognition for any fixed duration, using one shared
seam history on every internal boundary. No intermediate public snapshot is prescribed. -/
theorem planarEndpointAt_iff_restrictedPorts {copies steps : Nat} (rule : Rule) (seeds : Fin copies → Fin 512 → Prop)
    (admit : Fin (copies + 1) → SpatialSeamHistory steps → Prop)
    (allPhysical : ∀ states : Fin (steps + 1) → Fin copies → Fin 512, (∀ i, seeds i (states 0 i)) →
      ∀ i, admit i (fun t => spatialSeamAt (states t.castSucc) i))
    (allowed : Fin steps → Fin copies → Fin 2 → Prop) (snapshot : Fin copies → Fin 128) :
    PlanarEndpointAt rule seeds allowed snapshot ↔
      ∃ ports : Fin (copies + 1) → SpatialSeamHistory steps, (∀ i, admit i (ports i)) ∧
        (∀ t, (ports 0 t).1 = 0 ∧ (ports (Fin.last copies) t).2 = 0) ∧
        ∀ i, SpatialTileEndpoint rule (seeds i) (fun t => allowed t i)
          (ports i.castSucc) (ports i.succ) (snapshot i) := by
  let machine := placedFourSlotMachine copies 3 rule
  constructor
  · rintro ⟨start, seeded, drives, permitted, reports⟩
    let finish := machine.run start (List.ofFn drives)
    obtain ⟨states, initial, transitions, endState⟩ :=
      (machine.run_eq_iff_timeline start finish drives).mp rfl
    let ports (i : Fin (copies + 1)) (t : Fin steps) := spatialSeamAt (states t.castSucc) i
    refine ⟨ports, allPhysical states (fun i => by rw [initial]; exact seeded i), ?_, fun i => ⟨fun t => states t i, ?_, ?_, fun t => drives t i, ?_⟩⟩
    · intro t
      simp [ports, spatialSeamAt, Fin.val_last]
    · change seeds i (states 0 i)
      rw [initial]
      exact seeded i
    · change (fourSlotSource rule).emit (states (Fin.last steps) i) = snapshot i
      rw [endState]
      have report := congrFun reports i
      rw [placedFourSlot_chain_emit] at report
      exact report
    · intro t
      have moves := congrFun (transitions t) i
      rw [placedFourSlot_step_with_ports] at moves
      exact ⟨permitted t i, moves, seam_sendEast _ i, seam_sendWest _ i⟩
  · rintro ⟨ports, _, outside, localFits⟩
    let states (t : Fin (steps + 1)) (i : Fin copies) : Fin 512 := Classical.choose (localFits i) t
    have allChoices (i : Fin copies) := Classical.choose_spec (localFits i)
    let drives (t : Fin steps) (i : Fin copies) : Fin 2 := Classical.choose (allChoices i).2.2 t
    have checks (i : Fin copies) (t : Fin steps) := Classical.choose_spec (allChoices i).2.2 t
    have portsExact := spatialSeamHistory_determined states ports outside (fun i t => (checks i t).2.2)
    have moves (t : Fin steps) : machine.advance (drives t) (states t.castSucc) = states t.succ := by
      funext i
      rw [placedFourSlot_step_with_ports, ← portsExact i.castSucc t, ← portsExact i.succ t]
      exact (checks i t).2.1
    have finish := (machine.run_eq_iff_timeline (states 0) (states (Fin.last steps)) drives).mpr
      ⟨states, rfl, moves, rfl⟩
    refine ⟨states 0, fun i => (allChoices i).1, drives, fun t i => (checks i t).1, ?_⟩
    change machine.emit (machine.run (states 0) (List.ofFn drives)) = snapshot
    rw [finish]
    funext i
    rw [placedFourSlot_chain_emit]
    exact (allChoices i).2.1

theorem planarEndpointAt_iff_ports {copies steps : Nat} (rule : Rule) (seeds : Fin copies → Fin 512 → Prop)
    (allowed : Fin steps → Fin copies → Fin 2 → Prop) (snapshot : Fin copies → Fin 128) :
    PlanarEndpointAt rule seeds allowed snapshot ↔
      ∃ ports : Fin (copies + 1) → SpatialSeamHistory steps,
        (∀ t, (ports 0 t).1 = 0 ∧ (ports (Fin.last copies) t).2 = 0) ∧
        ∀ i, SpatialTileEndpoint rule (seeds i) (fun t => allowed t i)
          (ports i.castSucc) (ports i.succ) (snapshot i) := by
  rw [planarEndpointAt_iff_restrictedPorts rule seeds (fun _ _ => True) (fun _ _ _ => trivial)]
  simp only [implies_true, true_and]

private def seamLetters : List (Fin 4 × Fin 6) :=
  (List.finRange 4).flatMap fun east => (List.finRange 6).map fun west => (east,west)

private theorem seamLetters_cover (label : Fin 4 × Fin 6) : label ∈ seamLetters :=
  List.mem_flatMap.mpr ⟨label.1, mem_finRange _, List.mem_map.mpr ⟨label.2, mem_finRange _, rfl⟩⟩

/-- Explicit seam alphabet for bounded duration. Its size is independent of spatial chain length. -/
@[nospecialize] def spatialSeamHistories : (steps : Nat) → List (SpatialSeamHistory steps)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => seamLetters.flatMap fun label => (spatialSeamHistories n).map (Fin.cases label)

theorem spatialSeamHistories_cover (steps : Nat) (history : SpatialSeamHistory steps) :
    history ∈ spatialSeamHistories steps := by
  induction steps with
  | zero =>
    apply List.mem_singleton.mpr
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨history 0, seamLetters_cover _, List.mem_map.mpr ⟨fun t => history t.succ, ih _, ?_⟩⟩
    funext t
    exact Fin.cases rfl (fun _ => rfl) t

theorem spatialSeamHistories_length (steps : Nat) : (spatialSeamHistories steps).length = 24 ^ steps := by
  have alphabet : seamLetters.length = 24 := by decide +kernel
  induction steps with
  | zero => rfl
  | succ n ih =>
    simp [spatialSeamHistories, List.length_flatMap, List.map_const', ih, Nat.pow_succ, alphabet, Nat.mul_comm]
    omega

@[nospecialize] private def spatialFeasible {Port : Type} (allPorts : List Port) (rightOpen : Port → Bool)
    {n : Nat} (edges : Fin n → Port → Port → Bool) : List Port :=
  (List.ofFn edges).foldr (fun relation after => allPorts.filter (fun port => after.any (relation port)))
    (allPorts.filter rightOpen)

private theorem spatialFeasible_exact {Port : Type} (allPorts : List Port)
    (rightOpen : Port → Bool) {n : Nat} (edges : Fin n → Port → Port → Bool) (west : Port) :
    west ∈ spatialFeasible allPorts rightOpen edges ↔
      ∃ ports : Fin (n + 1) → Port, ports 0 = west ∧ (∀ i, ports i ∈ allPorts) ∧
        rightOpen (ports (Fin.last n)) = true ∧ ∀ tile, edges tile (ports tile.castSucc) (ports tile.succ) = true := by
  induction n generalizing west with
  | zero =>
    simp only [spatialFeasible, List.ofFn_zero, List.foldr_nil, List.mem_filter]
    constructor
    · rintro ⟨present, given⟩
      exact ⟨fun _ => west, rfl, fun _ => present, given, fun i => Fin.elim0 i⟩
    · rintro ⟨ports, first, each, last, _⟩
      exact first ▸ ⟨each 0, last⟩
  | succ n ih =>
    unfold spatialFeasible
    rw [List.ofFn_succ, List.foldr_cons, List.mem_filter, List.any_eq_true]
    change west ∈ allPorts ∧ (∃ next ∈ spatialFeasible allPorts rightOpen (fun j => edges j.succ), edges 0 west next = true) ↔ _
    constructor
    · rintro ⟨present, next, feasible, linked⟩
      obtain ⟨tail, first, each, right, localEdges⟩ := (ih _ next).mp feasible
      let ports : Fin (n + 2) → Port := Fin.cases west tail
      refine ⟨ports, rfl, fun j => Fin.cases present each j, right, ?_⟩
      intro tile
      refine Fin.cases ?_ (fun j => localEdges j) tile
      change edges 0 west (tail 0) = true
      rwa [first]
    · rintro ⟨ports, first, each, right, localEdges⟩
      refine ⟨first ▸ each 0, ports ((0 : Fin (n + 1)).succ), (ih _ _).mpr
        ⟨fun j => ports j.succ, rfl, fun j => each j.succ, right, fun j => localEdges j.succ⟩, ?_⟩
      have head := localEdges 0
      change edges 0 (ports 0) (ports ((0 : Fin (n + 1)).succ)) = true at head
      rwa [first] at head

@[nospecialize] private def spatialAutomatonCheck {Port : Type} (allPorts : List Port)
    {n : Nat} (edges : Fin n → Port → Port → Bool) (leftOpen rightOpen : Port → Bool) : Bool :=
  (spatialFeasible allPorts rightOpen edges).any leftOpen

private theorem spatialAutomatonCheck_exact {Port : Type} (allPorts : List Port)
    {n : Nat} (edges : Fin n → Port → Port → Bool) (leftOpen rightOpen : Port → Bool) :
    spatialAutomatonCheck allPorts edges leftOpen rightOpen = true ↔
      ∃ ports : Fin (n + 1) → Port, (∀ i, ports i ∈ allPorts) ∧
        leftOpen (ports 0) = true ∧ rightOpen (ports (Fin.last n)) = true ∧
        ∀ tile, edges tile (ports tile.castSucc) (ports tile.succ) = true := by
  rw [spatialAutomatonCheck, List.any_eq_true]
  constructor
  · rintro ⟨west, member, left⟩
    obtain ⟨ports, first, each, right, checks⟩ := (spatialFeasible_exact allPorts rightOpen edges west).mp member
    exact ⟨ports, each, first.symm ▸ left, right, checks⟩
  · rintro ⟨ports, each, left, right, checks⟩
    exact ⟨ports 0, (spatialFeasible_exact allPorts rightOpen edges _).mpr
      ⟨ports, rfl, each, right, checks⟩, left⟩

@[nospecialize] private def spatialTileNext (rule : Rule) (allowed : Fin 2 → Bool) (west east : Fin 4 × Fin 6)
    (pool : List (Fin 512)) : List (Fin 512) :=
  spatialDistinct (pool.flatMap fun state =>
    if (east.1 == chainToEast state) && (west.2 == seedWestMessage state) then
      ((List.finRange 2).filter allowed).map (fun command => chainAdvance rule command west.1 east.2 state)
    else [])

private theorem spatialTileNext_member (rule : Rule) (allowed : Fin 2 → Bool) (west east : Fin 4 × Fin 6)
    (pool : List (Fin 512)) (next : Fin 512) :
    next ∈ spatialTileNext rule allowed west east pool ↔
      ∃ state ∈ pool, east.1 = chainToEast state ∧ west.2 = seedWestMessage state ∧
        ∃ drive, allowed drive = true ∧ chainAdvance rule drive west.1 east.2 state = next := by
  simp only [spatialTileNext, mem_spatialDistinct, List.mem_flatMap]
  constructor
  · rintro ⟨state, present, generated⟩
    by_cases emits : ((east.1 == chainToEast state) && (west.2 == seedWestMessage state)) = true
    · obtain ⟨sendEast, sendWest⟩ := by
        simpa only [Bool.and_eq_true, beq_iff_eq] using emits
      obtain ⟨drive, permitted, updated⟩ := List.mem_map.mp (by simpa only [if_pos emits] using generated)
      exact ⟨state, present, sendEast, sendWest, drive, (List.mem_filter.mp permitted).2, updated⟩
    · simp [emits] at generated
  · rintro ⟨state, present, sendEast, sendWest, drive, permitted, updated⟩
    have emits : ((east.1 == chainToEast state) && (west.2 == seedWestMessage state)) = true := by
      simp [sendEast, sendWest]
    refine ⟨state, present, ?_⟩
    rw [if_pos emits]
    exact List.mem_map.mpr ⟨drive, List.mem_filter.mpr ⟨mem_finRange drive, permitted⟩, updated⟩

@[nospecialize] private def tileEndpointPool (rule : Rule) : {steps : Nat} → List (Fin 512) →
    (Fin steps → Fin 2 → Bool) → SpatialSeamHistory steps → SpatialSeamHistory steps → Fin 128 → Bool
  | 0, pool, _, _, _, visible => pool.any fun state => (fourSlotSource rule).emit state == visible
  | _ + 1, pool, allowed, west, east, visible =>
    tileEndpointPool rule (spatialTileNext rule (allowed 0) (west 0) (east 0) pool)
      (fun t => allowed t.succ) (fun t => west t.succ) (fun t => east t.succ) visible

/-- Advance the candidate set at each time and test the final public snapshot. -/
@[nospecialize] def tileEndpointCheck (rule : Rule) {steps : Nat} (seeded : Fin 512 → Bool)
    (allowed : Fin steps → Fin 2 → Bool) (west east : SpatialSeamHistory steps) (visible : Fin 128) : Bool :=
  tileEndpointPool rule ((List.finRange 512).filter seeded) allowed west east visible

private theorem tileEndpointPool_exact (rule : Rule) {steps : Nat} (pool : List (Fin 512))
    (allowed : Fin steps → Fin 2 → Bool) (west east : SpatialSeamHistory steps) (visible : Fin 128) :
    tileEndpointPool rule pool allowed west east visible = true ↔
      SpatialTileEndpoint rule (· ∈ pool) (fun t drive => allowed t drive = true) west east visible := by
  induction steps generalizing pool with
  | zero =>
    simp only [tileEndpointPool, List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨state, valid, report⟩
      exact ⟨fun _ => state, valid, report, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
    · rintro ⟨states, valid, report, _⟩
      exact ⟨states 0, valid, report⟩
  | succ steps ih =>
    rw [tileEndpointPool, ih]
    simp only [SpatialTileEndpoint, spatialTileNext_member]
    constructor
    · rintro ⟨tail, ⟨head, admissible, sendEast, sendWest, drive, legalHead, initial⟩, emits, drives, legal⟩
      let states : Fin (steps + 2) → Fin 512 := Fin.cases head tail
      let commands : Fin (steps + 1) → Fin 2 := Fin.cases drive drives
      refine ⟨states, admissible, emits, commands, fun t => ?_⟩
      exact Fin.cases ⟨legalHead, initial, sendEast, sendWest⟩ (fun j => legal j) t
    · rintro ⟨states, seed, emits, drives, legal⟩
      have first := legal 0
      exact ⟨fun t => states t.succ, ⟨states 0, seed, first.2.2.1, first.2.2.2, drives 0, first.1, first.2.1⟩,
        emits, fun t => drives t.succ, fun t => legal t.succ⟩

theorem tileEndpointCheck_exact (rule : Rule) {steps : Nat} (seeded : Fin 512 → Bool)
    (allowed : Fin steps → Fin 2 → Bool) (west east : SpatialSeamHistory steps) (visible : Fin 128) :
    tileEndpointCheck rule seeded allowed west east visible = true ↔
      SpatialTileEndpoint rule (fun state => seeded state = true) (fun t drive => allowed t drive = true) west east visible := by
  simp only [tileEndpointCheck, tileEndpointPool_exact, SpatialTileEndpoint, List.mem_filter, mem_finRange, true_and]

@[nospecialize] private def planarEndpointAtPortsCheck {copies steps : Nat} (rule : Rule)
    (ports : List (SpatialSeamHistory steps)) (seeds : Fin copies → List (Fin 512))
    (allowed : Fin steps → Fin copies → Fin 2 → Bool) (snapshot : Fin copies → Fin 128) : Bool :=
  spatialAutomatonCheck ports
    (fun i west east => tileEndpointPool rule (seeds i) (fun t u => allowed t i u) west east (snapshot i))
    (fun west => (List.finRange steps).all fun t => (west t).1 == 0)
    (fun east => (List.finRange steps).all fun t => (east t).2 == 0)

private theorem planarEndpointAtPortsCheck_exact {copies steps : Nat} (rule : Rule)
    (ports : List (SpatialSeamHistory steps)) (seeds : Fin copies → List (Fin 512))
    (covers : ∀ states : Fin (steps + 1) → Fin copies → Fin 512, (∀ i, states 0 i ∈ seeds i) →
      ∀ i, (fun t => spatialSeamAt (states t.castSucc) i) ∈ ports)
    (allowed : Fin steps → Fin copies → Fin 2 → Bool) (snapshot : Fin copies → Fin 128) :
    planarEndpointAtPortsCheck rule ports seeds allowed snapshot = true ↔
      PlanarEndpointAt rule (fun i state => state ∈ seeds i) (fun t i drive => allowed t i drive = true) snapshot := by
  rw [planarEndpointAtPortsCheck, spatialAutomatonCheck_exact,
    planarEndpointAt_iff_restrictedPorts rule _ (fun _ port => port ∈ ports) covers]
  simp only [List.all_eq_true, mem_finRange, true_implies, beq_iff_eq, tileEndpointPool_exact]
  constructor
  · rintro ⟨ports, admitted, left, right, each⟩
    exact ⟨ports, admitted, fun t => ⟨left t, right t⟩, each⟩
  · rintro ⟨ports, admitted, outside, each⟩
    exact ⟨ports, admitted, fun t => (outside t).1, fun t => (outside t).2, each⟩

/-- The cut search propagates feasible histories from right to left. Each layer
tests at most `(24^steps)^2` history pairs, independently of the spatial width. -/
@[nospecialize] def planarEndpointAtListCheck {copies steps : Nat} (rule : Rule) (seeds : Fin copies → List (Fin 512))
    (allowed : Fin steps → Fin copies → Fin 2 → Bool) (snapshot : Fin copies → Fin 128) : Bool :=
  planarEndpointAtPortsCheck rule (spatialSeamHistories steps) seeds allowed snapshot

theorem planarEndpointAtListCheck_exact {copies steps : Nat} (rule : Rule) (seeds : Fin copies → List (Fin 512))
    (allowed : Fin steps → Fin copies → Fin 2 → Bool) (snapshot : Fin copies → Fin 128) :
    planarEndpointAtListCheck rule seeds allowed snapshot = true ↔
      PlanarEndpointAt rule (fun i state => state ∈ seeds i) (fun t i drive => allowed t i drive = true) snapshot :=
  planarEndpointAtPortsCheck_exact rule _ seeds (fun _ _ _ => spatialSeamHistories_cover steps _) allowed snapshot

@[nospecialize] def planarEndpointAtCheck {copies steps : Nat} (rule : Rule) (seeds : Fin copies → Fin 512 → Bool)
    (allowed : Fin steps → Fin copies → Fin 2 → Bool) (snapshot : Fin copies → Fin 128) : Bool :=
  planarEndpointAtListCheck rule (fun i => (List.finRange 512).filter (seeds i)) allowed snapshot

theorem planarEndpointAtCheck_exact {copies steps : Nat} (rule : Rule) (seeds : Fin copies → Fin 512 → Bool)
    (allowed : Fin steps → Fin copies → Fin 2 → Bool) (snapshot : Fin copies → Fin 128) :
    planarEndpointAtCheck rule seeds allowed snapshot = true ↔
      PlanarEndpointAt rule (fun i state => seeds i state = true) (fun t i drive => allowed t i drive = true) snapshot := by
  rw [planarEndpointAtCheck, planarEndpointAtListCheck_exact]
  simp only [PlanarEndpointAt, List.mem_filter, mem_finRange, true_and]

/-- When initial eastbound messages are zero, only the westbound message varies at the first time. -/
@[nospecialize] def spatialQuietHistories (later : Nat) : List (SpatialSeamHistory (later + 1)) :=
  (List.finRange 6).flatMap fun west => (spatialSeamHistories later).map (Fin.cases (0, west))

theorem spatialQuietHistories_length (later : Nat) :
    (spatialQuietHistories later).length = 6 * 24 ^ later := by
  simp [spatialQuietHistories, List.length_flatMap, List.map_const', spatialSeamHistories_length]
  omega

theorem spatialQuietHistories_cover (later : Nat) (port : SpatialSeamHistory (later + 1))
    (quiet : (port 0).1 = 0) : port ∈ spatialQuietHistories later := by
  apply List.mem_flatMap.mpr
  refine ⟨(port 0).2, mem_finRange _, List.mem_map.mpr ⟨fun t => port t.succ, spatialSeamHistories_cover later _, ?_⟩⟩
  funext t
  exact Fin.cases (Prod.ext quiet.symm rfl) (fun _ => rfl) t

@[nospecialize] def planarEndpointQuietCheck {copies later : Nat} (rule : Rule) (seeds : Fin copies → List (Fin 512))
    (allowed : Fin (later + 1) → Fin copies → Fin 2 → Bool) (snapshot : Fin copies → Fin 128) : Bool :=
  planarEndpointAtPortsCheck rule (spatialQuietHistories later) seeds allowed snapshot

theorem planarEndpointQuietCheck_exact {copies later : Nat} (rule : Rule) (seeds : Fin copies → List (Fin 512))
    (initialSilence : ∀ i state, state ∈ seeds i → chainToEast state = 0)
    (allowed : Fin (later + 1) → Fin copies → Fin 2 → Bool) (snapshot : Fin copies → Fin 128) :
    planarEndpointQuietCheck rule seeds allowed snapshot = true ↔
      PlanarEndpointAt rule (fun i state => state ∈ seeds i) (fun t i drive => allowed t i drive = true) snapshot := by
  apply planarEndpointAtPortsCheck_exact
  intro states seeded port
  apply spatialQuietHistories_cover
  change (spatialSeamAt (states 0) port).1 = 0
  unfold spatialSeamAt
  split
  · exact initialSilence _ _ (seeded _)
  · rfl

end CVLab

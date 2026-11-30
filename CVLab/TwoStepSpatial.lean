import CVLab.SpatialTemporal
import CVLab.SpatialEndpointRecognizer
import CVLab.NumericChainStencil

namespace CVLab

open BoundaryMachine

abbrev TwoStepPort := Fin 144

def firstWest (port : TwoStepPort) : Fin 6 := ⟨port.val / 24, by have := port.isLt; omega⟩
def secondEast (port : TwoStepPort) : Fin 4 := ⟨port.val / 6 % 4, Nat.mod_lt _ (by decide)⟩
def secondWest (port : TwoStepPort) : Fin 6 := ⟨port.val % 6, Nat.mod_lt _ (by decide)⟩

def twoStepPort (first : Fin 6) (east : Fin 4) (west : Fin 6) : TwoStepPort :=
  ⟨24 * first.val + 6 * east.val + west.val, by
    have := first.isLt; have := east.isLt; have := west.isLt; omega⟩

theorem twoStepPort_roundtrip (port : TwoStepPort) :
    twoStepPort (firstWest port) (secondEast port) (secondWest port) = port :=
  (by decide +kernel : ∀ p : TwoStepPort, twoStepPort (firstWest p) (secondEast p) (secondWest p) = p) port

theorem twoStepPort_components (first : Fin 6) (east : Fin 4) (west : Fin 6) :
    firstWest (twoStepPort first east west) = first ∧
      secondEast (twoStepPort first east west) = east ∧ secondWest (twoStepPort first east west) = west :=
  (by decide +kernel : ∀ a : Fin 6, ∀ b : Fin 4, ∀ c : Fin 6,
    firstWest (twoStepPort a b c) = a ∧ secondEast (twoStepPort a b c) = b ∧ secondWest (twoStepPort a b c) = c)
    first east west

def twoStepHistory (port : TwoStepPort) : SpatialSeamHistory 2 :=
  Fin.cases (0, firstWest port) (fun _ => (secondEast port, secondWest port))

private theorem two_times (t : Fin 2) : t = 0 ∨ t = 1 :=
  (by decide +kernel : ∀ t : Fin 2, t = 0 ∨ t = 1) t

def twoStepLeftBoundary (port : TwoStepPort) : Bool := secondEast port == 0
def twoStepRightBoundary (port : TwoStepPort) : Bool := (firstWest port == 0) && (secondWest port == 0)

theorem twoStepLeftBoundary_exact (port : TwoStepPort) :
    twoStepLeftBoundary port = true ↔ ∀ t, (twoStepHistory port t).1 = 0 := by
  simp only [twoStepLeftBoundary, beq_iff_eq]
  constructor
  · intro eq t
    rcases two_times t with rfl | rfl
    · rfl
    · exact eq
  · intro each
    exact each 1

theorem twoStepRightBoundary_exact (port : TwoStepPort) :
    twoStepRightBoundary port = true ↔ ∀ t, (twoStepHistory port t).2 = 0 := by
  simp only [twoStepRightBoundary, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨first, last⟩ t
    rcases two_times t with rfl | rfl
    · exact first
    · exact last
  · intro each
    exact ⟨each 0, each 1⟩

private theorem twoStepHistory_covers (h : SpatialSeamHistory 2) (silent : (h 0).1 = 0) :
    twoStepHistory (twoStepPort (h 0).2 (h 1).1 (h 1).2) = h := by
  obtain ⟨first, east, west⟩ := twoStepPort_components (h 0).2 (h 1).1 (h 1).2
  funext t
  rcases two_times t with rfl | rfl
  · exact Prod.ext silent.symm first
  · exact Prod.ext east west

private theorem initialEastZero {copies : Nat} (states : Fin copies → Fin 512)
    (seeded : ∀ i, states i ∈ fourSlotSeeds) (port : Fin (copies + 1)) :
    (spatialSeamAt states port).1 = 0 := by
  unfold spatialSeamAt
  split
  · exact fourSlotSeeds_silent _ (seeded _)
  · rfl

def TwoStepPlanarRight (rule : Rule) (word : List (Fin 128)) : Prop :=
  PlanarEndpointAt (steps := 2) rule (fun _ s => s ∈ fourSlotSeeds) (fun _ _ _ => True)
    (fun i : Fin word.reverse.length => word.reverse[i.val])

theorem twoStepPlanar_ports (rule : Rule) {n : Nat} (snapshot : Fin n → Fin 128) :
    PlanarEndpointAt (steps := 2) rule (fun _ s => s ∈ fourSlotSeeds) (fun _ _ _ => True) snapshot ↔
      ∃ ports : Fin (n + 1) → TwoStepPort,
        twoStepLeftBoundary (ports 0) = true ∧ twoStepRightBoundary (ports (Fin.last n)) = true ∧
        ∀ i, SpatialTileEndpoint rule (· ∈ fourSlotSeeds) (fun _ _ => True)
          (twoStepHistory (ports i.castSucc)) (twoStepHistory (ports i.succ)) (snapshot i) := by
  have restrict : ∀ states : Fin 3 → Fin n → Fin 512, (∀ i, states 0 i ∈ fourSlotSeeds) →
      ∀ i, (spatialSeamAt (states 0) i).1 = 0 := fun states seeded i => initialEastZero (states 0) seeded i
  rw [planarEndpointAt_iff_restrictedPorts (steps := 2) rule (fun _ s => s ∈ fourSlotSeeds)
    (fun _ port => (port 0).1 = 0) restrict (fun _ _ _ => True) snapshot]
  constructor
  · rintro ⟨histories, silent, outside, each⟩
    let ports (i : Fin (n + 1)) := twoStepPort (histories i 0).2 (histories i 1).1 (histories i 1).2
    have same (i : Fin (n + 1)) : twoStepHistory (ports i) = histories i :=
      twoStepHistory_covers _ (silent i)
    refine ⟨ports, (twoStepLeftBoundary_exact _).mpr (fun t => ?_),
      (twoStepRightBoundary_exact _).mpr (fun t => ?_), fun i => ?_⟩
    · rw [same]; exact (outside t).1
    · rw [same]; exact (outside t).2
    · rw [same, same]; exact each i
  · rintro ⟨ports, left, right, each⟩
    exact ⟨twoStepHistory ∘ ports, fun _ => rfl, fun t =>
      ⟨(twoStepLeftBoundary_exact _).mp left t, (twoStepRightBoundary_exact _).mp right t⟩, each⟩

def fastChainAdvance (rule : Rule) (drive : Fin 2) (west : Fin 4) (east : Fin 6) (state : Fin 512) : Fin 512 :=
  numericChainAdvance rule drive west (chainEastRepresentative east) state

theorem fastChainAdvance_exact (rule : Rule) (drive : Fin 2) (west : Fin 4) (east : Fin 6) (state : Fin 512) :
    fastChainAdvance rule drive west east state = chainAdvance rule drive west east state :=
  numericChainAdvance_exact rule drive west _ state

abbrev MiddleSample := Fin 512 × Fin 6
abbrev TwoStepSample := Fin 128 × TwoStepPort

private def fastEast (state : Fin 512) : Fin 4 :=
  ⟨bit (state.val.testBit 8) + 2 * bit (state.val.testBit 6),
    by have checked : ∀ a b : Bool, bit a + 2 * bit b < 4 := by decide
       exact checked _ _⟩

private def fastWest (state : Fin 512) : Fin 6 :=
  chainEastCounts ⟨state.val % 8, Nat.mod_lt _ (by decide)⟩

private theorem fastEast_exact (state : Fin 512) : fastEast state = chainToEast state :=
  (by decide +kernel : ∀ s : Fin 512, fastEast s = chainToEast s) state

private theorem fastWest_exact (state : Fin 512) : fastWest state = seedWestMessage state :=
  (by decide +kernel : ∀ s : Fin 512, fastWest s = seedWestMessage s) state

@[nospecialize] def middleSamples (rule : Rule) (input : Fin 6) : List MiddleSample :=
  spatialDistinct (fourSlotSeeds.flatMap fun seed => (List.finRange 2).map fun drive =>
    (fastChainAdvance rule drive 0 input seed, fastWest seed))

theorem middleSamples_exact (rule : Rule) (input : Fin 6) (row : MiddleSample) :
    row ∈ middleSamples rule input ↔ ∃ seed ∈ fourSlotSeeds, ∃ drive,
      row = (fastChainAdvance rule drive 0 input seed, seedWestMessage seed) := by
  simp only [middleSamples, mem_spatialDistinct, List.mem_flatMap, List.mem_map, mem_finRange, true_and, eq_comm,
    fastWest_exact]

@[nospecialize] def finishSamplesWith (read : Fin 512 → Fin 4 → Fin 6 → Fin 2 → Fin 128)
    (middle : List MiddleSample) (right : TwoStepPort) : List TwoStepSample :=
  middle.flatMap fun (mid, first) =>
    if fastEast mid = secondEast right then
      (List.finRange 4).flatMap fun west => (List.finRange 2).map fun drive =>
        (read mid west (secondWest right) drive,
          twoStepPort first west (fastWest mid))
    else []

def finishRead (rule : Rule) (mid : Fin 512) (west : Fin 4) (east : Fin 6) (drive : Fin 2) : Fin 128 :=
  tileSnapshot (fastChainAdvance rule drive west east mid)

def finishSamples (rule : Rule) (middle : List MiddleSample) (right : TwoStepPort) : List TwoStepSample :=
  finishSamplesWith (finishRead rule) middle right

theorem finishSamples_agree (rule : Rule) (read : Fin 512 → Fin 4 → Fin 6 → Fin 2 → Fin 128)
    (middle : List MiddleSample) (right : TwoStepPort)
    (checked : ∀ row ∈ middle, ∀ west east drive, read row.1 west east drive = finishRead rule row.1 west east drive) :
    finishSamplesWith read middle right = finishSamples rule middle right := by
  unfold finishSamples finishSamplesWith
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨mid, first⟩ given
  by_cases sends : fastEast mid = secondEast right
  · simp only [if_pos sends]
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro west _
    apply List.map_congr_left
    intro drive _
    rw [checked (mid,first) given]
  · simp [sends]

def twoStepSamples (rule : Rule) (right : TwoStepPort) : List TwoStepSample :=
  finishSamples rule (middleSamples rule (firstWest right)) right

private theorem finishSamples_exact (rule : Rule) (middle : List MiddleSample) (right : TwoStepPort) (sample : TwoStepSample) :
    sample ∈ finishSamples rule middle right ↔
      ∃ row ∈ middle, chainToEast row.1 = secondEast right ∧ ∃ west drive,
        sample = (tileSnapshot (fastChainAdvance rule drive west (secondWest right) row.1),
          twoStepPort row.2 west (seedWestMessage row.1)) := by
  simp only [finishSamples, finishSamplesWith, finishRead, List.mem_flatMap]
  constructor
  · rintro ⟨⟨mid, first⟩, given, produced⟩
    by_cases ready : chainToEast mid = secondEast right
    · simp only [fastEast_exact, fastWest_exact, ready, if_true, List.mem_flatMap, List.mem_map, mem_finRange,
        true_and] at produced
      obtain ⟨west, drive, eq⟩ := produced
      exact ⟨(mid,first), given, ready, west, drive, eq.symm⟩
    · simp [fastEast_exact, ready] at produced
  · rintro ⟨⟨mid, first⟩, given, ready, west, drive, rfl⟩
    refine ⟨(mid,first), given, ?_⟩
    change _ ∈ (if fastEast mid = secondEast right then _ else [])
    rw [fastEast_exact, if_pos ready]
    simp only [fastWest_exact]
    exact List.mem_flatMap.mpr ⟨west, mem_finRange _, List.mem_map.mpr ⟨drive, mem_finRange _, rfl⟩⟩

private theorem tileRead_as_mask (rule : Rule) (state : Fin 512) : (fourSlotSource rule).emit state = tileSnapshot state :=
  (by decide +kernel : ∀ s : Fin 512, (fourSlotSource life).emit s = tileSnapshot s) state

/-- Reduced two-step samples encode exactly the physically valid tuples of boundary histories and final snapshot. -/
theorem twoStepSamples_exact (rule : Rule) (left right : TwoStepPort) (label : Fin 128) :
    (label,left) ∈ twoStepSamples rule right ↔
      SpatialTileEndpoint rule (· ∈ fourSlotSeeds) (fun _ _ => True)
        (twoStepHistory left) (twoStepHistory right) label := by
  rw [twoStepSamples, finishSamples_exact]
  constructor
  · rintro ⟨⟨mid, first⟩, existsMid, sentEast, west, drive, equal⟩
    obtain ⟨seed, seeded, firstDrive, middleEq⟩ := (middleSamples_exact rule _ _).mp existsMid
    have initialMid : fastChainAdvance rule firstDrive 0 (firstWest right) seed = mid := (congrArg Prod.fst middleEq).symm
    have initialWest : first = seedWestMessage seed := congrArg Prod.snd middleEq
    have finalRead : label = tileSnapshot (fastChainAdvance rule drive west (secondWest right) mid) := congrArg Prod.fst equal
    have port : left = twoStepPort first west (seedWestMessage mid) := congrArg Prod.snd equal
    have parts : firstWest left = first ∧ secondEast left = west ∧ secondWest left = seedWestMessage mid := by
      rw [port]; exact twoStepPort_components _ _ _
    let finish := fastChainAdvance rule drive west (secondWest right) mid
    let states : Fin 3 → Fin 512 := Fin.cases seed (Fin.cases mid (fun _ => finish))
    let commands : Fin 2 → Fin 2 := Fin.cases firstDrive (fun _ => drive)
    refine ⟨states, seeded, ?_, commands, fun t => ?_⟩
    · change (fourSlotSource rule).emit finish = label
      rw [tileRead_as_mask]; exact finalRead.symm
    · rcases two_times t with rfl | rfl
      · change True ∧ chainAdvance rule firstDrive 0 (firstWest right) seed = mid ∧
          (0 : Fin 4) = chainToEast seed ∧ firstWest left = seedWestMessage seed
        exact ⟨trivial, (fastChainAdvance_exact _ _ _ _ _).symm.trans initialMid,
          (fourSlotSeeds_silent seed seeded).symm, parts.1.trans initialWest⟩
      · change True ∧ chainAdvance rule drive (secondEast left) (secondWest right) mid = finish ∧
          secondEast right = chainToEast mid ∧ secondWest left = seedWestMessage mid
        rw [parts.2.1]
        exact ⟨trivial, (fastChainAdvance_exact _ _ _ _ _).symm, sentEast.symm, parts.2.2⟩
  · rintro ⟨states, seeded, finalRead, commands, transitions⟩
    obtain ⟨_, step0, _, sendWest0⟩ := transitions 0
    obtain ⟨_, step1, sendEast1, sendWest1⟩ := transitions 1
    let mid := states 1
    change chainAdvance rule (commands 0) 0 (firstWest right) (states 0) = mid at step0
    change firstWest left = seedWestMessage (states 0) at sendWest0
    change chainAdvance rule (commands 1) (secondEast left) (secondWest right) mid = states 2 at step1
    change secondEast right = chainToEast mid at sendEast1
    change secondWest left = seedWestMessage mid at sendWest1
    change (fourSlotSource rule).emit (states 2) = label at finalRead
    rw [← fastChainAdvance_exact] at step0 step1
    refine ⟨(mid, firstWest left), (middleSamples_exact rule _ _).mpr
      ⟨states 0, seeded, commands 0, Prod.ext step0.symm sendWest0⟩, sendEast1.symm, secondEast left, commands 1, ?_⟩
    apply Prod.ext
    · rw [step1, ← tileRead_as_mask rule]; exact finalRead.symm
    · rw [← sendWest1, twoStepPort_roundtrip]

end CVLab

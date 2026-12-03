import CVLab.IndependentChainBudgetAllocation

namespace CVLab.IndependentChainConditionalBudget

open HighLifeRowBlocks.Clause
open IndependentGliderQueries (Thresholds)
open DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

variable {m : Nat} {widths : Fin m → Nat}

/-- The completed first batch stores just the two endpoints per lane. -/
structure FirstAnswers (widths : Fin m → Nat) where
  spans : Vector (Nat × Nat) m
  upper : ∀ i, (spans.get i).2 ≤ widths i

def readFirst (outer : List (Port widths)) (sample : Port widths → Bool) : FirstAnswers widths :=
  let query := fun i => Chain.markerBoundsIn (laneSlots outer i) (fun slot => sample ⟨i,slot⟩) (0,widths i)
  ⟨Vector.ofFn query, fun i => by
    rw [show (Vector.ofFn query).get i = query i from Vector.getElem_ofFn i.isLt]
    exact Chain.markerBoundsIn_upper ..⟩

theorem readFirst_exact (outer : List (Port widths)) (t : Thresholds widths) (sample : Port widths → Bool)
    (agrees : ∀ p ∈ outer, sample p = read t p) (i : Fin m) :
    (readFirst outer sample).spans.get i = span outer t i := by
  let run (lane : Fin m) := Chain.markerBoundsIn (laneSlots outer lane) (fun slot => sample ⟨lane,slot⟩) (0,widths lane)
  change (Vector.ofFn run).get i = span outer t i
  rw [show (Vector.ofFn run).get i = run i from Vector.getElem_ofFn i.isLt]
  exact Chain.markerBoundsIn_congr _ _ _ _ (fun slot used => agrees ⟨i,slot⟩ ((mem_laneSlots ..).mp used))

def FirstAnswers.keysOn (answers : FirstAnswers widths) (i : Fin m) : List (Fin (widths i)) :=
  let span := answers.spans.get i
  Chain.intervalKey span.1 span.2 (answers.upper i)

def FirstAnswers.key (answers : FirstAnswers widths) : List (Port widths) :=
  joinSlots answers.keysOn

theorem FirstAnswers.key_length (answers : FirstAnswers widths) :
    answers.key.length = total fun i => (answers.spans.get i).2 - (answers.spans.get i).1 := by
  simp [key,joinSlots_length,keysOn,Chain.intervalKey]

/-- All coordinates in the second batch are chosen before any second answer is consumed. -/
def FirstAnswers.readSecond (answers : FirstAnswers widths) (sample : Port widths → Bool) : Vector Nat m :=
  Vector.ofFn fun i =>
    (Chain.markerBoundsIn (answers.keysOn i) (fun slot => sample ⟨i,slot⟩) (answers.spans.get i)).1

theorem FirstAnswers.readSecond_exact (answers : FirstAnswers widths) (t : Thresholds widths)
    (sample : Port widths → Bool)
    (inside : ∀ i, (answers.spans.get i).1 ≤ (t i).val ∧ (t i).val ≤ (answers.spans.get i).2)
    (agrees : ∀ i slot, slot ∈ answers.keysOn i → sample ⟨i,slot⟩ = read t ⟨i,slot⟩) (i : Fin m) :
    (answers.readSecond sample).get i = (t i).val := by
  let old := answers.spans.get i
  let key := answers.keysOn i
  let result := Chain.markerBoundsIn key (Chain.bits (t i)) old
  have exactBounds (w : Fin (widths i+1)) :
      result.1 ≤ w.val ∧ w.val ≤ result.2 ↔
        (old.1 ≤ w.val ∧ w.val ≤ old.2) ∧ ∀ j ∈ key, Chain.bits w j = Chain.bits (t i) j :=
    Chain.markerBoundsIn_exact key (t i) w old
  have present := (exactBounds (t i)).mpr ⟨inside i,fun _ _ => rfl⟩
  have cap := (t i).isLt
  let low : Fin (widths i+1) := ⟨result.1, by omega⟩
  have lowFits := (exactBounds low).mp ⟨Nat.le_refl _,Nat.le_trans present.1 present.2⟩
  have same := (Chain.interval_markers old.1 old.2 key).mpr
    (fun slot lo hi => (Chain.mem_intervalKey old.1 old.2 (answers.upper i) slot).mpr ⟨lo,hi⟩) low (t i)
    lowFits.1.1 lowFits.1.2 (inside i).1 (inside i).2 lowFits.2
  have readLower : (answers.readSecond sample).get i =
      (Chain.markerBoundsIn key (fun slot => sample ⟨i,slot⟩) old).1 := Vector.getElem_ofFn i.isLt
  rw [readLower,Chain.markerBoundsIn_congr key _ (Chain.bits (t i)) old (agrees i)]
  exact congrArg Fin.val same

/-- Recover thresholds from a read-only sampler. Intermediate storage has one pair of endpoints per lane. -/
def recover (outer : List (Port widths)) (sample : Port widths → Bool) : Vector Nat m :=
  (readFirst outer sample).readSecond sample

theorem recover_exact (outer : List (Port widths)) (t : Thresholds widths) (sample : Port widths → Bool)
    (agrees : ∀ p, sample p = read t p) (i : Fin m) :
    (recover outer sample).get i = (t i).val := by
  apply FirstAnswers.readSecond_exact (readFirst outer sample) t sample _ _ i
  · intro lane
    rw [readFirst_exact outer t sample (fun p _ => agrees p)]
    exact (fiber_exact outer t t).mp rfl lane
  · intro lane slot _
    exact agrees ⟨lane,slot⟩

theorem allocated_reads (widths : Fin m → Nat) (first : Nat) (t : Thresholds widths) (sample : Port widths → Bool) :
    let allocation := allocate widths first
    let outer := balancedKey widths allocation.counts
    (∀ p ∈ outer, sample p = read t p) →
      outer.length ≤ first ∧ (readFirst outer sample).key.length ≤ allocation.cost := by
  intro allocation outer agrees
  obtain ⟨firstBound,secondBound⟩ := balancedKey_cost widths allocation.counts t
  refine ⟨Nat.le_trans firstBound (allocate_exact widths first).1, ?_⟩
  rw [FirstAnswers.key_length,allocation.cost_eq]
  exact Nat.le_trans (total_mono _ _ fun i => by rw [readFirst_exact outer t sample agrees]; exact Nat.le_refl _) secondBound

def markAt (time : Nat) (config : Config) (port : Port widths) : Bool :=
  config (Glider.marker time port.1.val port.2.val)

theorem recover_evolution (rule : Rule) (supported : rule = life ∨ rule = highLife) (time : Nat)
    (outer : List (Port widths)) (t : Thresholds widths) (i : Fin m) :
    (recover outer (markAt time (evolve rule time ((IndependentGliderQueries.grid widths t).decode 0)))).get i =
      (t i).val := by
  apply recover_exact outer t _ _ i
  intro port
  rw [markAt,← IndependentGliderQueries.read_exact rule supported]
  exact IndependentGliderQueries.marker_read widths t time port.1 port.2

end CVLab.IndependentChainConditionalBudget

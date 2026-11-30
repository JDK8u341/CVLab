import CVLab.ChainPadding
import CVLab.TwoAdjacentTiles
import CVLab.FourSlotStencil
import CVLab.SlotInteraction

namespace CVLab

open BoundaryMachine

private def threeValues {α : Type} (a b c : α) (i : Fin 3) : α :=
  if i.val = 0 then a else if i.val = 1 then b else c

def threeTileOneStep (rule : Rule) (snapshot : Fin 3 → Fin 128) : Prop :=
  ∃ seed : Fin 3 → Fin 512, (∀ i, seed i ∈ fourSlotSeeds) ∧
    ∃ drive : Fin 8, (packedFourSlotChain rule 3).emit ((packedFourSlotChain rule 3).advance drive seed) = snapshot

def threeTileStart (rule : Rule) (snapshot : Fin 3 → Fin 128) : Prop :=
  ∃ seed : Fin 3 → Fin 512, (∀ i, seed i ∈ fourSlotSeeds) ∧ (packedFourSlotChain rule 3).emit seed = snapshot

private theorem emit_tile (rule : Rule) (states : Fin 3 → Fin 512) (i : Fin 3) :
    (packedFourSlotChain rule 3).emit states i = tileSnapshot (states i) := by
  change (placedFourSlotMachine 3 3 rule).emit states i = _
  rw [placedFourSlot_chain_emit]
  exact (by decide +kernel : ∀ s : Fin 512, (fourSlotSource life).emit s = tileSnapshot s) (states i)

/-- At time zero the pairwise projections suffice, since the public seed relation factors across tiles. -/
theorem threeTileStart_of_pairwise (rule : Rule) (snapshot : Fin 3 → Fin 128)
    (pairwise : ∀ omitted : Fin 3, ∃ report, threeTileStart rule report ∧
      ∀ i : Fin 3, i ≠ omitted → report i = snapshot i) :
    threeTileStart rule snapshot := by
  have localStart (i : Fin 3) : ∃ seed ∈ fourSlotSeeds, tileSnapshot seed = snapshot i := by
    let omitted : Fin 3 := if i = 0 then 1 else 0
    have different : i ≠ omitted := by
      by_cases first : i = 0 <;> simp [omitted, first]
    obtain ⟨report, ⟨seeds, allowed, reads⟩, same⟩ := pairwise omitted
    refine ⟨seeds i, allowed i, ?_⟩
    rw [← emit_tile rule seeds, reads, same i different]
  let seeds i := Classical.choose (localStart i)
  refine ⟨seeds, fun i => (Classical.choose_spec (localStart i)).1, ?_⟩
  funext i
  rw [emit_tile]
  exact (Classical.choose_spec (localStart i)).2

private theorem three_advance (rule : Rule) (seed : Fin 3 → Fin 512) (drive : Fin 8) :
    let after := (packedFourSlotChain rule 3).advance drive seed
    after 0 = chainStencilAdvance rule (unpackChainDrive (n := 3) drive 0) 0 (chainRawToWest (seed 1)) (seed 0) ∧
    after 1 = chainStencilAdvance rule (unpackChainDrive (n := 3) drive 1) (chainToEast (seed 0)) (chainRawToWest (seed 2)) (seed 1) ∧
    after 2 = chainStencilAdvance rule (unpackChainDrive (n := 3) drive 2) (chainToEast (seed 1)) 0 (seed 2) := by
  change (placedFourSlotMachine 3 3 rule).advance (unpackChainDrive (n := 3) drive) seed 0 = _ ∧
    (placedFourSlotMachine 3 3 rule).advance (unpackChainDrive (n := 3) drive) seed 1 = _ ∧
    (placedFourSlotMachine 3 3 rule).advance (unpackChainDrive (n := 3) drive) seed 2 = _
  simp only [placedFourSlot_raw_advance, chainStencilAdvance_correct]
  exact ⟨rfl,rfl,rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem reject_by_cut (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    (fourSlotSeeds.all fun state => decide (∀ drive : Fin 2, ∀ east : Fin 8,
      tileSnapshot (chainStencilAdvance rule drive 0 east state) = 6 → chainToEast state = 0 ∧ east ≠ 6)) = true ∧
    (fourSlotSeeds.all fun state => decide (∀ drive : Fin 2, ∀ west : Fin 4,
      tileSnapshot (chainStencilAdvance rule drive west 0 state) = 6 →
        chainRawToWest state = 1 ∨ chainRawToWest state = 2 ∨ chainRawToWest state = 3)) = true ∧
    (fourSlotSeeds.all fun state => decide (∀ drive : Fin 2, ∀ east : Fin 3,
      tileSnapshot (chainStencilAdvance rule drive 0 ⟨east.val + 1, by have := east.isLt; omega⟩ state) = 13 → chainRawToWest state = 6)) = true := by
  rcases supported with rfl | rfl <;> decide +kernel

def hiddenSeamTripleTarget : Fin 3 → Fin 128 := threeValues 6 13 6

theorem hiddenSeamTriple_rejected (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ¬ threeTileOneStep rule hiddenSeamTripleTarget := by
  rintro ⟨seed, seeds, drive, transcript⟩
  obtain ⟨first, centre, last⟩ := three_advance rule seed drive
  obtain ⟨leftChecks, rightChecks, centreChecks⟩ := reject_by_cut rule supported
  have labels (i : Fin 3) := congrFun transcript i
  simp only [emit_tile] at labels
  have left : chainToEast (seed 0) = 0 ∧ chainRawToWest (seed 1) ≠ 6 :=
    (of_decide_eq_true (List.all_eq_true.mp leftChecks (seed 0) (seeds 0)))
      (unpackChainDrive (n := 3) drive 0) (chainRawToWest (seed 1)) (first ▸ labels 0)
  have right : chainRawToWest (seed 2) = 1 ∨ chainRawToWest (seed 2) = 2 ∨ chainRawToWest (seed 2) = 3 :=
    (of_decide_eq_true (List.all_eq_true.mp rightChecks (seed 2) (seeds 2)))
      (unpackChainDrive (n := 3) drive 2) (chainToEast (seed 1)) (last ▸ labels 2)
  have centreReject := (of_decide_eq_true (List.all_eq_true.mp centreChecks (seed 1) (seeds 1)))
    (unpackChainDrive (n := 3) drive 1)
  have got : tileSnapshot (chainStencilAdvance rule (unpackChainDrive (n := 3) drive 1) 0
      (chainRawToWest (seed 2)) (seed 1)) = 13 := by
    simpa only [centre, left.1] using labels 1
  apply left.2
  rcases right with one | two | three
  · rw [one] at got
    exact centreReject 0 got
  · rw [two] at got
    exact centreReject 1 got
  · rw [three] at got
    exact centreReject 2 got

def hiddenSeamCube (flags : Fin 3 → Bool) (i : Fin 3) : Fin 128 :=
  if flags i then hiddenSeamTripleTarget i else 0

private def cubeSeed (a b c : Bool) : Fin 3 → Fin 512 :=
  threeValues (if a then 11 else 0) (if b then if a then 50 else 22 else 0)
    (if c then if b then 25 else 11 else 0)

set_option maxRecDepth 12000 in
private theorem cubeCorners_checked (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ∀ a b c : Bool, Bool.not (a && b && c) = true → ∀ i : Fin 3,
      cubeSeed a b c i ∈ fourSlotSeeds ∧
      (packedFourSlotChain rule 3).emit ((packedFourSlotChain rule 3).advance 0 (cubeSeed a b c)) i =
        hiddenSeamCube (threeValues a b c) i := by
  rcases supported with rfl | rfl <;> decide +kernel

private def cubeLaw (flags : Fin 3 → Bool) : Bool := !(flags 0 && flags 1 && flags 2)

/-- On a two-choice cube of public snapshots, only the all-nonzero corner is forbidden. -/
theorem hiddenSeamCube_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) (flags : Fin 3 → Bool) :
    threeTileOneStep rule (hiddenSeamCube flags) ↔ cubeLaw flags = true := by
  have coordinates (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
    (by decide +kernel : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
  constructor
  · intro legal
    cases law : cubeLaw flags with
    | true => rfl
    | false =>
      have full : flags 0 = true ∧ flags 1 = true ∧ flags 2 = true := by
        simpa only [cubeLaw, Bool.not_eq_false', Bool.and_eq_true, and_assoc] using law
      have same : hiddenSeamCube flags = hiddenSeamTripleTarget := by
        funext i
        rcases coordinates i with rfl | rfl | rfl <;> simp only [hiddenSeamCube, full.1, full.2.1, full.2.2, if_true]
      exact False.elim (hiddenSeamTriple_rejected rule supported (same ▸ legal))
  · intro law
    have recalled : threeValues (flags 0) (flags 1) (flags 2) = flags := by
      funext i
      rcases coordinates i with rfl | rfl | rfl <;> rfl
    have check := cubeCorners_checked rule supported (flags 0) (flags 1) (flags 2) law
    exact ⟨cubeSeed (flags 0) (flags 1) (flags 2), fun i => (check i).1, 0,
      funext (fun i => by simpa only [recalled] using (check i).2)⟩

/-- Forgetting any one tile separately permits the target, although the whole one-step snapshot is impossible. -/
theorem hiddenSeamTriple_pairwise_insufficient (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ¬ threeTileOneStep rule hiddenSeamTripleTarget ∧
      ∀ omitted : Fin 3, ∃ snapshot, threeTileOneStep rule snapshot ∧
        ∀ i : Fin 3, i ≠ omitted → snapshot i = hiddenSeamTripleTarget i := by
  refine ⟨hiddenSeamTriple_rejected rule supported, fun omitted =>
    ⟨hiddenSeamCube (fun i => decide (i ≠ omitted)), (hiddenSeamCube_exact rule supported _).mpr ?_, ?_⟩⟩
  · exact (by decide +kernel : ∀ i : Fin 3, cubeLaw (fun j => decide (j ≠ i)) = true) omitted
  · intro i distinct
    simp [hiddenSeamCube, distinct]

private def cubeDifferences : List (SlotChange (fun _ : Fin 3 => Bool)) :=
  [⟨0,false,true⟩, ⟨1,false,true⟩, ⟨2,false,true⟩]

/-- A hidden seam creates an exact third-order constraint even for one update
from product seeds. Each lower-order summand may be any function of its slots. -/
theorem hiddenSeamTriple_not_pairwise_linear (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (reads : Observation (Fin 3 → Fin 128))
    (exactRead : ∀ snapshot, reads snapshot = true ↔ threeTileOneStep rule snapshot) :
    ¬ SlotDegree 2 reads := by
  intro degreeTwo
  have degreeCube : SlotDegree 2 cubeLaw := by
    have encoded := slotDegree_pullback (fun i (flag : Bool) => if flag then hiddenSeamTripleTarget i else 0) degreeTwo
    have readsCube : (fun flags => reads (hiddenSeamCube flags)) = cubeLaw := by
      funext flags
      exact Bool.eq_iff_iff.mpr ((exactRead _).trans (hiddenSeamCube_exact rule supported flags))
    exact readsCube ▸ encoded
  have annihilates := slotDegree_annihilated degreeCube cubeDifferences (by decide +kernel) (by decide +kernel)
  have zero := congrFun annihilates (fun _ => false)
  have one : slotDifferences cubeDifferences cubeLaw (fun _ => false) = true := by decide +kernel
  rw [one] at zero
  contradiction

end CVLab

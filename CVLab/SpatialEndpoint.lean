import CVLab.FourSlotStencil
import CVLab.PackedWireLanguage
import CVLab.TwoAdjacentTiles

namespace CVLab

open BoundaryMachine

@[nospecialize] def spatialDistinct {α : Type} [BEq α] (states : List α) : List α :=
  states.foldr (fun state visited => visited.insert state) []

theorem mem_spatialDistinct {α : Type} [BEq α] [LawfulBEq α] (states : List α) (query : α) :
    query ∈ spatialDistinct states ↔ query ∈ states := by
  induction states with
  | nil => rfl
  | cons first rest ih =>
    change query ∈ (spatialDistinct rest).insert first ↔ query ∈ first :: rest
    simp only [List.mem_insert_iff, List.mem_cons, ih]

def seedWestMessage (state : Fin 512) : Fin 6 :=
  chainEastCounts (chainRawToWest state)

/-- Public readout of one update when the west neighbour sends zero. -/
def spatialLocalRead (rule : Rule) (seed : Fin 512) (drive : Fin 2) (incoming : Fin 6) : Fin 128 :=
  tileSnapshot (chainStencilAdvance rule drive 0 (chainEastRepresentative incoming) seed)

abbrev SpatialSample := Fin 128 × Fin 6

@[nospecialize] def spatialSamples (rule : Rule) (seeds : List (Fin 512)) (incoming : Fin 6) : List SpatialSample :=
  seeds.flatMap fun seed => (List.finRange 2).map fun drive =>
    (spatialLocalRead rule seed drive incoming, seedWestMessage seed)

def selectSpatialSamples (samples : List SpatialSample) (label : Fin 128) : List (Fin 6) :=
  samples.filterMap fun row => if row.1 = label then some row.2 else none

def spatialLocalOutputs (rule : Rule) (seeds : List (Fin 512)) (label : Fin 128)
    (incoming : Fin 6) : List (Fin 6) :=
  selectSpatialSamples (spatialSamples rule seeds incoming) label

theorem mem_spatialLocalOutputs (rule : Rule) (seeds : List (Fin 512)) (label : Fin 128) (incoming outgoing : Fin 6) :
    outgoing ∈ spatialLocalOutputs rule seeds label incoming ↔
      ∃ seed ∈ seeds, ∃ drive, spatialLocalRead rule seed drive incoming = label ∧ seedWestMessage seed = outgoing := by
  simp only [spatialLocalOutputs, selectSpatialSamples, spatialSamples, List.mem_filterMap, List.mem_flatMap,
    List.mem_map, mem_finRange, true_and]
  constructor
  · rintro ⟨row, ⟨seed, member, drive, rfl⟩, picked⟩
    by_cases wanted : spatialLocalRead rule seed drive incoming = label
    · exact ⟨seed, member, drive, wanted, by simpa [wanted] using picked⟩
    · simp [wanted] at picked
  · rintro ⟨seed, member, drive, reports, sends⟩
    exact ⟨_, ⟨seed, member, drive, rfl⟩, by simp [reports, sends]⟩

def spatialLocalRow (rule : Rule) (seeds : List (Fin 512)) (label : Fin 128) (incoming : Fin 6) : Nat :=
  packStateSet (spatialLocalOutputs rule seeds label incoming)

/-- Apply a row of right-to-left transitions to a six-bit set of incoming messages. -/
def transferMask (row : Fin 6 → Nat) (pool : Nat) : Nat :=
  (List.finRange 6).foldr (fun incoming out =>
    if pool.testBit incoming.val then row incoming ||| out else out) 0

theorem transferMask_member (row : Fin 6 → Nat) (pool : Nat) (outgoing : Nat) :
    (transferMask row pool).testBit outgoing = true ↔
      ∃ incoming : Fin 6, pool.testBit incoming.val = true ∧ (row incoming).testBit outgoing = true := by
  have search (indices : List (Fin 6)) :
      (indices.foldr (fun incoming out => if pool.testBit incoming.val then row incoming ||| out else out) 0).testBit outgoing =
        true ↔ ∃ i ∈ indices, pool.testBit i.val = true ∧ (row i).testBit outgoing = true := by
    induction indices with
    | nil => simp
    | cons head rest ih =>
      by_cases member : pool.testBit head.val = true
      · simp only [List.foldr_cons, if_pos member, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
        constructor
        · rintro (here | ⟨i, inRest, checked⟩)
          · exact ⟨head, Or.inl rfl, member, here⟩
          · exact ⟨i, Or.inr inRest, checked⟩
        · rintro ⟨i, rfl | inRest, checked⟩
          · exact Or.inl checked.2
          · exact Or.inr ⟨i, inRest, checked⟩
      · simp only [List.foldr_cons, if_neg member, ih, List.mem_cons]
        constructor
        · rintro ⟨i, inRest, checked⟩
          exact ⟨i, Or.inr inRest, checked⟩
        · rintro ⟨i, rfl | inRest, checked⟩
          · exact (member checked.1).elim
          · exact ⟨i, inRest, checked⟩
  simpa only [transferMask, mem_finRange, true_and] using search (List.finRange 6)

def spatialAdvanceMask (rule : Rule) (seeds : List (Fin 512)) (label : Fin 128) (pool : Nat) : Nat :=
  transferMask (spatialLocalRow rule seeds label) pool

def spatialEndMask (rule : Rule) (seeds : List (Fin 512)) (incoming : Fin 6) (word : List (Fin 128)) : Nat :=
  word.foldr (spatialAdvanceMask rule seeds) (2 ^ incoming.val)

theorem spatialAdvanceMask_member (rule : Rule) (seeds : List (Fin 512)) (label : Fin 128) (pool : Nat)
    (outgoing : Fin 6) :
    (spatialAdvanceMask rule seeds label pool).testBit outgoing.val = true ↔
      ∃ incoming : Fin 6, pool.testBit incoming.val = true ∧
        ∃ seed ∈ seeds, ∃ drive, spatialLocalRead rule seed drive incoming = label ∧ seedWestMessage seed = outgoing := by
  rw [spatialAdvanceMask, transferMask_member]
  refine exists_congr fun incoming => and_congr_right fun _ => ?_
  rw [spatialLocalRow, packStateSet_bit, ← mem_spatialLocalOutputs]
  exact ⟨fun ⟨msg, present, same⟩ => Fin.ext same ▸ present, fun present => ⟨outgoing, present, rfl⟩⟩

private theorem spatialAdvanceMask_bound (rule : Rule) (seeds : List (Fin 512)) (label : Fin 128) (pool : Nat) :
    spatialAdvanceMask rule seeds label pool < 2 ^ 6 := by
  apply Nat.lt_pow_two_of_testBit
  intro i far
  cases h : (spatialAdvanceMask rule seeds label pool).testBit i
  · rfl
  · obtain ⟨incoming, _, yes⟩ := (transferMask_member _ _ i).mp h
    obtain ⟨msg, _, same⟩ := (packStateSet_bit _ _).mp yes
    exact False.elim ((Nat.not_lt_of_ge far) (same ▸ msg.isLt))

private theorem spatialEndMask_bound (rule : Rule) (seeds : List (Fin 512)) (incoming : Fin 6) (word : List (Fin 128)) :
    spatialEndMask rule seeds incoming word < 2 ^ 6 := by
  cases word with
  | nil => exact Nat.pow_lt_pow_of_lt (by decide) incoming.isLt
  | cons label rest => exact spatialAdvanceMask_bound rule seeds label _

private theorem mask_nonempty {pool : Nat} (fits : pool < 2 ^ 6) :
    pool ≠ 0 ↔ ∃ i : Fin 6, pool.testBit i.val = true := by
  constructor
  · intro nonzero
    apply Classical.byContradiction
    intro all
    apply nonzero
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases small : i < 6
    · cases found : pool.testBit i
      · simp only [Nat.zero_testBit]
      · exact False.elim (all ⟨⟨i, small⟩, found⟩)
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt small))),
        Nat.zero_testBit]
  · rintro ⟨i, yes⟩ rfl
    simp at yes

/-- The boundary message at the left of a seed vector, with the eastern boundary passed through if it is empty. -/
def spatialLeftMessage {n : Nat} (incoming : Fin 6) (states : Fin n → Fin 512) : Fin 6 :=
  if nonempty : 0 < n then seedWestMessage (states ⟨0, nonempty⟩) else incoming

private theorem spatialNext_succ {α : Type} {n : Nat} (edge : α) (read : Fin (n + 1) → α) (i : Fin n) :
    chainNext edge read i.succ = chainNext edge (fun j => read j.succ) i := by
  by_cases inside : i.val + 1 < n
  · have larger : i.succ.val + 1 < n + 1 := by simp only [Fin.val_succ]; omega
    simp only [chainNext, dif_pos inside, dif_pos larger]
    rfl
  · have larger : ¬ i.succ.val + 1 < n + 1 := by simp only [Fin.val_succ]; omega
    simp only [chainNext, dif_neg inside, dif_neg larger]

private theorem spatialNext_zero {n : Nat} (east : Fin 6) (states : Fin (n + 1) → Fin 512) :
    chainNext east (seedWestMessage ∘ states) 0 =
      spatialLeftMessage east (fun i => states i.succ) := by
  cases n with
  | zero => rfl
  | succ n =>
    have fits : 1 < n + 1 + 1 := by omega
    simp only [chainNext, spatialLeftMessage, Fin.val_zero, Nat.zero_add, dif_pos fits, dif_pos (Nat.succ_pos n),
      Function.comp_apply]
    rfl

private theorem spatialLeftMessage_cons {n : Nat} (east : Fin 6) (states : Fin (n + 1) → Fin 512) :
    spatialLeftMessage east states = seedWestMessage (states 0) := by
  rw [spatialLeftMessage, dif_pos (Nat.succ_pos n)]
  rfl

def SpatialEndpoints (rule : Rule) (seeds : List (Fin 512)) (incoming outgoing : Fin 6)
    (word : List (Fin 128)) : Prop :=
  ∃ states : Fin word.length → Fin 512, (∀ i, states i ∈ seeds) ∧
    ∃ drives : Fin word.length → Fin 2,
      (∀ i, spatialLocalRead rule (states i) (drives i) (chainNext incoming (seedWestMessage ∘ states) i) =
        word[i.val]) ∧ spatialLeftMessage incoming states = outgoing

/-- Every retained message supplies a consistent seed and drive along the whole word, and conversely. -/
theorem spatialEndMask_exact (rule : Rule) (seeds : List (Fin 512)) (incoming outgoing : Fin 6) (word : List (Fin 128)) :
    (spatialEndMask rule seeds incoming word).testBit outgoing.val = true ↔
      SpatialEndpoints rule seeds incoming outgoing word := by
  induction word generalizing outgoing with
  | nil =>
    simp only [spatialEndMask, List.foldr_nil, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · intro eq
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
      exact Fin.ext eq
    · rintro ⟨_, _, _, _, eq⟩
      exact congrArg Fin.val eq
  | cons label rest ih =>
    change (spatialAdvanceMask rule seeds label (spatialEndMask rule seeds incoming rest)).testBit outgoing.val = true ↔ _
    rw [spatialAdvanceMask_member]
    constructor
    · rintro ⟨between, arrives, state, allowed, drive, atHead, leaves⟩
      obtain ⟨tail, tailAllowed, tailDrive, tailReports, tailOut⟩ := (ih between).mp arrives
      let all : Fin (rest.length + 1) → Fin 512 := Fin.cases state tail
      let inputs : Fin (rest.length + 1) → Fin 2 := Fin.cases drive tailDrive
      have exit : spatialLeftMessage incoming all = outgoing := by
        rw [spatialLeftMessage_cons]
        exact leaves
      refine ⟨all, fun i => Fin.cases allowed tailAllowed i, inputs, ?_, exit⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        change spatialLocalRead rule state drive (chainNext incoming (seedWestMessage ∘ all) 0) = label
        rw [spatialNext_zero]
        change spatialLocalRead rule state drive (spatialLeftMessage incoming tail) = label
        rwa [tailOut]
      | succ j =>
        change spatialLocalRead rule (tail j) (tailDrive j) (chainNext incoming (seedWestMessage ∘ all) j.succ) = rest[j.val]
        rw [spatialNext_succ]
        exact tailReports j
    · rintro ⟨all, allowed, drives, reports, exits⟩
      let tail : Fin rest.length → Fin 512 := fun i => all i.succ
      let tailDrive : Fin rest.length → Fin 2 := fun i => drives i.succ
      let between := spatialLeftMessage incoming tail
      let head : Fin (rest.length + 1) := 0
      have leaves : seedWestMessage (all head) = outgoing := by
        change spatialLeftMessage incoming (all : Fin (rest.length + 1) → Fin 512) = outgoing at exits
        rwa [spatialLeftMessage_cons] at exits
      refine ⟨between, (ih between).mpr ⟨tail, fun i => allowed i.succ, tailDrive, ?_, rfl⟩,
        all head, allowed head, drives head, ?_, leaves⟩
      · intro i
        have localReport := reports i.succ
        change spatialLocalRead rule (tail i) (tailDrive i)
          (chainNext incoming (seedWestMessage ∘ all) i.succ) = rest[i.val] at localReport
        rwa [spatialNext_succ] at localReport
      · have localReport := reports head
        change spatialLocalRead rule (all head) (drives head) (chainNext incoming (seedWestMessage ∘ all) head) = label at localReport
        have nextHead : chainNext incoming (seedWestMessage ∘ all) head = between :=
          spatialNext_zero incoming (all : Fin (rest.length + 1) → Fin 512)
        rwa [nextHead] at localReport

private theorem silentPrevious {n : Nat} (states : Fin n → Fin 512)
    (quiet : ∀ i, chainToEast (states i) = 0) (i : Fin n) :
    chainPrevious 0 (chainToEast ∘ states) i = 0 := by
  unfold chainPrevious
  split
  · exact quiet _
  · rfl

/-- The dead right boundary corresponds to incoming message zero. Independent seed choices and drives are hidden. -/
def PlanarOneStep (rule : Rule) (seeds : List (Fin 512)) {n : Nat} (snapshot : Fin n → Fin 128) : Prop :=
  ∃ states : Fin n → Fin 512, (∀ i, states i ∈ seeds) ∧
    ∃ drives, (placedFourSlotMachine n 3 rule).emit ((placedFourSlotMachine n 3 rule).advance drives states) = snapshot

theorem planarOneStep_local (rule : Rule) (seeds : List (Fin 512))
    (quiet : ∀ state ∈ seeds, chainToEast state = 0) {n : Nat} (states : Fin n → Fin 512)
    (allowed : ∀ i, states i ∈ seeds) (drives : Fin n → Fin 2) (i : Fin n) :
    (placedFourSlotMachine n 3 rule).emit ((placedFourSlotMachine n 3 rule).advance drives states) i =
      spatialLocalRead rule (states i) (drives i) (chainNext 0 (seedWestMessage ∘ states) i) := by
  rw [placedFourSlot_chain_emit]
  have read (state : Fin 512) : (fourSlotSource rule).emit state = tileSnapshot state :=
    (by decide +kernel : ∀ s : Fin 512, (fourSlotSource life).emit s = tileSnapshot s) state
  rw [read, fourSlotChain_physical]
  change tileSnapshot (chainAdvance rule (drives i) (chainPrevious 0 (chainToEast ∘ states) i)
    (chainNext 0 (seedWestMessage ∘ states) i) (states i)) = _
  rw [silentPrevious states (fun j => quiet _ (allowed j)) i]
  simp only [spatialLocalRead, chainStencilAdvance_correct, chainAdvance]

/-- Linear spatial scanning is sound and complete for all seed sets silent in the other direction. -/
theorem planarOneStep_iff_spatialMask (rule : Rule) (seeds : List (Fin 512))
    (quiet : ∀ state ∈ seeds, chainToEast state = 0) (word : List (Fin 128)) :
    PlanarOneStep rule seeds (fun i : Fin word.length => word[i.val]) ↔
      spatialEndMask rule seeds 0 word ≠ 0 := by
  rw [mask_nonempty (spatialEndMask_bound rule seeds 0 word)]
  constructor
  · rintro ⟨states, allowed, drives, actual⟩
    refine ⟨spatialLeftMessage 0 states, (spatialEndMask_exact _ _ _ _ _).mpr ⟨states, allowed, drives, ?_, rfl⟩⟩
    intro i
    rw [← planarOneStep_local rule seeds quiet states allowed drives i, actual]
  · rintro ⟨out, accepted⟩
    obtain ⟨states, allowed, drives, reports, _⟩ := (spatialEndMask_exact _ _ _ _ _).mp accepted
    exact ⟨states, allowed, drives, funext fun i => (planarOneStep_local rule seeds quiet states allowed drives i).trans (reports i)⟩

private theorem planarOneStep_cast (rule : Rule) (seeds : List (Fin 512)) {a b : Nat} (length : a = b)
    (snapshot : Fin b → Fin 128) :
    PlanarOneStep rule seeds (fun i : Fin a => snapshot (Fin.cast length i)) ↔ PlanarOneStep rule seeds snapshot := by
  subst b
  rfl

theorem planarOneStep_ofFn_iff (rule : Rule) (seeds : List (Fin 512))
    (quiet : ∀ state ∈ seeds, chainToEast state = 0) {n : Nat} (snapshot : Fin n → Fin 128) :
    PlanarOneStep rule seeds snapshot ↔ spatialEndMask rule seeds 0 (List.ofFn snapshot) ≠ 0 := by
  rw [← planarOneStep_cast rule seeds (List.length_ofFn (f := snapshot)) snapshot]
  simpa only [List.getElem_ofFn] using planarOneStep_iff_spatialMask rule seeds quiet (List.ofFn snapshot)

theorem fourSlotSeeds_silent (state : Fin 512) (given : state ∈ fourSlotSeeds) : chainToEast state = 0 :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
    (fourSlotSeeds.all fun seed => decide (chainToEast seed = 0)) = true) state given)

end CVLab

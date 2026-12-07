import CVLab.BoundaryBehavior
import CVLab.FiniteBoard
import CVLab.ConstraintFrames

namespace CVLab

abbrev SiteBits (sites : List Point) := Fin (2 ^ sites.length)

@[nospecialize] def encodeSites (sites : List Point) (config : Config) : SiteBits sites :=
  ⟨packBits (fun i => config (sites[i]?.getD (0,0))) 0 sites.length, packBits_bound _ _⟩

/-- Prepend one low-order bit to an ordered site key. -/
def pushSiteBit (bit : Bool) (key : Nat) : Nat :=
  (key <<< 1) ||| (if bit then 1 else 0)

private theorem pushSiteBit_zero (bit : Bool) (key : Nat) :
    (pushSiteBit bit key).testBit 0 = bit := by
  cases bit <;> simp [pushSiteBit, Nat.testBit_or]

private theorem pushSiteBit_succ (bit : Bool) (key i : Nat) :
    (pushSiteBit bit key).testBit (i + 1) = key.testBit i := by
  cases bit <;> simp [pushSiteBit, Nat.testBit_or, Nat.testBit_two_pow (n := 0)]

private theorem testBit_foldSites (sites : List Point) (config : Config) (i : Nat) :
    (sites.foldr (fun p key => pushSiteBit (config p) key) 0).testBit i =
      ((sites[i]?).map config).getD false := by
  induction sites generalizing i with
  | nil => simp
  | cons p rest ih =>
    cases i with
    | zero =>
      change (pushSiteBit (config p) _).testBit 0 = config p
      exact pushSiteBit_zero _ _
    | succ i => simp [pushSiteBit_succ, ih]

private theorem foldSites_eq (sites : List Point) (config : Config) :
    sites.foldr (fun p key => pushSiteBit (config p) key) 0 = (encodeSites sites config).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_foldSites]
  by_cases inside : i < sites.length
  · simp [encodeSites, testBit_packBits, List.getElem?_eq_getElem inside, inside]
  · have missing : sites[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt inside)
    simp [encodeSites, testBit_packBits, missing, inside]

/-- Read each ordered slot once and keep the original little-endian key. -/
@[nospecialize] def encodeSitesSequential (sites : List Point) (config : Config) : SiteBits sites :=
  ⟨sites.reverse.foldl (fun key p => pushSiteBit (config p) key) 0, by
    rw [List.foldl_reverse, foldSites_eq]
    exact (encodeSites sites config).isLt⟩

@[csimp] theorem encodeSites_eq_sequential : @encodeSites = @encodeSitesSequential := by
  funext sites config
  symm
  apply Fin.ext
  exact (List.foldl_reverse ..).trans (foldSites_eq sites config)

def decodeSites (sites : List Point) (bits : SiteBits sites) : Config :=
  fun p => bits.val.testBit (sites.idxOf p)

private theorem getElem?_idxOf_site (sites : List Point) {p : Point} (present : p ∈ sites) :
    sites[sites.idxOf p]? = some p := by
  induction sites with
  | nil => simp at present
  | cons q rest ih =>
    by_cases same : q = p
    · subst q
      simp
    · have tail : p ∈ rest := (List.mem_cons.mp present).resolve_left (Ne.symm same)
      simpa only [List.idxOf_cons, beq_iff_eq, cond_eq_if, if_neg same, List.getElem?_cons_succ] using ih tail

theorem decodeSites_outside (sites : List Point) (bits : SiteBits sites) {p : Point} (absent : p ∉ sites) :
    decodeSites sites bits p = false := by
  rw [decodeSites, List.idxOf_eq_length absent]
  exact Nat.testBit_lt_two_pow bits.isLt

theorem decodeSites_encode_at (sites : List Point) (config : Config) {p : Point} (present : p ∈ sites) :
    decodeSites sites (encodeSites sites config) p = config p := by
  have bound := List.idxOf_lt_length present
  simp only [decodeSites, encodeSites, testBit_packBits, Nat.zero_add, Nat.zero_le, true_and, if_pos bound,
    getElem?_idxOf_site sites present, Option.getD_some]

theorem encodeSites_congr (sites : List Point) {a b : Config} (agree : ∀ p ∈ sites, a p = b p) :
    encodeSites sites a = encodeSites sites b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases bound : i < sites.length
  · simp only [encodeSites, testBit_packBits, Nat.zero_le, Nat.zero_add, true_and, if_pos bound,
      List.getElem?_eq_getElem bound, Option.getD_some]
    exact agree _ (List.getElem_mem bound)
  · simp [encodeSites, testBit_packBits, bound]

structure PatchPorts where
  cells : List Point
  inlet : List Point
  outlet : List Point

def patchMachine (rule : Rule) (ports : PatchPorts) :
    BoundaryMachine (SiteBits ports.cells) (SiteBits ports.inlet) (SiteBits ports.outlet) where
  emit state := encodeSites ports.outlet (decodeSites ports.cells state)
  advance input state := encodeSites ports.cells (step rule (fun p =>
    decodeSites ports.cells state p || decodeSites ports.inlet input p))

structure PatchCover {Slot : Type} (owner : Point → Option Slot) (ports : Slot → PatchPorts)
    (ambient : List Point) : Prop where
  owns_cells : ∀ i p, owner p = some i ↔ p ∈ (ports i).cells
  inlet_external : ∀ i p, p ∈ (ports i).inlet → owner p ≠ some i
  inlet_covers : ∀ i p d, p ∈ (ports i).cells → d ∈ moore →
    owner (add p d) ≠ some i → (owner (add p d) ≠ none ∨ add p d ∈ ambient) → add p d ∈ (ports i).inlet
  outlet_owned : ∀ i p, p ∈ (ports i).outlet → owner p = some i
  outlet_covers : ∀ i j p d, p ∈ (ports i).cells → d ∈ moore →
    i ≠ j → owner (add p d) = some j → add p d ∈ (ports j).outlet

def patchWiring {Slot : Type} (owner : Point → Option Slot) (ports : Slot → PatchPorts) (ambient : List Point)
    (external : SiteBits ambient) (signals : ∀ i, SiteBits (ports i).outlet) (i : Slot) : SiteBits (ports i).inlet :=
  encodeSites (ports i).inlet (ConstraintSystem.fill owner (decodeSites ambient external)
    (fun j => decodeSites (ports j).outlet (signals j)))

def patchNetwork {Slot : Type} (rule : Rule) (owner : Point → Option Slot) (ports : Slot → PatchPorts)
    (ambient : List Point) :=
  feedbackMachine (fun i => patchMachine rule (ports i)) (patchWiring owner ports ambient)

def assemblePatches {Slot : Type} (owner : Point → Option Slot) (ports : Slot → PatchPorts) (ambient : List Point)
    (external : SiteBits ambient) (states : ∀ i, SiteBits (ports i).cells) : Config :=
  ConstraintSystem.fill owner (decodeSites ambient external) (fun j => decodeSites (ports j).cells (states j))

/-- Face, corner, and exterior inputs all use the same synchronous wiring law. -/
theorem patchNetwork_advance {Slot : Type} (rule : Rule) (owner : Point → Option Slot) (ports : Slot → PatchPorts)
    (ambient : List Point) (cover : PatchCover owner ports ambient) (external : SiteBits ambient)
    (states : ∀ i, SiteBits (ports i).cells) (i : Slot) :
    (patchNetwork rule owner ports ambient).advance external states i =
      encodeSites (ports i).cells (step rule (assemblePatches owner ports ambient external states)) := by
  let global := assemblePatches owner ports ambient external states
  let signals := fun j => (patchMachine rule (ports j)).emit (states j)
  let wired := patchWiring owner ports ambient external signals i
  let localState := fun q => decodeSites (ports i).cells (states i) q || decodeSites (ports i).inlet wired q
  change encodeSites (ports i).cells (step rule localState) = encodeSites (ports i).cells (step rule global)
  have own (q : Point) (same : owner q = some i) : localState q = global q := by
    have outside : q ∉ (ports i).inlet := fun mem => cover.inlet_external i q mem same
    simp [localState, global, assemblePatches, ConstraintSystem.fill, same, decodeSites_outside _ _ outside]
  apply encodeSites_congr
  intro p present
  have neighbor (d : Point) (member : d ∈ moore) : localState (add p d) = global (add p d) := by
    let q := add p d
    change localState q = global q
    by_cases same : owner q = some i
    · exact own q same
    have outside : q ∉ (ports i).cells := fun mem => same ((cover.owns_cells i q).mpr mem)
    by_cases active : owner q ≠ none ∨ q ∈ ambient
    · have received := cover.inlet_covers i p d present member same active
      change q ∈ (ports i).inlet at received
      have read := decodeSites_encode_at (ports i).inlet
        (ConstraintSystem.fill owner (decodeSites ambient external)
          (fun j => decodeSites (ports j).outlet (signals j))) received
      change decodeSites (ports i).inlet wired q = _ at read
      simp only [localState, decodeSites_outside _ _ outside, Bool.false_or, read]
      cases owns : owner q with
      | none => simp [global, assemblePatches, ConstraintSystem.fill, owns]
      | some j =>
        have different : i ≠ j := fun equal => same (equal ▸ owns)
        have sent := cover.outlet_covers i j p d present member different owns
        change q ∈ (ports j).outlet at sent
        simp [signals, patchMachine, global, assemblePatches, ConstraintSystem.fill, owns,
          decodeSites_encode_at _ _ sent]
    · have absent := not_or.mp active
      have neither : owner q = none ∧ q ∉ ambient := ⟨Classical.byContradiction absent.1, absent.2⟩
      have silent : decodeSites (ports i).inlet wired q = false := by
        by_cases received : q ∈ (ports i).inlet
        · simp [wired, patchWiring, decodeSites_encode_at _ _ received, ConstraintSystem.fill, neither.1,
            decodeSites_outside _ _ neither.2]
        · exact decodeSites_outside _ _ received
      simp [localState, silent, global, assemblePatches, ConstraintSystem.fill,
        decodeSites_outside _ _ outside, neither.1, decodeSites_outside _ _ neither.2]
  have readings : neighborCount localState p = neighborCount global p :=
    congrArg List.length (List.filter_congr neighbor)
  simp only [step, own p ((cover.owns_cells i p).mpr present), readings]

/-- The monolithic board uses the given ambient bits, clamping every other unowned site to dead. -/
def clampedPlane {Slot : Type} (rule : Rule) (owner : Point → Option Slot) (ports : Slot → PatchPorts)
    (ambient : List Point) : BoundaryMachine Config (SiteBits ambient) (∀ i, SiteBits (ports i).outlet) where
  advance exterior state := step rule (ConstraintSystem.fill owner (decodeSites ambient exterior) (fun _ => state))
  emit state i := encodeSites (ports i).outlet state

def splitPlane {Slot : Type} (rule : Rule) (owner : Point → Option Slot) (ports : Slot → PatchPorts)
    (ambient : List Point) (cover : PatchCover owner ports ambient) :
    (clampedPlane rule owner ports ambient).Encoding (patchNetwork rule owner ports ambient) where
  encode state i := encodeSites (ports i).cells state
  emit_preserved state := by
    funext i
    apply encodeSites_congr
    intro p present
    exact decodeSites_encode_at _ _ ((cover.owns_cells i p).mp (cover.outlet_owned i p present))
  advance_preserved exterior state := by
    funext i
    rw [patchNetwork_advance rule owner ports ambient cover]
    have source : assemblePatches owner ports ambient exterior (fun j => encodeSites (ports j).cells state) =
        ConstraintSystem.fill owner (decodeSites ambient exterior) (fun _ => state) := by
      funext p
      unfold assemblePatches ConstraintSystem.fill
      cases same : owner p with
      | none => rfl
      | some j => exact decodeSites_encode_at _ _ ((cover.owns_cells j p).mp same)
    rw [source]
    rfl

/-- Every exact slot encoding can be used in the same typed feedback wiring. -/
def feedbackEncodings {Slot Env : Type} {State Summary Input Output : Slot → Type}
    {source : ∀ i, BoundaryMachine (State i) (Input i) (Output i)}
    {target : ∀ i, BoundaryMachine (Summary i) (Input i) (Output i)}
    (maps : ∀ i, (source i).Encoding (target i)) (wiring : Env → (∀ i, Output i) → (∀ i, Input i)) :
    (feedbackMachine source wiring).Encoding (feedbackMachine target wiring) where
  encode states i := (maps i).encode (states i)
  emit_preserved states := funext fun i => (maps i).emit_preserved (states i)
  advance_preserved command states := by
    have emissions : (fun i => (target i).emit ((maps i).encode (states i))) =
        (fun i => (source i).emit (states i)) := funext fun i => (maps i).emit_preserved (states i)
    funext i
    simp only [feedbackMachine, emissions, (maps i).advance_preserved]

end CVLab

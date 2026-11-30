import CVLab.Certificates.SpatialEndpointTableData

namespace CVLab

def checkedSpatialTable (rule : Rule) : Array (Array Nat) :=
  if rule false 6 then highLifeSpatialTable else lifeSpatialTable

def checkedSpatialAdvance (rule : Rule) (label : Fin 128) (pool : Nat) : Nat :=
  transferMask (spatialTableGet (checkedSpatialTable rule) label) pool

theorem checkedSpatialAdvance_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (label : Fin 128) (pool : Nat) :
    spatialAdvanceMask rule fourSlotSeeds label pool = checkedSpatialAdvance rule label pool := by
  unfold spatialAdvanceMask checkedSpatialAdvance
  congr 1
  funext incoming
  rcases supported with rfl | rfl
  · exact lifeSpatialTable_exact label incoming
  · exact highLifeSpatialTable_exact label incoming

theorem checkedSpatialWord_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) (word : List (Fin 128)) :
    spatialEndMask rule fourSlotSeeds 0 word = word.foldr (checkedSpatialAdvance rule) 1 := by
  have advances : spatialAdvanceMask rule fourSlotSeeds = checkedSpatialAdvance rule :=
    funext fun label => funext fun pool => checkedSpatialAdvance_exact rule supported label pool
  simp only [spatialEndMask, advances, Fin.val_zero, Nat.pow_zero]

def spatialCubeInterior (flag : Bool) : Fin 128 := if flag then 68 else 4
def spatialCubeLeft (flag : Bool) : Fin 128 := if flag then 48 else 0
def spatialCubeRight (flag : Bool) : Fin 128 := if flag then 0 else 4

/-- Flags equal to true leave the forbidden snapshot unchanged. -/
def spatialEndpointCubeWord (left : Bool) (interior : List Bool) (right : Bool) : List (Fin 128) :=
  spatialCubeLeft left :: (interior.map spatialCubeInterior ++ [spatialCubeRight right])

private def cubePhase (mask : Nat) (changed : Bool) : Prop :=
  (mask = 31 ∧ changed = false) ∨ ((mask = 62 ∨ mask = 63) ∧ changed = true)

private instance cubePhaseDecidable (mask : Nat) (changed : Bool) : Decidable (cubePhase mask changed) :=
  inferInstanceAs (Decidable ((mask = 31 ∧ changed = false) ∨ ((mask = 62 ∨ mask = 63) ∧ changed = true)))

private theorem cubeBoundary (rule : Rule) (supported : rule = life ∨ rule = highLife) (right : Bool) :
    cubePhase (checkedSpatialAdvance rule (spatialCubeRight right) 1) (!right) := by
  rcases supported with rfl | rfl <;> cases right <;> decide +kernel

private theorem cubeInterior (rule : Rule) (supported : rule = life ∨ rule = highLife) (flag changed : Bool)
    (mask : Nat) (phase : cubePhase mask changed) :
    cubePhase (checkedSpatialAdvance rule (spatialCubeInterior flag) mask) (!flag || changed) := by
  rcases phase with ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> cases flag <;>
    rcases supported with rfl | rfl <;> decide +kernel

private theorem cubeLeftBoundary (rule : Rule) (supported : rule = life ∨ rule = highLife) (left changed : Bool)
    (mask : Nat) (phase : cubePhase mask changed) :
    checkedSpatialAdvance rule (spatialCubeLeft left) mask ≠ 0 ↔ ((!left) || changed) = true := by
  rcases phase with ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> cases left <;>
    rcases supported with rfl | rfl <;> decide +kernel

private theorem cubeFold (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (right : Bool) (interior : List Bool) :
    cubePhase ((interior.map spatialCubeInterior).foldr (checkedSpatialAdvance rule)
      (checkedSpatialAdvance rule (spatialCubeRight right) 1)) (!(interior.all id && right)) := by
  induction interior with
  | nil =>
    exact cubeBoundary rule supported right
  | cons head rest ih =>
    have step := cubeInterior rule supported head (!(rest.all id && right)) _ ih
    have flags : ((!head) || !(rest.all id && right)) = !((head :: rest).all id && right) := by
      simp only [List.all_cons, id_eq]
      cases head <;> cases rest.all id <;> cases right <;> decide
    simpa only [flags] using step

/-- In both planar rules the all-unchanged corner is the only impossible public snapshot in the cube. -/
theorem spatialEndpointCube_word_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (left : Bool) (interior : List Bool) (right : Bool) :
    let word := spatialEndpointCubeWord left interior right
    PlanarOneStep rule fourSlotSeeds (fun i : Fin word.length => word[i.val]) ↔
      Bool.not (left && interior.all id && right) = true := by
  dsimp only
  rw [planarOneStep_iff_spatialMask rule fourSlotSeeds fourSlotSeeds_silent, checkedSpatialWord_exact rule supported]
  simp only [spatialEndpointCubeWord, List.foldr_cons, List.foldr_append, List.foldr_nil]
  rw [cubeLeftBoundary rule supported left _ _ (cubeFold rule supported right interior)]
  cases left <;> cases interior.all id <;> cases right <;> decide

def spatialEndpointChoice (interior : Nat) (i : Fin (interior + 2)) (flag : Bool) : Fin 128 :=
  if i.val = 0 then spatialCubeLeft flag
  else if i.val = interior + 1 then spatialCubeRight flag
  else spatialCubeInterior flag

def spatialEndpointSnapshot (interior : Nat) (flags : Fin (interior + 2) → Bool) : Fin (interior + 2) → Fin 128 :=
  fun i => spatialEndpointChoice interior i (flags i)

private def innerPosition {interior : Nat} (j : Fin interior) : Fin (interior + 2) :=
  ⟨j.val + 1, by have := j.isLt; omega⟩

private def innerFlags (interior : Nat) (flags : Fin (interior + 2) → Bool) : List Bool :=
  List.ofFn fun j : Fin interior => flags (innerPosition j)

private theorem spatialEndpointWord_eq (interior : Nat) (flags : Fin (interior + 2) → Bool) :
    List.ofFn (spatialEndpointSnapshot interior flags) =
      spatialEndpointCubeWord (flags 0) (innerFlags interior flags) (flags (Fin.last (interior + 1))) := by
  unfold spatialEndpointCubeWord
  rw [List.ofFn_succ]
  change spatialCubeLeft (flags 0) :: List.ofFn (fun i : Fin (interior + 1) =>
    spatialEndpointSnapshot interior flags i.succ) = _
  apply congrArg (spatialCubeLeft (flags 0) :: ·)
  apply List.ext_getElem
  · simp [innerFlags]
  · intro j inLeft inRight
    have fits : j < interior + 1 := by simpa only [List.length_ofFn] using inLeft
    by_cases middle : j < interior
    · have inMiddle : j < ((innerFlags interior flags).map spatialCubeInterior).length := by
        simpa only [innerFlags, List.length_map, List.length_ofFn] using middle
      rw [List.getElem_append_left inMiddle, List.getElem_map]
      simp only [innerFlags, List.getElem_ofFn, spatialEndpointSnapshot, spatialEndpointChoice, innerPosition, Fin.val_succ,
        Nat.succ_ne_zero, show j + 1 ≠ interior + 1 by omega, if_false, if_neg]
      exact congrArg (fun i => spatialCubeInterior (flags i)) (Fin.ext (by simp [Fin.val_succ]))
    · have last : j = interior := by omega
      subst j
      have ends : ((innerFlags interior flags).map spatialCubeInterior).length = interior := by simp [innerFlags]
      rw [List.getElem_append_right (Nat.le_of_eq ends)]
      have position : interior - ((innerFlags interior flags).map spatialCubeInterior).length = 0 := by rw [ends, Nat.sub_self]
      simp only [List.getElem_ofFn, position, List.getElem_cons_zero]
      change spatialEndpointChoice interior (Fin.last (interior + 1)) (flags (Fin.last (interior + 1))) = _
      simp [spatialEndpointChoice, Fin.val_last]

private theorem allFlags_eq (interior : Nat) (flags : Fin (interior + 2) → Bool) :
    (flags 0 && (innerFlags interior flags).all id && flags (Fin.last (interior + 1))) =
      (List.finRange (interior + 2)).all flags := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.all_eq_true, mem_finRange, true_implies]
  constructor
  · rintro ⟨⟨first, inner⟩, last⟩ i
    by_cases atFirst : i.val = 0
    · exact (show i = 0 from Fin.ext atFirst) ▸ first
    · by_cases atLast : i.val = interior + 1
      · exact (show i = Fin.last (interior + 1) from Fin.ext atLast) ▸ last
      · let j : Fin interior := ⟨i.val - 1, by have := i.isLt; omega⟩
        have equal : innerPosition j = i := Fin.ext (by dsimp [innerPosition, j]; omega)
        have result := inner (flags (innerPosition j)) (List.mem_ofFn.mpr ⟨j, rfl⟩)
        simpa only [id_eq, equal] using result
  · intro all
    refine ⟨⟨all 0, ?_⟩, all (Fin.last (interior + 1))⟩
    intro flag member
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp member
    exact all (innerPosition j)

theorem spatialEndpointSnapshot_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (interior : Nat) (flags : Fin (interior + 2) → Bool) :
    PlanarOneStep rule fourSlotSeeds (spatialEndpointSnapshot interior flags) ↔
      Bool.not ((List.finRange (interior + 2)).all flags) = true := by
  have wordRule := spatialEndpointCube_word_exact rule supported (flags 0) (innerFlags interior flags)
    (flags (Fin.last (interior + 1)))
  dsimp only at wordRule
  rw [planarOneStep_iff_spatialMask rule fourSlotSeeds fourSlotSeeds_silent] at wordRule
  rw [planarOneStep_ofFn_iff rule fourSlotSeeds fourSlotSeeds_silent, spatialEndpointWord_eq]
  exact wordRule.trans (by rw [allFlags_eq])

/-- Every projection onto fewer than all slots has a legal completion, at every chain length. -/
theorem spatialEndpoint_proper_projections_fail (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (interior : Nat) :
    let target := spatialEndpointSnapshot interior (fun _ => true)
    ¬ PlanarOneStep rule fourSlotSeeds target ∧
      ∀ kept : List (Fin (interior + 2)), kept.length < interior + 2 →
        ∃ report, PlanarOneStep rule fourSlotSeeds report ∧ ∀ i ∈ kept, report i = target i := by
  dsimp only
  constructor
  · rw [spatialEndpointSnapshot_exact rule supported]
    simp
  · intro kept fewer
    have missing : ∃ i : Fin (interior + 2), i ∉ kept := by
      apply Classical.byContradiction
      intro noMissing
      have covers (i : Fin (interior + 2)) : i ∈ kept :=
        Classical.byContradiction fun absent => noMissing ⟨i, absent⟩
      have count := nodup_length_of_subset (List.finRange (interior + 2)) kept
        (finRange_distinct _) (fun i _ => covers i)
      simp only [List.length_finRange] at count
      omega
    obtain ⟨omitted, absent⟩ := missing
    let flags (i : Fin (interior + 2)) : Bool := decide (i ≠ omitted)
    refine ⟨spatialEndpointSnapshot interior flags, ?_, ?_⟩
    · rw [spatialEndpointSnapshot_exact rule supported]
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro all
      have impossible := List.all_eq_true.mp all omitted (mem_finRange omitted)
      simp [flags] at impossible
    · intro i present
      have separate : i ≠ omitted := fun same => absent (same ▸ present)
      simp [spatialEndpointSnapshot, flags, separate]

/-- The characteristic function of one-step planar reachability has full GF(2) slot degree. -/
theorem spatialEndpoint_full_slotDegree (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (interior : Nat) (reads : Observation (Fin (interior + 2) → Fin 128))
    (correct : ∀ snapshot, reads snapshot = true ↔ PlanarOneStep rule fourSlotSeeds snapshot) :
    SlotDegree (interior + 2) reads ∧ ∀ degree < interior + 2, ¬ SlotDegree degree reads := by
  refine ⟨?_, ?_⟩
  · simpa only [List.length_finRange] using
      slotDegree_of_complete_support (List.finRange (interior + 2)) (fun i => mem_finRange i) reads
  · intro degree less low
    have pulls := slotDegree_pullback (spatialEndpointChoice interior) low
    have exactCube : (fun flags : Fin (interior + 2) → Bool => reads (spatialEndpointSnapshot interior flags)) =
        fun flags => Bool.not ((List.finRange (interior + 2)).all flags) := by
      funext flags
      exact Bool.eq_iff_iff.mpr ((correct _).trans (spatialEndpointSnapshot_exact rule supported interior flags))
    change SlotDegree degree (fun flags => reads (spatialEndpointSnapshot interior flags)) at pulls
    rw [exactCube] at pulls
    have constant : SlotDegree degree (fun _ : Fin (interior + 2) → Bool => true) :=
      .generator ⟨[], Nat.zero_le _, fun _ _ _ => rfl⟩
    have restored : addObservation (fun flags : Fin (interior + 2) → Bool =>
        Bool.not ((List.finRange (interior + 2)).all flags)) (fun _ => true) =
        fun flags => (List.finRange (interior + 2)).all flags := by
      funext flags
      change Bool.xor (Bool.not ((List.finRange (interior + 2)).all flags)) true = _
      cases (List.finRange (interior + 2)).all flags <;> rfl
    have combined := BoolSpan.add pulls constant
    rw [restored] at combined
    exact slotDegree_all_lower (List.finRange (interior + 2)) (finRange_distinct _) degree
      (by simpa only [List.length_finRange]) combined

end CVLab

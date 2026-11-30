import CVLab.SpatialEndpointCube
import CVLab.ReachableFeedback

namespace CVLab

open BoundaryMachine

def spatialTableAdvance (table : Array (Array Nat)) (label : Fin 128) (mask : Nat) : Nat :=
  transferMask (spatialTableGet table label) mask

@[nospecialize] def spatialMaskMachine (table : Array (Array Nat)) : BoundaryMachine Nat (Fin 128) Bool where
  emit mask := mask != 0
  advance := spatialTableAdvance table

private theorem maskRun_fold (table : Array (Array Nat)) (mask : Nat) (word : List (Fin 128)) :
    (spatialMaskMachine table).run mask word = word.reverse.foldr (spatialTableAdvance table) mask := by
  induction word generalizing mask with
  | nil => rfl
  | cons first rest ih =>
    simp only [run, ih, List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rfl

/-- The input word is supplied from the rightmost tile to the leftmost one. -/
def SpatialRightReading (rule : Rule) (word : List (Fin 128)) : Prop :=
  PlanarOneStep rule fourSlotSeeds (fun i : Fin word.reverse.length => word.reverse[i.val])

theorem spatialMaskMachine_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) (word : List (Fin 128)) :
    (spatialMaskMachine (checkedSpatialTable rule)).emit ((spatialMaskMachine (checkedSpatialTable rule)).run 1 word) = true ↔
      SpatialRightReading rule word := by
  rw [maskRun_fold, SpatialRightReading, planarOneStep_iff_spatialMask rule fourSlotSeeds fourSlotSeeds_silent,
    checkedSpatialWord_exact rule supported]
  simp [spatialMaskMachine, spatialTableAdvance, checkedSpatialAdvance]

/-- An indexed certificate for a deterministic quotient of the reachable masks. -/
structure SpatialCompression (classes : Nat) where
  masks : List Nat
  letters : List (Fin 128)
  representatives : Array Nat
  lookup : Array (Fin classes)

namespace SpatialCompression

variable {classes : Nat} [NeZero classes]

def classify (certificate : SpatialCompression classes) (mask : Nat) : Fin classes :=
  certificate.lookup[mask]!

def automaton (certificate : SpatialCompression classes) (table : Array (Array Nat)) :
    BoundaryMachine (Fin classes) (Fin 128) Bool where
  emit state := certificate.representatives[state.val]! != 0
  advance label state := certificate.classify (spatialTableAdvance table label certificate.representatives[state.val]!)

@[nospecialize] def verify (certificate : SpatialCompression classes) (table : Array (Array Nat)) : Bool :=
  decide (0 ∈ certificate.masks ∧ 1 ∈ certificate.masks) &&
    (List.finRange 128).all (fun label =>
      decide (label ∈ certificate.letters ∨ ∀ incoming : Fin 6, spatialTableGet table label incoming = 0)) &&
    certificate.masks.all fun mask =>
      let representative := certificate.representatives[(certificate.classify mask).val]!
      decide ((mask != 0) = (representative != 0)) &&
        certificate.letters.all fun label =>
          let next := spatialTableAdvance table label mask
          decide (next ∈ certificate.masks ∧ certificate.classify next =
            certificate.classify (spatialTableAdvance table label representative))

theorem tableMask_emptyRow (table : Array (Array Nat)) (label : Fin 128) (mask : Nat)
    (empty : ∀ incoming : Fin 6, spatialTableGet table label incoming = 0) :
    spatialTableAdvance table label mask = 0 := by
  apply Nat.eq_of_testBit_eq
  intro bit
  cases h : (spatialTableAdvance table label mask).testBit bit
  · exact (Nat.zero_testBit _).symm
  · obtain ⟨i, _, set⟩ := (transferMask_member _ _ _).mp h
    simp [empty i, Nat.zero_testBit] at set

theorem accepts_of_verified (certificate : SpatialCompression classes) (table : Array (Array Nat))
    (valid : certificate.verify table = true) (word : List (Fin 128)) :
    (certificate.automaton table).emit ((certificate.automaton table).run (certificate.classify 1) word) =
      (spatialMaskMachine table).emit ((spatialMaskMachine table).run 1 word) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨zero, initial⟩, cover⟩, rows⟩ := valid
  let compressed := certificate.automaton table
  let raw := spatialMaskMachine table
  have transition (mask : Nat) (known : mask ∈ certificate.masks) (label : Fin 128) :
      raw.advance label mask ∈ certificate.masks ∧
        certificate.classify (raw.advance label mask) = compressed.advance label (certificate.classify mask) := by
    have covered := of_decide_eq_true (List.all_eq_true.mp cover label (mem_finRange label))
    rcases covered with listed | emptyRow
    · have onRow := List.all_eq_true.mp rows mask known
      simp only [Bool.and_eq_true] at onRow
      exact of_decide_eq_true (List.all_eq_true.mp onRow.2 label listed)
    · change spatialTableAdvance table label mask ∈ certificate.masks ∧
        certificate.classify (spatialTableAdvance table label mask) =
        certificate.classify (spatialTableAdvance table label certificate.representatives[(certificate.classify mask).val]!)
      rw [tableMask_emptyRow table label mask emptyRow, tableMask_emptyRow table label _ emptyRow]
      exact ⟨zero,rfl⟩
  have agree (mask : Nat) (known : mask ∈ certificate.masks) :
      compressed.emit (compressed.run (certificate.classify mask) word) = raw.emit (raw.run mask word) := by
    induction word generalizing mask with
    | nil =>
      have onRow := List.all_eq_true.mp rows mask known
      simp only [Bool.and_eq_true] at onRow
      exact (of_decide_eq_true onRow.1).symm
    | cons label rest ih =>
      have step := transition mask known label
      simp only [run]
      rw [← step.2]
      exact ih _ step.1
  exact agree 1 initial

theorem correct (certificate : SpatialCompression classes) (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (valid : certificate.verify (checkedSpatialTable rule) = true) (word : List (Fin 128)) :
    let automaton := certificate.automaton (checkedSpatialTable rule)
    automaton.emit (automaton.run (certificate.classify 1) word) = true ↔ SpatialRightReading rule word := by
  dsimp only
  rw [certificate.accepts_of_verified _ valid, spatialMaskMachine_exact rule supported]

end SpatialCompression

namespace BoundaryMachine

variable {k classes : Nat}

def recognitionProfiles (machine : BoundaryMachine State Input Bool) (initial : State)
    (probes : List (List Input)) (enter : List Input) : List Bool :=
  probes.map fun probe => machine.emit (machine.run initial (enter ++ probe))

/-- Distinct verified continuation profiles give a state lower bound for any deterministic recognizer of the same language. -/
theorem recognition_lower_bound_of_profiles (source : BoundaryMachine Source Input Bool) (initial : Source)
    (enters : Fin classes → List Input) (probes : List (List Input))
    (distinct : ((List.finRange classes).map (fun i => recognitionProfiles source initial probes (enters i))).Nodup)
    (target : BoundaryMachine (Fin k) Input Bool) (start : Fin k)
    (agrees : ∀ word, target.emit (target.run start word) = source.emit (source.run initial word)) : classes ≤ k := by
  let profile (i : Fin classes) := recognitionProfiles source initial probes (enters i)
  let states (i : Fin classes) := target.run start (enters i)
  have injective (a b : Fin classes) (collide : states a = states b) : a = b := by
    apply (classes_of_keys profile (fun x => x) (fun x => x) (fun _ => rfl) distinct a b).mpr
    apply List.map_congr_left
    intro probe _
    rw [← agrees, ← agrees, target.run_append, target.run_append]
    exact congrArg (fun state => target.emit (target.run state probe)) collide
  have unique : ((List.finRange classes).map states).Nodup := List.pairwise_map.mpr
    ((finRange_distinct _).imp fun different equal => different (injective _ _ equal))
  have count := nodup_length_of_subset _ (List.finRange k) unique (fun x _ => mem_finRange x)
  simpa only [List.length_map, List.length_finRange] using count

end BoundaryMachine

end CVLab

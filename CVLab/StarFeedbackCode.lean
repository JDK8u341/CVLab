import CVLab.StarBranch
import CVLab.FiniteBehavior

namespace CVLab

open BoundaryMachine

def starArmClasses (arm : Fin 3) : Nat := (starArmSites arm).length + 2

/-- A dead root remembers just the next cell. A live root remembers the length of its live tail. -/
def starArmFeedbackCode (arm : Fin 3) (state : StarArmState arm) : Fin (starArmClasses arm) :=
  ⟨if state.val.testBit 0 then
      2 + ((List.range ((starArmSites arm).length - 1)).takeWhile fun i => state.val.testBit (i + 1)).length
    else bit (state.val.testBit 1), by
    have hasRoot : 0 < (starArmSites arm).length := by simp [starArmSites]
    have range := (List.takeWhile_sublist (p := fun i : Nat => state.val.testBit (i + 1))
      (l := List.range ((starArmSites arm).length - 1))).length_le
    simp only [List.length_range] at range
    unfold starArmClasses
    split
    · omega
    · cases state.val.testBit 1 <;> simp [bit] <;> omega⟩

def starArmFeedbackRepresentative (arm : Fin 3) (label : Fin (starArmClasses arm)) : StarArmState arm :=
  ⟨(if label.val < 2 then 2 * label.val else 2 ^ (label.val - 1) - 1) % 2 ^ (starArmSites arm).length,
    Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

def starArmSource (rule : Rule) (arm : Fin 3) : BoundaryMachine (StarArmState arm) StarCenter (Fin 2) :=
  patchMachine rule (starArmPorts arm)

def starArmReduced (rule : Rule) (arm : Fin 3) : BoundaryMachine (Fin (starArmClasses arm)) StarCenter (Fin 2) where
  emit code := (starArmSource rule arm).emit (starArmFeedbackRepresentative arm code)
  advance drive code := starArmFeedbackCode arm
    ((starArmSource rule arm).advance drive (starArmFeedbackRepresentative arm code))

private theorem starArmFeedback_roundtrip (arm : Fin 3) (code : Fin (starArmClasses arm)) :
    starArmFeedbackCode arm (starArmFeedbackRepresentative arm code) = code :=
  (by decide +kernel : ∀ (i : Fin 3) (value : Fin (starArmClasses i)),
    starArmFeedbackCode i (starArmFeedbackRepresentative i value) = value) arm code

set_option maxRecDepth 18000 in
set_option maxHeartbeats 65000000 in
private theorem starArmFeedback_checked (arm : Fin 3) (state : StarArmState arm) :
    ((starArmReduced life arm).emit (starArmFeedbackCode arm state) = (starArmSource life arm).emit state ∧
      ∀ drive : StarCenter, (starArmReduced life arm).advance drive (starArmFeedbackCode arm state) =
        starArmFeedbackCode arm ((starArmSource life arm).advance drive state)) ∧
    ((starArmReduced highLife arm).emit (starArmFeedbackCode arm state) = (starArmSource highLife arm).emit state ∧
      ∀ drive : StarCenter, (starArmReduced highLife arm).advance drive (starArmFeedbackCode arm state) =
        starArmFeedbackCode arm ((starArmSource highLife arm).advance drive state)) :=
  (by decide +kernel : ∀ (i : Fin 3) (raw : StarArmState i),
    ((starArmReduced life i).emit (starArmFeedbackCode i raw) = (starArmSource life i).emit raw ∧
      ∀ drive : StarCenter, (starArmReduced life i).advance drive (starArmFeedbackCode i raw) =
        starArmFeedbackCode i ((starArmSource life i).advance drive raw)) ∧
    ((starArmReduced highLife i).emit (starArmFeedbackCode i raw) = (starArmSource highLife i).emit raw ∧
      ∀ drive : StarCenter, (starArmReduced highLife i).advance drive (starArmFeedbackCode i raw) =
        starArmFeedbackCode i ((starArmSource highLife i).advance drive raw))) arm state

def starArmFeedbackEncoding (rule : Rule) (supported : rule = life ∨ rule = highLife) (arm : Fin 3) :
    (starArmSource rule arm).Encoding (starArmReduced rule arm) where
  encode := starArmFeedbackCode arm
  emit_preserved state := by
    rcases supported with rfl | rfl
    · exact (starArmFeedback_checked arm state).1.1
    · exact (starArmFeedback_checked arm state).2.1
  advance_preserved drive state := by
    rcases supported with rfl | rfl
    · exact (starArmFeedback_checked arm state).1.2 drive
    · exact (starArmFeedback_checked arm state).2.2 drive

private def starArmResponseWords : List (List StarCenter) := [[],[3],[5],[1],[1,1],[1,1,1],[1,1,1,1]]

private def starArmResponse (rule : Rule) (arm : Fin 3) (state : StarArmState arm) : Nat :=
  starArmResponseWords.foldr (fun words tail =>
    ((starArmSource rule arm).emit ((starArmSource rule arm).run state words)).val + 2 * tail) 0

private def starArmResponseData : Array (Array Nat) :=
  #[#[0,2,3,15], #[0,4,5,15,31], #[0,2,3,15,31,63]]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 40000000 in
private theorem starArmResponse_checked (arm : Fin 3) (code : Fin (starArmClasses arm)) :
    starArmResponse life arm (starArmFeedbackRepresentative arm code) = starArmResponseData[arm.val]![code.val]! ∧
      starArmResponse highLife arm (starArmFeedbackRepresentative arm code) = starArmResponseData[arm.val]![code.val]! :=
  (by decide +kernel : ∀ (i : Fin 3) (c : Fin (starArmClasses i)),
    starArmResponse life i (starArmFeedbackRepresentative i c) = starArmResponseData[i.val]![c.val]! ∧
      starArmResponse highLife i (starArmFeedbackRepresentative i c) = starArmResponseData[i.val]![c.val]!) arm code

private theorem starArmResponse_of_equivalent (rule : Rule) (arm : Fin 3) {a b : StarArmState arm}
    (same : (starArmSource rule arm).Equivalent a b) : starArmResponse rule arm a = starArmResponse rule arm b := by
  unfold starArmResponse
  apply congrArg (fun report => starArmResponseWords.foldr report 0)
  funext commands suffix
  rw [same commands]

/-- The same typed quotient is minimal for arbitrary central command words under each rule. -/
def starArmFeedbackBehavior (rule : Rule) (supported : rule = life ∨ rule = highLife) (arm : Fin 3) :
    (starArmSource rule arm).FiniteBehavior (starArmClasses arm) where
  code := starArmFeedbackCode arm
  choose := starArmFeedbackRepresentative arm
  covers := starArmFeedback_roundtrip arm
  exactClass a b := by
    let encoding := starArmFeedbackEncoding rule supported arm
    constructor
    · exact encoding.equal_implies
    · intro same
      let l := starArmFeedbackCode arm a
      let r := starArmFeedbackCode arm b
      have left : (starArmSource rule arm).Equivalent (starArmFeedbackRepresentative arm l) a :=
        encoding.equal_implies (starArmFeedback_roundtrip arm l)
      have right : (starArmSource rule arm).Equivalent b (starArmFeedbackRepresentative arm r) :=
        encoding.equal_implies (starArmFeedback_roundtrip arm r).symm
      have obs := starArmResponse_of_equivalent rule arm (fun words => (left words).trans ((same words).trans (right words)))
      have different : ∀ (i : Fin 3) (c d : Fin (starArmClasses i)),
          starArmResponseData[i.val]![c.val]! = starArmResponseData[i.val]![d.val]! → c = d := by decide +kernel
      apply different arm
      rcases supported with rfl | rfl
      · simpa only [(starArmResponse_checked arm l).1, (starArmResponse_checked arm r).1] using obs
      · simpa only [(starArmResponse_checked arm l).2, (starArmResponse_checked arm r).2] using obs

def StarSummaryState (slot : Fin 4) : Type := Fin.cases StarCenter (fun arm => Fin (starArmClasses arm)) slot

def starSummaryPatch (rule : Rule) (slot : Fin 4) :
    BoundaryMachine (StarSummaryState slot) (SiteBits (starPorts slot).inlet) (SiteBits (starPorts slot).outlet) :=
  Fin.cases (patchMachine rule starCorePorts) (starArmReduced rule) slot

def starSummaryNetwork (rule : Rule) :=
  feedbackMachine (starSummaryPatch rule) (patchWiring starOwner starPorts [])

def starSummaryEncoding (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    (patchNetwork rule starOwner starPorts []).Encoding (starSummaryNetwork rule) :=
  feedbackEncodings (fun slot => Fin.cases
    (⟨id,fun _ => rfl,fun _ _ => rfl⟩ : (patchMachine rule starCorePorts).Encoding (patchMachine rule starCorePorts))
    (starArmFeedbackEncoding rule supported) slot) (patchWiring starOwner starPorts [])

theorem starRead_summary (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (steps : Nat) (central : StarCenter) (arms : StarArms) :
    starRead rule steps central arms = (starSummaryNetwork rule).emit
      ((starSummaryNetwork rule).run ((starSummaryEncoding rule supported).encode (starInitial central arms))
        (List.replicate steps 0)) 0 := by
  rw [starRead_network]
  rw [(starSummaryEncoding rule supported).run_preserved, (starSummaryEncoding rule supported).emit_preserved]

end CVLab

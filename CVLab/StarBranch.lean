import CVLab.PatchFeedback
import CVLab.Locality
import CVLab.FunctionalMultislot

namespace CVLab

open BoundaryMachine

def starCentralSites : List Point := [(0,0),(0,-1),(0,1),(1,0)]

def starRoot (arm : Fin 3) : Point :=
  if arm = 0 then (-1,-1) else if arm = 1 then (-1,1) else (1,-1)

def starArmSites (arm : Fin 3) : List Point :=
  starRoot arm :: (if arm = 0 then [(-2,-2)]
    else if arm = 1 then [(-2,2),(-3,3)] else [(2,-2),(3,-3),(4,-4)])

def starCorePorts : PatchPorts := ⟨starCentralSites,List.ofFn starRoot,starCentralSites⟩
def starArmPorts (arm : Fin 3) : PatchPorts := ⟨starArmSites arm,starCentralSites,[starRoot arm]⟩
def starPorts (slot : Fin 4) : PatchPorts := Fin.cases starCorePorts starArmPorts slot

def starOwner (point : Point) : Option (Fin 4) :=
  (List.finRange 4).find? fun slot => decide (point ∈ (starPorts slot).cells)

private theorem star_owns (slot : Fin 4) (p : Point) :
    starOwner p = some slot ↔ p ∈ (starPorts slot).cells := by
  have disjoint : ∀ i j : Fin 4, i ≠ j → ((starPorts i).cells.all fun q => decide (q ∉ (starPorts j).cells)) = true := by
    decide +kernel
  change (List.finRange 4).find? (fun i => decide (p ∈ (starPorts i).cells)) = some slot ↔ _
  constructor
  · intro found
    exact of_decide_eq_true (List.find?_some (p := fun i : Fin 4 => decide (p ∈ (starPorts i).cells)) found)
  · intro present
    cases found : starOwner p with
    | none =>
      have absent := List.find?_eq_none.mp found slot (mem_finRange slot)
      exact (absent (decide_eq_true present)).elim
    | some other =>
      have otherHas : p ∈ (starPorts other).cells :=
        of_decide_eq_true (List.find?_some (p := fun i : Fin 4 => decide (p ∈ (starPorts i).cells)) found)
      have same : slot = other := by
        apply Classical.byContradiction
        intro different
        exact (of_decide_eq_true (List.all_eq_true.mp (disjoint slot other different) p present)) otherHas
      exact found.trans (congrArg some same.symm)

private theorem starInletExternal : ∀ i : Fin 4,
    ((starPorts i).inlet.all fun p => decide (starOwner p ≠ some i)) = true := by decide +kernel

private theorem starOutletOwned : ∀ i : Fin 4,
    ((starPorts i).outlet.all fun p => decide (starOwner p = some i)) = true := by decide +kernel

private theorem starInletCover : ∀ i : Fin 4,
    ((starPorts i).cells.all fun p => moore.all fun d =>
      decide (starOwner (add p d) ≠ some i → starOwner (add p d) ≠ none →
        add p d ∈ (starPorts i).inlet)) = true := by decide +kernel

private theorem starOutletCover : ∀ i j : Fin 4,
    ((starPorts i).cells.all fun p => moore.all fun d =>
      decide (i ≠ j → starOwner (add p d) = some j → add p d ∈ (starPorts j).outlet)) = true := by decide +kernel

def starCover : PatchCover starOwner starPorts [] where
  owns_cells := star_owns
  inlet_external i p seen := of_decide_eq_true (List.all_eq_true.mp (starInletExternal i) p seen)
  inlet_covers i _ d seen offset other active :=
    (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (starInletCover i) _ seen) d offset))
      other (active.resolve_right List.not_mem_nil)
  outlet_owned i p seen := of_decide_eq_true (List.all_eq_true.mp (starOutletOwned i) p seen)
  outlet_covers i j _ d seen offset other owns :=
    (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (starOutletCover i j) _ seen) d offset)) other owns

/-- The three arms have no direct Moore-neighborhood communication. -/
theorem starArms_nonadjacent (a b : Fin 3) (different : a ≠ b) (p : Point) (inArm : p ∈ starArmSites a)
    (d : Point) (offset : d ∈ moore) : add p d ∉ starArmSites b := by
  have checked : ∀ a b : Fin 3, a ≠ b →
      ((starArmSites a).all fun p => moore.all fun d => decide (add p d ∉ starArmSites b)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (checked a b different) p inArm) d offset)

abbrev StarArmState (arm : Fin 3) := SiteBits (starArmSites arm)
abbrev StarArms := (arm : Fin 3) → StarArmState arm
abbrev StarCenter := SiteBits starCentralSites

def starInitial (central : StarCenter) (arms : StarArms) : (i : Fin 4) → SiteBits (starPorts i).cells :=
  Fin.cases central arms

def starPlane (rule : Rule) := clampedPlane rule starOwner starPorts []

def starRead (rule : Rule) (steps : Nat) (central : StarCenter) (arms : StarArms) : StarCenter :=
  (starPlane rule).emit ((starPlane rule).run
    (assemblePatches starOwner starPorts [] 0 (starInitial central arms)) (List.replicate steps 0)) 0

/-- Local pieces simulate the same full planar orbit under exact gluing. -/
theorem starRead_network (rule : Rule) (steps : Nat) (central : StarCenter) (arms : StarArms) :
    starRead rule steps central arms =
      (patchNetwork rule starOwner starPorts []).emit
        ((patchNetwork rule starOwner starPorts []).run (starInitial central arms) (List.replicate steps 0)) 0 := by
  let split := splitPlane rule starOwner starPorts [] starCover
  let start := starInitial central arms
  let board := assemblePatches starOwner starPorts [] 0 start
  have roundtrip (i : Fin 4) (state : SiteBits (starPorts i).cells) :
      encodeSites (starPorts i).cells (decodeSites (starPorts i).cells state) = state :=
    (by decide +kernel : ∀ (slot : Fin 4) (state : SiteBits (starPorts slot).cells),
      encodeSites (starPorts slot).cells (decodeSites (starPorts slot).cells state) = state) i state
  have initial : split.encode board = start := by
    funext i
    change encodeSites (starPorts i).cells board = start i
    rw [← roundtrip i (start i)]
    apply encodeSites_congr
    intro p seen
    simp [board, assemblePatches, ConstraintSystem.fill, (star_owns i p).mpr seen]
  have emits := split.emit_preserved ((starPlane rule).run board (List.replicate steps 0))
  have runs := split.run_preserved board (List.replicate steps 0)
  rw [initial] at runs
  unfold starPlane at emits
  rw [← runs] at emits
  exact (congrFun emits 0).symm

theorem clampedPlane_run_local {Slot : Type} (rule : Rule) (owner : Point → Option Slot)
    (ports : Slot → PatchPorts) (ambient : List Point) (commands : List (SiteBits ambient)) (p : Point)
    (first second : Config) (agrees : agreeWithin commands.length p first second) :
    (clampedPlane rule owner ports ambient).run first commands p =
      (clampedPlane rule owner ports ambient).run second commands p := by
  induction commands generalizing first second with
  | nil => exact agrees p (by simp [within])
  | cons drive rest ih =>
    apply ih
    intro q close
    apply step_local rule
    intro r localRead
    have near : within (drive :: rest).length p r := by
      simp only [List.length_cons]
      simp only [within] at close localRead ⊢
      omega
    unfold ConstraintSystem.fill
    cases owner r with
    | none => rfl
    | some i => exact agrees r near

def starHistoryCode (depth : Nat) (arm : Fin 3) (state : StarArmState arm) : Fin (2 ^ depth) :=
  ⟨state.val % 2 ^ depth,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

def starHistoryRepresentative (depth : Nat) (arm : Fin 3) (code : Fin (2 ^ depth)) : StarArmState arm :=
  ⟨code.val % 2 ^ (starArmSites arm).length,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

def starCodedRead (rule : Rule) (steps : Nat) (central : StarCenter) (codes : Fin 3 → Fin (2 ^ steps)) : StarCenter :=
  starRead rule steps central (fun i => starHistoryRepresentative steps i (codes i))

private theorem starDepth (arm : Fin 3) (p q : Point) (inside : p ∈ starCentralSites) (inArm : q ∈ starArmSites arm) :
    ¬ within ((starArmSites arm).idxOf q) p q := by
  have checked : ∀ arm : Fin 3, (starCentralSites.all fun p => (starArmSites arm).all fun q =>
      decide (¬ within ((starArmSites arm).idxOf q) p q)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (checked arm) p inside) q inArm)

theorem starRead_depth (rule : Rule) (steps : Nat) (central : StarCenter) (arms : StarArms) :
    starCodedRead rule steps central (fun i => starHistoryCode steps i (arms i)) = starRead rule steps central arms := by
  unfold starCodedRead starRead
  apply encodeSites_congr starCentralSites
  intro p inside
  apply clampedPlane_run_local
  intro q close
  have close : within steps p q := by simpa using close
  simp only [assemblePatches, ConstraintSystem.fill]
  cases owner : starOwner q with
  | none => rfl
  | some i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ arm =>
      have owned : q ∈ starArmSites arm := (star_owns _ q).mp owner
      have localIndex := List.idxOf_lt_length owned
      have timeIndex : (starArmSites arm).idxOf q < steps := by
        apply Classical.byContradiction
        intro later
        exact starDepth arm p q inside owned (by simp only [within] at close ⊢; omega)
      change (((arms arm).val % 2 ^ steps) % 2 ^ (starArmSites arm).length).testBit
        ((starArmSites arm).idxOf q) = (arms arm).val.testBit ((starArmSites arm).idxOf q)
      simp only [Nat.testBit_mod_two_pow, localIndex, timeIndex, decide_true, Bool.true_and]

/-- A physical three-input fragment can combine these independently encoded candidate pools. -/
theorem starRead_multislot (rule : Rule) (steps : Nat) (central : StarCenter) (pool : Fin 3 → Nat)
    (bounded : ∀ i, pool i < 2 ^ (2 ^ (starArmSites i).length)) :
    multislotTable (tabulateMultislot (starCodedRead rule steps central))
      (fun i => imagePorts (starHistoryCode steps i) (pool i)) =
    multislotTable (tabulateMultislot (starRead rule steps central)) pool := by
  have encoded := tabulateMultislot_recode (starRead rule steps central) (starCodedRead rule steps central)
    (starHistoryCode steps) id (starRead_depth rule steps central) pool bounded
  rw [encoded]
  apply Nat.eq_of_testBit_eq
  intro bit
  apply Bool.eq_iff_iff.mpr
  simp only [imagePorts_member, id_eq]
  constructor
  · rintro ⟨out,active,same⟩
    exact same ▸ active
  · intro yes
    obtain ⟨row,_,_,output⟩ := (multislotTable_member _ _ _).mp yes
    exact ⟨row.output,output.symm ▸ yes,output⟩

end CVLab

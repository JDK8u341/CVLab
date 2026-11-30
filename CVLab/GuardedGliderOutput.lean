import CVLab.Certificates.GuardedGliderData
import CVLab.GliderCollisionCascade

namespace CVLab.GuardedGliderOutput

def certRaster : PlanarRaster := ⟨(-16,-8),40,40⟩

def guardedSeed (a b c : Bool) : List Point := guardCells ++ GliderCollisionCascade.seed a b c

def guardedInitial (a b c : Bool) : Config := finitePattern (guardedSeed a b c)

def marker (cycle : Nat) : Point := PeriodicPiece.view (1,1) cycle (1,1)

def expectedExit : List Point := [(0,0),(0,2),(1,1),(1,2),(2,1)]

def outputWindow : List Point := (List.finRange 3).flatMap fun x => (List.finRange 3).map fun y => (x.val,y.val)

private theorem window_iff {p : Point} : p ∈ outputWindow ↔ within 1 (1,1) p := by
  have exactCoordinates : outputWindow =
      [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)] := by decide +kernel
  rw [exactCoordinates]
  rcases p with ⟨x,y⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,Prod.fst,Prod.snd]
  omega

def flag (n : Fin 8) : Bool := n == 7

def indexedSeed (n : Fin 8) : List Point := guardedSeed (n.val.testBit 2) (n.val.testBit 1) (n.val.testBit 0)

private def wanted (n : Fin 8) (point : Point) : Bool := flag n && finitePattern expectedExit point

private def cycleTime (n : Nat) : Nat := 9+4*n

def certificate (sixBirth : Bool) (n : Fin 8) : MovingCutCertificate :=
  ⟨cycleTime (compiled sixBirth n).1,4,(compiled sixBirth n).2⟩

private def readings (n : Fin 8) (cycle : Nat) : List (Point × Bool) :=
  (if 2 ≤ cycle then outputWindow else [(1,1)]).map
    (fun point => (PeriodicPiece.view (1,1) cycle point,wanted n point))

@[nospecialize] private def checks (sixBirth : Bool) (n : Fin 8) : Bool :=
  let (settled,_) := compiled sixBirth n
  let cert := certificate sixBirth n
  cert.checked certRaster sixBirth (indexedSeed n) &&
    outputWindow.all (fun point => cert.checkedProbe (PeriodicPiece.view (1,1) settled point) (1,1) (wanted n point)) &&
    (List.range settled).all (fun cycle => certRaster.checksSlice sixBirth (cycleTime cycle) (indexedSeed n) (readings n cycle))

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem checkedCases (sixBirth : Bool) (n : Fin 8) : checks sixBirth n = true := by
  have life : ∀ n : Fin 8, checks false n = true := by decide +kernel
  have high : ∀ n : Fin 8, checks true n = true := by decide +kernel
  cases sixBirth
  · exact life n
  · exact high n

theorem checkedCertificate (sixBirth : Bool) (n : Fin 8) :
    (certificate sixBirth n).checked certRaster sixBirth (indexedSeed n) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checkedCases sixBirth n)).1).1

private theorem view_add (drift : Point) (a b : Nat) (p : Point) :
    PeriodicPiece.view drift b (PeriodicPiece.view drift a p) = PeriodicPiece.view drift (a+b) p := by
  apply Prod.ext <;>
    simp [PeriodicPiece.view,PeriodicPiece.displacement,add,Int.natCast_add,Int.add_mul,Int.add_assoc]

private theorem read_checked (sixBirth : Bool) (n : Fin 8) (cycle : Nat) (p : Point)
    (atPort : p = (1,1) ∨ 2 ≤ cycle ∧ p ∈ outputWindow) :
    evolve (PlanarRaster.rasterRule sixBirth) (cycleTime cycle) (finitePattern (indexedSeed n))
      (PeriodicPiece.view (1,1) cycle p) = wanted n p := by
  let start := (compiled sixBirth n).1
  let cert := certificate sixBirth n
  have ⟨⟨exactCut,readForever⟩,readBefore⟩ := Bool.and_eq_true_iff.mp (checkedCases sixBirth n) |>.imp Bool.and_eq_true_iff.mp id
  by_cases before : cycle < start
  · apply PlanarRaster.checksSlice_sound (List.all_eq_true.mp readBefore cycle (List.mem_range.mpr before))
      (PeriodicPiece.view (1,1) cycle p,wanted n p)
    apply List.mem_map.mpr
    refine ⟨p,?_,rfl⟩
    by_cases window : 2 ≤ cycle
    · simp only [window,if_true]
      rcases atPort with rfl | ⟨_,inside⟩
      · exact window_iff.mpr (by decide)
      · exact inside
    · simp only [window,if_false,List.mem_singleton]
      exact atPort.elim id (fun evidence => (window evidence.1).elim)
  · have inside : p ∈ outputWindow := atPort.elim (fun equal => equal ▸ (window_iff.mpr (by decide))) And.right
    have good := List.all_eq_true.mp readForever p inside
    have equation := MovingCutCertificate.checkedProbe_exact exactCut good (cycle-start)
    change evolve (PlanarRaster.rasterRule sixBirth) (cycleTime start+4*(cycle-start)) (finitePattern (indexedSeed n))
      (PeriodicPiece.view (1,1) (cycle-start) (PeriodicPiece.view (1,1) start p)) = _ at equation
    have duration : cycleTime start+4*(cycle-start) = cycleTime cycle := by unfold cycleTime; omega
    rw [duration,view_add,show start+(cycle-start) = cycle by omega] at equation
    exact equation

def inputIndex (a b c : Bool) : Fin 8 :=
  ⟨4*a.toNat+2*b.toNat+c.toNat,by cases a <;> cases b <;> cases c <;> decide⟩

theorem inputIndex_seed (a b c : Bool) : indexedSeed (inputIndex a b c) = guardedSeed a b c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem inputIndex_flag (a b c : Bool) : flag (inputIndex a b c) = (a && b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem inputIndex_wanted (a b c : Bool) (p : Point) : wanted (inputIndex a b c) p =
    (a && b && c && finitePattern expectedExit p) := by cases a <;> cases b <;> cases c <;> rfl

private theorem physical_read (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b c : Bool) (cycle : Nat) (p : Point) (valid : p = (1,1) ∨ 2 ≤ cycle ∧ p ∈ outputWindow) :
    evolve rule (9+4*cycle) (guardedInitial a b c) (PeriodicPiece.view (1,1) cycle p) =
      (a && b && c && finitePattern expectedExit p) := by
  have lifeAnswer := read_checked false (inputIndex a b c) cycle p valid
  have highAnswer := read_checked true (inputIndex a b c) cycle p valid
  rw [inputIndex_seed,inputIndex_wanted] at lifeAnswer highAnswer
  rcases supported with rfl | rfl
  · exact lifeAnswer
  · exact highAnswer

/-- The physical moving marker implements AND at every period-four sample
    from the first sample onward, including after the unguarded late hit. -/
theorem marker_forever (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b c : Bool) (cycle : Nat) :
    evolve rule (9+4*cycle) (guardedInitial a b c) (marker cycle) = (a && b && c) := by
  have active : finitePattern expectedExit (1,1) = true := by decide +kernel
  simpa only [marker,active,Bool.and_true] using physical_read rule supported a b c cycle (1,1) (Or.inl rfl)

/-- From time seventeen, the entire moving three-by-three cut agrees
    with the optional output glider at every complete period. -/
theorem window_forever (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b c : Bool) (cycle : Nat) (late : 2 ≤ cycle) :
    agreeWithin 1 (marker cycle) (evolve rule (9+4*cycle) (guardedInitial a b c))
      (fun point => a && b && c && shift ((cycle : Int),cycle) (finitePattern expectedExit) point) := by
  intro p near
  let original := sub p ((cycle : Int),cycle)
  have before : within 1 (1,1) original := by
    simp only [original,sub,marker,PeriodicPiece.view,PeriodicPiece.displacement,add,Prod.fst,Prod.snd] at near ⊢
    omega
  have translate : PeriodicPiece.view (1,1) cycle original = p := by
    apply Prod.ext <;> simp [PeriodicPiece.view,PeriodicPiece.displacement,original,sub,add] <;> omega
  have physical := physical_read rule supported a b c cycle original (Or.inr ⟨late,window_iff.mpr before⟩)
  simpa only [translate,shift,original] using physical

/-- Any local consumer centered on the mark sees exactly the ideal
    optional pulse stencil, including when all relevant cells are dead. -/
theorem centered_consumer (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (consumer : Rule) (a b c : Bool) (cycle : Nat) (late : 2 ≤ cycle) :
    step consumer (evolve rule (9+4*cycle) (guardedInitial a b c)) (marker cycle) =
      step consumer (fun p => a && b && c && finitePattern expectedExit p) (1,1) := by
  rw [step_local consumer (window_forever rule supported a b c cycle late)]
  have shifts : (fun p => a && b && c && shift ((cycle : Int),cycle) (finitePattern expectedExit) p) =
      shift ((cycle : Int),cycle) (fun p => a && b && c && finitePattern expectedExit p) := rfl
  rw [shifts,step_shift]
  have original : sub (marker cycle) ((cycle : Int),cycle) = (1,1) := by
    apply Prod.ext <;> simp [marker,PeriodicPiece.view,PeriodicPiece.displacement,sub,add]
  exact congrArg (step consumer _) original

end CVLab.GuardedGliderOutput

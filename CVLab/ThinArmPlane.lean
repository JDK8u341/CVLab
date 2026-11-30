import CVLab.ThinArmErosion

namespace CVLab

/-- The arm occupies the nonnegative horizontal ray, truncated at the end of the state.
Two independently clamped sites to the west supply zero, one, or two neighbors to the root. -/
def thinPlaneConfig (drive : Fin 3) (state : Bool × List Bool) (p : Point) : Bool :=
  if p = (-1,0) then decide (1 ≤ drive.val)
  else if p = (-1,1) then decide (2 ≤ drive.val)
  else if p.2 = 0 ∧ 0 ≤ p.1 then ((state.1 :: state.2)[p.1.toNat]?).getD false
  else false

private theorem thinPlaneConfig_row (drive : Fin 3) (state : Bool × List Bool) (i : Nat) :
    thinPlaneConfig drive state (i,0) = ((state.1 :: state.2)[i]?).getD false := by
  have nonnegative : (0 : Int) ≤ i := Int.ofNat_zero_le _
  have different : (i : Int) ≠ -1 := by omega
  simp [thinPlaneConfig, nonnegative, different]

private theorem thinPlaneConfig_offRow (drive : Fin 3) (state : Bool × List Bool) (i : Nat)
    (y : Int) (off : y ≠ 0) :
    thinPlaneConfig drive state (i,y) = false := by
  have nonnegative : (0 : Int) ≤ i := Int.ofNat_zero_le _
  have different : (i : Int) ≠ -1 := by omega
  simp [thinPlaneConfig, different, off]

private theorem thinPlane_root (rule : Rule) (drive : Fin 3) (root : Bool) (tail : List Bool) :
    step rule (thinPlaneConfig drive (root,tail)) (0,0) = thinRootUpdate rule drive root (tail.headD false) := by
  have three : drive = 0 ∨ drive = 1 ∨ drive = 2 :=
    (by decide : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2) drive
  rcases three with rfl | rfl | rfl <;> cases tail with
  | nil => rfl
  | cons first trail => cases first <;> rfl

private theorem thinPlane_tail (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (drive : Fin 3) (state : Bool × List Bool) (i : Nat) :
    step rule (thinPlaneConfig drive state) ((i + 1 : Nat),0) =
      (((state.1 :: state.2)[i]?).getD false && ((state.1 :: state.2)[i+1]?).getD false &&
        ((state.1 :: state.2)[i+2]?).getD false) := by
  have west : ((i + 1 : Nat) : Int) + -1 = i := by omega
  have east : ((i + 1 : Nat) : Int) + 1 = ((i + 2 : Nat) : Int) := by omega
  simp only [step, neighborCount, moore, List.filter_cons, add, Prod.fst, Prod.snd, Int.zero_add,
    Int.add_zero, west, east]
  simp only [thinPlaneConfig_row, thinPlaneConfig_offRow _ _ _ _ (by decide : (-1 : Int) ≠ 0),
    thinPlaneConfig_offRow _ _ _ _ (by decide : (1 : Int) ≠ 0), List.filter_cons, Bool.false_eq_true, if_false]
  cases l : ((state.1 :: state.2)[i]?).getD false <;>
    cases c : ((state.1 :: state.2)[i+1]?).getD false <;>
    cases r : ((state.1 :: state.2)[i+2]?).getD false <;>
    rcases supported with rfl | rfl <;> simp [l,c,r,life,highLife]

private theorem erodeArm_length (root : Bool) (tail : List Bool) : (erodeArmTail root tail).length = tail.length := by
  induction tail generalizing root with
  | nil => rfl
  | cons first rest ih => simp [erodeArmTail, ih]

private theorem erodeArm_read (root : Bool) (tail : List Bool) (i : Nat) :
    ((erodeArmTail root tail)[i]?).getD false =
      (((root :: tail)[i]?).getD false && (tail[i]?).getD false && (tail[i+1]?).getD false) := by
  induction tail generalizing root i with
  | nil =>
    cases i <;> simp [erodeArmTail]
  | cons first rest ih =>
    cases i with
    | zero => cases rest <;> rfl
    | succ i =>
      simpa only [erodeArmTail, List.getElem?_cons_succ] using ih first i

def thinPlaneMachine (rule : Rule) : BoundaryMachine (Bool × List Bool) (Fin 3) Bool where
  emit := Prod.fst
  advance drive state :=
    let updated := step rule (thinPlaneConfig drive state)
    (updated (0,0), List.ofFn fun i : Fin state.2.length => updated ((i.val + 1 : Nat),0))

/-- The arithmetic model is the exact planar update for every longitudinal arm length. -/
theorem thinPlaneMachine_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    thinPlaneMachine rule = thinArmMachine (thinRootUpdate rule) := by
  unfold thinPlaneMachine thinArmMachine
  congr 1
  funext drive state
  rcases state with ⟨root,tail⟩
  apply Prod.ext
  · exact thinPlane_root rule drive root tail
  · apply List.ext_getElem
    · simp [erodeArm_length]
    · intro i left right
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem left, ← List.getElem?_eq_getElem right]
      have same :=
        (thinPlane_tail rule supported drive (root,tail) i).trans (erodeArm_read root tail i).symm
      have index : i < tail.length := by simpa using left
      rw [List.getElem?_ofFn, dif_pos index, List.getElem?_eq_getElem right]
      have read : i < (erodeArmTail root tail).length := right
      rw [List.getElem?_eq_getElem read, Option.getD_some] at same
      exact congrArg some same

theorem thinPlane_arm_equiv (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {tailCells : Nat} (a b : ThinArmAt tailCells) :
    (thinPlaneMachine rule).Equivalent a.val b.val ↔ thinArmFixedCode a = thinArmFixedCode b := by
  rw [thinPlaneMachine_exact rule supported]
  exact thinArmFixedCode_exact rule supported a b

theorem thinPlane_arm_minimum (rule : Rule) (supported : rule = life ∨ rule = highLife) {tailCells : Nat}
    (hasTail : 0 < tailCells) (encode : ThinArmAt tailCells → Fin classes)
    (keeps : ∀ a b, encode a = encode b → (thinPlaneMachine rule).Equivalent a.val b.val) :
    tailCells + 3 ≤ classes :=
  thinArmFixedCode_minimum rule supported hasTail encode (fun a b same => by
    rw [← thinPlaneMachine_exact rule supported]
    exact keeps a b same)

end CVLab

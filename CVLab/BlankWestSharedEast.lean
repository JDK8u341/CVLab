import CVLab.SharedEastTwoStep

namespace CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep.SharedEast.BlankWest

/-- The five-bit eastern windows that give live output on the blank west. -/
def live (east : Window) : Bool := east == 15 || east == 30

private theorem live_exact (east : Window) :
    (response (label 0)).testBit east.toNat = live east := by
  revert east
  decide +kernel

def allowed (wanted : Bool) : Check := fun east => live east == wanted

inductive Orientation where
  | start
  | finish
  | either
  deriving DecidableEq, BEq

/-- Count intervening zeros, with three or more capped at three. -/
inductive GapState where
  | before
  | reject
  | after (last : Orientation) (zeros : Fin 4)
  deriving DecidableEq, BEq

def GapState.isOpen : GapState → Bool
  | .reject => false
  | _ => true

def GapState.step (state : GapState) (wanted : Bool) : GapState :=
  match state with
  | .before => if wanted then .after .either 0 else .before
  | .reject => .reject
  | .after last zeros =>
      if wanted then
        match last with
        | .start => .after .finish 0
        | .finish => if zeros == 3 then .after .start 0 else .reject
        | .either => if zeros == 3 then .after .either 0 else .after .finish 0
      else .after last ⟨min 3 (zeros.val+1),by omega⟩

def accepts (word : List Bool) : Bool :=
  (word.foldl GapState.step .before).isOpen

private def related : List (Mask × GapState) :=
  [(65535,.before),(32896,.after .either 0),(34824,.after .either 1),(128,.after .finish 0),
   (41506,.after .either 2),(2056,.after .finish 1),(0,.reject),(54613,.after .either 3),
   (8738,.after .finish 2),(65535,.after .either 3),(21845,.after .finish 3),(32767,.after .finish 3),
   (32768,.after .start 0),(32768,.after .start 1),(32768,.after .start 2),(32768,.after .start 3)]

private def moves (state : Mask × GapState) (bit : Bool) : Mask × GapState :=
  (maskStepBy state.1 (allowed bit),state.2.step bit)

private def member (state : Mask × GapState) : Bool :=
  related.any fun item => decide (item = state)

private theorem member_exact (state : Mask × GapState) : member state = true ↔ state ∈ related := by
  simp only [member,List.any_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨_,known,same⟩ => same ▸ known,fun known => ⟨state,known,rfl⟩⟩

private def checked : Bool :=
  related.all fun state => ((state.1 != 0) == state.2.isOpen) &&
    member (moves state false) && member (moves state true)

private theorem checked_exact : checked = true := by decide +kernel

private theorem agrees (state : Mask × GapState) (bound : state ∈ related) :
    (state.1 != 0) = state.2.isOpen := by
  have certificate := List.all_eq_true.mp checked_exact state bound
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at certificate
  exact certificate.1.1

private theorem preserved (state : Mask × GapState) (bound : state ∈ related) (bit : Bool) :
    moves state bit ∈ related := by
  have certificate := List.all_eq_true.mp checked_exact state bound
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at certificate
  apply (member_exact _).mp
  cases bit
  · exact certificate.1.2
  · exact certificate.2

private theorem scan_agrees (word : List Bool) (state : Mask × GapState) (bound : state ∈ related) :
    (scan state.1 (word.map allowed) != 0) = (word.foldl GapState.step state.2).isOpen := by
  induction word generalizing state with
  | nil => exact agrees state bound
  | cons bit rest prior => exact prior (moves state bit) (preserved state bound bit)

private theorem schedule (wanted : Fin height → Bool) :
    (List.ofFn wanted).map allowed = List.ofFn (fun row => allowed (wanted row)) := by
  induction height with
  | zero => rfl
  | succ height prior => simp only [List.ofFn_succ,List.map_cons,prior]

theorem accepts_exact (high : Bool) (wanted : Fin height → Bool) :
    accepts (List.ofFn wanted) = true ↔
      ∃ east : Int → Row 1, ∀ row, measured high (fun _ => false) east row = wanted row := by
  have sameCheck : checksFor (fun _ => false) (fun row value => value == wanted row) =
      fun row => allowed (wanted row) := by
    funext row east
    have empty : slice (fun _ => false) row = 0 := by
      change pack (fun _ : Fin 5 => false) = (0 : Window)
      decide +kernel
    simp only [checksFor,empty,live_exact,allowed]
  have lookup := verify_exact high (fun _ => false) (fun row value => value == wanted row)
  rw [verify,sameCheck,← schedule wanted] at lookup
  have equivalence := scan_agrees (List.ofFn wanted) (allTails,.before) (by simp [allTails,related])
  rw [equivalence] at lookup
  simpa only [accepts,beq_iff_eq] using lookup


private theorem accepts_scan (word : List Bool) :
    (scan allTails (word.map allowed) != 0) = accepts word :=
  scan_agrees word (allTails,.before) (by simp [allTails,related])

theorem factor_closed (before middle after : List Bool) (valid : accepts (before ++ middle ++ after) = true) :
    accepts middle = true := by
  rw [← accepts_scan,bne_iff_ne] at valid ⊢
  simp only [List.map_append] at valid
  exact accepted_subsegment _ _ _ valid

private def longPair : List Bool := [false,false,false,true,false,false,false,true]

private def longPairs : Nat → List Bool
  | 0 => []
  | n+1 => longPair ++ longPairs n

private theorem longPairs_length (n : Nat) : (longPairs n).length = 8*n := by
  induction n with
  | zero => rfl
  | succ n prior =>
    rw [longPairs,List.length_append,prior]
    change 8+8*n = 8*(n+1)
    omega

private theorem longPairs_fold (n : Nat) (state : GapState)
    (cycle : longPair.foldl GapState.step state = state) :
    (longPairs n).foldl GapState.step state = state := by
  induction n with
  | zero => rfl
  | succ n prior => rw [longPairs,List.foldl_append,cycle,prior]

/-- Force two short gaps whose marker pairs have opposite parity. -/
def obstruction (n : Nat) : List Bool := [true,true] ++ longPairs n ++ [true]

theorem obstruction_length (n : Nat) : (obstruction n).length = 8*n+3 := by
  simp only [obstruction,List.length_append,longPairs_length,List.length_cons,List.length_nil]
  omega

theorem obstruction_rejected (n : Nat) : accepts (obstruction n) = false := by
  unfold accepts obstruction
  simp only [List.foldl_append]
  change (([true] : List Bool).foldl GapState.step
    ((longPairs n).foldl GapState.step (.after .finish 0))).isOpen = false
  rw [longPairs_fold n _ (by decide +kernel)]
  rfl

private theorem remove_right (n : Nat) : accepts ([true,true] ++ longPairs n) = true := by
  unfold accepts
  rw [List.foldl_append]
  change ((longPairs n).foldl GapState.step (.after .finish 0)).isOpen = true
  rw [longPairs_fold n _ (by decide +kernel)]
  rfl

private theorem remove_left (n : Nat) : accepts ([true] ++ longPairs n ++ [true]) = true := by
  unfold accepts
  simp only [List.foldl_append]
  change (([true] : List Bool).foldl GapState.step
    ((longPairs n).foldl GapState.step (.after .either 0))).isOpen = true
  rw [longPairs_fold n _ (by decide +kernel)]
  rfl

theorem obstruction_proper_factor (n : Nat) (before middle after : List Bool)
    (factor : obstruction n = before ++ middle ++ after)
    (proper : middle.length < (obstruction n).length) : accepts middle = true := by
  cases before with
  | nil =>
    simp only [List.nil_append] at factor
    have nonempty : after ≠ [] := by
      intro empty
      rw [empty,List.append_nil] at factor
      rw [factor] at proper
      omega
    have shorter := congrArg List.dropLast factor
    unfold obstruction at shorter
    rw [List.dropLast_concat,List.dropLast_append_of_ne_nil nonempty] at shorter
    have legal := remove_right n
    rw [shorter] at legal
    exact factor_closed [] middle after.dropLast legal
  | cons head tail =>
    have shorter := congrArg List.tail factor
    change [true] ++ longPairs n ++ [true] = tail ++ middle ++ after at shorter
    have legal := remove_left n
    rw [shorter] at legal
    exact factor_closed tail middle after legal

/-- No uniform bound on consecutive subword tests decides this joint interface. -/
theorem no_fixed_segment_bound (bound : Nat) :
    ∃ word : List Bool, accepts word = false ∧
      ∀ before middle after, word = before ++ middle ++ after → middle.length ≤ bound → accepts middle = true := by
  refine ⟨obstruction bound,obstruction_rejected _,fun before middle after factor short => ?_⟩
  apply obstruction_proper_factor _ _ _ _ factor
  rw [obstruction_length]
  omega


def Realizes (high : Bool) (word : List Bool) : Prop :=
  ∃ east : Int → Row 1, ∀ row : Fin word.length,
    measured high (fun _ => false) east row = word[row.val]

theorem realizes_iff (high : Bool) (word : List Bool) :
    Realizes high word ↔ accepts word = true := by
  let wanted : Fin word.length → Bool := fun j => word[j.val]
  have packed : List.ofFn wanted = word := by
    apply List.ext_getElem
    · simp
    · intros
      simp only [List.getElem_ofFn,wanted]
  have identified := accepts_exact high wanted
  rw [packed] at identified
  exact identified.symm

theorem physical_obstructions (high : Bool) (n : Nat) :
    ¬ Realizes high (obstruction n) ∧
      ∀ before middle after, obstruction n = before ++ middle ++ after →
        middle.length < (obstruction n).length → Realizes high middle := by
  constructor
  · intro can
    have accepted := (realizes_iff high _).mp can
    rw [obstruction_rejected] at accepted
    cases accepted
  · intro before middle after part shorter
    exact (realizes_iff high middle).mpr (obstruction_proper_factor n before middle after part shorter)

end CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep.SharedEast.BlankWest

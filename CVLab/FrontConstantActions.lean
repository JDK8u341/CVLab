import CVLab.FrontShortTailPhase

namespace CVLab.FrontFifth.History

open PeriodicColumns (liveInterval)

def Code.replayBlocks (c : Code t) : List FrontStream.Block :=
  match c with
  | .inl long => [⟨true,long.val+7⟩]
  | .inr ⟨count,none⟩ => [⟨true,count.val⟩]
  | .inr ⟨count,some (left,right)⟩ =>
    [⟨true,2*t-7+right.val-left.val⟩,⟨false,7-right.val-count.val⟩,⟨true,count.val⟩]

private theorem replay_one (n : Nat) (z : Int) (past : z < 0) :
    advancePast blankFuture [⟨true,n⟩] z = canonical n z := by
  simp only [advancePast,List.foldl_cons,List.foldl_nil,afterSegment,blankFuture,canonical,liveInterval]
  by_cases dead : (n : Int)+z < 0
  · rw [if_pos dead]
    exact (decide_eq_false (by omega)).symm
  · rw [if_neg dead]
    exact (decide_eq_true (by omega)).symm

private theorem replay_two (width gap count : Nat) (z : Int) (past : z < 0) :
    advancePast blankFuture [⟨true,width⟩,⟨false,gap⟩,⟨true,count⟩] z =
      (liveInterval (-(width : Int)-gap-count) (-(gap : Int)-count-1) z || canonical count z) := by
  simp only [advancePast,List.foldl_cons,List.foldl_nil,afterSegment,blankFuture]
  by_cases recent : (count : Int)+z < 0
  · rw [if_pos recent]
    have dark : canonical count z = false := decide_eq_false (by omega)
    rw [dark,Bool.or_false]
    by_cases insideGap : (gap : Int)+((count : Int)+z) < 0
    · rw [if_pos insideGap]
      by_cases earlier : (width : Int)+((gap : Int)+((count : Int)+z)) < 0
      · rw [if_pos earlier]
        exact (decide_eq_false (by omega)).symm
      · rw [if_neg earlier]
        exact (decide_eq_true (by omega)).symm
    · rw [if_neg insideGap]
      exact (decide_eq_false (by omega)).symm
  · rw [if_neg recent]
    have lit : canonical count z = true := decide_eq_true (by omega)
    rw [lit,Bool.or_true]

theorem Code.replayBlocks_exact (c : Code t) (late : 12 ≤ t) (z : Int) (past : z < 0) :
    advancePast blankFuture c.replayBlocks z = c.representative t z := by
  cases c with
  | inl long => exact replay_one _ z past
  | inr short =>
    obtain ⟨count,older⟩ := short
    cases older with
    | none => exact replay_one _ z past
    | some pair =>
      obtain ⟨left,right⟩ := pair
      have loBound := left.isLt
      have hiBound := right.isLt
      let width := 2*t-7+right.val-left.val
      let gap := 7-right.val-count.val
      have lo : -(width : Int)-(gap : Int)-(count.val : Int) = (left.val : Int)-2*(t : Int) := by
        dsimp [width,gap]
        omega
      have hi : -(gap : Int)-(count.val : Int)-1 = (right.val : Int)-8 := by dsimp [gap]; omega
      change advancePast blankFuture [⟨true,width⟩,⟨false,gap⟩,⟨true,count.val⟩] z =
        (liveInterval ((left.val : Int)-2*(t : Int)) ((right.val : Int)-8) z || canonical count.val z)
      rw [replay_two width gap count.val z past,lo,hi]

/-- Clear the incoming history, then replay at most two live intervals. -/
def Code.constantInput (c : Code t) : List FrontStream.Block :=
  ⟨false,8⟩ :: c.replayBlocks

theorem Code.constantInput_length (c : Code t) : c.constantInput.length ≤ 4 := by
  cases c with
  | inl _ => simp [constantInput,replayBlocks]
  | inr short =>
    obtain ⟨_,older⟩ := short
    cases older <;> simp [constantInput,replayBlocks]

theorem blank_stable (n : Nat) : afterSegment blankFuture (fun _ => false) n = blankFuture := by
  funext z
  simp [afterSegment,blankFuture]

theorem Segment.GuardedAdvance.constantInput_exact (machine : Segment.GuardedAdvance α) (late : 12 ≤ t)
    (raw : Code t) (start target : α) (witness : raw.representative t = machine.witness target)
    (reset : machine.appendBlock start false 8 = machine.encode blankFuture)
    (encode_past : ∀ a b : Int → Bool, (∀ z, z < 0 → a z = b z) → machine.encode a = machine.encode b) :
    machine.advance start raw.constantInput = target := by
  change machine.advance (machine.appendBlock start false 8) raw.replayBlocks = target
  rw [reset,machine.advance_encode,← machine.roundtrip target,← witness]
  exact encode_past _ _ (raw.replayBlocks_exact late)

def BlockProgram.constantInput (program : BlockProgram high t) (target : CompactCode high t) :
    List FrontStream.Block :=
  (program.witness target).constantInput

/-- Every history number is the output of a constant action. -/
theorem BlockProgram.constantInput_exact (program : BlockProgram high t) (late : 28 ≤ t)
    (start target : CompactCode high t) :
    program.advance late start (program.constantInput target) = target := by
  apply (Segment.fiveAdvance program late).constantInput_exact (by omega) (program.witness target) start target rfl
  · change program.appendBlock late start false 8 = program.catalog.encode blankFuture
    calc
      _ = program.appendBlock late (program.catalog.encode blankFuture) false 8 := by
        rw [program.appendBlock_dead late start (by decide),program.appendBlock_dead late _ (by decide)]
      _ = _ := by rw [program.appendBlock_encode,blank_stable]
  · intro a b agree
    apply (program.catalog.encode_eq_iff late a b).mpr
    intro future i
    congr 1
    funext z
    by_cases past : z < 0
    · simp only [FrontPair.join,if_pos past,agree z past]
    · simp only [FrontPair.join,if_neg past]

end CVLab.FrontFifth.History

namespace CVLab.FrontSixth.History

open FrontFifth.History (afterSegment blankFuture blank_stable)

def BlockProgram.constantInput (program : BlockProgram high t) (target : CompactCode high t) :
    List FrontStream.Block :=
  (program.witness target).constantInput

theorem BlockProgram.constantInput_exact (program : BlockProgram high t) (late : 60 ≤ t)
    (start target : CompactCode high t) :
    program.advance late start (program.constantInput target) = target := by
  apply (program.guarded late).constantInput_exact (by omega) (program.witness target) start target rfl
  · change program.appendBlock late start false 8 = program.catalog.encode blankFuture
    calc
      _ = program.appendBlock late (program.catalog.encode blankFuture) false 8 := by
        rw [program.appendBlock_dead late start (by decide),program.appendBlock_dead late _ (by decide)]
      _ = _ := by rw [program.appendBlock_encode,blank_stable]
  · intro a b agree
    apply (program.catalog.encode_eq_iff late a b).mpr
    intro future i
    congr 1
    funext z
    by_cases past : z < 0
    · simp only [FrontPair.join,if_pos past,agree z past]
    · simp only [FrontPair.join,if_neg past]

end CVLab.FrontSixth.History

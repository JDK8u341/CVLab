import CVLab.PackedPlanarReplay
import CVLab.LocalLinearLifting

namespace CVLab.PlanarRaster

private theorem read_union (box : PlanarRaster) (a b : BitVec box.capacity) :
    box.read (a ||| b) = configOr (box.read a) (box.read b) := by
  funext p
  by_cases inside : box.contains p <;>
    simp [read,configOr,inside,BitVec.getLsbD_or]

/-- Replay each constituent of a pair on the whole plane, and check the
    one-step superposition law at each frame reached independently. -/
private def pairSteps (box : PlanarRaster) (high : Bool) :
    Nat → BitVec box.capacity → BitVec box.capacity → Bool
  | 0, _, _ => true
  | time+1, left, right =>
    match box.replay high 1 left, box.replay high 1 right, box.replay high 1 (left ||| right) with
    | some a,some b,some joined => (joined == (a ||| b)) && box.pairSteps high time a b
    | _,_,_ => false

def PairStep (rule : Rule) (a b : Config) : Prop :=
  step rule (configOr a b) = configOr (step rule a) (step rule b)

theorem PairStep.shift {rule : Rule} {a b : Config} (valid : PairStep rule a b) (d : Point) :
    PairStep rule (CVLab.shift d a) (CVLab.shift d b) := by
  change step rule (CVLab.shift d (configOr a b)) =
    configOr (step rule (CVLab.shift d a)) (step rule (CVLab.shift d b))
  rw [step_shift,step_shift,step_shift,valid]
  rfl

private theorem pairSteps_sound (box : PlanarRaster) (high : Bool) (time : Nat)
    (left right : BitVec box.capacity) (pass : box.pairSteps high time left right = true) :
    ∀ tick < time, PairStep (rasterRule high)
      (evolve (rasterRule high) tick (box.read left)) (evolve (rasterRule high) tick (box.read right)) := by
  induction time generalizing left right with
  | zero => intro tick before; omega
  | succ time prior =>
    simp only [pairSteps] at pass
    cases a : box.replay high 1 left <;> rw [a] at pass
    · contradiction
    rename_i leftNext
    cases b : box.replay high 1 right <;> rw [b] at pass
    · contradiction
    rename_i rightNext
    cases together : box.replay high 1 (left ||| right) <;> rw [together] at pass
    · contradiction
    rename_i joined
    obtain ⟨same,rest⟩ := Bool.and_eq_true_iff.mp pass
    have aStep : step (rasterRule high) (box.read left) = box.read leftNext :=
      box.replay_exact high 1 _ _ a
    have bStep : step (rasterRule high) (box.read right) = box.read rightNext :=
      box.replay_exact high 1 _ _ b
    intro tick before
    cases tick with
    | zero =>
      unfold PairStep
      rw [evolve,evolve,aStep,bStep,← read_union,← read_union,← beq_iff_eq.mp same]
      exact box.replay_exact high 1 _ _ together
    | succ tick =>
      have relay (word next : BitVec box.capacity)
          (nextStep : step (rasterRule high) (box.read word) = box.read next) :
          evolve (rasterRule high) (tick+1) (box.read word) =
            evolve (rasterRule high) tick (box.read next) := by
        rw [show tick+1 = 1+tick by omega,evolve_add]
        change evolve (rasterRule high) tick (step (rasterRule high) (box.read word)) = _
        rw [nextStep]
      rw [relay left leftNext aStep,relay right rightNext bStep]
      exact prior _ _ rest tick (by omega)

@[nospecialize] def checksPairSteps (box : PlanarRaster) (high : Bool) (time : Nat)
    (left right : List Point) : Bool :=
  left.all (fun p => decide (box.contains p)) && right.all (fun p => decide (box.contains p)) &&
    box.pairSteps high time (box.encode left) (box.encode right)

theorem checksPairSteps_sound {box : PlanarRaster} {high : Bool} {time : Nat} {left right : List Point}
    (checked : box.checksPairSteps high time left right = true) :
    ∀ tick < time, PairStep (rasterRule high)
      (evolve (rasterRule high) tick (finitePattern left)) (evolve (rasterRule high) tick (finitePattern right)) := by
  have ⟨⟨a,b⟩,pass⟩ := Bool.and_eq_true_iff.mp checked |>.imp Bool.and_eq_true_iff.mp id
  rw [← box.encode_exact left (fun p member => of_decide_eq_true (List.all_eq_true.mp a p member)),
    ← box.encode_exact right (fun p member => of_decide_eq_true (List.all_eq_true.mp b p member))]
  exact box.pairSteps_sound high time _ _ pass

/-- Check a disagreement after one joint step from two independently
    evolved inputs. The witness does not assume prior pair compatibility. -/
@[nospecialize] def checksPairConflict (box : PlanarRaster) (high : Bool) (time : Nat)
    (left right : List Point) (site : Point) : Bool :=
  left.all (fun p => decide (box.contains p)) && right.all (fun p => decide (box.contains p)) &&
    (match box.replay high time (box.encode left),box.replay high time (box.encode right) with
      | some a,some b =>
        match box.replay high 1 a,box.replay high 1 b,box.replay high 1 (a ||| b) with
        | some aNext,some bNext,some jointNext =>
          box.read jointNext site != (box.read aNext site || box.read bNext site)
        | _,_,_ => false
      | _,_ => false)

theorem checksPairConflict_sound {box : PlanarRaster} {high : Bool} {time : Nat} {left right : List Point}
    {site : Point} (checked : box.checksPairConflict high time left right site = true) :
    let a := evolve (rasterRule high) time (finitePattern left)
    let b := evolve (rasterRule high) time (finitePattern right)
    step (rasterRule high) (configOr a b) site ≠
      configOr (step (rasterRule high) a) (step (rasterRule high) b) site := by
  unfold checksPairConflict at checked
  have ⟨⟨fitsA,fitsB⟩,passes⟩ := Bool.and_eq_true_iff.mp checked |>.imp Bool.and_eq_true_iff.mp id
  cases a : box.replay high time (box.encode left) <;> rw [a] at passes
  · contradiction
  rename_i aWord
  cases b : box.replay high time (box.encode right) <;> rw [b] at passes
  · contradiction
  rename_i bWord
  change (match box.replay high 1 aWord,box.replay high 1 bWord,box.replay high 1 (aWord ||| bWord) with
    | some aNext,some bNext,some jointNext =>
      box.read jointNext site != (box.read aNext site || box.read bNext site)
    | _,_,_ => false) = true at passes
  cases aStep : box.replay high 1 aWord <;> rw [aStep] at passes
  · contradiction
  rename_i aNext
  cases bStep : box.replay high 1 bWord <;> rw [bStep] at passes
  · contradiction
  rename_i bNext
  cases both : box.replay high 1 (aWord ||| bWord) <;> rw [both] at passes
  · contradiction
  rename_i bothNext
  have aExact := box.replay_exact high time _ _ a
  have bExact := box.replay_exact high time _ _ b
  rw [box.encode_exact left (fun p mem => of_decide_eq_true (List.all_eq_true.mp fitsA p mem))] at aExact
  rw [box.encode_exact right (fun p mem => of_decide_eq_true (List.all_eq_true.mp fitsB p mem))] at bExact
  have aUpdate : step (rasterRule high) (box.read aWord) = box.read aNext := box.replay_exact high 1 _ _ aStep
  have bUpdate : step (rasterRule high) (box.read bWord) = box.read bNext := box.replay_exact high 1 _ _ bStep
  have combined : step (rasterRule high) (configOr (box.read aWord) (box.read bWord)) = box.read bothNext := by
    rw [← read_union]
    exact box.replay_exact high 1 _ _ both
  simp only [aExact,bExact,combined,aUpdate,bUpdate]
  exact bne_iff_ne.mp passes

end CVLab.PlanarRaster

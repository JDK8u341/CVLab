import CVLab.QuotientRuns

namespace CVLab.QuotaBoxSearch

structure Band where
  mass : Nat
  lo : Nat
  hi : Nat
  positive : 0 < lo
  ordered : lo ≤ hi

abbrev Box := List Band

def dims (box : Box) : List Nat := box.map Band.mass
def lows (box : Box) : List Nat := box.map Band.lo
def highs (box : Box) : List Nat := box.map Band.hi

def span (box : Box) : Nat := (box.map fun b => b.hi-b.lo).sum

def Contains : Box → List Nat → Prop
  | [], [] => True
  | b::bs, x::xs => b.lo ≤ x ∧ x ≤ b.hi ∧ Contains bs xs
  | _, _ => False

def Le : List Nat → List Nat → Prop
  | [], [] => True
  | x::xs, y::ys => x ≤ y ∧ Le xs ys
  | _, _ => False

theorem lows_in (box : Box) : Contains box (lows box) := by
  induction box with
  | nil => trivial
  | cons b rest ih => exact ⟨Nat.le_refl _,b.ordered,ih⟩

theorem highs_in (box : Box) : Contains box (highs box) := by
  induction box with
  | nil => trivial
  | cons b rest ih => exact ⟨b.ordered,Nat.le_refl _,ih⟩

theorem lower (box : Box) (xs : List Nat) (fits : Contains box xs) : Le (lows box) xs := by
  induction box generalizing xs with
  | nil => cases xs <;> exact fits
  | cons b rest ih =>
    cases xs with
    | nil => exact False.elim fits
    | cons x tail => exact ⟨fits.1,ih tail fits.2.2⟩

theorem upper (box : Box) (xs : List Nat) (fits : Contains box xs) : Le xs (highs box) := by
  induction box generalizing xs with
  | nil => cases xs <;> exact fits
  | cons b rest ih =>
    cases xs with
    | nil => exact False.elim fits
    | cons x tail => exact ⟨fits.2.1,ih tail fits.2.2⟩

theorem sum_le (xs ys : List Nat) (ordered : Le xs ys) : xs.sum ≤ ys.sum := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    cases ys with
    | nil => exact False.elim ordered
    | cons y tail => exact Nat.add_le_add ordered.1 (ih tail ordered.2)

def quotient (box : Box) (xs : List Nat) : List Nat := List.zipWith Nat.div (dims box) xs

private def Band.cap (b : Band) (spare : Nat) : Band :=
  ⟨b.mass,b.lo,min b.hi (b.lo+spare),b.positive,Nat.le_min.mpr ⟨b.ordered,Nat.le_add_right ..⟩⟩

/-- Spend all the spare budget on each coordinate separately to get a safe upper corner. -/
def clip (box : Box) (budget : Nat) : Box := box.map (fun b => b.cap (budget-(lows box).sum))

private theorem clip_lows (box : Box) (budget : Nat) : lows (clip box budget) = lows box := by
  simp [clip,lows,List.map_map,Function.comp_def,Band.cap]

private theorem clip_dims (box : Box) (budget : Nat) : dims (clip box budget) = dims box := by
  simp [clip,dims,List.map_map,Function.comp_def,Band.cap]

private theorem clip_span (box : Box) (budget : Nat) : span (clip box budget) ≤ span box := by
  have bound (spare : Nat) : span (box.map (fun b => b.cap spare)) ≤ span box := by
    induction box with
    | nil => exact Nat.le_refl _
    | cons b rest ih =>
      change min b.hi (b.lo+spare)-b.lo+span (rest.map (fun a => a.cap spare)) ≤ b.hi-b.lo+span rest
      exact Nat.add_le_add (Nat.sub_le_sub_right (Nat.min_le_left ..) _) ih
  exact bound _

private theorem clip_subset (box : Box) (xs : List Nat) (budget : Nat) :
    Contains (clip box budget) xs → Contains box xs := by
  have subset (spare : Nat) (xs : List Nat) :
      Contains (box.map (fun b => b.cap spare)) xs → Contains box xs := by
    induction box generalizing xs with
    | nil => exact id
    | cons b rest ih =>
      cases xs with
      | nil => exact id
      | cons x tail =>
        rintro ⟨lo,high,restFits⟩
        exact ⟨lo,Nat.le_trans high (Nat.min_le_left ..),ih tail restFits⟩
  exact subset _ xs

private theorem clip_covers (box : Box) (xs : List Nat) (budget : Nat)
    (member : Contains box xs) (fits : xs.sum ≤ budget) : Contains (clip box budget) xs := by
  have spare (box : Box) (xs : List Nat) (k : Nat) (member : Contains box xs)
      (total : xs.sum ≤ (lows box).sum+k) : Contains (box.map (fun b => b.cap k)) xs := by
    induction box generalizing xs with
    | nil => exact member
    | cons b rest ih =>
      cases xs with
      | nil => exact False.elim member
      | cons x tail =>
        obtain ⟨lo,hi,tailFits⟩ := member
        have bound := sum_le _ _ (lower rest tail tailFits)
        change x+tail.sum ≤ b.lo+(lows rest).sum+k at total
        have xBound : x ≤ b.lo+k := by omega
        have tailBound : tail.sum ≤ (lows rest).sum+k := by omega
        exact ⟨lo,Nat.le_min.mpr ⟨hi,xBound⟩,ih tail tailFits tailBound⟩
  have bound : (lows box).sum ≤ xs.sum := sum_le _ _ (lower box xs member)
  exact spare box xs (budget-(lows box).sum) member (by omega)

private def Band.rightStart (b : Band) : Nat :=
  let mid := (b.lo+b.hi)/2
  let edge := QuotientRuns.next b.mass mid (b.hi+1)
  if edge ≤ b.hi then edge else QuotientRuns.first b.mass b.hi

private theorem Band.rightStart_range (b : Band) (variation : b.mass/b.lo ≠ b.mass/b.hi) :
    b.lo < b.rightStart ∧ b.rightStart ≤ b.hi := by
  let mid := (b.lo+b.hi)/2
  have room := b.ordered
  have atLo : b.lo ≤ mid := by dsimp [mid]; omega
  have atHi : mid ≤ b.hi := by dsimp [mid]; omega
  have edge := QuotientRuns.next_gt b.mass mid (b.hi+1) (Nat.lt_succ_of_le atHi)
  unfold rightStart
  dsimp only
  split
  · exact ⟨Nat.lt_of_le_of_lt atLo edge,‹_›⟩
  · have choose := QuotientRuns.first_le b.mass b.hi (Nat.lt_of_lt_of_le b.positive room)
    have quo := QuotientRuns.first_exact b.mass b.hi (Nat.lt_of_lt_of_le b.positive room)
    refine ⟨?_,choose⟩
    by_cases earlier : QuotientRuns.first b.mass b.hi ≤ b.lo
    · have down : b.mass/b.lo ≤ b.mass/QuotientRuns.first b.mass b.hi :=
        Nat.div_le_div_left earlier (QuotientRuns.first_pos ..)
      have up : b.mass/b.hi ≤ b.mass/b.lo := Nat.div_le_div_left room b.positive
      rw [quo] at down
      exact False.elim (variation (Nat.le_antisymm down up))
    · exact Nat.lt_of_not_ge earlier

private theorem Band.rightStart_drops (b : Band) (variation : b.mass/b.lo ≠ b.mass/b.hi) :
    b.mass/b.rightStart < b.mass/(b.rightStart-1) := by
  let mid := (b.lo+b.hi)/2
  let edge := QuotientRuns.next b.mass mid (b.hi+1)
  have ordered := b.ordered
  have lowMid : b.lo ≤ mid := by dsimp [mid]; omega
  have highMid : mid ≤ b.hi := by dsimp [mid]; omega
  have midPos := Nat.lt_of_lt_of_le b.positive lowMid
  have midBefore : mid < edge := QuotientRuns.next_gt _ _ _ (Nat.lt_succ_of_le highMid)
  have startRange := b.rightStart_range variation
  unfold rightStart at startRange ⊢
  dsimp only at startRange ⊢
  by_cases fits : edge ≤ b.hi
  · rw [if_pos fits]
    have same := QuotientRuns.within b.mass mid (b.hi+1) (edge-1) midPos
      (by omega) (by omega)
    rw [same]
    exact QuotientRuns.across _ _ _ (Nat.lt_succ_of_le fits)
  · rw [if_neg fits] at startRange ⊢
    let k := QuotientRuns.first b.mass b.hi
    have loAt : b.lo < k := startRange.1
    have positive : 0 < k-1 := by have := b.positive; omega
    have descending : b.mass/k ≤ b.mass/(k-1) :=
      Nat.div_le_div_left (Nat.sub_le ..) positive
    apply Nat.lt_of_le_of_ne descending
    intro same
    have equal := QuotientRuns.first_exact b.mass b.hi (Nat.lt_of_lt_of_le b.positive ordered)
    have impossible : k ≤ k-1 := QuotientRuns.first_minimal b.mass b.hi (k-1) positive (same.symm.trans equal)
    omega

/-- Split the first varying quotient coordinate at a quotient boundary. -/
def split : Box → Option (Box × Box)
  | [] => none
  | b::rest =>
    if diff : b.mass/b.lo ≠ b.mass/b.hi then
      let k := b.rightStart
      let band := b.rightStart_range diff
      some (⟨b.mass,b.lo,k-1,b.positive,Nat.le_sub_one_of_lt band.1⟩::rest,
        ⟨b.mass,k,b.hi,Nat.lt_trans b.positive band.1,band.2⟩::rest)
    else
      (split rest).map (fun (left,right) => (b::left,b::right))

private theorem split_empty (box : Box) (ended : split box = none) :
    quotient box (lows box) = quotient box (highs box) := by
  induction box with
  | nil => rfl
  | cons b rest ih =>
    unfold split at ended
    split at ended
    · contradiction
    · rename_i same
      change b.mass/b.lo :: quotient rest (lows rest) = b.mass/b.hi :: quotient rest (highs rest)
      have eq : b.mass/b.lo = b.mass/b.hi := Classical.byContradiction same
      have tail : split rest = none := by
        cases h : split rest with
        | none => rfl
        | some cut => simp [h] at ended
      rw [eq,ih tail]

private theorem split_exact {box left right : Box} (found : split box = some (left,right)) :
    (∀ xs, Contains box xs ↔ Contains left xs ∨ Contains right xs) ∧
      dims left = dims box ∧ dims right = dims box ∧
      span left < span box ∧ span right < span box := by
  induction box generalizing left right with
  | nil => contradiction
  | cons b rest ih =>
    by_cases diff : b.mass/b.lo ≠ b.mass/b.hi
    · have range := b.rightStart_range diff
      unfold split at found
      simp only [dif_pos diff] at found
      obtain ⟨l,r⟩ := Prod.mk.inj (Option.some.inj found)
      subst left
      subst right
      refine ⟨?_,rfl,rfl,?_,?_⟩
      · intro xs
        cases xs with
        | nil => simp [Contains]
        | cons x ys =>
          simp only [Contains]
          constructor
          · rintro ⟨lo,hi,tail⟩
            by_cases first : x < b.rightStart
            · exact .inl ⟨lo,Nat.le_sub_one_of_lt first,tail⟩
            · exact .inr ⟨Nat.le_of_not_gt first,hi,tail⟩
          · rintro (⟨lo,hi,tail⟩ | ⟨lo,hi,tail⟩)
            · exact ⟨lo,by omega,tail⟩
            · exact ⟨by omega,hi,tail⟩
      · change b.rightStart-1-b.lo+span rest < b.hi-b.lo+span rest
        omega
      · change b.hi-b.rightStart+span rest < b.hi-b.lo+span rest
        omega
    · unfold split at found
      rw [dif_neg diff] at found
      obtain ⟨⟨p,q⟩,deeper,same⟩ := Option.map_eq_some'.mp found
      obtain ⟨l,r⟩ := Prod.mk.inj same
      subst left
      subst right
      obtain ⟨covers,shapeA,shapeB,spanA,spanB⟩ := ih deeper
      refine ⟨?_,congrArg (b.mass :: ·) shapeA,congrArg (b.mass :: ·) shapeB,?_ ,?_⟩
      · intro xs
        cases xs with
        | nil => simp [Contains]
        | cons x ys =>
          simp only [Contains,covers ys,and_or_left]
      · exact Nat.add_lt_add_left spanA _
      · exact Nat.add_lt_add_left spanB _

/-- No quotient vector occurs in both children of a split. -/
theorem split_distinct_quotients {box left right : Box} (found : split box = some (left,right))
    {x y : List Nat} (fitsX : Contains left x) (fitsY : Contains right y) :
    quotient box x ≠ quotient box y := by
  induction box generalizing left right x y with
  | nil => contradiction
  | cons b rest ih =>
    by_cases diff : b.mass/b.lo ≠ b.mass/b.hi
    · unfold split at found
      simp only [dif_pos diff] at found
      obtain ⟨l,r⟩ := Prod.mk.inj (Option.some.inj found)
      subst left
      subst right
      cases x with
      | nil => exact False.elim fitsX
      | cons a xs =>
        cases y with
        | nil => exact False.elim fitsY
        | cons c ys =>
          have leftBound : b.mass/(b.rightStart-1) ≤ b.mass/a :=
            Nat.div_le_div_left fitsX.2.1 (Nat.lt_of_lt_of_le b.positive fitsX.1)
          have rightBound : b.mass/c ≤ b.mass/b.rightStart := Nat.div_le_div_left fitsY.1
            (Nat.lt_trans b.positive (b.rightStart_range diff).1)
          have distinct := Nat.lt_of_le_of_lt rightBound (Nat.lt_of_lt_of_le (b.rightStart_drops diff) leftBound)
          exact fun equal => (Nat.ne_of_lt distinct) (List.cons.inj equal).1.symm
    · unfold split at found
      rw [dif_neg diff] at found
      obtain ⟨⟨p,q⟩,deeper,same⟩ := Option.map_eq_some'.mp found
      obtain ⟨l,r⟩ := Prod.mk.inj same
      subst left
      subst right
      cases x with
      | nil => exact False.elim fitsX
      | cons a xs =>
        cases y with
        | nil => exact False.elim fitsY
        | cons c ys =>
          exact fun equal => ih deeper fitsX.2.2 fitsY.2.2 (List.cons.inj equal).2

def MonotoneOn (cost : List Nat → Nat) (box : Box) : Prop :=
  ∀ x y, Contains box x → Contains box y → Le x y → cost y ≤ cost x

def StableOn (cost : List Nat → Nat) (box : Box) : Prop :=
  ∀ x y, Contains box x → Contains box y → quotient box x = quotient box y → cost x = cost y

structure Result where
  point : Option (List Nat)
  visited : Nat
  calls : Nat
  budgetCuts : Nat
  optimisticCuts : Nat
  deriving Repr

private def Result.left (prior : Result) (extra : Nat) : Result :=
  ⟨prior.point,prior.visited+1,prior.calls+extra,prior.budgetCuts,prior.optimisticCuts⟩

private def Result.both (first second : Result) (extra : Nat) : Result :=
  ⟨second.point,first.visited+second.visited+1,first.calls+second.calls+extra,
    first.budgetCuts+second.budgetCuts,first.optimisticCuts+second.optimisticCuts⟩

/-- Depth-first bounded search. The stack keeps only interval boxes and the current witness. -/
def solveFuel (cost : List Nat → Nat) (budget target : Nat) : Nat → Box → Result
  | 0, _ => ⟨none,0,0,0,0⟩
  | fuel+1, box =>
    if budget < (lows box).sum then ⟨none,1,0,1,0⟩
    else
      let small := clip box budget
      if target < cost (highs small) then ⟨none,1,1,0,1⟩
      else
        match split small with
        | none => ⟨some (lows small),1,1,0,0⟩
        | some (left,right) =>
          if cost (lows small) ≤ target then ⟨some (lows small),1,2,0,0⟩
          else
            let first := solveFuel cost budget target fuel left
            if first.point.isSome then first.left 2
            else first.both (solveFuel cost budget target fuel right) 2

def solve (cost : List Nat → Nat) (budget target : Nat) (box : Box) : Result :=
  solveFuel cost budget target (span box+1) box

def Feasible (cost : List Nat → Nat) (budget target : Nat) (box : Box) (xs : List Nat) : Prop :=
  Contains box xs ∧ xs.sum ≤ budget ∧ cost xs ≤ target

def Correct (cost : List Nat → Nat) (budget target : Nat) (box : Box) (result : Option (List Nat)) : Prop :=
  match result with
  | none => ¬ ∃ xs, Feasible cost budget target box xs
  | some xs => Feasible cost budget target box xs

private theorem solveFuel_exact (cost : List Nat → Nat) (budget target fuel : Nat) (box : Box)
    (enough : span box < fuel) (mono : MonotoneOn cost box) (stable : StableOn cost box) :
    Correct cost budget target box (solveFuel cost budget target fuel box).point := by
  induction fuel generalizing box with
  | zero => omega
  | succ fuel ih =>
    rw [solveFuel]
    by_cases noMoney : budget < (lows box).sum
    · rw [if_pos noMoney]
      rintro ⟨xs,member,total,_⟩
      have low := sum_le _ _ (lower box xs member)
      omega
    · rw [if_neg noMoney]
      let small := clip box budget
      have source (xs : List Nat) (ok : Contains small xs) := clip_subset box xs budget ok
      have contained (xs : List Nat) (ok : Contains box xs) (cap : xs.sum ≤ budget) :=
        clip_covers box xs budget ok cap
      have lowBudget : (lows small).sum ≤ budget := by
        rw [show lows small = lows box from clip_lows box budget]
        omega
      by_cases high : target < cost (highs small)
      · rw [if_pos high]
        rintro ⟨xs,member,total,value⟩
        have slide := mono xs (highs small) member (source _ (highs_in small)) (upper small xs (contained _ member total))
        omega
      · rw [if_neg high]
        cases cut : split small with
        | none =>
          have shape := split_empty small cut
          have eq : quotient box (lows small) = quotient box (highs small) := by
            simpa only [quotient,show dims small = dims box from clip_dims box budget] using shape
          have score := stable _ _ (source _ (lows_in small)) (source _ (highs_in small)) eq
          change Feasible cost budget target box (lows small)
          exact ⟨source _ (lows_in small),lowBudget,by omega⟩
        | some parts =>
          obtain ⟨left,right⟩ := parts
          dsimp only
          by_cases low : cost (lows small) ≤ target
          · rw [if_pos (show cost (lows (clip box budget)) ≤ target from low)]
            exact ⟨source _ (lows_in small),lowBudget,low⟩
          · rw [if_neg (show ¬ cost (lows (clip box budget)) ≤ target from low)]
            obtain ⟨covers,shapeA,shapeB,decreaseA,decreaseB⟩ := split_exact cut
            have smallMeasure : span small ≤ span box := clip_span box budget
            have sourceA (xs : List Nat) (ok : Contains left xs) := source xs ((covers xs).mpr (.inl ok))
            have sourceB (xs : List Nat) (ok : Contains right xs) := source xs ((covers xs).mpr (.inr ok))
            have stableA : StableOn cost left := fun x y okX okY eq => stable x y
              (sourceA x okX) (sourceA y okY) (by
                simpa only [quotient,shapeA,show dims small = dims box from clip_dims box budget] using eq)
            have stableB : StableOn cost right := fun x y okX okY eq => stable x y
              (sourceB x okX) (sourceB y okY) (by
                simpa only [quotient,shapeB,show dims small = dims box from clip_dims box budget] using eq)
            have a := ih left (by omega) (fun x y a b h => mono x y (sourceA x a) (sourceA y b) h) stableA
            let runA := solveFuel cost budget target fuel left
            cases doneA : runA.point with
            | some p =>
              change Correct cost budget target left runA.point at a
              rw [doneA] at a
              simp only [Option.isSome_some,if_true,Result.left]
              rw [show (solveFuel cost budget target fuel left).point = some p from doneA]
              exact ⟨sourceA _ a.1,a.2⟩
            | none =>
              change Correct cost budget target left runA.point at a
              rw [doneA] at a
              have b := ih right (by omega) (fun x y xFits yFits order =>
                mono x y (sourceB x xFits) (sourceB y yFits) order) stableB
              simp only [Option.isSome_none,Bool.false_eq_true,if_false,Result.both]
              cases doneB : (solveFuel cost budget target fuel right).point with
              | some p =>
                rw [doneB] at b
                exact ⟨sourceB _ b.1,b.2⟩
              | none =>
                rw [doneB] at b
                rintro ⟨xs,here,fits,score⟩
                rcases (covers xs).mp (contained xs here fits) with leftFits | rightFits
                · exact a ⟨xs,leftFits,fits,score⟩
                · exact b ⟨xs,rightFits,fits,score⟩

theorem solve_exact (cost : List Nat → Nat) (budget target : Nat) (box : Box)
    (mono : MonotoneOn cost box) (stable : StableOn cost box) :
    Correct cost budget target box (solve cost budget target box).point :=
  solveFuel_exact cost budget target _ box (Nat.lt_succ_self _) mono stable

private theorem solveFuel_calls (cost : List Nat → Nat) (budget target fuel : Nat) (box : Box) :
    (solveFuel cost budget target fuel box).calls ≤ 2*(solveFuel cost budget target fuel box).visited := by
  induction fuel generalizing box with
  | zero => exact Nat.le_refl 0
  | succ fuel ih =>
    rw [solveFuel]
    split
    · decide
    · dsimp only
      split
      · decide
      · split
        · exact Nat.le_succ 1
        · rename_i left right _
          split
          · exact Nat.le_refl 2
          · split
            · have bound := ih left
              simp only [Result.left]
              omega
            · have first := ih left
              have second := ih right
              simp only [Result.both]
              omega

theorem solve_calls (cost : List Nat → Nat) (budget target : Nat) (box : Box) :
    (solve cost budget target box).calls ≤ 2*(solve cost budget target box).visited :=
  solveFuel_calls cost budget target _ box

/-- Search using a Boolean comparison at the fixed target. -/
def solveByTarget (within : List Nat → Bool) (budget : Nat) (box : Box) : Result :=
  solve (fun xs => if within xs then 0 else 1) budget 0 box

theorem solveByTarget_exact (cost : List Nat → Nat) (within : List Nat → Bool)
    (budget target : Nat) (box : Box)
    (sound : ∀ xs, Contains box xs → (within xs = true ↔ cost xs ≤ target))
    (mono : MonotoneOn cost box) (stable : StableOn cost box) :
    Correct cost budget target box (solveByTarget within budget box).point := by
  let tag (xs : List Nat) : Nat := if within xs then 0 else 1
  have tag_exact xs (fits : Contains box xs) : tag xs ≤ 0 ↔ cost xs ≤ target := by
    simpa [tag] using sound xs fits
  have tag_mono : MonotoneOn tag box := by
    intro x y fx fy order
    by_cases accepted : within x = true
    · have next := (sound y fy).mpr (Nat.le_trans (mono x y fx fy order) ((sound x fx).mp accepted))
      simp [tag,accepted,next]
    · simp [tag,accepted]
      split <;> decide
  have tag_stable : StableOn tag box := by
    intro x y fx fy same
    have equal : (within x = true) ↔ (within y = true) :=
      (sound x fx).trans ((stable x y fx fy same) ▸ (sound y fy).symm)
    simp [tag,equal]
  have solved := solve_exact tag budget 0 box tag_mono tag_stable
  change Correct cost budget target box (solve tag budget 0 box).point
  cases h : (solve tag budget 0 box).point with
  | none =>
    rw [h] at solved
    rintro ⟨xs,fits,sum,win⟩
    exact solved ⟨xs,fits,sum,(tag_exact xs fits).mpr win⟩
  | some xs =>
    rw [h] at solved
    exact ⟨solved.1,solved.2.1,(tag_exact xs solved.1).mp solved.2.2⟩

end CVLab.QuotaBoxSearch

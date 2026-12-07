import CVLab.PeriodicFifthSeam
import CVLab.PeriodicFifthExpiry

namespace CVLab.PeriodicColumns

/-- A live interval with one Boolean input from each of its boundary
holes. The inputs are consumed together in the transition from five to six. -/
structure FifthRunProgram where
  start : Int
  width : Nat
  leftPulse : Bool
  rightPulse : Bool

def FifthRunProgram.finish (run : FifthRunProgram) : Int := run.start+(run.width : Int)-1

def FifthRunProgram.ofSeed (row : Int → Bool) (start : Int) (width : Nat) : FifthRunProgram :=
  ⟨start,width,fifthPulse row (start-1),fifthPulse row (start+width)⟩

/-- A constructively checked readout of the shared input identity of
adjacent pieces. The only gap between the intervals is the shared hole. -/
theorem FifthRunProgram.adjacentPulse (row : Int → Bool) (start : Int) (leftWidth rightWidth : Nat) :
    (FifthRunProgram.ofSeed row start leftWidth).rightPulse =
      (FifthRunProgram.ofSeed row (start+leftWidth+1) rightWidth).leftPulse := by
  simp [ofSeed,show start+(leftWidth : Int)+1-1 = start+leftWidth by omega]

theorem FifthRunProgram.inputs_congr (row other : Int → Bool) (a : Int) (width : Nat)
    (left : fifthPulse row (a-1) = fifthPulse other (a-1))
    (right : fifthPulse row (a+width) = fifthPulse other (a+width)) :
    FifthRunProgram.ofSeed row a width = FifthRunProgram.ofSeed other a width := by
  simp only [ofSeed,left,right]

def FifthRunProgram.atFive (run : FifthRunProgram) (rule : Rule) (x : Int) : FifthColumn :=
  if x = run.start-1 then FifthColumn.pulse run.leftPulse
  else if x = run.start+run.width then FifthColumn.pulse run.rightPulse
  else fifthCone rule (liveInterval run.start run.finish) 5 x

def FifthRunProgram.atSix (run : FifthRunProgram) (rule : Rule) :
    Vector FifthColumn run.width :=
  let prior := runFifthPiece rule (Vector.replicate run.width true) 5
  Vector.ofFn fun i =>
    let left := if h : 0 < i.val then prior[i.val-1] else FifthColumn.pulse run.leftPulse
    let right := if h : i.val+1 < run.width then prior[i.val+1] else FifthColumn.pulse run.rightPulse
    FifthColumn.next rule left prior[i.val] right

private theorem FifthRunProgram.atFive_inside (run : FifthRunProgram) (rule : Rule)
    (supported : rule = life ∨ rule = highLife) (i : Fin run.width) :
    (runFifthPiece rule (Vector.replicate run.width true) 5)[i.val] =
      run.atFive rule (run.start+i.val) := by
  let a := run.start
  let width := run.width
  have fits := i.isLt
  have noLeft : a+(i.val : Int) ≠ a-1 := by omega
  have noRight : a+(i.val : Int) ≠ a+width := by omega
  have same : clipSeed (fun _ => true) a (a+(width : Int)-1) = liveInterval a (a+(width : Int)-1) := by
    funext x
    by_cases inside : a ≤ x ∧ x ≤ a+(width : Int)-1 <;> simp [clipSeed,liveInterval,inside]
  have vec : (Vector.ofFn fun _ : Fin width => true) = Vector.replicate width true := by
    ext j
    simp
  have exactAt := runFifthPiece_exact rule supported (fun _ => true) a width 5 i
  change (runFifthPiece rule (Vector.ofFn fun _ : Fin width => true) 5)[i.val] = _ at exactAt
  rw [vec, same] at exactAt
  change (runFifthPiece rule (Vector.replicate width true) 5)[i.val] =
    (if a+(i.val : Int) = a-1 then FifthColumn.pulse run.leftPulse
    else if a+(i.val : Int) = a+width then FifthColumn.pulse run.rightPulse
    else fifthCone rule _ 5 _)
  rw [if_neg noLeft,if_neg noRight,fifthCone_exact]
  exact exactAt

theorem FifthRunProgram.atSix_get (run : FifthRunProgram) (high : Bool) (i : Fin run.width) :
    (run.atSix (planarRule high)).get i =
      let x := run.start+i.val
      FifthColumn.next (planarRule high) (run.atFive (planarRule high) (x-1))
        (run.atFive (planarRule high) x) (run.atFive (planarRule high) (x+1)) := by
  let rule := planarRule high
  have supported : rule = life ∨ rule = highLife := by
    cases high
    · exact .inl rfl
    · exact .inr rfl
  let prior := runFifthPiece rule (Vector.replicate run.width true) 5
  let x := run.start+(i.val : Int)
  have fits := i.isLt
  change (run.atSix rule)[i.val] = _
  rw [atSix,Vector.getElem_ofFn]
  change FifthColumn.next rule
    (if h : 0 < i.val then prior[i.val-1] else FifthColumn.pulse run.leftPulse)
    prior[i.val] (if h : i.val+1 < run.width then prior[i.val+1] else FifthColumn.pulse run.rightPulse) =
    FifthColumn.next rule (run.atFive rule (x-1)) (run.atFive rule x) (run.atFive rule (x+1))
  rw [run.atFive_inside rule supported i]
  congr 1
  · split
    · rename_i pos
      have place : run.start+((i.val-1 : Nat) : Int) = x-1 := by dsimp [x]; omega
      rw [run.atFive_inside rule supported ⟨i.val-1,by omega⟩,place]
    · rename_i zero
      rw [show x-1 = run.start-1 by dsimp [x]; omega]
      simp [atFive]
  · split
    · rename_i near
      have place : run.start+((i.val+1 : Nat) : Int) = x+1 := by dsimp [x]; omega
      rw [run.atFive_inside rule supported ⟨i.val+1,near⟩,place]
    · rename_i edge
      have place : x+1 = run.start+(run.width : Int) := by dsimp [x]; omega
      have notLeft : run.start+(run.width : Int) ≠ run.start-1 := by omega
      simp [atFive,place,notLeft]

private theorem FifthRunProgram.atFive_exact (row : Int → Bool) (high : Bool) (a : Int) (width : Nat)
    (live : ∀ x, a ≤ x → x < a+width → row x = true)
    (left : row (a-1) = false) (right : row (a+width) = false)
    (x : Int) (lo : a-1 ≤ x) (hi : x ≤ a+width) :
    (FifthRunProgram.ofSeed row a width).atFive (planarRule high) x =
      FifthRows.column (fifthReplay (planarRule high) row 5) x := by
  by_cases atLeft : x = a-1
  · subst x
    simp [atFive,ofSeed,fifth_column_hole high row (a-1) left]
  · by_cases atRight : x = a+width
    · subst x
      simp [atFive,ofSeed,atLeft,fifth_column_hole high row (a+width) right]
    · have edge : a+(width : Int)-1+1 = a+width := by omega
      have endHole : row (a+(width : Int)-1+1) = false := by rwa [edge]
      simp only [atFive,ofSeed,if_neg atLeft,if_neg atRight,finish,fifthCone_exact]
      exact (fifth_before_exchange high row a (a+(width : Int)-1)
        (fun z first last => live z first (by omega)) left endHole 5 (by omega) x
        (by omega) (by omega)).symm

private theorem FifthRunProgram.atSix_exact (row : Int → Bool) (high : Bool) (a : Int) (width : Nat)
    (live : ∀ x, a ≤ x → x < a+width → row x = true)
    (left : row (a-1) = false) (right : row (a+width) = false) :
    (FifthRunProgram.ofSeed row a width).atSix (planarRule high) =
      cropFifth (fifthReplay (planarRule high) row 6) a width := by
  apply Vector.ext
  intro i fits
  let x := a+(i : Int)
  change i < width at fits
  let rule := planarRule high
  let run := FifthRunProgram.ofSeed row a width
  have atX (z : Int) (lo : a-1 ≤ z) (hi : z ≤ a+width) :
      run.atFive rule z = FifthRows.column (fifthReplay rule row 5) z :=
    atFive_exact row high a width live left right z lo hi
  change ((run.atSix rule).get ⟨i,fits⟩) = _
  have value : (cropFifth (fifthReplay rule row 6) a width)[i] =
      FifthRows.column (fifthReplay rule row 6) x := Vector.getElem_ofFn fits
  refine (run.atSix_get high ⟨i,fits⟩).trans (Eq.trans ?_ value.symm)
  change FifthColumn.next rule (run.atFive rule (x-1)) (run.atFive rule x) (run.atFive rule (x+1)) =
    (fifthTick rule (fifthReplay rule row 5)).column x
  rw [atX (x-1) (by dsimp [x]; omega) (by dsimp [x]; omega),
    atX x (by dsimp [x]; omega) (by dsimp [x]; omega),
    atX (x+1) (by dsimp [x]; omega) (by dsimp [x]; omega),fifthTick_column]

/-- The post-exchange snapshot evolves on the interval with both guards
blank. The result can be shared by all requests across the run. -/
def FifthRunProgram.afterExchange (run : FifthRunProgram) (high : Bool) (delta : Nat) :
    Vector FifthColumn run.width :=
  let rule := planarRule high
  iterate (stepFifthPiece rule) delta (run.atSix rule)

theorem FifthRunProgram.afterExchange_exact (row : Int → Bool) (high : Bool) (a : Int)
    (width delta : Nat) (live : ∀ x, a ≤ x → x < a+width → row x = true)
    (left : row (a-1) = false) (right : row (a+width) = false) :
    (FifthRunProgram.ofSeed row a width).afterExchange high delta =
      cropFifth (fifthReplay (planarRule high) row (delta+6)) a width := by
  induction delta with
  | zero => exact atSix_exact row high a width live left right
  | succ delta ih =>
    let rule := planarRule high
    change stepFifthPiece rule ((FifthRunProgram.ofSeed row a width).afterExchange high delta) =
      cropFifth (fifthTick rule (fifthReplay rule row (delta+6))) a width
    rw [ih]
    change stepFifthPiece rule (cropFifth (fifthReplay rule row (delta+6)) a width) = _
    apply stepFifthPiece_exact rule (fifthReplay rule row (delta+6)) a width
    · rw [fifth_column_hole high row (a-1) left,if_neg (by omega : delta+6 ≠ 5)]
      rfl
    · rw [fifth_column_hole high row (a+width) right,if_neg (by omega : delta+6 ≠ 5)]
      rfl

def fifthRunExpiry (width : Nat) : Nat :=
  let radius := (width+1)/2
  max 6 (4*radius)+radius

theorem fifthRun_expired (row : Int → Bool) (high : Bool) (a : Int)
    (width t : Nat) (live : ∀ x, a ≤ x → x < a+width → row x = true)
    (left : row (a-1) = false) (right : row (a+width) = false)
    (late : fifthRunExpiry width ≤ t) (x : Int) (lo : a ≤ x) (hi : x < a+width) :
    (fifthReplay (planarRule high) row t).2 x = false := by
  let rule := planarRule high
  have supported : rule = life ∨ rule = highLife := by
    cases high
    · exact .inl rfl
    · exact .inr rfl
  let b := a+(width : Int)-1
  let radius := (width+1)/2
  let base := max 6 (4*radius)
  let clipped := fun n => clipSeed (fifthReplay rule row n).2 a b
  have endEq : b+1 = a+(width : Int) := by dsimp [b]; omega
  have endHole : row (b+1) = false := by rwa [endEq]
  have full (z : Int) (l : a ≤ z) (r : z ≤ b) : row z = true := live z l (by dsimp [b] at r; omega)
  have widthBound : 4*radius ≤ base := Nat.le_max_right ..
  have begin : 6 ≤ base := Nat.le_max_left ..
  have timeEq : base+(t-base) = t := by change base+radius ≤ t at late; omega
  have elapsed : radius ≤ t-base := by change base+radius ≤ t at late; omega
  have erosive (age : Nat) (old : base ≤ age) : clipped (age+1) = rowErode (clipped age) := by
    let e := (fifthReplay rule row age).2
    let c := (innerReplay rule row age).2
    let d := (fourthReplay rule row age).2
    have cleared (z : Int) (l : a-1 ≤ z) (r : z ≤ b+1) : c z = false ∧ d z = false := by
      by_cases within : a ≤ z ∧ z ≤ b
      · obtain ⟨cBlank,dBlank⟩ := liveInterval_inner_empty rule supported a width age (by omega)
        exact ⟨(inner_isolate rule supported row a b full left endHole age z within.1 within.2).trans
          (congrFun cBlank z),
          (fourth_isolate rule supported row a b age z full left endHole within.1 within.2).trans
          (congrFun dBlank z)⟩
      · have whereHole : z = a-1 ∨ z = b+1 := by omega
        have empty : row z = false := by rcases whereHole with rfl | rfl <;> assumption
        exact ⟨inner_dead rule supported row z empty age,fourth_dead rule supported row z empty age⟩
    have agrees (z : Int) (l : a-1 ≤ z) (r : z ≤ b+1) : clipped age z = e z := by
      by_cases within : a ≤ z ∧ z ≤ b
      · simp [clipped,clipSeed,within,e]
      · have whereHole : z = a-1 ∨ z = b+1 := by omega
        have empty : row z = false := by rcases whereHole with rfl | rfl <;> assumption
        rw [show e z = _ from fifth_hole_trace high row z empty age,if_neg (by omega : age ≠ 5)]
        simp [clipped,clipSeed,within]
    funext z
    by_cases within : a ≤ z ∧ z ≤ b
    · have actual : clipped (age+1) z = innerStep rule c d e z := by
        have equal : (fifthReplay rule row (age+1)).2 z = innerStep rule c d e z := by
          change innerStep rule (fifthReplay rule row age).1.1.2 (fifthReplay rule row age).1.2 e z = _
          rw [fifth_prefix,fourth_prefix]
        simpa [clipped,clipSeed,within] using equal
      obtain ⟨cL,dL⟩ := cleared (z-1) (by omega) (by omega)
      obtain ⟨c0,d0⟩ := cleared z (by omega) (by omega)
      obtain ⟨cR,dR⟩ := cleared (z+1) (by omega) (by omega)
      rw [actual,rowErode,agrees (z-1) (by omega) (by omega),agrees z (by omega) (by omega),
        agrees (z+1) (by omega) (by omega)]
      simp only [innerStep,innerCount,cL,c0,cR,dL,d0,dR]
      rcases supported with form | form <;> rw [form] <;>
        cases e (z-1) <;> cases e z <;> cases e (z+1) <;> decide
    · have nowEmpty : clipped (age+1) z = false := by simp [clipped,clipSeed,within]
      have oldEmpty : clipped age z = false := by simp [clipped,clipSeed,within]
      simp [nowEmpty,rowErode,oldEmpty]
  have later (n : Nat) : clipped (base+n) = iterate rowErode n (clipped base) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show base+(n+1) = base+n+1 by omega,erosive _ (by omega),ih,iterate]
  have blank : clipped t x = false := by
    rw [← timeEq,later]
    apply Bool.eq_false_iff.mpr
    intro all
    rw [iterate_rowErode] at all
    have far : x-radius < a ∨ b < x+radius := by dsimp [radius,b]; omega
    rcases far with low | high
    · have yes := all (x-radius) (by omega) (by omega)
      simp [clipped,clipSeed,show ¬ a ≤ x-radius by omega] at yes
    · have yes := all (x+radius) (by omega) (by omega)
      simp [clipped,clipSeed,show ¬ x+radius ≤ b by omega] at yes
  have inside : a ≤ x ∧ x ≤ b := ⟨lo,by dsimp [b]; omega⟩
  simpa [clipped,clipSeed,inside,rule] using blank

def FifthRunProgram.read (run : FifthRunProgram) (high : Bool) (t : Nat) (i : Fin run.width) : Bool :=
  if fifthRunExpiry run.width ≤ t then false
  else if t < 6 then (fifthCone (planarRule high) (liveInterval run.start run.finish) t (run.start+i.val)).fifth
  else ((run.afterExchange high (t-6))[i.val]).fifth

theorem FifthRunProgram.read_exact (row : Int → Bool) (high : Bool) (a : Int)
    (width t : Nat) (i : Fin width)
    (live : ∀ x, a ≤ x → x < a+width → row x = true)
    (left : row (a-1) = false) (right : row (a+width) = false) :
    (FifthRunProgram.ofSeed row a width).read high t i =
      (fifthReplay (planarRule high) row t).2 (a+i.val) := by
  let stop := a+(width : Int)-1
  have bounds := i.isLt
  unfold read
  simp only [ofSeed] at ⊢
  split
  · rename_i late
    exact (fifthRun_expired row high a width t live left right late (a+i.val) (by omega) (by omega)).symm
  · split
    · rename_i early
      have edge : stop+1 = a+width := by dsimp [stop]; omega
      have exactAt := fifth_before_exchange high row a stop
        (fun z first last => live z first (by dsimp [stop] at last; omega)) left (edge ▸ right)
        t (by omega) (a+i.val) (by omega) (by dsimp [stop]; omega)
      simp only [finish,fifthCone_exact]
      exact congrArg FifthColumn.fifth exactAt.symm
    · rename_i late
      change (((FifthRunProgram.ofSeed row a width).afterExchange high (t-6))[i.val]).fifth = _
      have age : t-6+6 = t := by omega
      have exactAt := congrArg (fun data : Vector FifthColumn width => (data.get i).fifth)
        (afterExchange_exact row high a width (t-6) live left right)
      rw [age] at exactAt
      exact exactAt.trans (congrArg FifthColumn.fifth (Vector.getElem_ofFn i.isLt))

/-- Replacing the exterior of a live run preserves all its fifth-line
queries if it preserves the two exchanged bits and the boundary holes. -/
theorem fifth_run_replace (row other : Int → Bool) (high : Bool) (a : Int)
    (width t : Nat) (i : Fin width)
    (live : ∀ x, a ≤ x → x < a+width → row x = true ∧ other x = true)
    (left : row (a-1) = false ∧ other (a-1) = false)
    (right : row (a+width) = false ∧ other (a+width) = false)
    (leftInput : fifthPulse row (a-1) = fifthPulse other (a-1))
    (rightInput : fifthPulse row (a+width) = fifthPulse other (a+width)) :
    (fifthReplay (planarRule high) row t).2 (a+i.val) =
      (fifthReplay (planarRule high) other t).2 (a+i.val) := by
  have first := FifthRunProgram.read_exact row high a width t i
    (fun x lo hi => (live x lo hi).1) left.1 right.1
  have second := FifthRunProgram.read_exact other high a width t i
    (fun x lo hi => (live x lo hi).2) left.2 right.2
  have ports : (fifthPulse row (a-1),fifthPulse row (a+width)) =
      (fifthPulse other (a-1),fifthPulse other (a+width)) := Prod.ext leftInput rightInput
  have same := congrArg (fun pair : Bool × Bool =>
    (FifthRunProgram.mk a width pair.1 pair.2).read high t i) ports
  exact first.symm.trans (same.trans second)

end CVLab.PeriodicColumns

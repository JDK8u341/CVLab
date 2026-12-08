import CVLab.PeriodicFifthPhases
import CVLab.PeriodicEighthIsolation
import CVLab.PeriodicFifthSupport
import CVLab.PeriodicSixthSupport

namespace CVLab.PeriodicColumns

private def finalCycles (lo hi : Int) : Nat := (hi-lo-18).toNat/8

private def finalSkip (lo hi : Int) (keep : Nat := 2) : Nat :=
  let cycles := finalCycles lo hi
  4*(cycles-min keep cycles)

private def finalWidth (lo hi : Int) (keep : Nat := 2) : Nat :=
  (hi-lo-2*(finalSkip lo hi keep : Int)+1).toNat

private theorem final_width_bound (lo hi : Int) (keep : Nat := 2) :
    finalWidth lo hi keep ≤ 26+8*keep := by
  have retained := Nat.min_le_left keep (finalCycles lo hi)
  unfold finalWidth finalSkip
  dsimp only
  by_cases large : lo+18 ≤ hi
  · unfold finalCycles at retained ⊢
    omega
  · have cycles : finalCycles lo hi = 0 := by unfold finalCycles; omega
    simp only [cycles]
    omega

private theorem finalSixthExpiry_bound (lo hi : Int) : sixthRunExpiry (finalWidth lo hi) ≤ 126 := by
  have width := final_width_bound lo hi
  unfold sixthRunExpiry fifthRunExpiry
  dsimp only
  omega

private theorem readShort_bounds (a : Int) (width : Nat) (x : Int)
    (inside : 0 ≤ x-a ∧ x-a < width) : (x-a).toNat < width := by omega

private def readFifthShort (high : Bool) (a : Int) (width t : Nat) (x : Int) : Bool :=
  let seed := liveInterval a (a+width-1)
  if inside : 0 ≤ x-a ∧ x-a < width then
    let i : Fin width := ⟨(x-a).toNat,readShort_bounds a width x inside⟩
    (FifthRunProgram.compileForTime seed a width t).read high t i
  else false

private theorem readFifthShort_exact (high : Bool) (a : Int) (width t : Nat) (x : Int) :
    readFifthShort high a width t x =
      (fifthReplay (planarRule high) (liveInterval a (a+width-1)) t).2 x := by
  let b := a+(width : Int)-1
  let seed := liveInterval a b
  dsimp only [readFifthShort]
  split
  · rename_i inside
    let i : Fin width := ⟨(x-a).toNat,readShort_bounds a width x inside⟩
    have coordinate : a+(i.val : Int) = x := by dsimp [i]; omega
    have live (z : Int) (lo : a ≤ z) (hi : z < a+width) : seed z = true := by
      apply decide_eq_true
      exact ⟨lo,by dsimp [b]; omega⟩
    have left : seed (a-1) = false := decide_eq_false fun h => by omega
    have right : seed (a+width) = false := decide_eq_false fun h => by dsimp [b] at h; omega
    change (FifthRunProgram.compileForTime seed a width t).read high t i = _
    rw [FifthRunProgram.compileForTime_read,
      FifthRunProgram.read_exact seed high a width t i live left right,coordinate]
  · rename_i outside
    have supported : planarRule high = life ∨ planarRule high = highLife := by
      cases high
      · exact .inl rfl
      · exact .inr rfl
    have areas : clipSeed (fun _ => true) a b = seed := by
      funext z
      by_cases within : a ≤ z ∧ z ≤ b <;> simp [seed,clipSeed,liveInterval,within]
    have clip := clipped_outside (planarRule high) supported (fun _ => true) a b t x
      (by dsimp [b]; omega)
    rw [areas] at clip
    exact (congrArg FifthColumn.fifth clip).symm

private theorem final_endpoints (lo hi : Int) (order : lo ≤ hi) (keep : Nat := 2) :
    lo+(finalSkip lo hi keep : Int)+(finalWidth lo hi keep : Int)-1 = hi-finalSkip lo hi keep := by
  have enough : 0 ≤ hi-lo-2*(finalSkip lo hi keep : Int)+1 := by
    have hold := Nat.min_le_right keep (finalCycles lo hi)
    by_cases large : lo+18 ≤ hi
    · dsimp [finalSkip,finalCycles] at hold ⊢
      omega
    · have zero : finalCycles lo hi = 0 := by unfold finalCycles; omega
      simp [finalSkip,zero]
      omega
  dsimp [finalWidth] at enough ⊢
  rw [Int.toNat_of_nonneg enough]
  omega

/-- A fixed-cost fallback for the end of a wide trajectory. It keeps at
most two whole cycles of the original seed and the terminal interaction. -/
private def readFifthFinal (high : Bool) (lo hi : Int) (t : Nat) (x : Int) : Bool :=
  let skipped := finalSkip lo hi
  readFifthShort high (lo+skipped) (finalWidth lo hi) (t-skipped) x

private theorem final_reached (high : Bool) (lo hi : Int) (t : Nat) (x : Int)
    (active : 0 < t) (terminal : readFifthWide high lo hi t x = none) :
    4*finalCycles lo hi+1 ≤ t := by
  by_cases large : lo+18 ≤ hi
  · have failed : ¬ lo+1+4*(((t-1)/4 : Nat) : Int)+16 ≤ hi-1-4*(((t-1)/4 : Nat) : Int) := by
      intro would
      dsimp only [readFifthWide] at terminal
      change (if 0 < t ∧ lo+1+4*(((t-1)/4 : Nat) : Int)+16 ≤ hi-1-4*(((t-1)/4 : Nat) : Int)
        then some _ else none) = none at terminal
      rw [if_pos (And.intro active would)] at terminal
      contradiction
    unfold finalCycles
    omega
  · have zero : finalCycles lo hi = 0 := by unfold finalCycles; omega
    simpa [zero] using active

private theorem readFifthFinal_exact (high : Bool) (lo hi : Int) (t : Nat) (x : Int)
    (order : lo ≤ hi) (active : 0 < t) (terminal : readFifthWide high lo hi t x = none) :
    readFifthFinal high lo hi t x = (fifthReplay (planarRule high) (liveInterval lo hi) t).2 x := by
  let skip := finalSkip lo hi
  let width := finalWidth lo hi
  have endEq : lo+(skip : Int)+(width : Int)-1 = hi-skip := final_endpoints lo hi order
  change readFifthShort high (lo+skip) width (t-skip) x = _
  rw [readFifthShort_exact,endEq]
  by_cases large : lo+18 ≤ hi
  · have room : lo+18+8*(finalCycles lo hi : Int) ≤ hi := by unfold finalCycles; omega
    have passed := final_reached high lo hi t x active terminal
    exact (congrArg (fun band : FifthRows => band.2 x)
      (fifthReplay_trim high lo hi (finalCycles lo hi) t room passed)).symm
  · have none : finalCycles lo hi = 0 := by unfold finalCycles; omega
    simp [skip,finalSkip,none]

/-- The complete isolated-run reader uses the wide phases or a terminal
interval of width at most forty-two. -/
def readFifthIsolated (high : Bool) (lo hi : Int) (t : Nat) (x : Int) : Bool :=
  if t = 0 then false
  else match readFifthWide high lo hi t x with
    | some value => value
    | none => readFifthFinal high lo hi t x

theorem readFifthIsolated_exact (high : Bool) (lo hi : Int) (t : Nat) (x : Int) (order : lo ≤ hi) :
    readFifthIsolated high lo hi t x = (fifthReplay (planarRule high) (liveInterval lo hi) t).2 x := by
  unfold readFifthIsolated
  by_cases initial : t = 0
  · subst t
    rfl
  · rw [if_neg initial]
    cases val : readFifthWide high lo hi t x with
    | none => exact readFifthFinal_exact high lo hi t x order (by omega) val
    | some value => exact readFifthWide_exact high lo hi t x value val

theorem readFifthIsolated_support (high : Bool) (lo hi : Int) (t : Nat) (x : Int)
    (order : lo ≤ hi) (lit : readFifthIsolated high lo hi t x = true) :
    lo+(t : Int)-8 ≤ x ∧ x ≤ hi-t+8 := by
  have positive : t ≠ 0 := by
    intro zero
    simp [readFifthIsolated,zero] at lit
  unfold readFifthIsolated at lit
  rw [if_neg positive] at lit
  cases wide : readFifthWide high lo hi t x with
  | some bit =>
    rw [wide] at lit
    change bit = true at lit
    exact readFifthWide_support high lo hi t x (lit ▸ wide)
  | none =>
    rw [wide] at lit
    let skip := finalSkip lo hi
    let a := lo+(skip : Int)
    let width := finalWidth lo hi
    change readFifthShort high a width (t-skip) x = true at lit
    have bounded : width ≤ 42 := final_width_bound lo hi
    have read := lit
    unfold readFifthShort at read
    split at read
    · rename_i inside
      have support := fifthTerminal_support high a width (t-skip) x bounded (by omega)
        ((readFifthShort_exact high a width (t-skip) x).symm.trans lit)
      have reached := final_reached high lo hi t x (by omega) wide
      have enough : skip ≤ t := by dsimp [skip,finalSkip]; omega
      have endEq : a+(width : Int)-1 = hi-skip := final_endpoints lo hi order
      dsimp only [a] at support endEq
      omega
    · contradiction

/-- A finite live run can be read through its cone until its certified
extinction. It shares the original seed for the bounded early queries. -/
def readSixthFinite (high : Bool) (row : Int → Bool) (width t : Nat) (x : Int) : Bool :=
  if sixthRunExpiry width ≤ t then false else (sixthCone (planarRule high) row t x).sixth

theorem readSixthFinite_exact (high : Bool) (row : Int → Bool) (a : Int) (width t : Nat) (x : Int)
    (live : ∀ z, a ≤ z → z < a+width → row z = true)
    (left : row (a-1) = false) (right : row (a+width) = false)
    (lo : a ≤ x) (hi : x < a+width) :
    readSixthFinite high row width t x = (sixthReplay (planarRule high) row t).2 x := by
  unfold readSixthFinite
  split
  · next late => exact (sixth_run_expired high row a width t live left right late x lo hi).symm
  · exact congrArg SixthColumn.sixth (sixthCone_exact _ _ _ _)

private def readSixthFinal (high : Bool) (lo hi : Int) (t : Nat) (x : Int) : Bool :=
  let skip := finalSkip lo hi
  readSixthFinite high (liveInterval (lo+skip) (hi-skip)) (finalWidth lo hi) (t-skip) x

private theorem sixthFinal_replay (high : Bool) (lo hi : Int) (t : Nat) (x : Int)
    (late : 10 ≤ t) (terminal : readSixthWide high lo hi t x = none) :
    sixthReplay (planarRule high) (liveInterval lo hi) t =
      sixthReplay (planarRule high) (liveInterval (lo+finalSkip lo hi) (hi-finalSkip lo hi)) (t-finalSkip lo hi) ∧
    10 ≤ t-finalSkip lo hi := by
  by_cases large : lo+18 ≤ hi
  · have failed : ¬ lo+1+4*(((t-1)/4 : Nat) : Int)+16 ≤ hi-1-4*(((t-1)/4 : Nat) : Int) := by
      intro would
      have yes : 0 < t ∧ lo+1+4*(((t-1)/4 : Nat) : Int)+16 ≤ hi-1-4*(((t-1)/4 : Nat) : Int) :=
        ⟨by omega,would⟩
      dsimp only [readSixthWide] at terminal
      change (if 0 < t ∧ lo+1+4*(((t-1)/4 : Nat) : Int)+16 ≤ hi-1-4*(((t-1)/4 : Nat) : Int)
        then some _ else none) = none at terminal
      rw [if_pos yes] at terminal
      contradiction
    have room : lo+18+8*(finalCycles lo hi : Int) ≤ hi := by unfold finalCycles; omega
    have passed : 4*finalCycles lo hi+5 ≤ t := by unfold finalCycles; omega
    refine ⟨sixthReplay_trim high lo hi (finalCycles lo hi) t room (by omega),?_⟩
    unfold finalSkip
    dsimp only
    omega
  · have none : finalCycles lo hi = 0 := by unfold finalCycles; omega
    simpa [finalSkip,none] using late

private theorem readSixthFinal_exact (high : Bool) (lo hi : Int) (t : Nat) (x : Int)
    (order : lo ≤ hi) (late : 10 ≤ t) (terminal : readSixthWide high lo hi t x = none) :
    readSixthFinal high lo hi t x = (sixthReplay (planarRule high) (liveInterval lo hi) t).2 x := by
  let skip := finalSkip lo hi
  let width := finalWidth lo hi
  let rule := planarRule high
  let a := lo+(skip : Int)
  let b := hi-(skip : Int)
  let short := liveInterval a b
  have endEq : a+(width : Int)-1 = b := final_endpoints lo hi order
  have largeTime : (sixthReplay rule (liveInterval lo hi) t) =
      sixthReplay rule short (t-skip) := (sixthFinal_replay high lo hi t x late terminal).1
  change readSixthFinite high short width (t-skip) x = (sixthReplay rule (liveInterval lo hi) t).2 x
  rw [largeTime]
  have here (z : Int) (l : a ≤ z) (u : z < a+width) : short z = true :=
    decide_eq_true ⟨l,by omega⟩
  have left : short (a-1) = false := decide_eq_false (by omega)
  have right : short (a+width) = false := decide_eq_false (by omega)
  by_cases within : a ≤ x ∧ x < a+width
  · exact readSixthFinite_exact high short a width (t-skip) x here left right within.1 within.2
  · unfold readSixthFinite
    split
    · next expired =>
      have far : 10 ≤ t-skip := by
        have min := Nat.le_max_left 10 (fifthRunExpiry width)
        unfold sixthRunExpiry at expired
        omega
      have hole : short x = false := decide_eq_false (by omega)
      exact (sixth_hole_after_nine high short x hole (t-skip) far).symm
    · exact congrArg SixthColumn.sixth (sixthCone_exact _ _ _ _)

/-- Sixth-line counterpart of the fifth-line isolated reader. It uses a
fixed shape or a terminal interval of at most forty-two cells. -/
def readSixthIsolated (high : Bool) (lo hi : Int) (t : Nat) (x : Int) : Bool :=
  if t < 10 then (sixthCone (planarRule high) (liveInterval lo hi) t x).sixth
  else match readSixthWide high lo hi t x with
    | some value => value
    | none => readSixthFinal high lo hi t x

theorem readSixthIsolated_exact (high : Bool) (lo hi : Int) (t : Nat) (x : Int) (order : lo ≤ hi) :
    readSixthIsolated high lo hi t x = (sixthReplay (planarRule high) (liveInterval lo hi) t).2 x := by
  unfold readSixthIsolated
  by_cases early : t < 10
  · rw [if_pos early]
    exact congrArg SixthColumn.sixth (sixthCone_exact _ _ _ _)
  · rw [if_neg early]
    cases val : readSixthWide high lo hi t x with
    | none => exact readSixthFinal_exact high lo hi t x order (by omega) val
    | some value => exact readSixthWide_exact high lo hi t x value val

/-- A live sixth-line cell in an isolated run needs the same central
    interval as a live fifth-line cell. -/
theorem readSixthIsolated_support (high : Bool) (lo hi : Int) (t : Nat) (x : Int)
    (order : lo ≤ hi) (late : 10 ≤ t) (lit : readSixthIsolated high lo hi t x = true) :
    lo+(t : Int)-8 ≤ x ∧ x ≤ hi-t+8 := by
  cases wide : readSixthWide high lo hi t x with
  | some answer =>
    have eq : answer = true := by simpa only [readSixthIsolated,if_neg (by omega : ¬ t < 10),wide] using lit
    exact readSixthWide_support high lo hi t x (eq ▸ wide)
  | none =>
    let skip := finalSkip lo hi
    let width := finalWidth lo hi
    let a := lo+(skip : Int)
    let b := hi-(skip : Int)
    have endEq : a+(width : Int)-1 = b := final_endpoints lo hi order
    obtain ⟨replay,remaining⟩ := sixthFinal_replay high lo hi t x late wide
    rw [readSixthIsolated_exact high lo hi t x order,replay] at lit
    change (sixthReplay (planarRule high) (liveInterval a b) (t-skip)).2 x = true at lit
    have inside : a ≤ x ∧ x < a+width := by
      apply Classical.byContradiction
      intro outside
      have hole : liveInterval a b x = false := decide_eq_false (by omega)
      exact Bool.false_ne_true ((sixth_hole_after_nine high _ x hole (t-skip) remaining).symm.trans lit)
    rw [← endEq] at lit
    have support := sixthTerminal_support high a width (t-skip) x (final_width_bound lo hi) inside lit
    change 10 ≤ t-skip at remaining
    dsimp [a,b] at endEq support
    omega

/-- Once extinction has been certified, even a very large clock can be
answered without constructing any part of the column cone. -/
def readSeventhFinite (high : Bool) (row : Int → Bool) (width t : Nat) (x : Int) : Bool :=
  if seventhRunExpiry width ≤ t then false else (seventhCone (planarRule high) row t x).seventh

theorem readSeventhFinite_exact (high : Bool) (row : Int → Bool) (a : Int) (width t : Nat) (x : Int)
    (live : ∀ z, a ≤ z → z < a+width → row z = true)
    (left : row (a-1) = false) (right : row (a+width) = false)
    (lo : a ≤ x) (hi : x < a+width) :
    readSeventhFinite high row width t x = (seventhReplay (planarRule high) row t).2 x := by
  unfold readSeventhFinite
  split
  · next late => exact (seventh_run_expired high row a width t live left right late x lo hi).symm
  · exact congrArg SeventhColumn.seventh (seventhCone_exact _ _ _ _)

private def readSeventhFinal (high : Bool) (lo hi : Int) (t : Nat) (x : Int) : Bool :=
  let skip := finalSkip lo hi 3
  readSeventhFinite high (liveInterval (lo+skip) (hi-skip)) (finalWidth lo hi 3) (t-skip) x

theorem seventhTerminal_budget (lo hi : Int) :
    finalWidth lo hi 3 ≤ 50 ∧ seventhRunExpiry (finalWidth lo hi 3) ≤ 175 := by
  have bound := final_width_bound lo hi 3
  refine ⟨bound,?_⟩
  dsimp [seventhRunExpiry,sixthRunExpiry,fifthRunExpiry]
  omega

private theorem readSeventhFinal_exact (high : Bool) (lo hi : Int) (t : Nat) (x : Int)
    (order : lo ≤ hi) (late : 11 ≤ t) (terminal : readSeventhWide high lo hi t x = none) :
    readSeventhFinal high lo hi t x = (seventhReplay (planarRule high) (liveInterval lo hi) t).2 x := by
  let skip := finalSkip lo hi 3
  let width := finalWidth lo hi 3
  let rule := planarRule high
  let a := lo+(skip : Int)
  let b := hi-(skip : Int)
  let short := liveInterval a b
  have endEq : a+(width : Int)-1 = b := final_endpoints lo hi order 3
  have largeTime : seventhReplay rule (liveInterval lo hi) t =
      seventhReplay rule short (t-skip) := by
    by_cases large : lo+18 ≤ hi
    · have failed : ¬ lo+1+4*(((t-1)/4 : Nat) : Int)+16 ≤ hi-1-4*(((t-1)/4 : Nat) : Int) := by
        intro would
        have yes : 0 < t ∧ lo+1+4*(((t-1)/4 : Nat) : Int)+16 ≤ hi-1-4*(((t-1)/4 : Nat) : Int) :=
          ⟨by omega,would⟩
        change (if 0 < t ∧ lo+1+4*(((t-1)/4 : Nat) : Int)+16 ≤ hi-1-4*(((t-1)/4 : Nat) : Int)
          then some _ else none) = none at terminal
        rw [if_pos yes] at terminal
        contradiction
      have room : lo+18+8*(finalCycles lo hi : Int) ≤ hi := by unfold finalCycles; omega
      have passed : 4*finalCycles lo hi+1 ≤ t := by unfold finalCycles; omega
      exact seventhReplay_trim high lo hi (finalCycles lo hi) t room passed
    · have none : finalCycles lo hi = 0 := by unfold finalCycles; omega
      simp [a,b,short,skip,finalSkip,none]
  change readSeventhFinite high short width (t-skip) x = (seventhReplay rule (liveInterval lo hi) t).2 x
  rw [largeTime]
  by_cases within : a ≤ x ∧ x < a+width
  · exact readSeventhFinite_exact high short a width (t-skip) x
      (fun _ l u => decide_eq_true ⟨l,by omega⟩) (decide_eq_false (by omega))
      (decide_eq_false (by omega)) within.1 within.2
  · unfold readSeventhFinite
    split
    · next expired =>
      have minimum := Nat.le_max_left 11 (sixthRunExpiry width)
      have settled : seventhHoleSettled high ≤ 11 := by cases high <;> decide
      unfold seventhRunExpiry at expired
      exact (seventh_hole_settled high short x (decide_eq_false (by omega)) (t-skip) (by omega)).symm
    · exact congrArg SeventhColumn.seventh (seventhCone_exact _ _ _ _)

/-- The seventh-line isolated reader keeps at most three startup
cycles and a terminal interval of at most fifty cells. -/
def readSeventhIsolated (high : Bool) (lo hi : Int) (t : Nat) (x : Int) : Bool :=
  if t < 11 then (seventhCone (planarRule high) (liveInterval lo hi) t x).seventh
  else match readSeventhWide high lo hi t x with
    | some value => value
    | none => readSeventhFinal high lo hi t x

theorem readSeventhIsolated_exact (high : Bool) (lo hi : Int) (t : Nat) (x : Int) (order : lo ≤ hi) :
    readSeventhIsolated high lo hi t x = (seventhReplay (planarRule high) (liveInterval lo hi) t).2 x := by
  unfold readSeventhIsolated
  by_cases early : t < 11
  · rw [if_pos early]
    exact congrArg SeventhColumn.seventh (seventhCone_exact _ _ _ _)
  · rw [if_neg early]
    cases val : readSeventhWide high lo hi t x with
    | none => exact readSeventhFinal_exact high lo hi t x order (by omega) val
    | some value => exact readSeventhWide_exact high lo hi t x value val

/-- Once extinction has been certified, even a very large clock can be
answered without constructing any part of the column cone. -/
def readEighthFinite (high : Bool) (row : Int → Bool) (width t : Nat) (x : Int) : Bool :=
  if eighthRunExpiry width ≤ t then false else (eighthCone (planarRule high) row t x).eighth

theorem readEighthFinite_exact (high : Bool) (row : Int → Bool) (a : Int) (width t : Nat) (x : Int)
    (live : ∀ z, a ≤ z → z < a+width → row z = true)
    (left : row (a-1) = false) (right : row (a+width) = false)
    (lo : a ≤ x) (hi : x < a+width) :
    readEighthFinite high row width t x = (eighthReplay (planarRule high) row t).2 x := by
  unfold readEighthFinite
  split
  · next late => exact (eighth_run_expired high row a width t live left right late x lo hi).symm
  · exact congrArg EighthColumn.eighth (eighthCone_exact _ _ _ _)

private def readEighthFinal (high : Bool) (lo hi : Int) (t : Nat) (x : Int) : Bool :=
  let skip := finalSkip lo hi 3
  readEighthFinite high (liveInterval (lo+skip) (hi-skip)) (finalWidth lo hi 3) (t-skip) x

theorem eighthTerminal_budget (lo hi : Int) :
    finalWidth lo hi 3 ≤ 50 ∧ eighthRunExpiry (finalWidth lo hi 3) ≤ 200 := by
  have bound := final_width_bound lo hi 3
  refine ⟨bound,?_⟩
  dsimp [eighthRunExpiry,seventhRunExpiry,sixthRunExpiry,fifthRunExpiry]
  omega

private theorem readEighthFinal_exact (high : Bool) (lo hi : Int) (t : Nat) (x : Int)
    (order : lo ≤ hi) (late : 15 ≤ t) (terminal : readEighthWide high lo hi t x = none) :
    readEighthFinal high lo hi t x = (eighthReplay (planarRule high) (liveInterval lo hi) t).2 x := by
  let skip := finalSkip lo hi 3
  let width := finalWidth lo hi 3
  let rule := planarRule high
  let a := lo+(skip : Int)
  let b := hi-(skip : Int)
  let short := liveInterval a b
  have endEq : a+(width : Int)-1 = b := final_endpoints lo hi order 3
  have largeTime : eighthReplay rule (liveInterval lo hi) t =
      eighthReplay rule short (t-skip) := by
    by_cases large : lo+18 ≤ hi
    · have failed : ¬ lo+1+4*(((t-1)/4 : Nat) : Int)+16 ≤ hi-1-4*(((t-1)/4 : Nat) : Int) := by
        intro would
        have yes : 0 < t ∧ lo+1+4*(((t-1)/4 : Nat) : Int)+16 ≤ hi-1-4*(((t-1)/4 : Nat) : Int) :=
          ⟨by omega,would⟩
        change (if 0 < t ∧ lo+1+4*(((t-1)/4 : Nat) : Int)+16 ≤ hi-1-4*(((t-1)/4 : Nat) : Int)
          then some _ else none) = none at terminal
        rw [if_pos yes] at terminal
        contradiction
      have room : lo+18+8*(finalCycles lo hi : Int) ≤ hi := by unfold finalCycles; omega
      have passed : 4*finalCycles lo hi+1 ≤ t := by unfold finalCycles; omega
      exact eighthReplay_trim high lo hi (finalCycles lo hi) t room passed
    · have none : finalCycles lo hi = 0 := by unfold finalCycles; omega
      simp [a,b,short,skip,finalSkip,none]
  change readEighthFinite high short width (t-skip) x = (eighthReplay rule (liveInterval lo hi) t).2 x
  rw [largeTime]
  by_cases within : a ≤ x ∧ x < a+width
  · exact readEighthFinite_exact high short a width (t-skip) x
      (fun _ l u => decide_eq_true ⟨l,by omega⟩) (decide_eq_false (by omega))
      (decide_eq_false (by omega)) within.1 within.2
  · unfold readEighthFinite
    split
    · next expired =>
      have minimum := Nat.le_max_left 15 (seventhRunExpiry width)
      have settled : eighthHoleSettled high ≤ 15 := by cases high <;> decide
      unfold eighthRunExpiry at expired
      exact (eighth_hole_settled high short x (decide_eq_false (by omega)) (t-skip) (by omega)).symm
    · exact congrArg EighthColumn.eighth (eighthCone_exact _ _ _ _)

/-- The eighth-line isolated reader keeps at most three startup
cycles and a terminal interval of at most fifty cells. -/
def readEighthIsolated (high : Bool) (lo hi : Int) (t : Nat) (x : Int) : Bool :=
  if t < 15 then (eighthCone (planarRule high) (liveInterval lo hi) t x).eighth
  else match readEighthWide high lo hi t x with
    | some value => value
    | none => readEighthFinal high lo hi t x

theorem readEighthIsolated_exact (high : Bool) (lo hi : Int) (t : Nat) (x : Int) (order : lo ≤ hi) :
    readEighthIsolated high lo hi t x = (eighthReplay (planarRule high) (liveInterval lo hi) t).2 x := by
  unfold readEighthIsolated
  by_cases early : t < 15
  · rw [if_pos early]
    exact congrArg EighthColumn.eighth (eighthCone_exact _ _ _ _)
  · rw [if_neg early]
    cases val : readEighthWide high lo hi t x with
    | none => exact readEighthFinal_exact high lo hi t x order (by omega) val
    | some value => exact readEighthWide_exact high lo hi t x value val

end CVLab.PeriodicColumns

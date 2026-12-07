import CVLab.PeriodicFifthPhases

namespace CVLab.PeriodicColumns

private def finalCycles (lo hi : Int) : Nat := (hi-lo-18).toNat/8

private def finalSkip (lo hi : Int) : Nat :=
  let cycles := finalCycles lo hi
  4*(cycles-min 2 cycles)

private def finalWidth (lo hi : Int) : Nat := (hi-lo-2*(finalSkip lo hi : Int)+1).toNat

private theorem final_width_bound (lo hi : Int) : finalWidth lo hi ≤ 42 := by
  have keep := Nat.min_le_left 2 (finalCycles lo hi)
  unfold finalWidth finalSkip
  dsimp only
  by_cases large : lo+18 ≤ hi
  · unfold finalCycles at keep ⊢
    omega
  · have cycles : finalCycles lo hi = 0 := by unfold finalCycles; omega
    simp only [cycles]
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

/-- A fixed-cost fallback for the end of a wide trajectory. It keeps at
most two whole cycles of the original seed and the terminal interaction. -/
private def readFifthFinal (high : Bool) (lo hi : Int) (t : Nat) (x : Int) : Bool :=
  let skipped := finalSkip lo hi
  readFifthShort high (lo+skipped) (finalWidth lo hi) (t-skipped) x

private theorem readFifthFinal_exact (high : Bool) (lo hi : Int) (t : Nat) (x : Int)
    (order : lo ≤ hi) (active : 0 < t) (terminal : readFifthWide high lo hi t x = none) :
    readFifthFinal high lo hi t x = (fifthReplay (planarRule high) (liveInterval lo hi) t).2 x := by
  let skip := finalSkip lo hi
  let width := finalWidth lo hi
  have endEq : lo+(skip : Int)+(width : Int)-1 = hi-skip := by
    have enough : 0 ≤ hi-lo-2*(skip : Int)+1 := by
      have hold := Nat.min_le_right 2 (finalCycles lo hi)
      by_cases large : lo+18 ≤ hi
      · dsimp [skip,finalSkip,finalCycles] at hold ⊢
        omega
      · have zero : finalCycles lo hi = 0 := by unfold finalCycles; omega
        simp [skip,finalSkip,zero]
        omega
    dsimp [width,finalWidth,skip] at enough ⊢
    rw [Int.toNat_of_nonneg enough]
    omega
  change readFifthShort high (lo+skip) width (t-skip) x = _
  rw [readFifthShort_exact,endEq]
  by_cases large : lo+18 ≤ hi
  · have failed : ¬ lo+1+4*(((t-1)/4 : Nat) : Int)+16 ≤ hi-1-4*(((t-1)/4 : Nat) : Int) := by
      intro would
      dsimp only [readFifthWide] at terminal
      have yes : 0 < t ∧ lo+1+4*(((t-1)/4 : Nat) : Int)+16 ≤ hi-1-4*(((t-1)/4 : Nat) : Int) :=
        ⟨active,would⟩
      change (if 0 < t ∧ lo+1+4*(((t-1)/4 : Nat) : Int)+16 ≤ hi-1-4*(((t-1)/4 : Nat) : Int)
        then some _ else none) = none at terminal
      rw [if_pos yes] at terminal
      contradiction
    have room : lo+18+8*(finalCycles lo hi : Int) ≤ hi := by unfold finalCycles; omega
    have passed : 4*finalCycles lo hi+1 ≤ t := by unfold finalCycles; omega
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

end CVLab.PeriodicColumns

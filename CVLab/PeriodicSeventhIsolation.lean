import CVLab.PeriodicSeventhPiece
import CVLab.PeriodicSixthIsolation

namespace CVLab.PeriodicColumns

/-- At clock eleven the seven-line state within a run of width at
least twenty-two depends only on its two endpoints. -/
theorem seventh_run_forget (high : Bool) (row other : Int → Bool) (lo hi : Int) (wide : lo+21 ≤ hi)
    (live : ∀ x, lo ≤ x → x ≤ hi → row x = true)
    (liveOther : ∀ x, lo ≤ x → x ≤ hi → other x = true)
    (left : row (lo-1) = false) (right : row (hi+1) = false)
    (leftOther : other (lo-1) = false) (rightOther : other (hi+1) = false)
    (t : Nat) (late : 11 ≤ t) (x : Int) (lower : lo ≤ x) (upper : x ≤ hi) :
    (seventhReplay (planarRule high) row t).column x =
      (seventhReplay (planarRule high) other t).column x := by
  let rule := planarRule high
  have settled : seventhHoleSettled high ≤ 11 := by cases high <;> decide
  have agree (age : Nat) : ∀ z, lo ≤ z → z ≤ hi →
      (seventhReplay rule row (age+11)).column z =
        (seventhReplay rule other (age+11)).column z := by
    induction age with
    | zero =>
      exact liveRun_cut_congr (seventhTick rule) SeventhRows.column (SeventhColumn.next rule)
        seventhSeed (fun b => ⟨⟨FifthColumn.seed b,false⟩,false⟩)
        (seventhTick_column rule) (fun _ _ => rfl) 11 (by decide) (seventhEdgeAfterEleven_exact high)
        row other lo hi (by omega) live liveOther left right leftOther rightOther
    | succ age ih =>
      intro z l u
      have sync (y : Int) (a : lo-1 ≤ y) (b : y ≤ hi+1) :
          (seventhReplay rule row (age+11)).column y =
            (seventhReplay rule other (age+11)).column y := by
        by_cases inside : lo ≤ y ∧ y ≤ hi
        · exact ih y inside.1 inside.2
        · have atGuard : y = lo-1 ∨ y = hi+1 := by omega
          have mature : seventhHoleSettled high ≤ age+11 := by omega
          rcases atGuard with rfl | rfl
          · exact (seventh_column_hole high row _ left _ mature).trans
              (seventh_column_hole high other _ leftOther _ mature).symm
          · exact (seventh_column_hole high row _ right _ mature).trans
              (seventh_column_hole high other _ rightOther _ mature).symm
      rw [show age+1+11 = age+11+1 by omega]
      change (seventhTick rule (seventhReplay rule row (age+11))).column z =
        (seventhTick rule (seventhReplay rule other (age+11))).column z
      rw [seventhTick_column,seventhTick_column,
        sync (z-1) (by omega) (by omega),sync z (by omega) (by omega),sync (z+1) (by omega) (by omega)]
  simpa only [show t-11+11 = t by omega] using agree (t-11) x lower upper

theorem seventh_run_isolate (high : Bool) (row : Int → Bool) (lo hi : Int) (wide : lo+21 ≤ hi)
    (live : ∀ x, lo ≤ x → x ≤ hi → row x = true)
    (left : row (lo-1) = false) (right : row (hi+1) = false) (t : Nat) (late : 11 ≤ t)
    (x : Int) (lower : lo ≤ x) (upper : x ≤ hi) :
    (seventhReplay (planarRule high) row t).column x =
      (seventhReplay (planarRule high) (liveInterval lo hi) t).column x :=
  seventh_run_forget high row (liveInterval lo hi) lo hi wide live
    (fun _ l r => decide_eq_true ⟨l,r⟩) left right
    (decide_eq_false (by omega)) (decide_eq_false (by omega)) t late x lower upper

def seventhRunExpiry (width : Nat) : Nat :=
  max 11 (sixthRunExpiry width)+(width+1)/2

theorem seventhSmallRun_budget (width : Nat) (small : width ≤ 21) : seventhRunExpiry width ≤ 77 := by
  dsimp [seventhRunExpiry,sixthRunExpiry,fifthRunExpiry]
  omega

theorem seventh_run_expired (high : Bool) (row : Int → Bool) (a : Int) (width t : Nat)
    (live : ∀ x, a ≤ x → x < a+width → row x = true)
    (left : row (a-1) = false) (right : row (a+width) = false)
    (late : seventhRunExpiry width ≤ t) (x : Int) (lo : a ≤ x) (hi : x < a+width) :
    (seventhReplay (planarRule high) row t).2 x = false := by
  let rule := planarRule high
  let base := max 11 (sixthRunExpiry width)
  have settled : seventhHoleSettled high ≤ 11 := by cases high <;> decide
  refine clippedInner_expired high (fun n => (fifthReplay rule row n).2)
    (fun n => (sixthReplay rule row n).2) (fun n => (seventhReplay rule row n).2)
    a width base t ?_ ?_ ?_ late x lo hi
  · intro age z
    change innerStep rule (seventhReplay rule row age).1.1.2 (seventhReplay rule row age).1.2
      (seventhReplay rule row age).2 z = _
    rw [seventh_prefix,sixth_prefix]
  · intro age past z l u
    have eleventh : 11 ≤ age := Nat.le_trans (Nat.le_max_left ..) past
    have sixthLate : sixthRunExpiry width ≤ age := Nat.le_trans (Nat.le_max_right ..) past
    have fifthLate : fifthRunExpiry width ≤ age := by
      unfold sixthRunExpiry at sixthLate
      have bound := Nat.le_max_right 10 (fifthRunExpiry width)
      omega
    by_cases here : a ≤ z ∧ z < a+width
    · exact ⟨fifthRun_expired row high a width age live left right fifthLate z here.1 here.2,
        sixth_run_expired high row a width age live left right sixthLate z here.1 here.2⟩
    · have atGuard : z = a-1 ∨ z = a+width := by omega
      have hole : row z = false := by rcases atGuard with rfl | rfl <;> assumption
      exact ⟨(fifth_hole_trace high row z hole age).trans (if_neg (by omega)),
        sixth_hole_after_nine high row z hole age (by omega)⟩
  · intro age past
    have mature : seventhHoleSettled high ≤ age :=
      Nat.le_trans settled (Nat.le_trans (Nat.le_max_left ..) past)
    exact ⟨seventh_hole_settled high row (a-1) left age mature,
      seventh_hole_settled high row (a+width) right age mature⟩

end CVLab.PeriodicColumns

import CVLab.PeriodicEighthPiece
import CVLab.PeriodicSeventhIsolation
import CVLab.Certificates.EighthRunEdges

namespace CVLab.PeriodicColumns

/-- At clock fifteen the eight-line state within a run of width at
least thirty depends only on its two endpoints. -/
theorem eighth_run_forget (high : Bool) (row other : Int → Bool) (lo hi : Int) (wide : lo+29 ≤ hi)
    (live : ∀ x, lo ≤ x → x ≤ hi → row x = true)
    (liveOther : ∀ x, lo ≤ x → x ≤ hi → other x = true)
    (left : row (lo-1) = false) (right : row (hi+1) = false)
    (leftOther : other (lo-1) = false) (rightOther : other (hi+1) = false)
    (t : Nat) (late : 15 ≤ t) (x : Int) (lower : lo ≤ x) (upper : x ≤ hi) :
    (eighthReplay (planarRule high) row t).column x =
      (eighthReplay (planarRule high) other t).column x := by
  let rule := planarRule high
  have settled : eighthHoleSettled high ≤ 15 := by cases high <;> decide
  have agree (age : Nat) : ∀ z, lo ≤ z → z ≤ hi →
      (eighthReplay rule row (age+15)).column z =
        (eighthReplay rule other (age+15)).column z := by
    induction age with
    | zero =>
      exact liveRun_cut_congr (eighthTick rule) EighthRows.column (EighthColumn.next rule)
        eighthSeed (fun b => ⟨⟨⟨FifthColumn.seed b,false⟩,false⟩,false⟩)
        (eighthTick_column rule) (fun _ _ => rfl) 15 (by decide) (eighthEdgeAfterFifteen_exact high)
        row other lo hi (by omega) live liveOther left right leftOther rightOther
    | succ age ih =>
      intro z l u
      have sync (y : Int) (a : lo-1 ≤ y) (b : y ≤ hi+1) :
          (eighthReplay rule row (age+15)).column y =
            (eighthReplay rule other (age+15)).column y := by
        by_cases inside : lo ≤ y ∧ y ≤ hi
        · exact ih y inside.1 inside.2
        · have atGuard : y = lo-1 ∨ y = hi+1 := by omega
          have mature : eighthHoleSettled high ≤ age+15 := by omega
          rcases atGuard with rfl | rfl
          · exact (eighth_column_hole high row _ left _ mature).trans
              (eighth_column_hole high other _ leftOther _ mature).symm
          · exact (eighth_column_hole high row _ right _ mature).trans
              (eighth_column_hole high other _ rightOther _ mature).symm
      rw [show age+1+15 = age+15+1 by omega]
      change (eighthTick rule (eighthReplay rule row (age+15))).column z =
        (eighthTick rule (eighthReplay rule other (age+15))).column z
      rw [eighthTick_column,eighthTick_column,
        sync (z-1) (by omega) (by omega),sync z (by omega) (by omega),sync (z+1) (by omega) (by omega)]
  simpa only [show t-15+15 = t by omega] using agree (t-15) x lower upper

theorem eighth_run_isolate (high : Bool) (row : Int → Bool) (lo hi : Int) (wide : lo+29 ≤ hi)
    (live : ∀ x, lo ≤ x → x ≤ hi → row x = true)
    (left : row (lo-1) = false) (right : row (hi+1) = false) (t : Nat) (late : 15 ≤ t)
    (x : Int) (lower : lo ≤ x) (upper : x ≤ hi) :
    (eighthReplay (planarRule high) row t).column x =
      (eighthReplay (planarRule high) (liveInterval lo hi) t).column x :=
  eighth_run_forget high row (liveInterval lo hi) lo hi wide live
    (fun _ l r => decide_eq_true ⟨l,r⟩) left right
    (decide_eq_false (by omega)) (decide_eq_false (by omega)) t late x lower upper

def eighthRunExpiry (width : Nat) : Nat :=
  max 15 (seventhRunExpiry width)+(width+1)/2

theorem eighthSmallRun_budget (width : Nat) (small : width ≤ 29) : eighthRunExpiry width ≤ 120 := by
  dsimp [eighthRunExpiry,seventhRunExpiry,sixthRunExpiry,fifthRunExpiry]
  omega

theorem eighth_run_expired (high : Bool) (row : Int → Bool) (a : Int) (width t : Nat)
    (live : ∀ x, a ≤ x → x < a+width → row x = true)
    (left : row (a-1) = false) (right : row (a+width) = false)
    (late : eighthRunExpiry width ≤ t) (x : Int) (lo : a ≤ x) (hi : x < a+width) :
    (eighthReplay (planarRule high) row t).2 x = false := by
  let rule := planarRule high
  let base := max 15 (seventhRunExpiry width)
  have settled : eighthHoleSettled high ≤ 15 := by cases high <;> decide
  refine clippedInner_expired high (fun n => (sixthReplay rule row n).2)
    (fun n => (seventhReplay rule row n).2) (fun n => (eighthReplay rule row n).2)
    a width base t ?_ ?_ ?_ late x lo hi
  · intro age z
    change innerStep rule (eighthReplay rule row age).1.1.2 (eighthReplay rule row age).1.2
      (eighthReplay rule row age).2 z = _
    rw [eighth_prefix,seventh_prefix]
  · intro age past z l u
    have cutoff : 15 ≤ age := Nat.le_trans (Nat.le_max_left ..) past
    have seventhLate : seventhRunExpiry width ≤ age := Nat.le_trans (Nat.le_max_right ..) past
    have sixthLate : sixthRunExpiry width ≤ age := by
      unfold seventhRunExpiry at seventhLate
      have bound := Nat.le_max_right 11 (sixthRunExpiry width)
      omega
    by_cases here : a ≤ z ∧ z < a+width
    · exact ⟨sixth_run_expired high row a width age live left right sixthLate z here.1 here.2,
        seventh_run_expired high row a width age live left right seventhLate z here.1 here.2⟩
    · have atGuard : z = a-1 ∨ z = a+width := by omega
      have hole : row z = false := by rcases atGuard with rfl | rfl <;> assumption
      have seventhReady : seventhHoleSettled high ≤ 15 := by cases high <;> decide
      exact ⟨sixth_hole_after_nine high row z hole age (by omega),
        seventh_hole_settled high row z hole age (Nat.le_trans seventhReady cutoff)⟩
  · intro age past
    have mature : eighthHoleSettled high ≤ age :=
      Nat.le_trans settled (Nat.le_trans (Nat.le_max_left ..) past)
    exact ⟨eighth_hole_settled high row (a-1) left age mature,
      eighth_hole_settled high row (a+width) right age mature⟩

end CVLab.PeriodicColumns

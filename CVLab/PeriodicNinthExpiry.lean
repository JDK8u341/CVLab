import CVLab.PeriodicNinthPiece
import CVLab.PeriodicEighthIsolation

namespace CVLab.PeriodicColumns

/-- After the preceding two lines expire, the ninth line erodes between
the same two seed guards. -/
def ninthRunExpiry (high : Bool) (width : Nat) : Nat :=
  max (ninthCutClock high 8) (eighthRunExpiry width)+(width+1)/2

theorem ninthSmallRun_budget (high : Bool) (width : Nat) (small : width ≤ 29) :
    ninthRunExpiry high width ≤ 135 := by
  have earlier := eighthSmallRun_budget width small
  have clock : ninthCutClock high 8 ≤ 120 := by cases high <;> decide
  unfold ninthRunExpiry
  have ready := Nat.max_le.mpr ⟨clock,earlier⟩
  omega

theorem ninth_run_expired (high : Bool) (settled : NinthGuardsSettle high)
    (row : Int → Bool) (origin a : Int) (width t : Nat)
    (live : ∀ x, a ≤ x → x < a+width → row x = true)
    (left : row (a-1) = false) (right : row (a+width) = false)
    (late : ninthRunExpiry high width ≤ t) (x : Int) (lo : a ≤ x) (hi : x < a+width) :
    evolve (planarRule high) t (rowSeed origin row) (x,origin-t+8) = false := by
  let base := max (ninthCutClock high 8) (eighthRunExpiry width)
  let rule := planarRule high
  have earlier : seventhRunExpiry width ≤ eighthRunExpiry width := by
    unfold eighthRunExpiry
    omega
  have seven : seventhHoleSettled high ≤ ninthCutClock high 8 := by cases high <;> decide
  have eight : eighthHoleSettled high ≤ ninthCutClock high 8 := by cases high <;> decide
  refine clippedInner_expired high (fun n => (seventhReplay rule row n).2)
    (fun n => (eighthReplay rule row n).2)
    (fun n x => evolve rule n (rowSeed origin row) (x,origin-n+8))
    a width base t ?_ ?_ ?_ late x lo hi
  · intro n z
    dsimp only
    have coord : origin-((n+1 : Nat) : Int)+8 = origin-n+7 := by omega
    rw [coord,evolve,← innerStep_planar]
    rw [show origin-(n : Int)+7-1 = origin-n+6 by omega,
      show origin-(n : Int)+7+1 = origin-n+8 by omega,
      funext (seventh_exact rule (ruleChoice high) row origin n),
      funext (eighth_exact rule (ruleChoice high) row origin n)]
  · intro age past z lower upper
    have ready : eighthRunExpiry width ≤ age := Nat.le_trans (Nat.le_max_right ..) past
    have cut : ninthCutClock high 8 ≤ age := Nat.le_trans (Nat.le_max_left ..) past
    by_cases present : a ≤ z ∧ z < a+width
    · exact ⟨seventh_run_expired high row a width age live left right
        (Nat.le_trans earlier ready) z present.1 present.2,
        eighth_run_expired high row a width age live left right ready z present.1 present.2⟩
    · have guard : z = a-1 ∨ z = a+width := by omega
      have hole : row z = false := by rcases guard with rfl | rfl <;> assumption
      exact ⟨seventh_hole_settled high row z hole age (Nat.le_trans seven cut),
        eighth_hole_settled high row z hole age (Nat.le_trans eight cut)⟩
  · intro n past
    have mature := Nat.le_trans (Nat.le_max_left (ninthCutClock high 8) (eighthRunExpiry width)) past
    exact ⟨settled row origin (a-1) left n mature 8 (by decide),
      settled row origin (a+width) right n mature 8 (by decide)⟩

/-- Query a single position in the exact eroded-input light cone. -/
def readNinthLocal (high : Bool) (row : Int → Bool) (t : Nat) (x : Int) : Bool :=
  match t with
  | 0 => false
  | n+1 =>
    (runColumnCone (layerColumnStep high) n
      (Vector.ofFn fun i => erodedLayers 9 false (rowErode row (x-n+i.val))))[8]

theorem readNinthLocal_exact (high : Bool) (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    readNinthLocal high row t x = evolve (planarRule high) t (rowSeed origin row) (x,origin-t+8) := by
  cases t with
  | zero =>
    have outside : origin-(0 : Nat)+8 ≠ origin := by omega
    simp only [readNinthLocal,evolve,rowSeed,beq_eq_false_iff_ne.mpr outside,Bool.false_and]
  | succ n => exact erodedLayerCone_read high row origin 9 n x ⟨8,by decide⟩

/-- A late query bypasses the cone entirely. Before expiry use the
eroded input and the exact local column recurrence. -/
def readNinthRun (high : Bool) (row : Int → Bool) (width t : Nat) (x : Int) : Bool :=
  if ninthRunExpiry high width ≤ t then false else readNinthLocal high row t x

theorem readNinthRun_exact (high : Bool) (settled : NinthGuardsSettle high)
    (row : Int → Bool) (origin a : Int) (width t : Nat)
    (live : ∀ y, a ≤ y → y < a+width → row y = true)
    (left : row (a-1) = false) (right : row (a+width) = false)
    (x : Int) (lo : a ≤ x) (hi : x < a+width) :
    readNinthRun high row width t x =
      evolve (planarRule high) t (rowSeed origin row) (x,origin-t+8) := by
  unfold readNinthRun
  split
  · next late => symm; exact ninth_run_expired high settled row origin a width t live left right late x lo hi
  · exact readNinthLocal_exact high row origin t x

theorem readNinthRun_above (high : Bool) (settled : NinthGuardsSettle high)
    (row : Int → Bool) (origin a : Int) (width t : Nat)
    (live : ∀ y, a ≤ y → y < a+width → row y = true)
    (left : row (a-1) = false) (right : row (a+width) = false)
    (x : Int) (lo : a ≤ x) (hi : x < a+width) :
    readNinthRun high row width t x =
      evolve (planarRule high) t (rowSeed origin row) (x,origin+t-8) := by
  rw [rowSeed_evolve_reflect]
  change readNinthRun high row width t x =
    evolve (planarRule high) t (rowSeed (-origin) row) (x,-(origin+t-8))
  rw [show -(origin+(t : Int)-8) = -origin-t+8 by omega]
  exact readNinthRun_exact high settled row (-origin) a width t live left right x lo hi

theorem readNinthLifeRun_exact (row : Int → Bool) (origin a : Int) (width t : Nat)
    (live : ∀ y, a ≤ y → y < a+width → row y = true)
    (left : row (a-1) = false) (right : row (a+width) = false)
    (x : Int) (lo : a ≤ x) (hi : x < a+width) :
    readNinthRun false row width t x = evolve life t (rowSeed origin row) (x,origin-t+8) :=
  readNinthRun_exact false (by unfold NinthGuardsSettle; exact ninthLife_column_blank)
    row origin a width t live left right x lo hi

end CVLab.PeriodicColumns

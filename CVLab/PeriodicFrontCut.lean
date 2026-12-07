import CVLab.PeriodicThirdBand

namespace CVLab.PeriodicColumns

/-- A moving band can perpetuate a blank interval if its two preceding
lines are blank one cell further out. At most two neighbors can survive. -/
private theorem blankLineStep (high : Bool) (g : Config) (z level radius : Int)
    (above : ∀ x, z-radius-1 ≤ x → x ≤ z+radius+1 →
      g (x,level-1) = false ∧ g (x,level) = false)
    (back : ∀ x, z-radius ≤ x → x ≤ z+radius → g (x,level+1) = false)
    (x : Int) (lo : z-radius ≤ x) (hi : x ≤ z+radius) :
    step (planarRule high) g (x,level) = false := by
  rw [← innerStep_planar]
  obtain ⟨a,b⟩ := above (x-1) (by omega) (by omega)
  obtain ⟨c,d⟩ := above x (by omega) (by omega)
  obtain ⟨e,f⟩ := above (x+1) (by omega) (by omega)
  unfold innerStep innerCount
  simp only [a,b,c,d,e,f,back x lo hi]
  cases high <;> cases g (x-1,level+1) <;> cases g (x+1,level+1) <;> rfl

/-- For each moving line at depth `d`, a certificate gives the first
time its centered interval of radius `radius-d` is blank. The times can
be staggered, as long as preceding lines enter no later. -/
def FrontCutBase (high : Bool) (row : Int → Bool) (origin center : Int) (radius : Nat)
    (clock : Nat → Nat) : Prop :=
  ∀ d, d ≤ radius → ∀ x : Int,
    center-((radius-d : Nat) : Int) ≤ x → x ≤ center+(radius-d : Nat) →
    evolve (planarRule high) (clock d) (rowSeed origin row) (x,origin-clock d+d) = false

theorem frontCut_persistent (high : Bool) (row : Int → Bool) (origin center : Int) (radius : Nat)
    (clock : Nat → Nat) (ordered : ∀ n m, n ≤ m → clock n ≤ clock m)
    (certificate : FrontCutBase high row origin center radius clock) :
    ∀ age d, d ≤ radius → clock d ≤ age → ∀ x : Int,
    center-((radius-d : Nat) : Int) ≤ x → x ≤ center+(radius-d : Nat) →
    evolve (planarRule high) age (rowSeed origin row) (x,origin-age+d) = false := by
  have quiet : planarRule high false 0 = false := by cases high <;> rfl
  have before (t : Nat) (x y : Int) (early : y < origin-t) :
      evolve (planarRule high) t (rowSeed origin row) (x,y) = false :=
    beforeFront (planarRule high) quiet origin _ (by
      intro p lo
      have ne : p.2 ≠ origin := by omega
      simp [rowSeed,beq_eq_false_iff_ne.mpr ne]) t (x,y) early
  intro age
  induction age with
  | zero =>
    intro d fit start x lo hi
    have eq : clock d = 0 := by omega
    simpa only [eq] using certificate d fit x lo hi
  | succ t ih =>
    intro d fit start x lo hi
    by_cases first : clock d = t+1
    · simpa only [first] using certificate d fit x lo hi
    have reached : clock d ≤ t := by omega
    let level := origin-(t : Int)+(d : Int)-1
    let r : Int := ((radius-d : Nat) : Int)
    have upper (k : Nat) (pos : Int) (near : center-r-1 ≤ pos) (far : pos ≤ center+r+1)
        (take : 1 ≤ k) (small : k ≤ 2) :
        evolve (planarRule high) t (rowSeed origin row) (pos,origin-t+(d : Int)-k) = false := by
      by_cases present : k ≤ d
      · have height : origin-(t : Int)+(d : Int)-(k : Int) = origin-t+((d-k : Nat) : Int) := by omega
        rw [height]
        exact ih (d-k) (by omega) (Nat.le_trans (ordered _ _ (by omega)) reached)
          pos (by dsimp [r] at near; omega) (by dsimp [r] at far; omega)
      · exact before t pos _ (by omega)
    have coordinate : origin-((t+1 : Nat) : Int)+(d : Int) = level := by dsimp [level]; omega
    rw [coordinate,evolve]
    apply blankLineStep high _ center level r _ _ x lo hi
    · intro y l u
      constructor
      · have eq : level-1 = origin-(t : Int)+(d : Int)-(2 : Nat) := by dsimp [level]; omega
        rw [eq]
        exact upper 2 y l u (by decide) (by decide)
      · exact upper 1 y l u (by decide) (by decide)
    · intro y l u
      have eq : level+1 = origin-(t : Int)+d := by dsimp [level]; omega
      rw [eq]
      exact ih d fit reached y l u

/-- The entire center column is blank through the certified depth once
all its entry clocks have elapsed. -/
theorem frontCut_column (high : Bool) (row : Int → Bool) (origin center : Int) (radius : Nat)
    (clock : Nat → Nat) (ordered : ∀ n m, n ≤ m → clock n ≤ clock m)
    (certificate : FrontCutBase high row origin center radius clock)
    (age : Nat) (ready : clock radius ≤ age) (d : Nat) (fit : d ≤ radius) :
    evolve (planarRule high) age (rowSeed origin row) (center,origin-age+d) = false :=
  frontCut_persistent high row origin center radius clock ordered certificate age d fit
    (Nat.le_trans (ordered _ _ fit) ready) center (by omega) (by omega)

end CVLab.PeriodicColumns

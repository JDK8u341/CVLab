import Std

namespace CVLab.NonnegativePair

/-- Extended Euclidean recursion. The recursive call replaces the first
    argument by the remainder, even if the target is very large. -/
private def coeff (a b : Nat) : Int × Int :=
  if _h : a = 0 then (0,1)
  else
    let uv := coeff (b%a) a
    (uv.2 - ((b/a : Nat) : Int) * uv.1, uv.1)
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

private theorem bezout (a b : Nat) :
    (a : Int)*(coeff a b).1 + (b : Int)*(coeff a b).2 = Nat.gcd a b := by
  induction a,b using Nat.gcd.induction with
  | H0 b => simp [coeff]
  | H1 a b pos ih =>
    rw [coeff,dif_neg (by omega),Nat.gcd_rec]
    have step := congrArg (fun n : Nat => (n : Int)) (Nat.mod_add_div b a)
    simp only [Int.ofNat_add,Int.ofNat_mul] at step
    dsimp only
    have split : (b : Int)*(coeff (b%a) a).1 =
        ((b%a : Nat) : Int)*(coeff (b%a) a).1 +
        (a : Int)*(((b/a : Nat) : Int)*(coeff (b%a) a).1) := by
      rw [← Int.mul_assoc,← Int.add_mul,step]
    rw [split,Int.mul_sub]
    omega

/-- A Bézout coefficient projects any solution to its first coordinate
    modulo b/g, where g is the gcd. -/
private theorem project (A B u v x y : Int) (unit : A*u+B*v = 1) :
    u*(A*x+B*y) = x+B*(u*y-v*x) := by
  have combine : (A*u+B*v)*x = x := by rw [unit,Int.one_mul]
  rw [Int.add_mul] at combine
  rw [Int.mul_add,Int.mul_sub,
    show u*(A*x) = A*u*x by ac_rfl, show u*(B*y) = B*(u*y) by ac_rfl,← Int.mul_assoc B v x]
  omega

private def residue (a b t : Nat) : Nat :=
  let g := Nat.gcd a b
  (((coeff a b).1 * ((t/g : Nat) : Int)) % ((b/g : Nat) : Int)).toNat

private theorem residue_eq (a b x y : Nat) (pos : 0 < b) :
    residue a b (a*x+b*y) = x % (b / Nat.gcd a b) := by
  let g := Nat.gcd a b
  let A := a/g
  let B := b/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ pos
  have ga : g*A = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have gb : g*B = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have unit : (A : Int)*(coeff a b).1 + (B : Int)*(coeff a b).2 = 1 := by
    apply Int.eq_of_mul_eq_mul_left (a := (g : Int)) (by omega)
    rw [Int.mul_add,← Int.mul_assoc,← Int.mul_assoc,← Int.ofNat_mul,← Int.ofNat_mul,
      ga,gb,Int.mul_one]
    exact bezout a b
  have target : (a*x+b*y)/g = A*x+B*y := by
    rw [← Nat.mul_div_right (A*x+B*y) gp, Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc,ga,gb]
  change (((coeff a b).1 * (((a*x+b*y)/g : Nat) : Int)) % (B : Int)).toNat = x%B
  rw [target,Int.ofNat_add,Int.ofNat_mul,Int.ofNat_mul,project _ _ _ _ _ _ unit,
    Int.add_mul_emod_self_left,← Int.ofNat_emod,Int.toNat_ofNat]

private def first (a b t : Nat) : Nat :=
  if b = 0 then t/a else residue a b t

/-- Find the nonnegative solution with least first coordinate. If there
    is no solution, the final arithmetic check rejects the candidate. -/
def solve? (a b t : Nat) : Option (Nat × Nat) :=
  let x := first a b t
  let y := (t-a*x)/b
  if a*x+b*y = t then some (x,y) else none

theorem sound (hit : solve? a b t = some (x,y)) : a*x+b*y = t := by
  unfold solve? at hit
  dsimp only at hit
  split at hit
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    assumption
  · contradiction

/-- The tie break is canonical even when one or both coefficients vanish. -/
theorem least (hit : solve? a b t = some (x,y)) (other : a*u+b*v = t) : x ≤ u := by
  have choice : first a b t = x := by
    unfold solve? at hit
    dsimp only at hit
    split at hit
    · exact (Prod.mk.inj (Option.some.inj hit)).1
    · contradiction
  rw [← choice,← other]
  by_cases zero : b = 0
  · subst b
    simp only [first,if_pos rfl,Nat.zero_mul,Nat.add_zero]
    by_cases az : a = 0
    · simp [az]
    rw [Nat.mul_div_right u (by omega : 0 < a)]
    simp
  · rw [first,if_neg zero,residue_eq _ _ _ _ (by omega)]
    exact Nat.mod_le _ _

/-- For a fixed first coordinate the second one is forced when b is
    positive. In the free case the solver chooses zero. -/
theorem second_least (hit : solve? a b t = some (x,y)) (other : a*x+b*v = t) : y ≤ v := by
  by_cases zero : b = 0
  · subst b
    unfold solve? at hit
    dsimp only at hit
    split at hit
    · rw [← (Prod.mk.inj (Option.some.inj hit)).2,Nat.div_zero]
      exact Nat.zero_le _
    · contradiction
  · have eq : b*y = b*v := Nat.add_left_cancel ((sound hit).trans other.symm)
    exact Nat.le_of_eq (Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) eq)

private theorem found (a b x y : Nat) :
    ∃ z : Nat, a*first a b (a*x+b*y)+b*z = a*x+b*y := by
  by_cases zero : b = 0
  · subst b
    refine ⟨0,?_⟩
    simp only [first,if_pos rfl,Nat.zero_mul,Nat.add_zero]
    exact Nat.mul_div_cancel' (Nat.dvd_mul_right _ _)
  rw [first,if_neg zero,residue_eq _ _ _ _ (by omega)]
  let g := Nat.gcd a b
  let A := a/g
  let B := b/g
  have ga : g*A = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have gb : g*B = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have swap : b*A = a*B := by
    rw [← gb,← ga]
    ac_rfl
  refine ⟨A*(x/B)+y,?_⟩
  change a*(x%B) + b*(A*(x/B)+y) = _
  rw [Nat.mul_add,← Nat.mul_assoc,swap,Nat.mul_assoc,← Nat.add_assoc,← Nat.mul_add,
    Nat.mod_add_div]

theorem exact (a b t : Nat) : (solve? a b t).isSome ↔ ∃ x y : Nat, a*x+b*y = t := by
  constructor
  · intro success
    cases hit : solve? a b t with
    | none => simp [hit] at success
    | some p => exact ⟨p.1,p.2,sound hit⟩
  · rintro ⟨x,y,rfl⟩
    obtain ⟨z,eq⟩ := found a b x y
    let i := first a b (a*x+b*y)
    have div : b ∣ a*x+b*y-a*i := ⟨z,by unfold i; omega⟩
    have pass : a*i+b*((a*x+b*y-a*i)/b) = a*x+b*y := by
      rw [Nat.mul_div_cancel' div]
      unfold i
      omega
    rw [solve?,if_pos pass]
    rfl

end CVLab.NonnegativePair

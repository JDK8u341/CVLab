import CVLab.PeriodicTrailRuns
import CVLab.PeriodicFrontProgram

namespace CVLab.PeriodicColumns

private def minimumDistance {α : Type} (xs : List α) (distance : α → Int) (bound : Int) : Int :=
  xs.foldl (fun best i => min best (distance i)) bound

private theorem minimumDistance_spec {α : Type} (xs : List α) (distance : α → Int) (bound : Int) :
    minimumDistance xs distance bound ≤ bound ∧
    (∀ i ∈ xs, minimumDistance xs distance bound ≤ distance i) ∧
    (minimumDistance xs distance bound = bound ∨
      ∃ i ∈ xs, minimumDistance xs distance bound = distance i) := by
  induction xs generalizing bound with
  | nil => simp [minimumDistance]
  | cons head tail ih =>
    let next := min bound (distance head)
    obtain ⟨shorter,each,attained⟩ := ih next
    change minimumDistance tail distance next ≤ bound ∧
      (∀ i ∈ head :: tail, minimumDistance tail distance next ≤ distance i) ∧
      (minimumDistance tail distance next = bound ∨
        ∃ i ∈ head :: tail, minimumDistance tail distance next = distance i)
    refine ⟨Int.le_trans shorter (Int.min_le_left ..),?_,?_⟩
    · intro i listed
      rcases List.mem_cons.mp listed with rfl | prior
      · exact Int.le_trans shorter (Int.min_le_right ..)
      · exact each i prior
    · rcases attained with atNext | ⟨i,listed,atI⟩
      · by_cases le : bound ≤ distance head
        · exact .inl (atNext.trans (Int.min_eq_left le))
        · exact .inr ⟨head,by simp,atNext.trans (Int.min_eq_right (by omega))⟩
      · exact .inr ⟨i,List.mem_cons_of_mem _ listed,atI⟩

private theorem nearest_spec {α : Type} (xs : List α) (someInput : xs ≠ [])
    (distance : α → Int) (bound : Int) (range : ∀ i, 0 ≤ distance i ∧ distance i < bound) :
    0 ≤ minimumDistance xs distance bound ∧
    (∀ i ∈ xs, minimumDistance xs distance bound ≤ distance i) ∧
    (∃ i ∈ xs, minimumDistance xs distance bound = distance i) := by
  obtain ⟨_,each,attained⟩ := minimumDistance_spec xs distance bound
  have below : minimumDistance xs distance bound < bound := by
    cases xs with
    | nil => exact False.elim (someInput rfl)
    | cons head tail => exact Int.lt_of_le_of_lt (each head (by simp)) (range head).2
  obtain ⟨i,listed,atI⟩ := attained.resolve_left (by omega)
  exact ⟨atI.symm ▸ (range i).1,each,⟨i,listed,atI⟩⟩

private def leftDistance {p : Nat} (x : Int) (i : Fin (p+1)) : Int :=
  (x-(i.val : Int)) % ((p+1 : Nat) : Int)

private def rightDistance {p : Nat} (x : Int) (i : Fin (p+1)) : Int :=
  ((i.val : Int)-x) % ((p+1 : Nat) : Int)

private theorem residue_leftDistance {p : Nat} (x : Int) (i : Fin (p+1)) :
    residue p (x-leftDistance x i) = i := by
  apply Fin.ext
  apply Int.ofNat.inj
  change ((residue p (x-leftDistance x i)).val : Int) = (i.val : Int)
  rw [residue_value,leftDistance,Int.sub_emod_emod,
    show x-(x-(i.val : Int)) = i.val by omega,Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)]

private theorem residue_rightDistance {p : Nat} (x : Int) (i : Fin (p+1)) :
    residue p (x+rightDistance x i) = i := by
  apply Fin.ext
  apply Int.ofNat.inj
  change ((residue p (x+rightDistance x i)).val : Int) = (i.val : Int)
  rw [residue_value,rightDistance,Int.add_emod_emod,
    show x+((i.val : Int)-x) = i.val by omega,Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)]

private theorem nonneg_emod_le (a n : Int) (nonneg : 0 ≤ a) (pos : 0 < n) : a%n ≤ a := by
  have q := Int.ediv_nonneg nonneg (by omega : 0 ≤ n)
  have product := Int.mul_nonneg (by omega : 0 ≤ n) q
  have division := Int.emod_add_ediv a n
  omega

/-- A closed input with a binary period and a list of dead addresses.
Repeated addresses denote the same dead cell. -/
def rowFromHoles {p : Nat} (holes : List (Fin (p+1))) : Row p :=
  fun i => !holes.contains i

/-- Query the second moving row without materializing its period or
replaying its history. Two sparse scans find the endpoints of the run. -/
def readPeriodicTrail {p : Nat} (holes : List (Fin (p+1))) (t : Nat) (x : Int) : Bool :=
  if holes.isEmpty then t%2 == 1 else
    let left := minimumDistance holes (leftDistance x) (p+1 : Nat)
    let right := minimumDistance holes (rightDistance x) (p+1 : Nat)
    if left = 0 ∨ right = 0 then false else readRun (x-left+1) (x+right-1) t x

theorem readPeriodicTrail_exact {p : Nat} (holes : List (Fin (p+1))) (t : Nat) (x : Int) :
    readPeriodicTrail holes t x = trailingRow (rowFromHoles holes) (fun _ => false) t x := by
  rw [← moving_periodic_trail]
  cases holes with
  | nil =>
    change (t%2 == 1) = (movingReplay (fun _ => true) t).2 x
    rw [moving_full]
  | cons hole rest =>
    let holes := hole :: rest
    let row := fun z => rowFromHoles holes (residue p z)
    let period : Int := (p+1 : Nat)
    let left := minimumDistance holes (leftDistance x) period
    let right := minimumDistance holes (rightDistance x) period
    let a := x-left+1
    let b := x+right-1
    have pos : 0 < period := by dsimp [period]; omega
    have modRange (n : Int) : 0 ≤ n%period ∧ n%period < period :=
      ⟨Int.emod_nonneg n (by omega),Int.emod_lt_of_pos n pos⟩
    obtain ⟨leftNonneg,leftLower,⟨i,inLeft,atLeft⟩⟩ :=
      nearest_spec holes (by simp [holes]) (leftDistance x) period (fun i => modRange (x-i.val))
    obtain ⟨rightNonneg,rightLower,⟨j,inRight,atRight⟩⟩ :=
      nearest_spec holes (by simp [holes]) (rightDistance x) period (fun j => modRange (j.val-x))
    change 0 ≤ left at leftNonneg
    change 0 ≤ right at rightNonneg
    change left = leftDistance x i at atLeft
    change right = rightDistance x j at atRight
    have hole_iff (z : Int) : row z = false ↔ residue p z ∈ holes := by
      simp [row,rowFromHoles]
    have leftDead : row (x-left) = false :=
      (hole_iff _).mpr (by rwa [atLeft,residue_leftDistance])
    have rightDead : row (x+right) = false :=
      (hole_iff _).mpr (by rwa [atRight,residue_rightDistance])
    change (if left = 0 ∨ right = 0 then false else readRun a b t x) = (movingReplay row t).2 x
    split
    · rename_i onHole
      have dead : row x = false := by
        rcases onHole with isLeft | isRight
        · simpa [isLeft] using leftDead
        · simpa [isRight] using rightDead
      exact (moving_dead row x dead t).2.symm
    · rename_i offHoles
      have clear (z : Int) (lo : a ≤ z) (hi : z ≤ b) : row z = true := by
        cases dead : row z with
        | true => rfl
        | false =>
          exfalso
          have listed := (hole_iff z).mp dead
          have zMod := residue_value p z
          change ((residue p z).val : Int) = z % period at zMod
          by_cases side : z ≤ x
          · have near := leftLower (residue p z) listed
            change left ≤ (x-((residue p z).val : Int))%period at near
            rw [zMod,Int.sub_emod_emod] at near
            have fit := nonneg_emod_le (x-z) period (by omega) pos
            dsimp only [a] at lo
            omega
          · have near := rightLower (residue p z) listed
            change right ≤ (((residue p z).val : Int)-x)%period at near
            rw [zMod,Int.emod_sub_emod] at near
            have fit := nonneg_emod_le (z-x) period (by omega) pos
            dsimp only [b] at hi
            omega
      have l : a-1 = x-left := by dsimp [a]; omega
      have r : b+1 = x+right := by dsimp [b]; omega
      rw [readRun_exact]
      exact (moving_isolate row a b clear (l ▸ leftDead) (r ▸ rightDead) t x
        (by dsimp only [a]; omega) (by dsimp only [b]; omega)).2.symm

theorem rowFromHoles_sparse {p : Nat} (holes : List (Fin (p+1))) :
    rowFromHoles holes = (SparseRow.ofZeros p holes).alive := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [SparseRow.ofZeros_alive]
  simp [rowFromHoles]

/-- Reordering or deduplicating the input addresses preserves every read. -/
theorem readPeriodicTrail_congr {p : Nat} {first second : List (Fin (p+1))}
    (same : ∀ i, i ∈ first ↔ i ∈ second) (t : Nat) (x : Int) :
    readPeriodicTrail first t x = readPeriodicTrail second t x := by
  have rowSame : rowFromHoles first = rowFromHoles second := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simpa [rowFromHoles] using not_congr (same i)
  rw [readPeriodicTrail_exact,readPeriodicTrail_exact,rowSame]

theorem readPeriodicTrail_plane (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {p : Nat} (holes : List (Fin (p+1))) (origin : Int) (t : Nat) (x : Int) :
    readPeriodicTrail holes t x =
      evolve rule t (rowSeed origin (fun z => rowFromHoles holes (residue p z))) (x,origin-t+1) := by
  rw [readPeriodicTrail_exact]
  let row := rowFromHoles holes
  let initial := rowSeed origin (fun z => row (residue p z))
  have blank (site : Point) (outside : site.2 < origin) : initial site = false := by
    simp [initial,rowSeed,beq_eq_false_iff_ne.mpr (by omega : site.2 ≠ origin)]
  have adjacent : (fun z => initial (z,origin+1)) = fun _ => false := by
    funext z
    simp [initial,rowSeed,beq_eq_false_iff_ne.mpr (by omega : origin+1 ≠ origin)]
  have boundary (z : Int) : initial (z,origin) = row (residue p z) := by
    simp [initial,rowSeed]
  simpa only [adjacent] using trailingRow_exact rule supported row origin initial blank boundary t x

theorem readPeriodicTrail_above (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {p : Nat} (holes : List (Fin (p+1))) (origin : Int) (t : Nat) (x : Int) :
    readPeriodicTrail holes t x =
      evolve rule t (rowSeed origin (fun z => rowFromHoles holes (residue p z))) (x,origin+t-1) := by
  rw [rowSeed_evolve_reflect rule origin _ t (x,origin+t-1)]
  change _ = evolve rule t (rowSeed (-origin) _) (x,-(origin+(t : Int)-1))
  rw [show -(origin+(t : Int)-1) = -origin-(t : Int)+1 by omega]
  exact readPeriodicTrail_plane rule supported holes (-origin) t x

/-- Output a finite segment of the second moving row using the same seed
description for every query. -/
def trailingWindow {p : Nat} (holes : List (Fin (p+1))) (t : Nat) (start : Int) (width : Nat) :
    Vector Bool width :=
  Vector.ofFn fun i => readPeriodicTrail holes t (start+i.val)

theorem trailingWindow_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {p : Nat} (holes : List (Fin (p+1))) (origin : Int) (t : Nat) (start : Int) (width : Nat)
    (i : Fin width) :
    (trailingWindow holes t start width).get i =
      evolve rule t (rowSeed origin (fun z => rowFromHoles holes (residue p z)))
        (start+(i.val : Int),origin-t+1) := by
  change (trailingWindow holes t start width)[i.val] = _
  rw [trailingWindow,Vector.getElem_ofFn]
  exact readPeriodicTrail_plane rule supported holes origin t _

end CVLab.PeriodicColumns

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
    readTrailDistances left right t x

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
    have pos : 0 < period := by dsimp [period]; omega
    have modRange (n : Int) : 0 ≤ n%period ∧ n%period < period :=
      ⟨Int.emod_nonneg n (by omega),Int.emod_lt_of_pos n pos⟩
    obtain ⟨leftNonneg,leftLower,⟨i,inLeft,atLeft⟩⟩ :=
      nearest_spec holes (by simp [holes]) (leftDistance x) period (fun i => modRange (x-i.val))
    obtain ⟨rightNonneg,rightLower,⟨j,inRight,atRight⟩⟩ :=
      nearest_spec holes (by simp [holes]) (rightDistance x) period (fun j => modRange (j.val-x))
    have dead_iff (i : Fin (p+1)) : rowFromHoles holes i = false ↔ i ∈ holes := by
      simp [rowFromHoles]
    change readTrailDistances left right t x = (movingReplay row t).2 x
    rw [moving_periodic_trail]
    exact readTrailDistances_exact (rowFromHoles holes) x t left right
      ⟨leftNonneg,⟨i,(dead_iff i).mpr inLeft,atLeft⟩,fun i dead => leftLower i ((dead_iff i).mp dead)⟩
      ⟨rightNonneg,⟨j,(dead_iff j).mpr inRight,atRight⟩,fun j dead => rightLower j ((dead_iff j).mp dead)⟩

theorem rowFromHoles_sparse {p : Nat} (holes : List (Fin (p+1))) :
    rowFromHoles holes = (SparseRow.ofZeros p holes).alive := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [SparseRow.ofZeros_alive]
  simp [rowFromHoles]

theorem SparseRow.trail_ofZeros {p : Nat} (holes : List (Fin (p+1))) (t : Nat) (x : Int) :
    (SparseRow.ofZeros p holes).trail t x = readPeriodicTrail holes t x := by
  rw [SparseRow.trail_exact,readPeriodicTrail_exact,rowFromHoles_sparse]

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
  exact trailingRow_seed rule supported _ origin t x

theorem readPeriodicTrail_above (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {p : Nat} (holes : List (Fin (p+1))) (origin : Int) (t : Nat) (x : Int) :
    readPeriodicTrail holes t x =
      evolve rule t (rowSeed origin (fun z => rowFromHoles holes (residue p z))) (x,origin+t-1) := by
  rw [readPeriodicTrail_exact]
  exact trailingRow_seed_above rule supported _ origin t x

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

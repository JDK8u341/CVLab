import CVLab.Lifting
import Init.Data.Vector.Lemmas

namespace CVLab.PeriodicColumns

private def shrinkColumnCone (step : α → α → α → α) (columns : Vector α (n+2)) : Vector α n :=
  Vector.ofFn fun i => step columns[i.val] columns[i.val+1] columns[i.val+2]

/-- Return a whole window using one shared shrinking halo. -/
def runColumnWindow (step : α → α → α → α) (width : Nat) :
    (time : Nat) → Vector α (width+2*time) → Vector α width
  | 0, columns => columns
  | t+1, columns => runColumnWindow step width t (shrinkColumnCone step columns)

theorem runColumnWindow_succ_ofFn (step : α → α → α → α) (width time : Nat)
    (f : Nat → α) :
    runColumnWindow step width (time+1) (Vector.ofFn fun i => f i.val) =
      runColumnWindow step width time
        (Vector.ofFn fun i => step (f i.val) (f (i.val+1)) (f (i.val+2))) := by
  simp only [runColumnWindow,shrinkColumnCone]
  apply congrArg (runColumnWindow step width time)
  apply Vector.ext
  intro i fits
  simp only [Vector.getElem_ofFn,Fin.val_mk]
  have read (j : Nat) (limit : j < width+2*time+2) :
      (Vector.ofFn (n := width+2*(time+1)) (fun p => f p.val))[j]'(by omega) = f j :=
    Vector.getElem_ofFn (by omega)
  exact congr (congr (congrArg step (read i (by omega))) (read (i+1) (by omega)))
    (read (i+2) (by omega))

theorem runColumnWindow_map (step : α → α → α → α) (other : β → β → β → β) (read : α → β)
    (commutes : ∀ l m r, read (step l m r) = other (read l) (read m) (read r))
    (width time : Nat) (input : Vector α (width+2*time)) :
    (runColumnWindow step width time input).map read =
      runColumnWindow other width time (input.map read) := by
  induction time with
  | zero => rfl
  | succ t ih =>
    simp only [runColumnWindow,ih]
    congr 1
    apply Vector.ext
    intro j inside
    simp only [shrinkColumnCone,Vector.getElem_map,Vector.getElem_ofFn,commutes]
    have entry (k : Nat) (room : k < width+2*(t+1)) : (input.map read)[k] = read input[k] :=
      Vector.getElem_map read room
    exact congr (congr (congrArg other (entry j (by omega)).symm)
      (entry (j+1) (by omega)).symm) (entry (j+2) (by omega)).symm

/-- Evaluate a radius-one rule on a shrinking horizontal cone. Each
intermediate column is computed once and shared by its neighbors. -/
def runColumnCone (step : α → α → α → α) : (time : Nat) → Vector α (2*time+1) → α
  | 0, columns => columns[0]
  | t+1, columns => runColumnCone step t (shrinkColumnCone step columns)

theorem runColumnCone_map (step : α → α → α → α) (other : β → β → β → β) (read : α → β)
    (commutes : ∀ l m r, read (step l m r) = other (read l) (read m) (read r))
    (time : Nat) (input : Vector α (2*time+1)) :
    read (runColumnCone step time input) = runColumnCone other time (input.map read) := by
  induction time with
  | zero => simp [runColumnCone]
  | succ t ih =>
    simp only [runColumnCone,ih]
    congr 1
    apply Vector.ext
    intro j inside
    simp only [shrinkColumnCone,Vector.getElem_map,Vector.getElem_ofFn,commutes]
    have entry (k : Nat) (room : k < 2*(t+1)+1) : (input.map read)[k] = read input[k] :=
      Vector.getElem_map read room
    exact congr (congr (congrArg other (entry j (by omega)).symm)
      (entry (j+1) (by omega)).symm) (entry (j+2) (by omega)).symm

private theorem iterate_head (tick : α → α) (t : Nat) (band : α) :
    iterate tick t (tick band) = iterate tick (t+1) band := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [iterate,ih]

theorem runColumnWindow_exact (tick : β → β) (column : β → Int → α) (step : α → α → α → α)
    (locality : ∀ band x, column (tick band) x =
      step (column band (x-1)) (column band x) (column band (x+1)))
    (width t : Nat) (band : β) (a : Int) :
    runColumnWindow step width t (Vector.ofFn fun i => column band (a-t+i.val)) =
      Vector.ofFn (fun (i : Fin width) => column (iterate tick t band) (a+i.val)) := by
  induction t generalizing band with
  | zero => simp [runColumnWindow,iterate]
  | succ t ih =>
    have sample :
        shrinkColumnCone step (n := width+2*t)
          (Vector.ofFn fun i => column band (a-((t+1 : Nat) : Int)+i.val)) =
        Vector.ofFn fun i => column (tick band) (a-t+i.val) := by
      apply Vector.ext
      intro i fits
      simp only [shrinkColumnCone,Vector.getElem_ofFn,locality,Int.natCast_add,Int.ofNat_eq_coe]
      congr 2 <;> omega
    change runColumnWindow step width t (shrinkColumnCone step (Vector.ofFn fun i =>
      column band (a-((t+1 : Nat) : Int)+i.val))) = _
    rw [sample,ih,iterate_head]

/-- A column reader following a radius-one update can be evaluated by
sampling its initial cone and applying `runColumnCone`. -/
theorem runColumnCone_exact (tick : β → β) (column : β → Int → α) (step : α → α → α → α)
    (locality : ∀ band x, column (tick band) x =
      step (column band (x-1)) (column band x) (column band (x+1)))
    (t : Nat) (band : β) (x : Int) :
    runColumnCone step t (Vector.ofFn fun i => column band (x-t+i.val)) =
      column (iterate tick t band) x := by
  induction t generalizing band with
  | zero => simp [runColumnCone,iterate]
  | succ t ih =>
    have sample :
        shrinkColumnCone step (n := 2*t+1)
          (Vector.ofFn fun i => column band (x-((t+1 : Nat) : Int)+i.val)) =
        Vector.ofFn fun i => column (tick band) (x-t+i.val) := by
      apply Vector.ext
      intro i fits
      simp only [shrinkColumnCone,Vector.getElem_ofFn,locality,Int.natCast_add,Int.ofNat_eq_coe]
      congr 2 <;> omega
    change runColumnCone step t (shrinkColumnCone step (Vector.ofFn fun i =>
      column band (x-((t+1 : Nat) : Int)+i.val))) = _
    rw [sample,ih,iterate_head]

end CVLab.PeriodicColumns

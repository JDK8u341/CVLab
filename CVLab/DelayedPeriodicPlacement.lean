import CVLab.DelayedPeriodicTiles

namespace CVLab.DelayedBlocks.PeriodicTiles

open LatePeriodic (Period)

/-- A separately translated view, with its own physical pitch and time palette. -/
structure Placed (high : Bool) where
  view : View high
  origin : Point

def Placed.read (a : Placed high) : Config := shift a.origin a.view.read

theorem Placed.read_exact (high : Bool) (atlas : Atlas high) (t : Nat) (p : Period) (d : Point) :
    (Placed.mk (prepare high atlas t p) d).read = evolve (rule high) t (shift d (p.seed high)) := by
  rw [Placed.read,evolve_shift]
  exact congrArg (shift d) (PeriodicTiles.read_exact high atlas t p)

theorem Placed.read_repeat (a : Placed high) (x y : Int) :
    a.read (x+(a.view.horizontalPeriod : Int),y) = a.read (x,y) := by
  change a.view.read (x+(a.view.horizontalPeriod : Int)-a.origin.1,y-a.origin.2) = _
  rw [show x+(a.view.horizontalPeriod : Int)-a.origin.1 =
    x-a.origin.1+(a.view.horizontalPeriod : Int) by omega]
  exact a.view.read_horizontalPeriod (x-a.origin.1,y-a.origin.2)

private def Placed.rows (a : Placed high) : List Int :=
  (List.range 16).map fun (i : Nat) => a.origin.2-6+(i : Int)

private theorem Placed.mem_rows (a : Placed high) (y : Int) :
    y ∈ a.rows ↔ -6 ≤ y-a.origin.2 ∧ y-a.origin.2 < 10 := by
  simp only [Placed.rows,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,small,atRow⟩
    omega
  · intro inside
    exact ⟨(y-a.origin.2+6).toNat,by omega,by omega⟩

private theorem Placed.read_off_rows (a : Placed high) (x y : Int) (outside : y ∉ a.rows) :
    a.read (x,y) = false := by
  have off : ¬ (-6 ≤ y-a.origin.2 ∧ y-a.origin.2 < 10) :=
    fun inside => outside ((a.mem_rows y).mpr inside)
  change a.view.read (x-a.origin.1,y-a.origin.2) = false
  rw [View.read,dif_neg off]

/-- Search only in the two translated bands and a sum of physical period lengths.
    The rule, origin, and clock of each input may be chosen independently. -/
@[nospecialize] def Placed.difference (a : Placed h) (b : Placed k) : Option Point :=
  let columns := List.range (a.view.horizontalPeriod+b.view.horizontalPeriod)
  (a.rows++b.rows).findSome? fun y =>
    columns.findSome? fun (x : Nat) =>
      let point : Point := (x,y)
      if a.read point == b.read point then none else some point

theorem Placed.difference_sound (a : Placed h) (b : Placed k) (point : Point)
    (found : a.difference b = some point) : a.read point ≠ b.read point := by
  obtain ⟨y,_,atRow⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨x,_,atCol⟩ := List.exists_of_findSome?_eq_some atRow
  by_cases same : a.read (x,y) = b.read (x,y)
  · simp [same] at atCol
  · have pos : ((x : Int),y) = point := by simpa [same] using atCol
    exact pos ▸ same

theorem Placed.difference_none (a : Placed h) (b : Placed k) :
    a.difference b = none ↔ a.read = b.read := by
  simp only [Placed.difference,List.findSome?_eq_none_iff,List.mem_range]
  constructor
  · intro checked
    funext p
    by_cases row : p.2 ∈ a.rows++b.rows
    · apply PeriodicWordCompare.periodic_agree_int (fun x => a.read (x,p.2)) (fun x => b.read (x,p.2))
        _ _ a.view.horizontalPeriod_pos b.view.horizontalPeriod_pos
        (fun x => a.read_repeat x p.2) (fun x => b.read_repeat x p.2) _ p.1
      intro x small
      by_cases same : a.read (x,p.2) = b.read (x,p.2)
      · exact same
      · have impossible := checked p.2 row x small
        simp [same] at impossible
    · rw [a.read_off_rows p.1 p.2 (fun mem => row (List.mem_append_left _ mem)),
        b.read_off_rows p.1 p.2 (fun mem => row (List.mem_append_right _ mem))]
  · intro same
    simp [same]

def Placed.compare (a : Placed h) (b : Placed k) : Bool := (a.difference b).isNone

theorem Placed.compare_exact (a : Placed h) (b : Placed k) :
    a.compare b = true ↔ a.read = b.read := by
  simpa [Placed.compare] using a.difference_none b

theorem Placed.compare_evolve (a : Atlas h) (b : Atlas k) (s t : Nat) (p q : Period) (d e : Point) :
    (Placed.mk (prepare h a s p) d).compare (Placed.mk (prepare k b t q) e) = true ↔
      evolve (rule h) s (shift d (p.seed h)) = evolve (rule k) t (shift e (q.seed k)) := by
  rw [Placed.compare_exact,Placed.read_exact,Placed.read_exact]

end CVLab.DelayedBlocks.PeriodicTiles

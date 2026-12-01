import CVLab.OneColumnRunReadout
import CVLab.RunPlan

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse

def singleTimeModel (time : Nat) : CVLab.RunPlan.Model Check where
  darkPass check := check dark
  permitsRun := permitsRun time
  replay input origin := checkRows (run time empty (tape origin input)) origin
  nil := fun _ _ => rfl
  deadCons := deadCons_check time
  finalRun := finalRun_check time
  runCons := runCons_check time

abbrev Derives (time : Nat) := CVLab.RunPlan.Derives (singleTimeModel time)
abbrev FiniteFits (time : Nat) := CVLab.RunPlan.FiniteFits (singleTimeModel time)

theorem Derives.finiteFits {time : Nat} {requests : List Check} (derived : Derives time requests)
    (origin : Int) : FiniteFits time origin requests :=
  CVLab.RunPlan.Derives.finiteFits derived origin

theorem derives_iff_finite (time : Nat) (origin : Int) (requests : List Check) :
    Derives time requests ↔ FiniteFits time origin requests :=
  CVLab.RunPlan.derives_iff_finite (singleTimeModel time) origin requests

def unrestricted : Check := fun _ => true

def withHalo (time : Nat) (requests : List Check) : List Check :=
  List.replicate time unrestricted ++ requests ++ List.replicate time unrestricted

private theorem checkRows_unrestricted (tracks : Line × Line) (origin : Int) (count : Nat) :
    checkRows tracks origin (List.replicate count unrestricted) = true := by
  induction count generalizing origin with
  | zero => rfl
  | succ count prior => simp [List.replicate_succ,checkRows,unrestricted,prior]

theorem checkRows_withHalo (tracks : Line × Line) (origin : Int) (time : Nat) (requests : List Check) :
    checkRows tracks (origin-(time : Int)) (withHalo time requests) = checkRows tracks origin requests := by
  simp only [withHalo,checkRows_append,List.length_replicate,checkRows_unrestricted,Bool.true_and,Bool.and_true]
  rw [show origin-(time : Int)+(time : Int) = origin by omega]

def Fits (time : Nat) (origin : Int) (requests : List Check) : Prop :=
  ∃ east : Line, checkRows (run time empty east) origin requests = true

/-- A finite request window never needs more than its two radius-time buffers,
    even if the original eastern column is infinite. -/
theorem derives_iff_fits (time : Nat) (origin : Int) (requests : List Check) :
    Derives time (withHalo time requests) ↔ Fits time origin requests := by
  rw [derives_iff_finite time (origin-(time : Int))]
  constructor
  · rintro ⟨input,_,reads⟩
    simp only [singleTimeModel] at reads
    rw [checkRows_withHalo] at reads
    exact ⟨tape (origin-(time : Int)) input,reads⟩
  · rintro ⟨east,reads⟩
    let low := origin-(time : Int)
    let extent := (withHalo time requests).length
    let input := List.ofFn fun i : Fin extent => east (low+(i.val : Int))
    refine ⟨input,List.length_ofFn,?_⟩
    simp only [singleTimeModel]
    rw [checkRows_withHalo]
    have same : checkRows (run time empty (tape low input)) origin requests =
        checkRows (run time empty east) origin requests := by
      apply checkRows_eq
      intro y yLow yHigh
      have localReads := run_local empty (tape low input) empty east time y (by
        intro j lower upper
        refine ⟨rfl,?_⟩
        change tape low (List.ofFn (fun i : Fin extent => east (low+(i.val : Int)))) j = east j
        rw [tape_window]
        apply if_pos
        dsimp [low,extent]
        simp only [withHalo,List.length_append,List.length_replicate,Int.natCast_add]
        omega)
      exact Prod.ext localReads.1 localReads.2
    exact same.trans reads

def physicalTracks (high : Bool) (grid : Config) (column : Int) (time : Nat) : Line × Line :=
  (fun y => CVLab.evolve (probeRule high) time grid (column+(time : Int),y),
   fun y => CVLab.evolve (probeRule high) time grid (column+(time : Int)+1,y))

theorem tracks_exact (high : Bool) (grid : Config) (column : Int) (time : Nat)
    (eastBlank : ∀ p, column+1 < p.1 → grid p = false)
    (westBlank : ∀ y, grid (column,y) = false) :
    physicalTracks high grid column time = run time empty (fun y => grid (column+1,y)) := by
  apply Prod.ext <;> funext y
  · have exactValue := physical_exact high grid column eastBlank time y (0 : Fin 2)
    rw [funext westBlank] at exactValue
    change CVLab.evolve (probeRule high) time grid (column+(time : Int)+0,y) = _ at exactValue
    simpa only [physicalTracks,Int.add_zero] using exactValue
  · have exactValue := physical_exact high grid column eastBlank time y (1 : Fin 2)
    rw [funext westBlank] at exactValue
    exact exactValue

def installs (column : Int) (east : Line) : Config :=
  fun p => if p.1 = column+1 then east p.2 else false

def PhysicalFits (high : Bool) (column : Int) (time : Nat) (origin : Int) (requests : List Check) : Prop :=
  ∃ grid : Config, (∀ p, column+1 < p.1 → grid p = false) ∧
    (∀ y, grid (column,y) = false) ∧
    checkRows (physicalTracks high grid column time) origin requests = true

theorem fits_iff_physical (high : Bool) (column : Int) (time : Nat) (origin : Int) (requests : List Check) :
    Fits time origin requests ↔ PhysicalFits high column time origin requests := by
  constructor
  · rintro ⟨east,reads⟩
    have eastBlank (p : Point) (outside : column+1 < p.1) : installs column east p = false := by
      exact if_neg (by omega)
    have westBlank (y : Int) : installs column east (column,y) = false := by
      exact if_neg (by simp; omega)
    refine ⟨installs column east,eastBlank,westBlank,?_⟩
    rw [tracks_exact high _ column time eastBlank westBlank]
    simpa only [installs,if_pos rfl] using reads
  · rintro ⟨grid,eastBlank,westBlank,reads⟩
    rw [tracks_exact high _ column time eastBlank westBlank] at reads
    exact ⟨fun y => grid (column+1,y),reads⟩

end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse

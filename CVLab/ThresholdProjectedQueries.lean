import CVLab.ThresholdOrdinalIndex

namespace CVLab.ThresholdSeamClosure.Projection

open HighLifeRowBlocks.Clause
open DelayedBlocks.Dense.Named.LifeHistory.RectangleCover
open IndependentGliderQueries (Thresholds grid)

variable {m : Nat} {widths : Fin m → Nat}

def Admitted (seams : List (Seam widths)) (lo hi : Fin m → Nat) (thresholds : Thresholds widths) : Prop :=
  (∀ i, lo i ≤ (thresholds i).val ∧ (thresholds i).val ≤ hi i) ∧
    ∀ e ∈ seams, e.fits (fun i => (thresholds i).val)

theorem witness_thresholds (seams : List (Seam widths)) (lo hi : Fin m → Nat)
    (within : ∀ i, hi i ≤ widths i) (lane : Fin m) (x : Nat) :
    Witness seams lo hi lane x ↔ ∃ thresholds : Thresholds widths,
      Admitted seams lo hi thresholds ∧ (thresholds lane).val = x := by
  constructor
  · rintro ⟨values,bounds,fits,atX⟩
    let thresholds (i : Fin m) : Fin (widths i+1) := ⟨values i,Nat.lt_succ_of_le (Nat.le_trans (bounds i).2 (within i))⟩
    exact ⟨thresholds,⟨bounds,fits⟩,atX⟩
  · rintro ⟨thresholds,⟨bounds,fits⟩,atX⟩
    exact ⟨fun i => (thresholds i).val,bounds,fits,atX⟩

theorem possible_on_evolution (rule : Rule) (supported : rule = life ∨ rule = highLife) (time : Nat)
    (seams : List (Seam widths)) (lo hi : Fin m → Nat) (within : ∀ i, hi i ≤ widths i)
    (lane : Fin m) (slot : Fin (widths lane)) (value : Bool) :
    possible (compile seams lo hi lane) slot.val value = true ↔
      ∃ thresholds : Thresholds widths, Admitted seams lo hi thresholds ∧
        evolve rule time ((grid widths thresholds).decode 0) (Glider.marker time (lane.val : Int) (slot.val : Int)) = value := by
  rw [possible_exact _ (fun r used => (compile_range seams lo hi lane r used).2.1)]
  simp only [compile_exact,witness_thresholds seams lo hi within,← IndependentGliderQueries.read_exact rule supported,
    IndependentGliderQueries.marker_read,Chain.bits]
  constructor
  · rintro ⟨threshold,⟨thresholds,fit,rfl⟩,value⟩
    exact ⟨thresholds,fit,value⟩
  · rintro ⟨thresholds,fit,value⟩
    exact ⟨(thresholds lane).val,⟨thresholds,fit,rfl⟩,value⟩

def recoverLane (index : OrdinalIndex) (lane : Fin m) (time : Nat) (config : Config) : Option MonotoneSearch.Result :=
  index.recover (fun slot => config (Glider.marker time (lane.val : Int) (slot : Int)))

theorem recoverLane_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) (time : Nat)
    (seams : List (Seam widths)) (lo hi : Fin m → Nat) (within : ∀ i, hi i ≤ widths i) (lane : Fin m)
    (thresholds : Thresholds widths) (valid : Admitted seams lo hi thresholds) :
    let ranges := compile seams lo hi lane
    ∃ result, recoverLane (OrdinalIndex.build ranges) lane time (evolve rule time ((grid widths thresholds).decode 0)) = some result ∧
      result.index = (thresholds lane).val ∧ result.comparisons ≤ Chain.budget (count ranges-1) := by
  let ranges := compile seams lo hi lane
  let config := evolve rule time ((grid widths thresholds).decode 0)
  have found : ∃ i, select ranges i = some (thresholds lane).val :=
    (select_support ..).mpr ⟨fun i => (thresholds i).val,valid.1,valid.2,rfl⟩
  simp only [recoverLane,OrdinalIndex.recover_exact]
  apply recover_exact ranges _ _ (compile_ordered ..) found
  intro i x before atX
  have next := (select_some ranges (i+1)).mpr before
  obtain ⟨y,high⟩ := Option.isSome_iff_exists.mp next
  have later := select_strict ranges (compile_ordered ..) i (i+1) x y atX high (Nat.lt_succ_self _)
  obtain ⟨r,member,_,upperY⟩ := select_member ranges (i+1) y high
  have limit := (compile_range seams lo hi lane r member).2.2
  have small : x < widths lane := by have := within lane; omega
  change config (Glider.marker time (lane.val : Int) (x : Int)) = _
  rw [show config = IndependentGliderQueries.read widths thresholds time from
    (IndependentGliderQueries.read_exact rule supported widths thresholds time).symm]
  exact IndependentGliderQueries.marker_read widths thresholds time lane ⟨x,small⟩

private theorem counted_finish {α β Q : Type} (config : Q → Bool) (plan : CellQueryPlan.Plan α Q) (answer : α → β) :
    CellQueryPlan.runCounted config (CellQueryPlan.bind plan (fun a => .done (answer a))) =
      (answer (CellQueryPlan.run config plan),(CellQueryPlan.runCounted config plan).2) := by
  induction plan with
  | done a => rfl
  | ask point next ih =>
    simp only [CellQueryPlan.bind,CellQueryPlan.runCounted,CellQueryPlan.run,ih]

/-- Any physical query plan returning the selected threshold distinguishes all supported ordinals. -/
theorem information_bound (rule : Rule) (time : Nat) (seams : List (Seam widths)) (lo hi : Fin m → Nat)
    (within : ∀ i, hi i ≤ widths i) (lane : Fin m) (plan : CellQueryPlan.Plan Nat) (budget : Nat)
    (solves : ∀ thresholds : Thresholds widths, Admitted seams lo hi thresholds →
      CellQueryPlan.run (evolve rule time ((grid widths thresholds).decode 0)) plan = (thresholds lane).val)
    (atMost : ∀ thresholds : Thresholds widths, Admitted seams lo hi thresholds →
      (CellQueryPlan.runCounted (evolve rule time ((grid widths thresholds).decode 0)) plan).2 ≤ budget) :
    count (compile seams lo hi lane) ≤ 2^budget := by
  classical
  let ranges := compile seams lo hi lane
  let total := count ranges
  have chooseInput (i : Fin total) : ∃ thresholds : Thresholds widths, Admitted seams lo hi thresholds ∧
      select ranges i.val = some (thresholds lane).val := by
    obtain ⟨x,found⟩ := Option.isSome_iff_exists.mp ((select_some ranges i.val).mpr i.isLt)
    have witnessed := (select_support ..).mp ⟨i.val,found⟩
    obtain ⟨thresholds,admitted,atX⟩ := (witness_thresholds seams lo hi within lane x).mp witnessed
    exact ⟨thresholds,admitted,atX.symm ▸ found⟩
  let input := fun i : Fin total => Classical.choose (chooseInput i)
  let world (i : Nat) : Config := if h : i < total then evolve rule time ((grid widths (input ⟨i,h⟩)).decode 0)
    else fun _ => false
  let answer := fun x => (rank ranges x).getD 0
  let decode := CellQueryPlan.bind plan (fun x => .done (answer x))
  change total ≤ _
  rw [← @List.length_range total]
  apply CellQueryPlan.output_count_bound decode world _ List.nodup_range _
  · intro x member
    let i : Fin total := ⟨x,List.mem_range.mp member⟩
    have model := (Classical.choose_spec (chooseInput i)).1
    have code := rank_select ranges (compile_ordered ..) x (input i lane).val (Classical.choose_spec (chooseInput i)).2
    have eq : world x = evolve rule time ((grid widths (input i)).decode 0) := dif_pos i.isLt
    rw [eq,CellQueryPlan.run_bind,solves _ model]
    change (rank ranges (input i lane).val).getD 0 = x
    simp [code]
  · intro x member
    let i : Fin total := ⟨x,List.mem_range.mp member⟩
    have eq : world x = evolve rule time ((grid widths (input i)).decode 0) := dif_pos i.isLt
    simp only [decode,counted_finish,eq]
    exact atMost _ (Classical.choose_spec (chooseInput i)).1

theorem worst_input (rule : Rule) (time : Nat) (seams : List (Seam widths)) (lo hi : Fin m → Nat)
    (within : ∀ i, hi i ≤ widths i) (lane : Fin m) (plan : CellQueryPlan.Plan Nat)
    (nonempty : 0 < count (compile seams lo hi lane))
    (solves : ∀ thresholds : Thresholds widths, Admitted seams lo hi thresholds →
      CellQueryPlan.run (evolve rule time ((grid widths thresholds).decode 0)) plan = (thresholds lane).val) :
    ∃ thresholds : Thresholds widths, Admitted seams lo hi thresholds ∧
      Chain.budget (count (compile seams lo hi lane)-1) ≤
        (CellQueryPlan.runCounted (evolve rule time ((grid widths thresholds).decode 0)) plan).2 := by
  classical
  let ranges := compile seams lo hi lane
  let budget := Chain.budget (count ranges-1)
  change ∃ thresholds, Admitted seams lo hi thresholds ∧ budget ≤ _
  by_cases zero : budget = 0
  · obtain ⟨x,found⟩ := Option.isSome_iff_exists.mp ((select_some ranges 0).mpr nonempty)
    have witnessed := (select_support ..).mp ⟨0,found⟩
    obtain ⟨thresholds,valid,_⟩ := (witness_thresholds seams lo hi within lane x).mp witnessed
    exact ⟨thresholds,valid,zero.symm ▸ Nat.zero_le _⟩
  · apply Classical.byContradiction
    intro fails
    have smaller := information_bound rule time seams lo hi within lane plan (budget-1) solves
      (fun thresholds model => by
        have insufficient : ¬budget ≤
            (CellQueryPlan.runCounted (evolve rule time ((grid widths thresholds).decode 0)) plan).2 :=
          fun h => fails ⟨thresholds,model,h⟩
        omega)
    have enough : (count ranges-1)+1 ≤ 2^(budget-1) := by
      have shape : (count ranges-1)+1 = count ranges := by change 0 < count ranges at nonempty; omega
      rw [shape]
      exact smaller
    have impossible : budget ≤ budget-1 := (Chain.budget_exact _ _).mpr enough
    omega

end CVLab.ThresholdSeamClosure.Projection

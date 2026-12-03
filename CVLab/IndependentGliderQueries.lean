import CVLab.IndependentProbeQueries
import CVLab.MonotoneQueryPlan
import CVLab.ThresholdGliderQueries

namespace CVLab.IndependentGliderQueries

open HighLifeRowBlocks.Clause
open DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

variable {m : Nat}

abbrev Thresholds (widths : Fin m → Nat) := (lane : Fin m) → Fin (widths lane+1)

def grid (widths : Fin m → Nat) (thresholds : Thresholds widths) : DiagonalGliderGrid :=
  ⟨fun _ => 0,fun lane row =>
    if h : 0 ≤ lane ∧ lane.toNat < m then Chain.word (thresholds ⟨lane.toNat,h.2⟩) row else false⟩

def read (widths : Fin m → Nat) (thresholds : Thresholds widths) (time : Nat) : Config :=
  let source := grid widths thresholds
  fun p => (DiagonalGliderGrid.observationKey source.alignment (time,p)).elim false
    (fun name => source.data name.1 name.2)

theorem read_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (widths : Fin m → Nat) (thresholds : Thresholds widths) (time : Nat) :
    read widths thresholds time = evolve rule time ((grid widths thresholds).decode 0) :=
  funext fun p => DiagonalGliderGrid.observationKey_exact rule supported (grid widths thresholds) (time,p)

theorem advance (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (widths : Fin m → Nat) (thresholds : Thresholds widths) (time ticks : Nat) :
    read widths thresholds (time+ticks) = evolve rule ticks (read widths thresholds time) := by
  rw [read_exact rule supported,read_exact rule supported,evolve_add]

/-- All physical cells at a known clock are constant or read one lane. -/
def probe (widths : Fin m → Nat) (time : Nat) (p : Point) : IndependentProbeQueries.Probe m :=
  match DiagonalGliderGrid.observationKey (fun _ => 0) (time,p) with
  | none => .constant false
  | some (lane,row) =>
    if h : 0 ≤ lane ∧ lane.toNat < m then
      .coordinate ⟨lane.toNat,h.2⟩ (fun cut => decide ((cut : Int) ≤ row ∧ row < (widths ⟨lane.toNat,h.2⟩ : Int)))
    else .constant false

theorem probe_exact (widths : Fin m → Nat) (thresholds : Thresholds widths) (time : Nat) :
    (fun p => (probe widths time p).eval (fun i => (thresholds i).val)) = read widths thresholds time := by
  funext p
  cases key : DiagonalGliderGrid.observationKey (fun _ => 0) (time,p) with
  | none => simp [probe,read,grid,key,IndependentProbeQueries.Probe.eval]
  | some name =>
    obtain ⟨lane,row⟩ := name
    by_cases fits : 0 ≤ lane ∧ lane.toNat < m <;>
      simp [probe,read,grid,key,fits,IndependentProbeQueries.Probe.eval,Chain.word]

theorem marker_read (widths : Fin m → Nat) (thresholds : Thresholds widths) (time : Nat)
    (lane : Fin m) (i : Fin (widths lane)) :
    read widths thresholds time (Glider.marker time (lane.val : Int) (i.val : Int)) = Chain.bits (thresholds lane) i := by
  have valid : (0 : Int) ≤ ↑lane.val ∧ ((lane.val : Int).toNat < m) := by simp [lane.isLt]
  have key : (⟨(lane.val : Int).toNat,valid.2⟩ : Fin m) = lane := Fin.ext (by simp)
  simp [read,grid,Glider.marker_key,valid,key,Chain.word,Chain.bits,i.isLt]

def budget (widths : Fin m → Nat) : Nat := ((List.finRange m).map (Chain.budget ∘ widths)).sum

theorem worst_input (widths : Fin m → Nat) (time : Nat) (plan : CellQueryPlan.Plan (Fin m → Nat))
    (solves : ∀ thresholds : Thresholds widths,
      CellQueryPlan.run (read widths thresholds time) plan = (fun i => (thresholds i).val)) :
    ∃ thresholds : Thresholds widths,
      budget widths ≤ (CellQueryPlan.runCounted (read widths thresholds time) plan).2 := by
  let domain := fun i : Fin m => List.range (widths i+1)
  obtain ⟨input,fits,lower⟩ := IndependentProbeQueries.worst_input plan (probe widths time) domain
    (fun i empty => by have len := congrArg List.length empty; simp [domain] at len)
    (fun _ => List.nodup_range) (fun input fits => by
      let cuts : Thresholds widths := fun i => ⟨input i,List.mem_range.mp (fits i)⟩
      exact (congrArg (fun f => CellQueryPlan.run f plan) (probe_exact widths cuts time)).trans (solves cuts))
  let cuts : Thresholds widths := fun i => ⟨input i,List.mem_range.mp (fits i)⟩
  refine ⟨cuts,?_⟩
  rw [← probe_exact widths cuts time]
  simpa [IndependentProbeQueries.budget,domain,budget,Function.comp_def] using lower

theorem depth_lower_bound (widths : Fin m → Nat) (time : Nat) (plan : CellQueryPlan.Plan (Fin m → Nat))
    (solves : ∀ thresholds : Thresholds widths,
      CellQueryPlan.run (read widths thresholds time) plan = (fun i => (thresholds i).val)) :
    budget widths ≤ plan.depth := by
  obtain ⟨cuts,lower⟩ := worst_input widths time plan solves
  exact Nat.le_trans lower (CellQueryPlan.counted_le_depth (read widths cuts time) plan)

theorem evolve_worst_input (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (widths : Fin m → Nat) (time : Nat) (plan : CellQueryPlan.Plan (Fin m → Nat))
    (solves : ∀ cuts : Thresholds widths,
      CellQueryPlan.run (evolve rule time ((grid widths cuts).decode 0)) plan = fun i => (cuts i).val) :
    ∃ cuts : Thresholds widths,
      budget widths ≤ (CellQueryPlan.runCounted (evolve rule time ((grid widths cuts).decode 0)) plan).2 := by
  obtain ⟨cuts,lower⟩ := worst_input widths time plan (fun cuts => by
    rw [read_exact rule supported]
    exact solves cuts)
  exact ⟨cuts,read_exact rule supported widths cuts time ▸ lower⟩

def lanePlan (widths : Fin m → Nat) (time : Nat) (lane : Fin m) : CellQueryPlan.Plan Nat :=
  CellQueryPlan.rename (fun i : Nat => Glider.marker time (lane.val : Int) (i : Int))
    (MonotoneSearch.plan 0 (widths lane))

theorem lanePlan_run (widths : Fin m → Nat) (thresholds : Thresholds widths) (time : Nat) (lane : Fin m) :
    CellQueryPlan.run (read widths thresholds time) (lanePlan widths time lane) = (thresholds lane).val := by
  let sample := fun i : Nat => read widths thresholds time (Glider.marker time (lane.val : Int) (i : Int))
  let guarded := fun i : Nat => if i < widths lane then sample i else true
  rw [lanePlan,CellQueryPlan.run_rename,MonotoneSearch.plan_congr sample guarded _ _ (by
    intro i _ inside
    simp [guarded,inside]),MonotoneSearch.plan_run _ _ _ 0]
  exact Chain.locateBy_exact (thresholds lane) sample (marker_read widths thresholds time lane)

theorem lanePlan_budget (widths : Fin m → Nat) (time : Nat) (lane : Fin m) :
    (lanePlan widths time lane).depth ≤ Chain.budget (widths lane) := by
  have cap := (Chain.budget_exact (widths lane) _).mp (Nat.le_refl _)
  have bound := MonotoneSearch.plan_budget (Chain.budget (widths lane)) 0 (widths lane) (by omega)
  exact Nat.le_trans (Nat.le_of_eq (CellQueryPlan.depth_rename _ _)) bound

private def collect (widths : Fin m → Nat) (time : Nat) :
    List (Fin m) → Vector Nat m → CellQueryPlan.Plan (Fin m → Nat)
  | [], found => .done found.get
  | i::todo, found => CellQueryPlan.bind (lanePlan widths time i) (fun cut => collect widths time todo (found.set i cut))

private theorem collect_run (widths : Fin m → Nat) (thresholds : Thresholds widths) (time : Nat)
    (lanes : List (Fin m)) (found : Vector Nat m) (j : Fin m) :
    CellQueryPlan.run (read widths thresholds time) (collect widths time lanes found) j =
      if j ∈ lanes then (thresholds j).val else found.get j := by
  induction lanes generalizing found with
  | nil => simp [collect,CellQueryPlan.run]
  | cons i todo ih =>
    rw [collect,CellQueryPlan.run_bind,lanePlan_run,ih]
    by_cases listed : j ∈ todo
    · simp [listed]
    · by_cases eq : j = i
      · subst j
        simp only [List.mem_cons, true_or, if_true,listed,if_false]
        change (found.set i.val (thresholds i).val i.isLt)[i.val] = _
        simp
      · simp only [List.mem_cons,eq,listed,or_self,if_false]
        change (found.set i.val (thresholds i).val i.isLt)[j.val] = found[j.val]
        have ne : i.val ≠ j.val := fun e => eq (Fin.ext e.symm)
        simp [Vector.getElem_set,ne]

private theorem collect_depth (widths : Fin m → Nat) (time : Nat) (lanes : List (Fin m)) (found : Vector Nat m) :
    (collect widths time lanes found).depth ≤ (lanes.map (Chain.budget ∘ widths)).sum := by
  induction lanes generalizing found with
  | nil => exact Nat.le_refl _
  | cons i todo ih =>
    simp only [collect,List.map_cons,List.sum_cons,Function.comp_apply]
    exact Nat.le_trans (CellQueryPlan.depth_bind_le _ _ _ (fun cut => ih (found.set i cut)))
      (Nat.add_le_add_right (lanePlan_budget widths time i) _)

def recover (widths : Fin m → Nat) (time : Nat) : CellQueryPlan.Plan (Fin m → Nat) :=
  collect widths time (List.finRange m) (Vector.replicate m 0)

theorem recover_exact (widths : Fin m → Nat) (thresholds : Thresholds widths) (time : Nat) :
    CellQueryPlan.run (read widths thresholds time) (recover widths time) = fun i => (thresholds i).val := by
  funext i
  simp [recover,collect_run,mem_finRange]

theorem recover_depth (widths : Fin m → Nat) (time : Nat) : (recover widths time).depth = budget widths :=
  Nat.le_antisymm (collect_depth _ _ _ _) (depth_lower_bound widths time _ (fun c => recover_exact _ c time))

theorem evolve_recover_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (widths : Fin m → Nat) (thresholds : Thresholds widths) (time : Nat) :
    CellQueryPlan.run (evolve rule time ((grid widths thresholds).decode 0)) (recover widths time) =
      fun i => (thresholds i).val := by
  rw [← read_exact rule supported widths thresholds time,recover_exact]

end CVLab.IndependentGliderQueries

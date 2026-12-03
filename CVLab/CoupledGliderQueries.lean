import CVLab.IndependentGliderQueries

namespace CVLab.IndependentGliderQueries.Coupled

open HighLifeRowBlocks HighLifeRowBlocks.Clause
open DelayedBlocks.Dense.Named.LifeHistory.RectangleCover
open CellQueryPlan

def widths : Fin 2 → Nat := fun _ => 2

abbrev CutPair := Fin 3 × Fin 3

def thresholds (cuts : CutPair) : Thresholds widths := fun i => if i = 0 then cuts.1 else cuts.2

def Pair.read (cuts : CutPair) (time : Nat) : Config := IndependentGliderQueries.read widths (thresholds cuts) time

def source (cuts : CutPair) (name : Fin 2 × Fin 2) : Bool :=
  Chain.bits (thresholds cuts name.1) name.2

def alignedEdge : Clause (Fin 2 × Fin 2) := .arrow (0,0) (1,0)
def offsetEdge : Clause (Fin 2 × Fin 2) := .arrow (0,0) (1,1)

/-- Exactly the threshold pairs allowed by the aligned cross-lane implication. -/
def aligned : List CutPair := [(0,0),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

/-- Moving the target one slot removes just one of the nine joint choices. -/
def offset : List CutPair := [(0,0),(0,1),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

theorem aligned_exact (cuts : CutPair) : cuts ∈ aligned ↔ eval (source cuts) alignedEdge = true := by
  have checked : ∀ a b : Fin 3, (a,b) ∈ aligned ↔ eval (source (a,b)) alignedEdge = true := by decide +kernel
  exact checked cuts.1 cuts.2

theorem offset_exact (cuts : CutPair) : cuts ∈ offset ↔ eval (source cuts) offsetEdge = true := by
  have checked : ∀ a b : Fin 3, (a,b) ∈ offset ↔ eval (source (a,b)) offsetEdge = true := by decide +kernel
  exact checked cuts.1 cuts.2

private theorem atMarker (cuts : CutPair) (time : Nat) (i j : Fin 2) :
    Pair.read cuts time (Glider.marker time (i.val : Int) (j.val : Int)) = source cuts (i,j) :=
  marker_read widths (thresholds cuts) time i j

private def askMarker (i j : Fin 2) (next : Bool → Plan α (Fin 2 × Fin 2)) : Plan α (Fin 2 × Fin 2) :=
  .ask (i,j) next

-- Query lane 1 first. Its threshold separates a product of size 3 from one of size 4.
def recoverAlignedMarkers : Plan CutPair (Fin 2 × Fin 2) :=
  askMarker 1 0 fun other =>
    if other then
      askMarker 0 0 fun first =>
        if first then .done (0,0) else askMarker 0 1 fun second => .done (if second then 1 else 2,0)
    else
      askMarker 0 1 fun first =>
        askMarker 1 1 fun second => .done (if first then 1 else 2,if second then 1 else 2)

private def physicalPlan (time : Nat) (plan : Plan α (Fin 2 × Fin 2)) : Plan α :=
  rename (fun (i,j) => Glider.marker time (i.val : Int) (j.val : Int)) plan

private theorem physicalPlan_run (time : Nat) (cuts : CutPair) (plan : Plan α (Fin 2 × Fin 2)) :
    run (Pair.read cuts time) (physicalPlan time plan) = run (source cuts) plan := by
  rw [physicalPlan,run_rename]
  exact congrArg (fun sample => run sample plan) (funext (fun q => atMarker cuts time q.1 q.2))

def recoverAligned (time : Nat) : Plan CutPair := physicalPlan time recoverAlignedMarkers

theorem recoverAligned_exact (time : Nat) (cuts : CutPair) (fits : cuts ∈ aligned) :
    run (Pair.read cuts time) (recoverAligned time) = cuts := by
  have finite : ∀ a b : Fin 3, (a,b) ∈ aligned →
      run (source (a,b)) recoverAlignedMarkers = (a,b) := by decide +kernel
  exact (physicalPlan_run time cuts _).trans (finite cuts.1 cuts.2 fits)

theorem recoverAligned_depth (time : Nat) : (recoverAligned time).depth = 3 := by
  exact (depth_rename _ _).trans (by decide +kernel)

theorem aligned_lower (time : Nat) (plan : Plan CutPair)
    (solves : ∀ cuts ∈ aligned, run (Pair.read cuts time) plan = cuts) :
    ∃ cuts ∈ aligned, 3 ≤ (runCounted (Pair.read cuts time) plan).2 := by
  classical
  apply Classical.byContradiction
  intro no
  have fits (cuts : CutPair) (member : cuts ∈ aligned) : (runCounted (Pair.read cuts time) plan).2 ≤ 2 := by
    apply Nat.le_of_not_gt
    intro tooLong
    exact no ⟨cuts,member,tooLong⟩
  have count := output_count_bound plan (Pair.read · time) aligned (by decide) 2 solves fits
  exact (by decide : ¬aligned.length ≤ 2^2) count

private def thresholdProbe : IndependentProbeQueries.Probe 2 → Prop
  | .constant _ => True
  | .coordinate _ test => ∃ row : Int, ∀ cut : Nat, test cut = decide ((cut : Int) ≤ row ∧ row < 2)

private theorem physicalThreshold (time : Nat) (p : Point) : thresholdProbe (probe widths time p) := by
  unfold probe
  split
  · trivial
  · split
    · exact ⟨_,fun _ => rfl⟩
    · trivial

private theorem largeBranch (test : IndependentProbeQueries.Probe 2) (shape : thresholdProbe test) :
    ∃ sign : Bool, 4 < (offset.filter (fun cuts => test.eval (fun i => (thresholds cuts i).val) == sign)).length := by
  let members := fun name : Fin 2 × Fin 2 => fun sign => (offset.filter (fun cuts => source cuts name == sign)).length
  have finite : ∀ i j : Fin 2, 4 < members (i,j) false ∨ 4 < members (i,j) true := by decide +kernel
  cases test with
  | constant value => exact ⟨value,by simp [IndependentProbeQueries.Probe.eval,offset]⟩
  | coordinate lane test =>
    obtain ⟨row,asThreshold⟩ := shape
    by_cases inside : 0 ≤ row ∧ row < 2
    · let idx : Fin 2 := ⟨row.toNat,by omega⟩
      have same : (idx.val : Int) = row := Int.toNat_of_nonneg inside.1
      have eq (cuts : CutPair) :
          (IndependentProbeQueries.Probe.coordinate lane test).eval (fun i => (thresholds cuts i).val) = source cuts (lane,idx) := by
        change test (thresholds cuts lane).val = _
        rw [asThreshold,← same]
        have bounded : (idx.val : Int) < 2 := same ▸ inside.2
        simp [bounded,source,Chain.bits]
      rcases finite lane idx with side | side
      · exact ⟨false,by simpa only [eq] using side⟩
      · exact ⟨true,by simpa only [eq] using side⟩
    · have no (cut : Nat) : test cut = false := by
        rw [asThreshold]
        apply decide_eq_false
        omega
      exact ⟨false,by simp [IndependentProbeQueries.Probe.eval,no,offset]⟩

/-- The offset edge leaves eight inputs, but no physical first read splits them evenly. -/
theorem offset_lower (time : Nat) (plan : Plan CutPair)
    (solves : ∀ cuts ∈ offset, run (Pair.read cuts time) plan = cuts) :
    ∃ cuts ∈ offset, 4 ≤ (runCounted (Pair.read cuts time) plan).2 := by
  classical
  have short (plan : Plan CutPair) (no : ¬∃ cuts ∈ offset, 4 ≤ (runCounted (Pair.read cuts time) plan).2) :
      ∀ cuts ∈ offset, (runCounted (Pair.read cuts time) plan).2 ≤ 3 := by
    intro cuts member
    apply Nat.le_of_not_gt
    exact fun tooLong => no ⟨cuts,member,tooLong⟩
  cases plan with
  | done result =>
    have impossible : offset.length ≤ 2^0 := output_count_bound (.done result) (Pair.read · time)
      offset (by decide) 0 solves (fun _ _ => Nat.le_refl _)
    exact False.elim ((by decide : ¬offset.length ≤ 2^0) impossible)
  | ask p next =>
    obtain ⟨sign,large⟩ := largeBranch (probe widths time p) (physicalThreshold time p)
    let domain := offset.filter (fun cuts => Pair.read cuts time p == sign)
    have big : 4 < domain.length := by
      have eq (cuts : CutPair) : (probe widths time p).eval (fun i => (thresholds cuts i).val) = Pair.read cuts time p :=
        congrFun (probe_exact widths (thresholds cuts) time) p
      simp only [eq] at large
      exact large
    apply Classical.byContradiction
    intro no
    have bound := output_count_bound (next sign) (Pair.read · time) domain
      ((by decide : offset.Nodup).filter _) 2
      (fun cuts fits => by
        obtain ⟨member,answer⟩ : cuts ∈ offset ∧ Pair.read cuts time p = sign := by simpa [domain] using fits
        simpa [run,answer] using solves cuts member)
      (fun cuts fits => by
        obtain ⟨member,answer⟩ : cuts ∈ offset ∧ Pair.read cuts time p = sign := by simpa [domain] using fits
        have visits := short (.ask p next) no cuts member
        simpa [runCounted,answer] using visits)
    omega

def recoverPairMarkers : Plan CutPair (Fin 2 × Fin 2) :=
  let lane := fun i k => askMarker i 1 fun right =>
    if right then askMarker i 0 fun left => k (if left then 0 else 1) else k 2
  lane 0 fun a => lane 1 fun b => .done (a,b)

def recoverPair (time : Nat) : Plan CutPair := physicalPlan time recoverPairMarkers

theorem recoverPair_exact (time : Nat) (cuts : CutPair) : run (Pair.read cuts time) (recoverPair time) = cuts := by
  have finite : ∀ a b : Fin 3, run (source (a,b)) recoverPairMarkers = (a,b) := by decide +kernel
  exact (physicalPlan_run time cuts _).trans (finite cuts.1 cuts.2)

theorem recoverPair_depth (time : Nat) : (recoverPair time).depth = 4 :=
  (depth_rename _ _).trans (by decide +kernel)

end CVLab.IndependentGliderQueries.Coupled

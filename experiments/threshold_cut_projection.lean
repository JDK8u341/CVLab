import CVLab.ThresholdEndpointSignatures

namespace CVLab.ThresholdCuts

/-- The maximum retained false cut is the least threshold matching the retained reads. -/
def frontier (cuts : List Nat) (read : Nat → Bool) : Nat :=
  (cuts.filter (fun p => !read p)).foldr max 0

private theorem member_le_fold (cut : Nat) (xs : List Nat) (h : cut ∈ xs) : cut ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    rcases List.mem_cons.mp h with same | later
    · subst x
      exact Nat.le_max_left ..
    · exact Nat.le_trans (ih later) (Nat.le_max_right ..)

private theorem fold_le (limit : Nat) (xs : List Nat) (h : ∀ p ∈ xs, p ≤ limit) :
    xs.foldr max 0 ≤ limit := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    exact Nat.max_le.mpr ⟨h x List.mem_cons_self,ih (fun p hit => h p (List.mem_cons_of_mem x hit))⟩

theorem frontier_le_of_reads (cuts : List Nat) (read : Nat → Bool) (t : Nat)
    (agrees : ∀ p ∈ cuts, read p = true ↔ t < p) : frontier cuts read ≤ t := by
  apply fold_le
  intro p hit
  obtain ⟨used,off⟩ := List.mem_filter.mp hit
  apply Nat.le_of_not_gt
  intro beyond
  simp [(agrees p used).mpr beyond] at off

theorem frontier_bound (width : Nat) (cuts : List Nat) (read : Nat → Bool)
    (inRange : ∀ p ∈ cuts, p ≤ width+1) (top : read (width+1) = true) : frontier cuts read ≤ width := by
  apply fold_le
  intro p hit
  obtain ⟨used,off⟩ := List.mem_filter.mp hit
  have le := inRange p used
  have ne : p ≠ width+1 := by
    rintro rfl
    simp [top] at off
  omega

theorem frontier_reads (cuts : List Nat) (read : Nat → Bool) (zero : read 0 = false)
    (ordered : ∀ p ∈ cuts, ∀ q ∈ cuts, p ≤ q → read p = true → read q = true)
    (p : Nat) (used : p ∈ cuts) : read p = true ↔ frontier cuts read < p := by
  constructor
  · intro on
    have positive : 0 < p := by
      apply Nat.pos_of_ne_zero
      intro eq
      simp [eq,zero] at on
    have all : ∀ q ∈ cuts.filter (fun q => !read q), q ≤ p-1 := by
      intro q hit
      obtain ⟨here,off⟩ := List.mem_filter.mp hit
      by_cases less : q < p
      · omega
      · simp [ordered p used q here (Nat.le_of_not_gt less) on] at off
    have bound := fold_le (p-1) _ all
    change frontier cuts read ≤ p-1 at bound
    omega
  · intro small
    cases b : read p
    · have le := member_le_fold p (cuts.filter (fun q => !read q)) (List.mem_filter.mpr ⟨used,by simp [b]⟩)
      change p ≤ frontier cuts read at le
      omega
    · rfl

def crossingCost (lo hi : Bool) (weight : Nat) : Nat :=
  (if hi then 0 else weight) + (if lo then weight else 0)

theorem crossing_balance (lo hi : Bool) (weight : Nat) (valid : lo = true → hi = true) :
    crossingCost lo hi weight + (if hi && !lo then weight else 0) = weight := by
  cases lo <;> cases hi <;> simp_all [crossingCost]

/-- Check the order and implication only across adjacent cut coordinates. -/
def Adjacent (read : Nat → Bool) : List Nat → Prop
  | a::b::rest => (a ≤ b ∧ (read a = true → read b = true)) ∧ Adjacent read (b::rest)
  | _ => True

theorem adjacent_of_threshold (t : Nat) {cuts : List Nat} (sorted : cuts.Pairwise (· ≤ ·)) :
    Adjacent (fun p => decide (t < p)) cuts := by
  induction cuts with
  | nil => trivial
  | cons a tail ih =>
    cases tail with
    | nil => trivial
    | cons b rest =>
      obtain ⟨head,inner⟩ := List.pairwise_cons.mp sorted
      have smaller := head b List.mem_cons_self
      exact ⟨⟨smaller,fun on => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true on) smaller)⟩,ih inner⟩

private theorem adjacent_pairwise (read : Nat → Bool) {cuts : List Nat} (neighbors : Adjacent read cuts) :
    cuts.Pairwise (fun a b => a ≤ b ∧ (read a = true → read b = true)) := by
  induction cuts with
  | nil => exact .nil
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b rest =>
      have inner := ih neighbors.2
      apply List.pairwise_cons.mpr
      refine ⟨?_,inner⟩
      intro c here
      rcases List.mem_cons.mp here with rfl | later
      · exact neighbors.1
      · have next := (List.pairwise_cons.mp inner).1 c later
        exact ⟨Nat.le_trans neighbors.1.1 next.1,fun on => next.2 (neighbors.1.2 on)⟩

theorem Adjacent.ordered {read : Nat → Bool} {cuts : List Nat} (neighbors : Adjacent read cuts) :
    ∀ p ∈ cuts, ∀ q ∈ cuts, p ≤ q → read p = true → read q = true := by
  have all := adjacent_pairwise read neighbors
  clear neighbors
  induction cuts with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp all
    intro p here q there le on
    rcases List.mem_cons.mp here with rfl | later
    · rcases List.mem_cons.mp there with rfl | next
      · exact on
      · exact (head q next).2 on
    · rcases List.mem_cons.mp there with rfl | next
      · rw [Nat.le_antisymm le (head p later).1] at on
        exact on
      · exact ih tail p later q next le on

open ThresholdSeamClosure
open ThresholdSeamClosure.EndpointSignatures (Legal)
open IndependentGliderQueries (Thresholds)

variable {m : Nat} {widths : Fin m → Nat}

/-- The adjacent implications and physical seams characterize the joint endpoint reads. -/
theorem projection {seams : List (Seam widths)} (cuts : Fin m → List Nat) (read : Fin m → Nat → Bool)
    (inRange : ∀ lane p, p ∈ cuts lane → p ≤ widths lane+1)
    (zero : ∀ lane, read lane 0 = false) (top : ∀ lane, read lane (widths lane+1) = true)
    (neighbors : ∀ lane, Adjacent (read lane) (cuts lane))
    (inSource : ∀ e ∈ seams, e.trigger.val+1 ∈ cuts e.src)
    (inTarget : ∀ e ∈ seams, e.target.val+1 ∈ cuts e.dst) :
    (∀ e ∈ seams, read e.src (e.trigger.val+1) = true → read e.dst (e.target.val+1) = true) ↔
      ∃ t : Thresholds widths, Legal seams t ∧
        ∀ lane p, p ∈ cuts lane → (read lane p = true ↔ (t lane).val < p) := by
  constructor
  · intro arrows
    let t : Thresholds widths := fun lane => ⟨frontier (cuts lane) (read lane),
      Nat.lt_succ_of_le (frontier_bound _ _ _ (inRange lane) (top lane))⟩
    have agreement lane p (h : p ∈ cuts lane) : read lane p = true ↔ (t lane).val < p :=
      frontier_reads _ _ (zero lane) (neighbors lane).ordered p h
    refine ⟨t,?_,agreement⟩
    intro e used enters
    have on := (agreement e.src _ (inSource e used)).mpr (Nat.lt_succ_of_le enters)
    exact Nat.le_of_lt_succ ((agreement e.dst _ (inTarget e used)).mp (arrows e used on))
  · rintro ⟨t,legal,agreement⟩ e used on
    have before := Nat.le_of_lt_succ ((agreement e.src _ (inSource e used)).mp on)
    exact (agreement e.dst _ (inTarget e used)).mpr (Nat.lt_succ_of_le (legal e used before))

private def span : Nat := 2^128

private def cutoffs : List Nat := [0,1,span,span+1]

private def wideFrontiers : Nat × Nat × Nat :=
  (frontier cutoffs (fun p => decide (0 < p)),
   frontier cutoffs (fun p => decide (span-1 < p)),
   frontier cutoffs (fun p => decide (span < p)))

private theorem wide_frontiers : wideFrontiers = (0,1,2^128) := by decide +kernel

private def wideSeam : Seam (fun _ : Fin 2 => span) :=
  ⟨0,⟨0,by decide⟩,1,⟨span-1,by decide⟩⟩

private def seamFits (a b : Nat) : Bool :=
  !(decide (a ≤ wideSeam.trigger.val)) || decide (b ≤ wideSeam.target.val)

private theorem wide_joint : seamFits 0 (span-1) = true ∧ seamFits 0 span = false ∧
    seamFits wideFrontiers.1 wideFrontiers.2.1 = true := by decide +kernel

end CVLab.ThresholdCuts

open CVLab.ThresholdCuts

def main : IO Unit := do
  let (a,b,c) := wideFrontiers
  unless seamFits a b && !seamFits a c do
    throw (IO.userError "the retained cuts lost the shared seam condition")
  IO.println s!"Four cuts per track recovered representative thresholds 0, 1, and {c}. The seam accepted (0, 1) and rejected (0, {c})."

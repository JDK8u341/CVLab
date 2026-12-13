import CVLab.FrontSixthMaskEngine
import CVLab.FrontSixthMaskBalanced

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Engine

/-- Reference semantics for proofs. The sparse compiler does not
    enumerate the n positions or call this function at runtime. -/
def maskOf (n : Nat) (holes : List Nat) : List Bool :=
  (List.range n).map fun i => !holes.contains i

theorem maskOf_length (n : Nat) (holes : List Nat) : (maskOf n holes).length = n := by
  simp [maskOf]

private def segment (start n : Nat) (hs : List Nat) : List Bool :=
  (List.range' start (n-start)).map fun i => !hs.contains i

private theorem ignore_hole (start n i : Nat) (hs : List Nat) (out : ¬ (start ≤ i ∧ i < n)) :
    segment start n (i::hs) = segment start n hs := by
  apply List.map_congr_left
  intro j mem
  have := List.mem_range'_1.mp mem
  have ne : j ≠ i := by omega
  simp [List.contains_cons,ne]

private theorem take_hole (start n i : Nat) (hs : List Nat)
    (sorted : ∀ j ∈ hs, i ≤ j) (low : start ≤ i) (high : i < n) :
    segment start n (i::hs) =
      List.replicate (i-start) true ++ false :: segment (i+1) n hs := by
  have split : List.range' start (n-start) =
      List.range' start (i-start) ++ i :: List.range' (i+1) (n-(i+1)) := by
    rw [show n-start = (i-start)+(n-(i+1)+1) by omega,← List.range'_append,
      Nat.one_mul,Nat.add_sub_of_le low,List.range'_succ]
  have left : (List.range' start (i-start)).map (fun j => !(i::hs).contains j) =
      List.replicate (i-start) true := by
    apply Eq.trans _ (congrArg (fun k => List.replicate k true) (List.length_range' (s := start) (step := 1)))
    apply List.map_eq_replicate_iff.mpr
    intro j mem
    have := List.mem_range'_1.mp mem
    have miss : j ∉ i::hs := by
      intro h
      rcases List.mem_cons.mp h with rfl|h
      · omega
      · have := sorted j h
        omega
    simp [miss]
  have right := ignore_hole (i+1) n i hs (by omega)
  unfold segment at *
  rw [split,List.map_append,List.map_cons,left,right]
  simp

/-- Omit zero-length runs between consecutive holes and at both ends. -/
private def keepRun (k : Nat) (xs : List Engine) :=
  if k = 0 then xs else run true k :: xs

/-- The cursor advances past each genuine hole. Once a position has
    been consumed, equal positions are behind the cursor and skipped. -/
private def emit (n start : Nat) : List Nat → List Engine
  | [] => keepRun (n-start) []
  | i::hs =>
    if start ≤ i ∧ i < n then keepRun (i-start) (run false 1 :: emit n (i+1) hs)
    else emit n start hs

private theorem keepRun_models (k : Nat) {xs : List Engine} {m : List Bool}
    (ok : ModelsList xs m) : ModelsList (keepRun k xs) (List.replicate k true ++ m) := by
  unfold keepRun
  split
  · subst k; exact ok
  · exact .cons (run_models true k) ok

private theorem emit_models (n start : Nat) (hs : List Nat) (sorted : hs.Pairwise (· ≤ ·)) :
    ModelsList (emit n start hs) (segment start n hs) := by
  induction hs generalizing start with
  | nil =>
    have eq : segment start n [] = List.replicate (n-start) true ++ [] := by
      simp [segment,List.map_const']
    rw [emit,eq]
    exact keepRun_models _ .nil
  | cons i hs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    rw [emit]
    split
    next ok =>
      rw [take_hole _ _ _ _ head ok.1 ok.2]
      exact keepRun_models _ (.cons (run_models false 1) (ih _ tail))
    next bad =>
      rw [ignore_hole _ _ _ _ bad]
      exact ih start tail

private theorem emit_bounds (n start : Nat) (hs : List Nat) :
    (emit n start hs).length ≤ 2*hs.length + 1 ∧
    ∀ a ∈ emit n start hs, a.data.depth = 0 := by
  induction hs generalizing start with
  | nil =>
    rw [emit,keepRun]
    split <;> simp [run,Reader.run]
  | cons i hs ih =>
    rw [emit,List.length_cons]
    split
    · obtain ⟨size,flat⟩ := ih (i+1)
      unfold keepRun
      split
      · refine ⟨by rw [List.length_cons]; omega,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · rfl
        · exact flat a ha
      · refine ⟨by simp only [List.length_cons]; omega,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · rfl
        rcases List.mem_cons.mp ha with rfl|ha
        · rfl
        · exact flat a ha
    · obtain ⟨size,flat⟩ := ih start
      exact ⟨by omega,flat⟩

/-- Compile unrestricted zero-based indices using a single sort and
    a traversal of those indices. Out-of-range holes are ignored. -/
def chunks (n : Nat) (holes : List Nat) : List Engine :=
  emit n 0 (holes.mergeSort (fun i j => decide (i ≤ j)))

theorem chunks_models (n : Nat) (holes : List Nat) :
    ModelsList (chunks n holes) (maskOf n holes) := by
  let sorted := holes.mergeSort (fun i j => decide (i ≤ j))
  have order : sorted.Pairwise (· ≤ ·) := by
    apply (List.sorted_mergeSort (le := fun i j : Nat => decide (i ≤ j)) ?_ ?_ holes).imp
    · exact fun h => of_decide_eq_true h
    · intro i j k; simp; omega
    · intro i j; simp; omega
  have same : maskOf n holes = segment 0 n sorted := by
    rw [maskOf,List.range_eq_range',segment,Nat.sub_zero]
    apply List.map_congr_left
    intro i _
    have eq : holes.contains i = sorted.contains i :=
      Bool.eq_iff_iff.mpr (by simp [sorted])
    rw [eq]
  rw [same]
  exact emit_models n 0 sorted order

theorem chunks_length (n : Nat) (holes : List Nat) :
    (chunks n holes).length ≤ 2*holes.length + 1 := by
  unfold chunks
  exact Nat.le_trans (emit_bounds ..).1 (by rw [(List.mergeSort_perm ..).length_eq]; exact Nat.le_refl _)

theorem chunks_depth (n : Nat) (holes : List Nat) :
    ∀ a ∈ chunks n holes, a.data.depth = 0 := (emit_bounds ..).2

def sparse (n : Nat) (holes : List Nat) : Engine := balanced (chunks n holes)

theorem sparse_models (n : Nat) (holes : List Nat) :
    (sparse n holes).Models (maskOf n holes) :=
  balanced_models (chunks_models n holes)

theorem sparse_length (n : Nat) (holes : List Nat) :
    (sparse n holes).data.len = n := (sparse_models n holes).len.trans (maskOf_length n holes)

theorem sparse_depth (n : Nat) (holes : List Nat) :
    (sparse n holes).data.depth ≤ ceilLog2 (2*holes.length + 1) := by
  have size : (chunks n holes).length ≤ 2 ^ ceilLog2 (2*holes.length + 1) :=
    Nat.le_trans (chunks_length n holes) (ceilLog2_le.mp (Nat.le_refl _))
  simpa only [sparse,Nat.zero_add] using balanced_depth_pow
    (fun a mem => Nat.le_of_eq (chunks_depth n holes a mem)) size

/-- A bound on the number of append nodes visited by one query,
    separate from the binary costs of arithmetic and comparisons. -/
theorem sparse_visits (n : Nat) (holes : List Nat) (l r : ContiguousSeam.CountTransfer.Pair)
    (i : Nat) :
    ((sparse n holes).data.query l r i).2 ≤ ceilLog2 (2*holes.length + 1) :=
  Nat.le_trans ((sparse n holes).visits ..) (sparse_depth n holes)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Engine

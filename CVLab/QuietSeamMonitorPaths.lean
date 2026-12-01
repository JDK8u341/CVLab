import CVLab.QuietSeamMonitor

namespace CVLab.CausalColumnSeam.QuietProbe

def runRows (checks : Nat → MonitorRow) (rows : Nat → Row) : Nat → Nat
  | 0 => 1
  | i+1 => advanceRank (checks i) (rows i) (rows (i+1)) (rows (i+2)) (runRows checks rows i)

theorem runRows_congr (checks : Nat → MonitorRow) (first second : Nat → Row) (length : Nat)
    (same : ∀ i, i ≤ length+1 → first i = second i) :
    runRows checks first length = runRows checks second length := by
  induction length with
  | zero => rfl
  | succ n ih =>
    rw [runRows,runRows,ih (fun i bound => same i (by omega)),same n (by omega),
      same (n+1) (by omega),same (n+2) (by omega)]

theorem runRows_positive_before (checks : Nat → MonitorRow) (rows : Nat → Row) (i n : Nat)
    (before : i ≤ n) (survives : 0 < runRows checks rows n) : 0 < runRows checks rows i := by
  induction n with
  | zero => simpa [show i = 0 by omega] using survives
  | succ n ih =>
    by_cases last : i = n+1
    · exact last ▸ survives
    · apply ih (by omega)
      cases prev : runRows checks rows n with
      | zero => rw [runRows,prev,advanceRank_zero] at survives; omega
      | succ => omega

private def startingPaths : RankPaths := fun _ _ rank => rank = 1

theorem scanPaths_reads (checks : Nat → MonitorRow) (length : Nat) (a b : Row) (rank : Nat) :
    scanPaths startingPaths ((List.range length).map checks) a b rank ↔
      0 < rank ∧ ∃ rows : Nat → Row, rows length = a ∧ rows (length+1) = b ∧ runRows checks rows length = rank := by
  induction length generalizing a b rank with
  | zero =>
    change rank = 1 ↔ 0 < rank ∧ ∃ rows : Nat → Row, rows 0 = a ∧ rows 1 = b ∧ 1 = rank
    constructor
    · rintro rfl
      exact ⟨by decide,(fun i => if i = 0 then a else b),rfl,rfl,rfl⟩
    · rintro ⟨_,_,_,_,rfl⟩
      rfl
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,scanPaths,List.foldl_append,
      List.foldl_cons,List.foldl_nil,advancePaths]
    change (0 < rank ∧ ∃ previous k, scanPaths startingPaths ((List.range n).map checks) previous a k ∧
      advanceRank (checks n) previous a b k = rank) ↔ _
    constructor
    · rintro ⟨positive,previous,k,pass,finish⟩
      obtain ⟨_,rows,atN,atNext,atRank⟩ := (ih previous a k).mp pass
      let extended := fun i => if i = n+2 then b else rows i
      have agrees : ∀ i, i ≤ n+1 → extended i = rows i :=
        fun i bound => if_neg (by omega)
      have previousRank := runRows_congr checks extended rows n agrees
      refine ⟨positive,extended,(agrees (n+1) (by omega)).trans atNext,if_pos rfl,?_⟩
      rw [runRows,previousRank,agrees n (by omega),agrees (n+1) (by omega),atN,atNext,atRank,
        show extended (n+2) = b from if_pos rfl]
      exact finish
    · rintro ⟨positive,rows,atNext,atLast,atRank⟩
      have earlier := runRows_positive_before checks rows n (n+1) (by omega) (atRank ▸ positive)
      refine ⟨positive,rows n,runRows checks rows n,?_ ,?_⟩
      · exact (ih _ _ _).mpr ⟨earlier,rows,rfl,atNext,rfl⟩
      · rw [← atNext,← atLast,← atRank]
        rfl

theorem hasRank_rows (checks : Nat → MonitorRow) (length : Nat) :
    hasRank (scanRanks startRanks ((List.range length).map checks)) = true ↔
      ∃ rows, 0 < runRows checks rows length := by
  rw [hasRank_exact (scanRanks_exact startRanks_exact _)]
  constructor
  · rintro ⟨a,b,rank,path,_⟩
    obtain ⟨positive,rows,_,_,rfl⟩ := (scanPaths_reads checks length a b rank).mp path
    exact ⟨rows,positive⟩
  · rintro ⟨rows,positive⟩
    refine ⟨rows length,rows (length+1),runRows checks rows length,?_,positive⟩
    exact (scanPaths_reads checks length _ _ _).mpr ⟨positive,rows,rfl,rfl,rfl⟩

end CVLab.CausalColumnSeam.QuietProbe

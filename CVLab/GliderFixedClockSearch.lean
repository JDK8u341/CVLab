import CVLab.GliderCycleClockProbes

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.SingleClock

/-- Number of fixed points used for an interval of candidate cycle numbers. -/
def fixedClockBudget (size : Nat) := (2*(size-1)+2)/3

/-- A three-candidate group uses two overlapping adjacent-pair queries. The
    final candidate, at the end of the whole interval, needs no dedicated site. -/
def fixedSites (start size : Nat) : List Point :=
  match size with
  | 0 | 1 => []
  | 2 => [singlePoint start]
  | 3 => [singlePoint start,singlePoint (start+1)]
  | n+4 => pairPoint start :: pairPoint (start+1) :: fixedSites (start+3) (n+1)
termination_by size

/-- Decode one flat Boolean transcript. The promised interval and its schedule
    determine the meaning of each bit. Missing bits read as false. -/
def readFixed (start size : Nat) (answers : List Bool) : Nat :=
  match size with
  | 0 | 1 => start
  | 2 => if answers.headD false then start else start+1
  | 3 => if answers.headD false then start else if (answers.drop 1).headD false then start+1 else start+2
  | n+4 =>
    if answers.headD false then
      if (answers.drop 1).headD false then start+1 else start
    else if (answers.drop 1).headD false then start+2
    else readFixed (start+3) (n+1) (answers.drop 2)
termination_by size

theorem fixedSites_length (start size : Nat) : (fixedSites start size).length = fixedClockBudget size := by
  match size with
  | 0 | 1 | 2 | 3 => simp [fixedSites,fixedClockBudget]
  | n+4 =>
    rw [fixedSites]
    simp only [List.length_cons,fixedSites_length (start+3) (n+1),fixedClockBudget]
    omega
termination_by size

/-- Every promised cycle number is recovered from the actual fixed point
    readings. Neither constructing the schedule nor decoding uses candidate planes. -/
theorem readFixed_exact (start size k : Nat) (lo : start ≤ k) (hi : k < start+size) :
    readFixed start size ((fixedSites start size).map (frame k)) = k := by
  match size with
  | 0 => omega
  | 1 => simp [readFixed]; omega
  | 2 =>
    simp [fixedSites,readFixed,single_iff]
    split <;> omega
  | 3 =>
    simp [fixedSites,readFixed,single_iff]
    split <;> (first | omega | split <;> omega)
  | n+4 =>
    rw [fixedSites,readFixed]
    simp only [List.map_cons,List.headD_cons,List.drop_succ_cons,List.drop_zero,pair_iff]
    split
    · split <;> omega
    · split
      · omega
      · exact readFixed_exact (start+3) (n+1) k (by omega) (by omega)
termination_by size

/-- Equality of transcripts on the promised interval is equality of cycles. -/
theorem fixedSites_identify (start size s t : Nat) (hs : start ≤ s) (hs' : s < start+size)
    (ht : start ≤ t) (ht' : t < start+size) :
    (fixedSites start size).map (frame s) = (fixedSites start size).map (frame t) ↔ s=t := by
  constructor
  · intro same
    have decoded := congrArg (readFixed start size) same
    simpa only [readFixed_exact _ _ _ hs hs',readFixed_exact _ _ _ ht ht'] using decoded
  · rintro rfl
    rfl

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.SingleClock

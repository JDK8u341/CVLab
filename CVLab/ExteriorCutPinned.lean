import CVLab.ExteriorCutBanks

namespace CVLab.CausalColumnSeam.ExteriorCut

/-- A physical search problem with its final local geometry prescribed. -/
structure PinnedBank (depth tracked span : Nat) where
  bank : Bank depth tracked span
  line : Int → Bool
  last : ConditionalRanks.State 4 (2*depth)

def PinnedBank.pinned (exampleBank : PinnedBank depth tracked span) (rows : Int → Row 2) : Prop :=
  ConditionalRanks.boundary (sampled depth 0 rows) (2*depth) span = exampleBank.last

def PinnedBank.holds (exampleBank : PinnedBank depth tracked span) (high : Bool) (rows : Int → Row 2)
    (stage : Fin (tracked+1)) : Prop :=
  ∀ q ∈ exampleBank.bank.requests stage, physical q high (exampleBank.bank.time stage).val 0 exampleBank.line rows

def PinnedBank.rank (exampleBank : PinnedBank depth tracked span) (high : Bool) (stream : Nat → Row 2)
    (stage : Fin (tracked+1)) : Nat :=
  rankAt (ConditionalRanks.run (exampleBank.bank.script high 0 exampleBank.line 2) stream span) stage

theorem PinnedBank.rank_exact (exampleBank : PinnedBank depth tracked span) (high : Bool)
    (rows : Int → Row 2) (stage : Fin (tracked+1)) :
    0 < exampleBank.rank high (sampled depth 0 rows) stage ↔ exampleBank.holds high rows stage :=
  bank_stage_exact exampleBank.bank high 0 exampleBank.line rows stage

def PinnedBank.stream (exampleBank : PinnedBank depth tracked span) (before : Fin span → Row 2) (i : Nat) : Row 2 :=
  if first : i < span then before ⟨i,first⟩
  else if kept : i-span < 2*depth then exampleBank.last ⟨i-span,kept⟩ else 0

theorem PinnedBank.stream_boundary (exampleBank : PinnedBank depth tracked span) (before : Fin span → Row 2) :
    ConditionalRanks.boundary (exampleBank.stream before) (2*depth) span = exampleBank.last := by
  funext j
  have fits := j.isLt
  change exampleBank.stream before (span+j.val) = exampleBank.last j
  simp only [PinnedBank.stream,dif_neg (show ¬ span+j.val < span by omega),show span+j.val-span = j.val by omega,dif_pos fits]

theorem PinnedBank.stream_agrees (exampleBank : PinnedBank depth tracked span) (rows : Nat → Row 2)
    (pinned : ConditionalRanks.boundary rows (2*depth) span = exampleBank.last) :
    ∀ i, i < span+2*depth → exampleBank.stream (fun j => rows j.val) i = rows i := by
  intro i fits
  by_cases first : i < span
  · exact dif_pos first
  · have visible : i-span < 2*depth := by omega
    have atLast := congrFun pinned ⟨i-span,visible⟩
    change rows (span+(i-span)) = exampleBank.last ⟨i-span,visible⟩ at atLast
    simpa only [PinnedBank.stream,dif_neg first,dif_pos visible,show span+(i-span) = i by omega] using atLast.symm

theorem PinnedBank.realize (exampleBank : PinnedBank depth tracked span) (high : Bool) (before : Fin span → Row 2)
    (stages : Fin (tracked+1) → Prop) (pass : ∀ stage, stages stage → 0 < exampleBank.rank high (exampleBank.stream before) stage) :
    ∃ rows, exampleBank.pinned rows ∧ ∀ stage, stages stage → exampleBank.holds high rows stage := by
  let stream := exampleBank.stream before
  let rows := place depth span 0 stream
  have matchesRun := ConditionalRanks.run_congr (exampleBank.bank.script high 0 exampleBank.line 2) _ stream span
    (sample_place depth span 0 stream)
  refine ⟨rows,?_,?_⟩
  · have same : ConditionalRanks.boundary (sampled depth 0 rows) (2*depth) span =
        ConditionalRanks.boundary stream (2*depth) span := by
      funext j
      exact sample_place depth span 0 stream _ (by have fits := j.isLt; omega)
    exact same.trans (exampleBank.stream_boundary before)
  · intro stage included
    apply (exampleBank.rank_exact high rows stage).mp
    unfold PinnedBank.rank
    rw [matchesRun]
    exact pass stage included

theorem PinnedBank.exclude (exampleBank : PinnedBank depth tracked span) (high : Bool)
    (fail : ∀ before, ¬ ∀ stage, 0 < exampleBank.rank high (exampleBank.stream before) stage) :
    ¬ ∃ rows, exampleBank.pinned rows ∧ ∀ stage, exampleBank.holds high rows stage := by
  rintro ⟨rows,pinned,all⟩
  let stream := sampled depth 0 rows
  have same := ConditionalRanks.run_congr (exampleBank.bank.script high 0 exampleBank.line 2) _ _ span
    (exampleBank.stream_agrees stream pinned)
  apply fail (fun i => stream i.val)
  intro stage
  have yes := (exampleBank.rank_exact high rows stage).mpr (all stage)
  unfold PinnedBank.rank
  rwa [same]

end CVLab.CausalColumnSeam.ExteriorCut

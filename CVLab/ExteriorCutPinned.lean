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
  rankAt (ConditionalRanks.run (exampleBank.bank.scriptFixed high 0 exampleBank.line 2) stream span) stage

theorem PinnedBank.rank_exact (exampleBank : PinnedBank depth tracked span) (high : Bool)
    (rows : Int → Row 2) (stage : Fin (tracked+1)) :
    0 < exampleBank.rank high (sampled depth 0 rows) stage ↔ exampleBank.holds high rows stage := by
  rw [PinnedBank.rank,← exampleBank.bank.script_eq_fixed]
  exact bank_stage_exact exampleBank.bank high 0 exampleBank.line rows stage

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

def PinnedBank.fill (exampleBank : PinnedBank depth tracked span) (before : Fin span → Row 2) : Int → Row 2 :=
  place depth span 0 (exampleBank.stream before)

theorem PinnedBank.fill_pinned (exampleBank : PinnedBank depth tracked span) (before : Fin span → Row 2) :
    exampleBank.pinned (exampleBank.fill before) := by
  unfold PinnedBank.pinned PinnedBank.fill
  rw [← exampleBank.stream_boundary before]
  funext i
  exact sample_place depth span 0 _ _ (by have fits := i.isLt; omega)

theorem PinnedBank.fill_agrees (exampleBank : PinnedBank depth tracked span) (before : Fin span → Row 2)
    (rows : Int → Row 2) (pinned : exampleBank.pinned rows) (j : Int)
    (fits : -(depth : Int) ≤ j ∧ j < (span : Int)+(depth : Int))
    (first : ∀ index : Fin span, j = (index.val : Int)-(depth : Int) → before index = rows j) :
    exampleBank.fill before j = rows j := by
  let i := (j+(depth : Int)).toNat
  have finite : i < span+2*depth := by dsimp [i]; omega
  have address : j = 0-(depth : Int)+(i : Int) := by dsimp [i]; omega
  have lookup : exampleBank.fill before j = exampleBank.stream before i := by
    rw [address]
    exact sample_place depth span 0 _ i finite
  rw [lookup]
  by_cases earlier : i < span
  · rw [PinnedBank.stream,dif_pos earlier]
    exact first ⟨i,earlier⟩ (show j = (i : Int)-(depth : Int) by omega)
  · have agreed := exampleBank.stream_agrees (sampled depth 0 rows) pinned i finite
    have same : exampleBank.stream before i =
        exampleBank.stream (fun k => sampled depth 0 rows k.val) i := by simp only [PinnedBank.stream,dif_neg earlier]
    exact same.trans (agreed.trans (congrArg rows address.symm))

theorem PinnedBank.fill_congr (exampleBank : PinnedBank depth tracked span) (before other : Fin span → Row 2)
    (j : Int) (same : ∀ i : Fin span, j = (i.val : Int)-(depth : Int) → before i = other i) :
    exampleBank.fill before j = exampleBank.fill other j := by
  unfold PinnedBank.fill place
  split
  · rename_i visible
    let i := (j-0+(depth : Int)).toNat
    change exampleBank.stream before i = exampleBank.stream other i
    by_cases fits : i < span
    · simp only [PinnedBank.stream,dif_pos fits]
      exact same ⟨i,fits⟩ (by dsimp [i]; omega)
    · simp only [PinnedBank.stream,dif_neg fits]
  · rfl

def PinnedBank.withSuffix (exampleBank : PinnedBank depth tracked span) (offset : Nat)
    (rows : Fin (span-offset) → Row 2) : Int → Row 2 :=
  exampleBank.fill (fun i => if fits : offset ≤ i.val then rows ⟨i.val-offset,by have h := i.isLt; omega⟩ else 0)

theorem PinnedBank.withSuffix_pinned (exampleBank : PinnedBank depth tracked span) (offset : Nat)
    (rows : Fin (span-offset) → Row 2) : exampleBank.pinned (exampleBank.withSuffix offset rows) :=
  exampleBank.fill_pinned _

theorem PinnedBank.withSuffix_agrees (exampleBank : PinnedBank depth tracked span) (offset : Nat)
    (rows : Int → Row 2) (pinned : exampleBank.pinned rows) (j : Int)
    (lo : (offset : Int)-(depth : Int) ≤ j) (hi : j < (span : Int)+(depth : Int)) :
    exampleBank.withSuffix offset (fun i => rows ((i.val : Int)+(offset : Int)-(depth : Int))) j = rows j := by
  apply exampleBank.fill_agrees _ rows pinned j ⟨by omega,hi⟩
  intro i address
  have fits : offset ≤ i.val := by omega
  simp only [dif_pos fits]
  have aligned : (((i.val-offset : Nat) : Int)+(offset : Int)-(depth : Int)) = j := by omega
  exact congrArg rows aligned

theorem PinnedBank.realize (exampleBank : PinnedBank depth tracked span) (high : Bool) (before : Fin span → Row 2)
    (stages : Fin (tracked+1) → Prop) (pass : ∀ stage, stages stage → 0 < exampleBank.rank high (exampleBank.stream before) stage) :
    ∃ rows, exampleBank.pinned rows ∧ ∀ stage, stages stage → exampleBank.holds high rows stage := by
  let stream := exampleBank.stream before
  let rows := exampleBank.fill before
  have matchesRun := ConditionalRanks.run_congr (exampleBank.bank.scriptFixed high 0 exampleBank.line 2) (sampled depth 0 rows) stream span
    (sample_place depth span 0 stream)
  refine ⟨rows,exampleBank.fill_pinned before,?_⟩
  intro stage included
  apply (exampleBank.rank_exact high rows stage).mp
  unfold PinnedBank.rank
  rw [matchesRun]
  exact pass stage included

theorem PinnedBank.exclude (exampleBank : PinnedBank depth tracked span) (high : Bool)
    (fail : ∀ before, ¬ ∀ stage, 0 < exampleBank.rank high (exampleBank.stream before) stage) :
    ¬ ∃ rows, exampleBank.pinned rows ∧ ∀ stage, exampleBank.holds high rows stage := by
  rintro ⟨rows,pinned,all⟩
  let stream := sampled depth 0 rows
  have same := ConditionalRanks.run_congr (exampleBank.bank.scriptFixed high 0 exampleBank.line 2) _ _ span
    (exampleBank.stream_agrees stream pinned)
  apply fail (fun i => stream i.val)
  intro stage
  have yes := (exampleBank.rank_exact high rows stage).mpr (all stage)
  unfold PinnedBank.rank
  rwa [same]

end CVLab.CausalColumnSeam.ExteriorCut

import CVLab.ExteriorCutBanks
import CVLab.SparseConditionalRanks

namespace CVLab.CausalColumnSeam.ExteriorCut

private def distinctKeys : List Nat → List Nat
  | [] => []
  | key::rest =>
    let tail := distinctKeys rest
    if tail.contains key then tail else key::tail

private theorem mem_distinct (keys : List Nat) (k : Nat) : k ∈ distinctKeys keys ↔ k ∈ keys := by
  induction keys generalizing k with
  | nil => rfl
  | cons key rest ih =>
    by_cases older : key ∈ distinctKeys rest
    · have present := (ih key).mp older
      simp only [distinctKeys,List.contains_iff_mem,if_pos older,List.mem_cons,ih k]
      exact ⟨.inr,fun found => found.elim (fun eq => eq.symm ▸ present) id⟩
    · simp only [distinctKeys,List.contains_iff_mem,if_neg older,List.mem_cons,ih k]

private theorem distinct_length (keys : List Nat) : (distinctKeys keys).length ≤ keys.length := by
  induction keys with
  | nil => simp [distinctKeys]
  | cons key rest ih =>
    by_cases older : key ∈ distinctKeys rest <;>
      simp only [distinctKeys,List.contains_iff_mem,if_pos,if_neg,older,not_false_eq_true,List.length_cons] <;> omega

private theorem distinct_nodup (keys : List Nat) : (distinctKeys keys).Nodup := by
  induction keys with
  | nil => simp [distinctKeys]
  | cons key rest earlier =>
    by_cases older : key ∈ distinctKeys rest
    · simpa only [distinctKeys,List.contains_iff_mem,if_pos older] using earlier
    · simpa only [distinctKeys,List.contains_iff_mem,if_neg older,List.nodup_cons] using And.intro older earlier

private def deathKeys (bank : Bank depth tracked span) : List Nat :=
  (List.finRange tracked).flatMap fun stage =>
    ((bank.requests stage.castSucc).filter fun q => !q.live).map (·.lo + 2)

/-- The initial liveness check and the distinct positive deadlines
    appearing in the tracked groups. The maximized group carries no
    threshold index. -/
def Bank.thresholdKeys (bank : Bank depth tracked span) : List Nat := distinctKeys (1::deathKeys bank)

theorem Bank.thresholdKeys_bound (bank : Bank depth tracked span) :
    bank.thresholdKeys.length ≤ 1+(deathKeys bank).length := by
  simpa only [Bank.thresholdKeys,List.length_cons,Nat.add_comm] using distinct_length (1::deathKeys bank)

theorem Bank.thresholdKeys_nodup (bank : Bank depth tracked span) : bank.thresholdKeys.Nodup :=
  distinct_nodup _

private theorem has_one (bank : Bank depth tracked span) : 1 ∈ bank.thresholdKeys :=
  (mem_distinct _ _).mpr List.mem_cons_self

private theorem key_small (bank : Bank depth tracked span) (k : Nat) (mem : k ∈ bank.thresholdKeys) :
    k < span+2 := by
  have known := (mem_distinct _ _).mp mem
  simp only [List.mem_cons] at known
  rcases known with rfl|earlier
  · omega
  · obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp earlier
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hit
    have fits := q.rightFits
    unfold QuietProbe.Observation.lo
    omega

private theorem max_mem (keys : List Nat) (positive : 0 < keys.foldr max 0) :
    keys.foldr max 0 ∈ keys := by
  induction keys with
  | nil => simp at positive
  | cons first rest ih =>
    simp only [List.foldr_cons,List.mem_cons] at positive ⊢
    by_cases before : first ≤ rest.foldr max 0
    · rw [Nat.max_eq_right before] at positive ⊢
      exact .inr (ih positive)
    · exact .inl (Nat.max_eq_left (by omega))

private theorem bank_keeps_deadlines (bank : Bank depth tracked span) (high : Bool) (origin : Int)
    (line : Int → Bool) (width : Nat) :
    ConditionalRanks.Sparse.KeepsDeadlines bank.thresholdKeys (bank.script high origin line width) span := by
  intro i _ _ _ stage
  let qs := bank.requests stage.castSucc
  change QuietProbe.deadDeadline qs i = 0 ∨ QuietProbe.deadDeadline qs i ∈ bank.thresholdKeys
  by_cases zero : QuietProbe.deadDeadline qs i = 0
  · exact .inl zero
  · apply Or.inr
    apply (mem_distinct _ _).mpr
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨stage,mem_finRange _,?_⟩
    have positive : 0 < QuietProbe.deadDeadline qs i := by omega
    have hit := max_mem _ positive
    obtain ⟨q,there,chosen⟩ := List.mem_map.mp hit
    by_cases ends : (!q.live && (q.hi == i)) = true
    · have dead := (Bool.and_eq_true_iff.mp ends).1
      simp only [if_pos ends] at chosen
      exact List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨there,dead⟩,chosen⟩
    · have absent : 0 = QuietProbe.deadDeadline qs i := by simpa only [if_neg ends] using chosen
      exact False.elim (zero absent.symm)

def Bank.acceptsSparse (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) : Bool :=
  ConditionalRanks.Sparse.accepts bank.thresholdKeys (ConditionalRanks.sliding (2^width) (2*depth))
    (bank.script high origin line width) (span+2) span

theorem Bank.acceptsSparse_eq (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) :
    bank.acceptsSparse high origin line width = bank.accepts high origin line width :=
  ConditionalRanks.Sparse.accepts_eq _ _ _ _ _ (has_one bank) (key_small bank) (bank_keeps_deadlines bank high origin line width)

theorem Bank.acceptsSparse_exact (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) :
    bank.acceptsSparse high origin line width = true ↔ ∃ rows : Int → Row width, bank.Holds high origin line rows := by
  rw [bank.acceptsSparse_eq,bank.accepts_complete]

end CVLab.CausalColumnSeam.ExteriorCut

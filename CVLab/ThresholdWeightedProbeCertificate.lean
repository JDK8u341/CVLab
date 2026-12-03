import CVLab.ThresholdEndpointProbeWeights

namespace CVLab.ThresholdSeamClosure.EndpointSignatures

open HighLifeRowBlocks.Clause
open IndependentChainConditionalBudget (Layout)

structure WeightedChain where
  members : List ProbeSignature
  copies : Nat
  deriving Repr

structure WeightedProbeCertificate where
  antichain : List ProbeSignature
  cover : List WeightedChain
  deriving Repr

def WeightedChain.Ordered (chain : WeightedChain) : Prop :=
  chain.members.Pairwise (fun a b => a.before b = true)

private def ordered : List ProbeSignature → Bool
  | [] => true
  | a::tail => tail.all a.before && ordered tail

private theorem ordered_exact (items : List ProbeSignature) :
    ordered items = true ↔ items.Pairwise (fun a b => a.before b = true) := by
  induction items with
  | nil => simp [ordered]
  | cons a tail ih => simp [ordered,List.all_eq_true,ih,List.pairwise_cons]

private def coverWeight (cover : List WeightedChain) (sig : ProbeSignature) : Nat :=
  (cover.map fun row => if row.members.contains sig then row.copies else 0).sum

def WeightedProbeCertificate.bound (certificate : WeightedProbeCertificate) : Nat :=
  (certificate.cover.map WeightedChain.copies).sum

def WeightedProbeCertificate.Valid (certificate : WeightedProbeCertificate) (pieces : List (ProbeSignature × Nat)) : Prop :=
  (certificate.antichain.map (pieceWeight pieces)).sum = certificate.bound ∧
    certificate.antichain.Nodup ∧
    (∀ sig ∈ certificate.antichain, 0 < pieceWeight pieces sig) ∧
    (∀ a ∈ certificate.antichain, ∀ b ∈ certificate.antichain, a.before b = false) ∧
    (∀ chain ∈ certificate.cover, chain.Ordered) ∧
    ∀ sig, pieceWeight pieces sig ≤ coverWeight certificate.cover sig

def WeightedProbeCertificate.check (certificate : WeightedProbeCertificate) (pieces : List (ProbeSignature × Nat)) : Bool :=
  ((certificate.antichain.map (pieceWeight pieces)).sum == certificate.bound) &&
    decide certificate.antichain.Nodup &&
    certificate.antichain.all (fun sig => 0 < pieceWeight pieces sig) &&
    certificate.antichain.all (fun a => certificate.antichain.all (fun b => !a.before b)) &&
    certificate.cover.all (fun chain => ordered chain.members) &&
    pieces.all (fun row => pieceWeight pieces row.1 ≤ coverWeight certificate.cover row.1)

private theorem weight_absent (pieces : List (ProbeSignature × Nat)) (sig : ProbeSignature)
    (absent : sig ∉ pieces.map Prod.fst) : pieceWeight pieces sig = 0 := by
  induction pieces with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    obtain ⟨diff,rest⟩ := absent
    unfold pieceWeight at ih ⊢
    have test : (a.fst == sig) = false := Bool.eq_false_iff.mpr (fun hit => diff (beq_iff_eq.mp hit).symm)
    simp only [List.map_cons,List.sum_cons,test,Bool.false_eq_true,if_false,Nat.zero_add,ih rest]

theorem WeightedProbeCertificate.check_exact (certificate : WeightedProbeCertificate) (pieces : List (ProbeSignature × Nat)) :
    certificate.check pieces = true ↔ certificate.Valid pieces := by
  have coverage :
      (∀ a b, (a,b) ∈ pieces → pieceWeight pieces a ≤ coverWeight certificate.cover a) ↔
        ∀ sig, pieceWeight pieces sig ≤ coverWeight certificate.cover sig := by
    constructor
    · intro all sig
      by_cases found : sig ∈ pieces.map Prod.fst
      · obtain ⟨row,listed,rfl⟩ := List.mem_map.mp found
        exact all row.1 row.2 listed
      · rw [weight_absent _ _ found]
        exact Nat.zero_le _
    · exact fun all a _ _ => all a
  simp [check,Valid,Bool.and_eq_true_iff,beq_iff_eq,List.all_eq_true,ordered_exact,WeightedChain.Ordered,
    and_assoc,coverage]

private theorem sum_le (items : List α) (a b : α → Nat) (grows : ∀ i ∈ items, a i ≤ b i) :
    (items.map a).sum ≤ (items.map b).sum := by
  induction items with
  | nil => exact Nat.le_refl _
  | cons i rest ih => exact Nat.add_le_add (grows i (by simp)) (ih (fun j h => grows j (List.mem_cons_of_mem _ h)))

private theorem sum_add (items : List α) (a b : α → Nat) :
    (items.map (fun i => a i + b i)).sum = (items.map a).sum + (items.map b).sum := by
  induction items with
  | nil => rfl
  | cons i rest ih => simp [ih,Nat.add_left_comm,Nat.add_comm,Nat.add_assoc]

private theorem sum_commute (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun a => (ys.map (f a)).sum)).sum = (ys.map (fun b => (xs.map (fun a => f a b)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    induction ys with
    | nil => rfl
    | cons b rest ih => simpa only [List.map_cons,List.sum_cons,Nat.zero_add] using ih
  | cons i rest ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,sum_add]

private theorem chain_compare {chain : List ProbeSignature} {a b : ProbeSignature}
    (order : chain.Pairwise (fun p q => p.before q = true)) (usedA : a ∈ chain) (usedB : b ∈ chain)
    (different : a ≠ b) : a.before b = true ∨ b.before a = true := by
  induction chain with
  | nil => simp at usedA
  | cons c rest ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp usedA with rfl | inner
    · exact .inl (head b ((List.mem_cons.mp usedB).resolve_left (Ne.symm different)))
    · rcases List.mem_cons.mp usedB with rfl | other
      · exact .inr (head a inner)
      · exact ih tail inner other

private theorem charge_chain (chain : WeightedChain) (ordered : chain.Ordered) (picked : List ProbeSignature)
    (distinct : picked.Nodup) (apart : ∀ a ∈ picked, ∀ b ∈ picked, a.before b = false) :
    (picked.map (fun a => if chain.members.contains a then chain.copies else 0)).sum ≤ chain.copies := by
  induction picked with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    obtain ⟨different,tailDistinct⟩ := List.nodup_cons.mp distinct
    by_cases visited : a ∈ chain.members
    · have none (b : ProbeSignature) (inside : b ∈ rest) : b ∉ chain.members := by
        intro other
        have neq : a ≠ b := fun eq => different (eq.symm ▸ inside)
        rcases chain_compare ordered visited other neq with relation | relation
        · exact Bool.noConfusion ((apart a (by simp) b (List.mem_cons_of_mem _ inside)).symm.trans relation)
        · exact Bool.noConfusion ((apart b (List.mem_cons_of_mem _ inside) a (by simp)).symm.trans relation)
      have zero : (rest.map fun b => if chain.members.contains b then chain.copies else 0).sum = 0 := by
        have changes : (rest.map fun b => if chain.members.contains b then chain.copies else 0) = rest.map (fun _ => 0) :=
          List.map_congr_left (fun b used => by simp [List.contains_iff_mem,none b used])
        rw [changes]
        induction rest <;> simp_all
      simp only [List.map_cons,List.sum_cons,zero,List.contains_iff_mem.mpr visited,if_true,Nat.add_zero,Nat.le_refl]
    · simpa [List.contains_iff_mem,visited] using ih tailDistinct
        (fun a part b used => apart a (List.mem_cons_of_mem _ part) b (List.mem_cons_of_mem _ used))

theorem WeightedProbeCertificate.bounds (certificate : WeightedProbeCertificate) (pieces : List (ProbeSignature × Nat))
    (valid : certificate.Valid pieces) (picked : List ProbeSignature) (distinct : picked.Nodup)
    (apart : ∀ a ∈ picked, ∀ b ∈ picked, a.before b = false) :
    (picked.map (pieceWeight pieces)).sum ≤ certificate.bound := by
  have charge := sum_le picked (pieceWeight pieces) (coverWeight certificate.cover)
    (fun i _ => valid.2.2.2.2.2 i)
  unfold coverWeight at charge
  rw [sum_commute] at charge
  exact Nat.le_trans charge (sum_le _ _ _ (fun chain listed => charge_chain chain (valid.2.2.2.2.1 chain listed) _ distinct apart))

variable {m : Nat} {widths : Fin m → Nat}

/-- A valid compact certificate gives both the worst legal budget and a matching lower bound. -/
theorem WeightedProbeCertificate.budget_exact (certificate : WeightedProbeCertificate)
    (seams : List (Seam widths)) (layout : Layout widths) (outer : List (Fin layout.size))
    (verified : certificate.check (weightedPieces seams (outer.map layout.port)) = true) (budget : Nat) :
    (denseRoot seams layout).HasSecondBatchBudget outer budget ↔ certificate.bound ≤ budget := by
  rw [secondBatch_exact]
  dsimp only
  have valid := (certificate.check_exact _).mp verified
  constructor
  · intro enough
    rw [← valid.1]
    exact enough _ valid.2.1 valid.2.2.1 valid.2.2.2.1
  · intro enough picked distinct _ apart
    exact Nat.le_trans (certificate.bounds _ valid picked distinct apart) enough

/-- Check an externally constructed certificate using only seam endpoints and its weighted records. -/
def verifyWidth (seams : List (Seam widths)) (outer : List (IndependentChainConditionalBudget.Port widths))
    (certificate : WeightedProbeCertificate) : Option Nat :=
  if certificate.check (weightedPieces seams outer) then some certificate.bound else none

theorem verifyWidth_exact (seams : List (Seam widths)) (layout : Layout widths) (outer : List (Fin layout.size))
    (certificate : WeightedProbeCertificate) {width : Nat}
    (accepted : verifyWidth seams (outer.map layout.port) certificate = some width) (budget : Nat) :
    (denseRoot seams layout).HasSecondBatchBudget outer budget ↔ width ≤ budget := by
  unfold verifyWidth at accepted
  split at accepted
  · rename_i checked
    rw [← Option.some.inj accepted]
    exact certificate.budget_exact seams layout outer checked budget
  · contradiction

end CVLab.ThresholdSeamClosure.EndpointSignatures

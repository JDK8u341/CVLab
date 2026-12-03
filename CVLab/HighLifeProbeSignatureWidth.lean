import CVLab.HighLifeOuterProbeWidth
import CVLab.QuietVerticalSignatureCount

namespace CVLab.HighLifeRowBlocks.Clause

variable {k : Nat}

/-- Store only reachability to and from the observed ports, in their input order. -/
abbrev ProbeSignature := List (Bool × Bool)

def Summary.probeSignature (s : Summary k) (outer : List (Fin k)) (i : Fin k) : ProbeSignature :=
  outer.map fun o => (s.reaches i o,s.reaches o i)

def ProbeSignature.before (a b : ProbeSignature) : Bool :=
  (a.zip b).any fun (left,right) => left.1 && right.2

theorem Summary.probeSignature_before (s : Summary k) (outer : List (Fin k)) (a b : Fin k) :
    (s.probeSignature outer a).before (s.probeSignature outer b) = s.viaOuter outer a b := by
  induction outer with
  | nil => rfl
  | cons p tail ih =>
    change ((s.reaches a p && s.reaches p b) ||
      (s.probeSignature tail a).before (s.probeSignature tail b)) =
      ((s.reaches a p && s.reaches p b) || s.viaOuter tail a b)
    rw [ih]

def Summary.signaturePorts (s : Summary k) (outer : List (Fin k)) (sig : ProbeSignature) : List (Fin k) :=
  (s.residualCandidates outer).filter (fun i => s.probeSignature outer i == sig)

theorem Summary.mem_signaturePorts (s : Summary k) (outer : List (Fin k)) (sig : ProbeSignature) (i : Fin k) :
    i ∈ s.signaturePorts outer sig ↔ i ∈ s.residualCandidates outer ∧ s.probeSignature outer i = sig := by
  simp [signaturePorts,beq_iff_eq]

def Summary.signatureWeight (s : Summary k) (outer : List (Fin k)) (sig : ProbeSignature) : Nat :=
  (s.signaturePorts outer sig).length

def Summary.expandSignatures (s : Summary k) (outer : List (Fin k)) (picked : List ProbeSignature) : List (Fin k) :=
  picked.flatMap (s.signaturePorts outer)

private theorem Summary.expand_mem (s : Summary k) (outer : List (Fin k)) (picked : List ProbeSignature) (i : Fin k) :
    i ∈ s.expandSignatures outer picked ↔ i ∈ s.residualCandidates outer ∧ s.probeSignature outer i ∈ picked := by
  simp only [expandSignatures,List.mem_flatMap,s.mem_signaturePorts]
  exact ⟨fun ⟨sig,inPick,candidate,same⟩ => ⟨candidate,same.symm ▸ inPick⟩,fun ⟨candidate,inPick⟩ =>
    ⟨_,inPick,candidate,rfl⟩⟩

theorem Summary.expandSignatures_length (s : Summary k) (outer : List (Fin k)) (picked : List ProbeSignature) :
    (s.expandSignatures outer picked).length = (picked.map (s.signatureWeight outer)).sum := by
  rw [expandSignatures,List.length_flatMap]
  rfl

private def increment (sig : ProbeSignature) : List (ProbeSignature × Nat) → List (ProbeSignature × Nat)
  | [] => [(sig,1)]
  | (a,count)::rest =>
    if sig == a then (a,count+1)::rest else (a,count)::increment sig rest

private theorem increment_mem (sig name : ProbeSignature) (items : List (ProbeSignature × Nat)) :
    name ∈ (increment sig items).map Prod.fst ↔ name = sig ∨ name ∈ items.map Prod.fst := by
  induction items with
  | nil => simp [increment]
  | cons pair tail ih =>
    obtain ⟨a,n⟩ := pair
    by_cases same : sig = a
    · subst a
      simp [increment]
    · simp [increment,beq_iff_eq,same,ih,or_left_comm]

private theorem increment_distinct (sig : ProbeSignature) (items : List (ProbeSignature × Nat))
    (distinct : (items.map Prod.fst).Nodup) : ((increment sig items).map Prod.fst).Nodup := by
  induction items with
  | nil => simp [increment]
  | cons pair tail ih =>
    obtain ⟨a,n⟩ := pair
    by_cases same : sig = a
    · subst a
      simpa [increment] using distinct
    · obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
      simp only [increment,beq_iff_eq,same,if_false,List.map_cons,List.nodup_cons,increment_mem]
      exact ⟨fun seen => seen.elim (fun hit => same hit.symm) fresh,ih rest⟩

def ProbeSignature.weightOf (items : List (ProbeSignature × Nat)) (sig : ProbeSignature) : Nat :=
  ((items.find? fun pair => pair.1 == sig).map Prod.snd).getD 0

private theorem weightAfter (sig asked : ProbeSignature) (items : List (ProbeSignature × Nat)) :
    ProbeSignature.weightOf (increment sig items) asked =
      ProbeSignature.weightOf items asked + (sig == asked).toNat := by
  induction items with
  | nil =>
    cases hit : sig == asked <;> simp [increment,ProbeSignature.weightOf,hit]
  | cons pair tail ih =>
    obtain ⟨a,n⟩ := pair
    by_cases sa : sig = a
    · subst sig
      by_cases eq : a = asked <;> simp [increment,ProbeSignature.weightOf,beq_iff_eq,eq]
    · by_cases eq : a = asked
      · subst asked
        simp [increment,ProbeSignature.weightOf,beq_iff_eq,sa]
      · simpa [increment,ProbeSignature.weightOf,beq_iff_eq,sa,eq] using ih

private theorem weightFold (asked : ProbeSignature) (ports : List (Fin k)) (signature : Fin k → ProbeSignature)
    (items : List (ProbeSignature × Nat)) :
    ProbeSignature.weightOf (ports.foldl (fun counts i => increment (signature i) counts) items) asked =
      ProbeSignature.weightOf items asked + (ports.filter (fun i => signature i == asked)).length := by
  induction ports generalizing items with
  | nil => simp
  | cons i rest ih =>
    rw [List.foldl_cons,ih,weightAfter]
    cases hit : signature i == asked <;> simp [hit,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- A finite histogram of the signatures that actually occur. -/
def Summary.signatureHistogram (s : Summary k) (outer : List (Fin k)) : List (ProbeSignature × Nat) :=
  (s.residualCandidates outer).foldl (fun counts i => increment (s.probeSignature outer i) counts) []

theorem Summary.signatureHistogram_exact (s : Summary k) (outer : List (Fin k)) (sig : ProbeSignature) :
    ProbeSignature.weightOf (s.signatureHistogram outer) sig = s.signatureWeight outer sig := by
  rw [signatureHistogram,weightFold]
  exact Nat.zero_add _

theorem Summary.signatureHistogram_distinct (s : Summary k) (outer : List (Fin k)) :
    ((s.signatureHistogram outer).map Prod.fst).Nodup := by
  have preserve (ports : List (Fin k)) (counts : List (ProbeSignature × Nat)) (distinct : (counts.map Prod.fst).Nodup) :
      ((ports.foldl (fun table i => increment (s.probeSignature outer i) table) counts).map Prod.fst).Nodup := by
    induction ports generalizing counts with
    | nil => exact distinct
    | cons i tail ih =>
      exact ih _ (increment_distinct (s.probeSignature outer i) counts distinct)
  exact preserve _ [] (by simp)

private theorem Summary.expand_distinct (s : Summary k) (outer : List (Fin k)) (picked : List ProbeSignature)
    (distinct : picked.Nodup) : (s.expandSignatures outer picked).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _ => (((finRange_distinct k).filter _).filter _).filter _,distinct.imp ?_⟩
  intro a b diff i one j two same
  subst j
  exact diff (((s.mem_signaturePorts outer a i).mp one).2.symm.trans ((s.mem_signaturePorts outer b i).mp two).2)

def Summary.SignatureAntichain (s : Summary k) (outer : List (Fin k)) (picked : List ProbeSignature) : Prop :=
  picked.Nodup ∧ (∀ a ∈ picked, (s.signaturePorts outer a).length > 0) ∧
    ∀ a ∈ picked, ∀ b ∈ picked, a.before b = false

theorem Summary.expand_is_antichain (s : Summary k) (outer : List (Fin k)) (picked : List ProbeSignature)
    (good : s.SignatureAntichain outer picked) : s.ResidualAntichain outer (s.expandSignatures outer picked) := by
  refine ⟨s.expand_distinct outer picked good.1,fun i listed => ((s.expand_mem ..).mp listed).1,?_⟩
  intro a partA b partB
  rw [← s.probeSignature_before]
  exact good.2.2 _ ((s.expand_mem ..).mp partA).2 _ ((s.expand_mem ..).mp partB).2

/-- Saturate any antichain by taking each of its signature classes in full. -/
theorem Summary.signatureAntichain_cover (s : Summary k) (outer classes : List (Fin k))
    (good : s.ResidualAntichain outer classes) :
    ∃ picked, s.SignatureAntichain outer picked ∧ ∀ i ∈ classes, i ∈ s.expandSignatures outer picked := by
  let picked := (classes.map (s.probeSignature outer)).eraseDups
  have listed (sig : ProbeSignature) : sig ∈ picked ↔ ∃ i ∈ classes, s.probeSignature outer i = sig := by
    simp [picked,List.eraseDups,eraseDupsLoop_member]
  refine ⟨picked,⟨eraseDupsLoop_distinct _ [] List.Pairwise.nil,?_,?_⟩,fun i included => (s.expand_mem ..).mpr
    ⟨good.2.1 i included,(listed _).mpr ⟨i,included,rfl⟩⟩⟩
  · intro a available
    obtain ⟨i,member,rfl⟩ := (listed _).mp available
    exact List.length_pos_of_mem ((s.mem_signaturePorts ..).mpr ⟨good.2.1 i member,rfl⟩)
  · intro a hasA b hasB
    obtain ⟨i,iIn,rfl⟩ := (listed _).mp hasA
    obtain ⟨j,jIn,rfl⟩ := (listed _).mp hasB
    exact (s.probeSignature_before ..).trans (good.2.2 i iIn j jIn)

/-- Quotient by equal observations of the order, with multiplicity as a weight. -/
theorem Summary.weightedSecondBatch_exact (s : Summary k) (closed : s.Closed) {seed : Fin k → Bool}
    (legal : s.Accepts seed) (outer : List (Fin k)) (budget : Nat) :
    s.HasSecondBatchBudget outer budget ↔
      ∀ picked, s.SignatureAntichain outer picked → (picked.map (s.signatureWeight outer)).sum ≤ budget := by
  rw [s.secondBatchBudget_exact closed legal outer]
  constructor
  · intro enough picked good
    rw [← s.expandSignatures_length]
    exact enough _ (s.expand_is_antichain outer picked good)
  · intro enough classes good
    obtain ⟨picked,antichain,covers⟩ := s.signatureAntichain_cover outer classes good
    exact Nat.le_trans (nodup_length_of_subset _ _ good.1 covers)
      (by rw [s.expandSignatures_length]; exact enough _ antichain)

end CVLab.HighLifeRowBlocks.Clause

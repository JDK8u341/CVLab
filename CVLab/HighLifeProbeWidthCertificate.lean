import CVLab.HighLifeOuterProbeWidth

namespace CVLab.HighLifeRowBlocks.Clause

variable {k : Nat}

def Summary.checkResidualAntichain (s : Summary k) (outer candidates : List (Fin k)) : Bool :=
  let eligible := s.residualCandidates outer
  decide candidates.Nodup && candidates.all eligible.contains &&
    candidates.all (fun a => candidates.all (fun b => !s.viaOuter outer a b))

theorem Summary.checkResidualAntichain_exact (s : Summary k) (outer candidates : List (Fin k)) :
    s.checkResidualAntichain outer candidates = true ↔ s.ResidualAntichain outer candidates := by
  simp [checkResidualAntichain, ResidualAntichain, List.all_eq_true, List.contains_iff_mem, and_assoc]

private def checkChain (s : Summary k) (outer : List (Fin k)) : List (Fin k) → Bool
  | a :: b :: tail => s.viaOuter outer a b && checkChain s outer (b :: tail)
  | _ => true

private theorem checkChain_exact (s : Summary k) (closed : s.Closed) (outer chain : List (Fin k)) :
    checkChain s outer chain = true ↔ chain.Pairwise (fun a b => s.viaOuter outer a b = true) := by
  induction chain with
  | nil => simp [checkChain]
  | cons a tail ih =>
    cases tail with
    | nil => simp [checkChain]
    | cons b rest =>
      rw [checkChain,Bool.and_eq_true_iff,ih]
      constructor
      · rintro ⟨first,restChain⟩
        refine List.pairwise_cons.mpr ⟨?_,restChain⟩
        intro c used
        rcases List.mem_cons.mp used with rfl | later
        · exact first
        · exact s.viaOuter_trans closed first (List.rel_of_pairwise_cons restChain later)
      · intro whole
        obtain ⟨fromHead,restChain⟩ := List.pairwise_cons.mp whole
        exact ⟨fromHead b (by simp),restChain⟩

def Summary.ResidualChainCover (s : Summary k) (outer : List (Fin k)) (chains : List (List (Fin k))) : Prop :=
  (∀ chain ∈ chains, chain.Pairwise (fun a b => s.viaOuter outer a b = true)) ∧
    ∀ i ∈ s.residualCandidates outer, ∃ chain ∈ chains, i ∈ chain

def Summary.checkResidualChainCover (s : Summary k) (outer : List (Fin k)) (chains : List (List (Fin k))) : Bool :=
  chains.all (checkChain s outer) &&
    (s.residualCandidates outer).all (fun i => chains.any (fun chain => chain.contains i))

theorem Summary.checkResidualChainCover_exact (s : Summary k) (closed : s.Closed) (outer : List (Fin k))
    (chains : List (List (Fin k))) :
    s.checkResidualChainCover outer chains = true ↔ s.ResidualChainCover outer chains := by
  simp [checkResidualChainCover,ResidualChainCover,List.all_eq_true,List.any_eq_true,checkChain_exact s closed,List.contains_iff_mem]

private theorem chain_distinguishes (s : Summary k) (outer chain : List (Fin k))
    (ordered : chain.Pairwise (fun a b => s.viaOuter outer a b = true)) {a b : Fin k}
    (ha : a ∈ chain) (hb : b ∈ chain) (diff : a ≠ b) :
    s.viaOuter outer a b = true ∨ s.viaOuter outer b a = true := by
  induction chain with
  | nil => simp at ha
  | cons head tail ih =>
    obtain ⟨moves,remaining⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp ha with rfl | laterA
    · exact .inl (moves b ((List.mem_cons.mp hb).resolve_left (Ne.symm diff)))
    · rcases List.mem_cons.mp hb with rfl | laterB
      · exact .inr (moves a laterA)
      · exact ih remaining laterA laterB

theorem Summary.chainCover_bounds (s : Summary k) {outer candidates : List (Fin k)} {chains : List (List (Fin k))}
    (cover : s.ResidualChainCover outer chains) (compatible : s.ResidualAntichain outer candidates) :
    candidates.length ≤ chains.length := by
  let assign := fun i => chains.findIdx (fun chain => chain.contains i)
  have assigned (i : Fin k) (used : i ∈ candidates) : assign i < chains.length := by
    obtain ⟨chain,listed,inChain⟩ := cover.2 i (compatible.2.1 i used)
    exact List.findIdx_lt_length.mpr ⟨chain,listed,List.contains_iff_mem.mpr inChain⟩
  have belongs (i : Fin k) (used : i ∈ candidates) : i ∈ chains[assign i]'(assigned i used) :=
    List.contains_iff_mem.mp List.findIdx_getElem
  have unique : (candidates.map assign).Nodup := by
    apply List.pairwise_map.mpr
    exact compatible.1.imp_of_mem fun {a b} ha hb diff equal => by
      have equalChain : chains[assign a]'(assigned a ha) = chains[assign b]'(assigned b hb) := by
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem (assigned a ha), ← List.getElem?_eq_getElem (assigned b hb), equal]
      have inB : b ∈ chains[assign a]'(assigned a ha) := equalChain.symm ▸ belongs b hb
      have inList : chains[assign a]'(assigned a ha) ∈ chains := by
        simpa only [List.get_eq_getElem] using chains.get_mem ⟨assign a,assigned a ha⟩
      rcases chain_distinguishes s outer _ (cover.1 _ inList) (belongs a ha) inB diff with first | second
      · exact Bool.noConfusion ((compatible.2.2 a ha b hb).symm.trans first)
      · exact Bool.noConfusion ((compatible.2.2 b hb a ha).symm.trans second)
  have large := nodup_length_of_subset (candidates.map assign) (List.range chains.length) unique (by
    intro n seen
    obtain ⟨i,used,rfl⟩ := List.mem_map.mp seen
    exact List.mem_range.mpr (assigned i used))
  simpa using large

structure ProbeWidthCertificate (k : Nat) where
  antichain : List (Fin k)
  chains : List (List (Fin k))

def ProbeWidthCertificate.check (certificate : ProbeWidthCertificate k) (s : Summary k) (outer : List (Fin k)) : Bool :=
  certificate.antichain.length == certificate.chains.length &&
    s.checkResidualAntichain outer certificate.antichain && s.checkResidualChainCover outer certificate.chains

theorem ProbeWidthCertificate.check_exact (certificate : ProbeWidthCertificate k) (s : Summary k) (closed : s.Closed)
    (outer : List (Fin k)) :
    certificate.check s outer = true ↔ certificate.antichain.length = certificate.chains.length ∧
      s.ResidualAntichain outer certificate.antichain ∧ s.ResidualChainCover outer certificate.chains := by
  simp [check,Bool.and_eq_true_iff,beq_iff_eq,s.checkResidualAntichain_exact,s.checkResidualChainCover_exact closed,and_assoc]

/-- A checked certificate proves both the budget bound and a legal request attaining it. -/
theorem ProbeWidthCertificate.attained (certificate : ProbeWidthCertificate k) (s : Summary k) (closed : s.Closed)
    {seed : Fin k → Bool} (legal : s.Accepts seed) (outer : List (Fin k)) (checked : certificate.check s outer = true) :
    let v := s.residualWitness certificate.antichain
    s.HasSecondBatchBudget outer certificate.chains.length ∧ s.Accepts v ∧
      (s.fiberSummary outer v).freeRepresentatives.length = certificate.chains.length := by
  obtain ⟨equal,antichain,cover⟩ := (certificate.check_exact s closed outer).mp checked
  obtain ⟨valid,subset⟩ := s.antichain_witness closed legal outer certificate.antichain antichain
  have bound := (s.secondBatchBudget_exact closed legal outer _).mpr (fun _ set => s.chainCover_bounds cover set)
  have attained : certificate.chains.length ≤ (s.fiberSummary outer (s.residualWitness certificate.antichain)).freeRepresentatives.length := by
    rw [← equal]
    exact nodup_length_of_subset _ _ antichain.1 subset
  exact ⟨bound, valid, Nat.le_antisymm (s.chainCover_bounds cover (s.fiber_is_antichain closed outer valid)) attained⟩

theorem ProbeWidthCertificate.budget_exact (certificate : ProbeWidthCertificate k) (s : Summary k) (closed : s.Closed)
    {seed : Fin k → Bool} (legal : s.Accepts seed) (outer : List (Fin k)) (checked : certificate.check s outer = true)
    (budget : Nat) :
    s.HasSecondBatchBudget outer budget ↔ certificate.chains.length ≤ budget := by
  obtain ⟨atWidth,legalWorst,width⟩ := certificate.attained s closed legal outer checked
  constructor
  · intro small
    obtain ⟨key,bounded,determines⟩ := small _ legalWorst
    rw [← width]
    exact Nat.le_trans ((s.fiberPortKey_minimal closed legalWorst outer).2 key determines) bounded
  · intro enough v fits
    obtain ⟨key,bounded,determines⟩ := atWidth v fits
    exact ⟨key,Nat.le_trans bounded enough,determines⟩

end CVLab.HighLifeRowBlocks.Clause

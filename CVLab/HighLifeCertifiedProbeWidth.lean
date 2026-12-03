import CVLab.FinitePosetMatching
import CVLab.HighLifeProbeWidthSearch

namespace CVLab.HighLifeRowBlocks.Clause

variable {k : Nat}

private def residualGraph (s : Summary k) (outer : List (Fin k)) : BipartiteAugmentation.Graph k :=
  ⟨s.residualCandidates outer, ((finRange_distinct k).filter _).filter _, s.viaOuter outer⟩

private theorem residualOrder (s : Summary k) (closed : s.Closed) (outer : List (Fin k)) :
    BipartiteAugmentation.StrictOrder (residualGraph s outer) :=
  ⟨fun _ i => s.viaOuter_irrefl i,fun ab bc => s.viaOuter_trans closed ab bc⟩

/-- Produce a width certificate using the terminating, kernel-verified matching algorithm. -/
def Summary.certifiedWidthCertificate (s : Summary k) (closed : s.Closed) (outer : List (Fin k)) :
    { certificate : ProbeWidthCertificate k // certificate.check s outer = true } :=
  let graph := residualGraph s outer
  let strict := residualOrder s closed outer
  let result := BipartiteAugmentation.maximum graph
  let m := result.1
  let saturation := result.2
  let certificate : ProbeWidthCertificate k := ⟨saturation.antichain m, m.chains⟩
  ⟨certificate, (certificate.check_exact s closed outer).mpr
    ⟨saturation.antichain_count m strict,
      ⟨saturation.antichain_distinct m,fun _ found => saturation.antichain_inside m found,
        fun _ left _ right => saturation.antichain_unordered m left right⟩,
      ⟨m.chains_ordered strict,m.chains_cover strict⟩⟩⟩

/-- Try the existing fast proposer. The total backend handles any rejected proposal. -/
def Summary.widthCertificate (s : Summary k) (closed : s.Closed) (outer : List (Fin k)) :
    { certificate : ProbeWidthCertificate k // certificate.check s outer = true } :=
  match s.findWidthCertificate outer with
  | some proposal => proposal
  | none => s.certifiedWidthCertificate closed outer

theorem Summary.widthCertificate_budget (s : Summary k) (closed : s.Closed) {seed : Fin k → Bool}
    (legal : s.Accepts seed) (outer : List (Fin k)) (budget : Nat) :
    s.HasSecondBatchBudget outer budget ↔ (s.widthCertificate closed outer).val.chains.length ≤ budget :=
  s.foundWidth_exact closed legal outer (s.widthCertificate closed outer) budget

end CVLab.HighLifeRowBlocks.Clause

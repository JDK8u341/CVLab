import CVLab.HighLifeSharedProbeSearch
import CVLab.HighLifeChainQueries

namespace CVLab.HighLifeRowBlocks.Clause.ProbeBenefitExample

def chain : Summary 5 := summarize (Chain.clauses 5) id

private theorem closed : chain.Closed := summarize_closed _ _

private theorem legal : chain.Accepts (fun _ => true) := (chain.check_exact _).mp (by decide)

private theorem widthOf (outer : List (Fin 5)) (certificate : ProbeWidthCertificate 5)
    (correct : certificate.check chain outer = true) :
    (Summary.WidthState.prepare chain outer).width = certificate.chains.length := by
  let state := Summary.WidthState.prepare chain outer
  have cert := certificate.budget_exact chain closed legal outer correct
  have prepared := state.budget_exact closed legal
  exact Nat.le_antisymm ((prepared _).mp ((cert _).mpr (Nat.le_refl _)))
    ((cert _).mp ((prepared _).mpr (Nat.le_refl _)))

/-- Even on a chain, a port can be more valuable after another port has been selected. -/
theorem diminishing_returns_fails :
    let width := fun key => (Summary.WidthState.prepare chain key).width
    ([2] : List (Fin 5)).Sublist [4,2] ∧
    width [2] - width [0,2] < width [4,2] - width [0,4,2] := by
  have a : (Summary.WidthState.prepare chain [2]).width = 2 :=
    widthOf [2] ⟨[0,1],[[0,3],[1,4]]⟩ (by decide)
  have ap : (Summary.WidthState.prepare chain [0,2]).width = 2 :=
    widthOf [0,2] ⟨[3,4],[[1,3],[4]]⟩ (by decide)
  have b : (Summary.WidthState.prepare chain [4,2]).width = 2 :=
    widthOf [4,2] ⟨[0,1],[[0,3],[1]]⟩ (by decide)
  have bp : (Summary.WidthState.prepare chain [0,4,2]).width = 1 :=
    widthOf [0,4,2] ⟨[1],[[1,3]]⟩ (by decide)
  dsimp only
  rw [a,ap,b,bp]
  exact ⟨(List.Sublist.refl [2]).cons 4,by decide⟩

end CVLab.HighLifeRowBlocks.Clause.ProbeBenefitExample

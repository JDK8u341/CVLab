import CVLab.FrontSixthMaskCompose

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority

open ContiguousSeam.CountTransfer

/-- For one entrance, list the reachable exits in the order of their
    least witnesses. A row stores at most four endpoint pairs. -/
abbrev Row := List Pair

abbrev Summary := PairTable Row

def single (b : Bool) (c : Pair) : Row :=
  seedOptions.filter (fun r => entry (one (test b)) c r)

/-- Expand earlier prefixes first and keep the first arrival at each exit. -/
def advance (xs : Row) (b : Bool) : Row := (xs.flatMap (single b)).eraseDups

def initial : Summary := tabulatePairs (fun l => [l])

def step (s : Summary) (b : Bool) : Summary :=
  tabulatePairs fun l => advance (readPair s l) b

def summary (m : List Bool) : Summary := m.foldl step initial

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority

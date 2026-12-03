import CVLab.HighLifeProbeWidthCertificate

namespace CVLab.HighLifeRowBlocks.Clause

variable {k : Nat}

private structure AugmentState where
  owner : Array (Option Nat)
  seen : Array Bool
  augmented : Bool

/-- Search the alternating graph. Failed recursive searches also keep their visited vertices. -/
private def augment (edges : Array (Array Nat)) (left : Nat) (state : AugmentState) : Nat → AugmentState
  | 0 => state
  | fuel+1 => Id.run do
    let mut state := state
    for right in edges.getD left #[] do
      unless state.seen.getD right false do
        state := {state with seen := state.seen.set! right true}
        if let some displaced := state.owner.getD right none then
          state := augment edges displaced state fuel
          if state.augmented then
            return {state with owner := state.owner.set! right (some left)}
        else
          return {state with owner := state.owner.set! right (some left), augmented := true}
    return state

private def matching (edges : Array (Array Nat)) : Array (Option Nat) := Id.run do
  let count := edges.size
  let mut owner := Array.replicate count none
  for left in [:count] do
    owner := (augment edges left ⟨owner, Array.replicate count false, false⟩ (count+1)).owner
  return owner

private def successors (owner : Array (Option Nat)) : Array (Option Nat) := Id.run do
  let mut next := Array.replicate owner.size none
  for right in [:owner.size] do
    if let some left := owner.getD right none then
      next := next.set! left (some right)
  return next

private def chainFrom (next : Array (Option Nat)) (current : Nat) : Nat → List Nat
  | 0 => []
  | fuel+1 => current :: ((next.getD current none).elim [] (fun i => chainFrom next i fuel))

private def alternatingReach (edges : Array (Array Nat)) (owner next : Array (Option Nat)) :
    Array Bool × Array Bool := Id.run do
  let count := edges.size
  let mut reachedL := next.map Option.isNone
  let mut reachedR := Array.replicate count false
  let mut work := (List.range count).filter (fun i => reachedL.getD i false)
  for _ in [:count] do
    let left :: rest := work | break
    work := rest
    for right in edges.getD left #[] do
      unless next.getD left none == some right || reachedR.getD right false do
        reachedR := reachedR.set! right true
        if let some other := owner.getD right none then
          unless reachedL.getD other false do
            reachedL := reachedL.set! other true
            work := other :: work
  return (reachedL,reachedR)

private def proposedCertificate (s : Summary k) (outer : List (Fin k)) : ProbeWidthCertificate k :=
  let names := (s.residualCandidates outer).toArray
  let indices := List.finRange names.size
  let edges := indices.toArray.map fun a =>
    ((indices.filter fun b => s.viaOuter outer names[a.val] names[b.val]).map Fin.val).toArray
  let owner := matching edges
  let next := successors owner
  let (reachedL,reachedR) := alternatingReach edges owner next
  let antichain := ((List.range names.size).filter fun i => reachedL.getD i false && !reachedR.getD i false)
    |>.filterMap (fun i => names[i]?)
  let starts := (List.range names.size).filter fun i => (owner.getD i none).isNone
  let chains := starts.map fun i => (chainFrom next i names.size).filterMap (fun j => names[j]?)
  ⟨antichain,chains⟩

/-- The search proposes a matching certificate. Only a certificate accepted by the checker is returned. -/
def Summary.findWidthCertificate (s : Summary k) (outer : List (Fin k)) :
    Option { cert : ProbeWidthCertificate k // cert.check s outer = true } :=
  let proposal := proposedCertificate s outer
  if verified : proposal.check s outer = true then some ⟨proposal,verified⟩ else none

theorem Summary.foundWidth_exact (s : Summary k) (closed : s.Closed) {seed : Fin k → Bool}
    (legal : s.Accepts seed) (outer : List (Fin k))
    (found : { cert : ProbeWidthCertificate k // cert.check s outer = true }) (budget : Nat) :
    s.HasSecondBatchBudget outer budget ↔ found.val.chains.length ≤ budget :=
  found.val.budget_exact s closed legal outer found.property budget

end CVLab.HighLifeRowBlocks.Clause

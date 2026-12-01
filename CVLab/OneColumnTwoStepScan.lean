import CVLab.OneColumnTwoStepCount

namespace CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep

def acceptsSuffix (state : State) (suffix : List Label) : Bool :=
  machine.final (machine.scan state suffix)

private def arrivals : Vector (List Label) 30 :=
  #v[[0,1],[],[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[13],
    [14],[15],[16],[17],[18],[20],[4,3],[4,15],[6,4],[7,3],[9,10],[13,9],[16,9],[4,3,3],[9,10,10]]

private theorem arrival_exact (state : State) : machine.scan start arrivals[state.val] = state := by
  revert state
  decide +kernel

def suffixTests : Vector (List Label) 19 :=
  #v[[3],[10],[1],[9],[13],[2],[19],[4],[3,2],[5,1],[],[5,16],[15,18],[6],[8],[0],[11],[16],[18]]

private def signature (state : State) : BitVec 19 :=
  pack (fun i => acceptsSuffix state suffixTests[i.val])

private def signatureTable (state : State) : BitVec 19 :=
  (#v[0,524287,33808,33812,1028,5409,5153,132228,1156,1281,132224,1602,3650,9216,263192,1040,279560,17416,3074,66560,1024,5377,263176,5121,1057,3586,1538,1090,1313,3138] : Vector (BitVec 19) 30)[state.val]

private theorem signature_checked (state : State) : signature state = signatureTable state := by
  revert state
  decide +kernel

private theorem table_injective (a b : State) : signatureTable a = signatureTable b → a = b := by
  revert a b
  decide +kernel

theorem suffixTests_separate (a b : State)
    (same : ∀ i : Fin 19, acceptsSuffix a suffixTests[i.val] = acceptsSuffix b suffixTests[i.val]) :
    a = b := by
  apply table_injective
  rw [← signature_checked,← signature_checked,signature,signature]
  exact congrArg pack (funext same)

/-- The 30 states are necessary for a deterministic segment scanner,
    even if the replacement scanner has different transition rules. -/
theorem minimum_states {states : Nat} (alternative : LocalDfaCode.Machine states 22)
    (entry : Fin states)
    (agrees : ∀ word, alternative.final (alternative.scan entry word) = acceptsSuffix start word) :
    30 ≤ states := by
  let classify (state : State) := alternative.scan entry arrivals[state.val]
  have preserves (a b : State) (same : classify a = classify b) (suffix : List Label) :
      acceptsSuffix a suffix = acceptsSuffix b suffix := by
    have fromArrival (state : State) :
        alternative.final (alternative.scan (classify state) suffix) = acceptsSuffix state suffix := by
      unfold classify
      rw [← alternative.scan_append,agrees]
      unfold acceptsSuffix
      rw [machine.scan_append,arrival_exact]
    rw [← fromArrival a,← fromArrival b,same]
  let query (request : List Label × Bool) (state : State) : Prop := acceptsSuffix state request.1 = request.2
  have exact : ExactCutCode query query classify := by
    intro l r
    constructor
    · rintro ⟨a,b,left,right,same⟩
      exact ⟨a,left,(preserves a b same r.1).trans right⟩
    · rintro ⟨state,left,right⟩
      exact ⟨state,state,left,right,rfl⟩
  apply exactCutCode_clique_lower query query classify (fun state : State => state) exact
  intro a b distinct
  obtain ⟨i,split⟩ := Classical.not_forall.mp (fun same => distinct (suffixTests_separate a b same))
  let suffix := suffixTests[i.val]
  apply Or.inl
  refine ⟨(suffix,acceptsSuffix a suffix),(suffix,acceptsSuffix b suffix),rfl,rfl,?_⟩
  rintro ⟨state,left,right⟩
  exact split (left.symm.trans right)

end CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep

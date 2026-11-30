import CVLab.StencilReachPaths

namespace CVLab.StencilCompletion

/-- Leaving one output row free reduces a two-row seam to one shared input
    row. Both subwords still have exact certificates at their outer ports. -/
theorem rowFragment_oneRowCut (high : Bool) (entry exit : RowSeam) (left right : List Row3) :
    (∃ gap : Row3, Nonempty (RowFragment high entry exit (left ++ gap :: right))) ↔
      ∃ older shared newer : Row5,
        Nonempty (RowFragment high entry (older,shared) left) ∧
          Nonempty (RowFragment high (shared,newer) exit right) := by
  constructor
  · rintro ⟨gap,⟨whole⟩⟩
    obtain ⟨⟨older,shared⟩,first,tail,_⟩ := whole.cut
    obtain ⟨newer,second,_,_⟩ := tail.uncons
    exact ⟨older,shared,newer,⟨first⟩,⟨second⟩⟩
  · rintro ⟨older,shared,newer,⟨first⟩,⟨second⟩⟩
    let value := middleRow high older shared newer
    let bridge : RowFragment high (older,shared) (shared,newer) [value] := ⟨[newer],rfl⟩
    exact ⟨value,⟨first.attach (bridge.attach second)⟩⟩

def freeRowEdges : EdgeTable := Vector.replicate 32 fullSeamSet

theorem freeRowEdges_has (a b c : Row5) : edgeHas freeRowEdges a b c = true := by
  change seamHas (freeRowEdges[a.val]) (b,c) = true
  rw [freeRowEdges,Vector.getElem_replicate,fullSeamSet_has]

private theorem seamSet_ext (a b : SeamSet)
    (same : ∀ p, seamHas a p = seamHas b p) : a = b := by
  apply Vector.ext
  intro i ha
  apply BitVec.eq_of_getLsbD_eq
  intro j good
  exact same (⟨i,ha⟩,⟨j,good⟩)

theorem looseSeam_forward (states : SeamSet) :
    forwardRows freeRowEdges states = fullSeamSet ↔ ∀ b, ∃ a, seamHas states (a,b) = true := by
  constructor
  · intro full b
    have hit : seamHas (forwardRows freeRowEdges states) (b,0) = true := by rw [full,fullSeamSet_has]
    obtain ⟨a,before,_⟩ := (forwardRows_has ..).mp hit
    exact ⟨a,before⟩
  · intro covers
    apply seamSet_ext
    rintro ⟨b,c⟩
    rw [fullSeamSet_has,forwardRows_has]
    obtain ⟨a,before⟩ := covers b
    exact ⟨a,before,freeRowEdges_has a b c⟩

theorem looseSeam_backward (states : SeamSet) :
    backwardRows freeRowEdges states = fullSeamSet ↔ ∀ b, ∃ c, seamHas states (b,c) = true := by
  constructor
  · intro full b
    have hit : seamHas (backwardRows freeRowEdges states) (0,b) = true := by rw [full,fullSeamSet_has]
    obtain ⟨c,_,after⟩ := (backwardRows_has ..).mp hit
    exact ⟨c,after⟩
  · intro covers
    apply seamSet_ext
    rintro ⟨a,b⟩
    rw [fullSeamSet_has,backwardRows_has]
    obtain ⟨c,after⟩ := covers b
    exact ⟨c,freeRowEdges_has a b c,after⟩

end CVLab.StencilCompletion

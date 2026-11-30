import CVLab.StencilProjectionCounts
import CVLab.StencilReachPaths

namespace CVLab.StencilCompletion

def completeTables (high : Bool) (zero two : EdgeTable) (want : Row3) : EdgeTable :=
  if want = 0 then zero else if want = 2 then two else
    Vector.ofFn fun a => Vector.ofFn fun b =>
      OddSupport.writeBits fun c => middleRow high a b c == want

theorem completeTables_valid (high : Bool) (zero two : EdgeTable)
    (zeroValid : ∀ a b c, edgeHas zero a b c = (middleRow high a b c == 0))
    (twoValid : ∀ a b c, edgeHas two a b c = (middleRow high a b c == 2)) :
    ValidEdgeTables high (completeTables high zero two) := by
  intro want a b c
  by_cases first : want = 0
  · subst want
    simpa only [completeTables,if_true] using zeroValid a b c
  · by_cases second : want = 2
    · subst want
      simpa only [completeTables,if_neg first,if_true] using twoValid a b c
    · unfold completeTables
      rw [if_neg first,if_neg second]
      change OddSupport.readBits (Vector.ofFn fun a => Vector.ofFn fun b =>
        OddSupport.writeBits fun c => middleRow high a b c == want)[a.val][b.val] c = _
      simp only [Vector.getElem_ofFn,OddSupport.readBits_writeBits]

def verticalBlock : List Row3 := [2,2,0]

def blockForward (tables : Row3 → EdgeTable) (start : SeamSet) : SeamSet :=
  scanForward tables start verticalBlock

def blockBackward (tables : Row3 → EdgeTable) (finish : SeamSet) : SeamSet :=
  scanBackward tables finish verticalBlock

def phaseEdge (tables : Row3 → EdgeTable) (phase : Fin 3) : EdgeTable :=
  tables verticalBlock[phase.val]

def phaseLeft (tables : Row3 → EdgeTable) (blocks : Nat) (phase : Fin 3) : SeamSet :=
  scanForward tables (iterate (blockForward tables) blocks fullSeamSet) (verticalBlock.take phase.val)

def phaseRight (tables : Row3 → EdgeTable) (blocks : Nat) (phase : Fin 3) : SeamSet :=
  scanBackward tables (iterate (blockBackward tables) blocks fullSeamSet) (verticalBlock.drop (phase.val+1))

def rigidProjection (edges : EdgeTable) (left right : SeamSet) : Prop :=
  ∀ delta, (∀ triple, allowedProjection edges left right triple = true →
    allowedProjection edges left right (triple ^^^ delta) = true) → delta = 0

def rigidPhase (tables : Row3 → EdgeTable) (left right : Nat) (phase : Fin 3) : Prop :=
  rigidProjection (phaseEdge tables phase) (phaseLeft tables left phase) (phaseRight tables right phase)

end CVLab.StencilCompletion

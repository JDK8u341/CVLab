import CVLab.JointQuietCrop
import CVLab.PackedWindow

namespace CVLab

abbrev jointPairIndex : WindowPair 8 → Fin 64 := windowPairIndex
abbrev jointPairDecode : Fin 64 → WindowPair 8 := @windowPairDecode 8

@[simp] theorem jointPairIndex_decode (i : Fin 64) : jointPairIndex (jointPairDecode i) = i :=
  windowPairIndex_decode (columns := 8) i

@[simp] theorem jointPairDecode_index (p : WindowPair 8) : jointPairDecode (jointPairIndex p) = p :=
  windowPairDecode_index p

abbrev jointPoolFull : Nat := windowPoolFull 8
abbrev jointEdgeMask := windowEdgeMask jointQuietEdge
abbrev jointPackedAdvance := windowPackedAdvance jointQuietEdge
abbrev jointPackedRun := windowPackedRun jointQuietEdge

theorem jointEdgeMask_bit (label : JointQuietLabel) (source target : WindowPair 8) :
    (jointEdgeMask label (jointPairIndex source)).testBit (jointPairIndex target).val =
      ((source.2 == target.1) && jointQuietEdge source.1 source.2 target.2 label) :=
  windowEdgeMask_bit jointQuietEdge label source target

theorem jointPackedAdvance_bit (mask : Nat) (label : JointQuietLabel) (target : WindowPair 8) :
    (jointPackedAdvance mask label).testBit (jointPairIndex target).val = true ↔
      ∃ a : Fin 8, mask.testBit (jointPairIndex (a,target.1)).val = true ∧
        jointQuietEdge a target.1 target.2 label = true :=
  windowPackedAdvance_bit jointQuietEdge mask label target

theorem jointPackedAdvance_set (state : Nat) (label : JointQuietLabel) (q : WindowPair 8)
    (pool : List (WindowPair 8)) (same : ∀ p, p ∈ pool ↔ state.testBit (jointPairIndex p).val = true) :
    q ∈ windowAdvance jointQuietEdge pool label ↔
      (jointPackedAdvance state label).testBit (jointPairIndex q).val = true :=
  windowPackedAdvance_set jointQuietEdge state label q pool same

theorem jointPackedRun_set (state : Nat) (word : List JointQuietLabel) (q : WindowPair 8)
    (pool : List (WindowPair 8)) (same : ∀ p, p ∈ pool ↔ state.testBit (jointPairIndex p).val = true) :
    q ∈ windowRun jointQuietEdge pool word ↔ (jointPackedRun state word).testBit (jointPairIndex q).val = true :=
  windowPackedRun_set jointQuietEdge state word q pool same

theorem jointPackedRun_full (word : List JointQuietLabel) (q : WindowPair 8) :
    q ∈ windowRun jointQuietEdge (windowPairs 8) word ↔
      (jointPackedRun jointPoolFull word).testBit (jointPairIndex q).val = true :=
  windowPackedRun_full jointQuietEdge word q

theorem maskSubset_bits {small wide : Nat} (subset : small &&& wide = small) (j : Nat)
    (active : small.testBit j = true) : wide.testBit j = true := by
  have eq := congrArg (fun m : Nat => m.testBit j) subset
  simpa only [Nat.testBit_and,active,Bool.true_and] using eq

theorem jointPackedAdvance_monotone {small wide : Nat} (sub : ∀ j, small.testBit j = true → wide.testBit j = true)
    (label : JointQuietLabel) (p : WindowPair 8)
    (read : (jointPackedAdvance small label).testBit (jointPairIndex p).val = true) :
    (jointPackedAdvance wide label).testBit (jointPairIndex p).val = true := by
  obtain ⟨a,on,edge⟩ := (jointPackedAdvance_bit small label p).mp read
  exact (jointPackedAdvance_bit wide label p).mpr ⟨a,sub _ on,edge⟩

end CVLab

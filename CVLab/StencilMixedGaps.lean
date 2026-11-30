import CVLab.StencilMixedStack

namespace CVLab.StencilCompletion

inductive StripGap where
  | three | four | five
  deriving DecidableEq

def StripGap.distance : StripGap → Nat
  | .three => 3
  | .four => 4
  | .five => 5

private def joinGap (shared : Bool) : StripGap := if shared then .four else .five

/-- Every list of gaps includes one initial window. Adding a gap specifies
    the displacement to the next window. -/
def planeGapChain (high : Bool) (seed : Config) : List StripGap → Int → Bool
  | [], base => timedCode high 1 (0,base+2) seed == 258
  | gap::rest, base => (timedCode high 1 (0,base+2) seed == 258) &&
      planeGapChain high seed rest (base+(gap.distance : Int))

private theorem planeGapChain_append (high : Bool) (seed : Config) (first second : List StripGap)
    (gap : StripGap) (base : Int) :
    planeGapChain high seed (first++gap::second) base =
      (planeGapChain high seed first base &&
        planeGapChain high seed second (base+(↑((first.map StripGap.distance).sum+gap.distance) : Int))) := by
  induction first generalizing base with
  | nil => simp only [List.nil_append,planeGapChain,List.map_nil,List.sum_nil,Nat.zero_add]
  | cons head tail ih =>
    simp only [List.cons_append,planeGapChain,ih,List.map_cons,List.sum_cons]
    rw [Bool.and_assoc]
    rw [show base+(head.distance : Int)+↑((tail.map StripGap.distance).sum+gap.distance) =
        base+↑(head.distance+(tail.map StripGap.distance).sum+gap.distance) by omega]

private theorem readWindows_chain (high : Bool) (seed : Config) (base : Int) (n : Nat) :
    readWindows high seed base (n+1) = planeGapChain high seed (List.replicate n .three) base := by
  induction n generalizing base with
  | zero => simp only [readWindows,planeGapChain,List.replicate_zero,Bool.and_true]
  | succ n ih => rw [readWindows,List.replicate_succ,planeGapChain,ih]; rfl

namespace MixedStack

private theorem sum_append_gap (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons head tail ih => simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]

def gaps : MixedStack → List StripGap
  | .run count => List.replicate count .three
  | .join shared low high => low.gaps ++ joinGap shared :: high.gaps

theorem height_of_gaps (stack : MixedStack) :
    stack.height = (stack.gaps.map StripGap.distance).sum+5 := by
  induction stack with
  | run count =>
    simp only [height,overlapWord_length,gaps,List.map_replicate,StripGap.distance,List.sum_replicate_nat]
    omega
  | join shared low high lo hi =>
    cases shared <;>
      simp only [height,gaps,lo,hi,List.map_append,sum_append_gap,List.map_cons,List.sum_cons,
        seamRows,joinGap,Bool.false_eq_true,if_true,if_false,StripGap.distance] <;> omega

theorem windowCount_of_gaps (stack : MixedStack) : stack.windows = stack.gaps.length+1 := by
  induction stack with
  | run count => simp only [windows,gaps,List.length_replicate]
  | join shared low high lo hi =>
    simp only [windows,gaps,List.length_append,List.length_cons,lo,hi]
    omega

theorem planeReadout_gaps (high : Bool) (seed : Config) (stack : MixedStack) (base : Int) :
    stack.planeReadout high seed base = planeGapChain high seed stack.gaps base := by
  induction stack generalizing base with
  | run count => exact readWindows_chain high seed base count
  | join shared low upper lo hi =>
    simp only [planeReadout,lo,hi,gaps,planeGapChain_append]
    have coordinate : low.height-seamRows shared = (low.gaps.map StripGap.distance).sum+(joinGap shared).distance := by
      rw [height_of_gaps]
      cases shared <;> rfl
    rw [coordinate]

def fromGaps (seen : Nat) : List StripGap → MixedStack
  | [] => .run seen
  | .three::rest => fromGaps (seen+1) rest
  | .four::rest => .join true (.run seen) (fromGaps 0 rest)
  | .five::rest => .join false (.run seen) (fromGaps 0 rest)

theorem gaps_fromGaps (seen : Nat) (gaps : List StripGap) :
    (fromGaps seen gaps).gaps = List.replicate seen .three ++ gaps := by
  induction gaps generalizing seen with
  | nil => simp only [fromGaps,MixedStack.gaps,List.append_nil]
  | cons first rest ih =>
    cases first with
    | three => rw [fromGaps,ih,List.replicate_succ',List.append_assoc,List.singleton_append]
    | four =>
      rw [fromGaps,MixedStack.gaps,ih]
      rfl
    | five =>
      rw [fromGaps,MixedStack.gaps,ih]
      rfl

theorem fromGaps_readout (high : Bool) (gaps : List StripGap) (base : Int)
    (input : BitVec (fromGaps 0 gaps).width) :
    (fromGaps 0 gaps).readout high input = planeGapChain high ((fromGaps 0 gaps).place base input) gaps base := by
  rw [readout_place,planeReadout_gaps,gaps_fromGaps,List.replicate_zero,List.nil_append]

/-- Contact order and geometry determine the readout. Reparenthesizing
    joins preserves it even on planes with arbitrary exterior cells. -/
theorem planeReadout_same_gaps (high : Bool) (seed : Config) (base : Int) (first second : MixedStack)
    (same : first.gaps = second.gaps) :
    first.planeReadout high seed base = second.planeReadout high seed base := by
  rw [planeReadout_gaps,planeReadout_gaps,same]

private theorem unpack_transport {n m : Nat} (h : n = m) (bits : BitVec (5*n)) :
    unpackRows m (bits.cast (congrArg (5 * ·) h)) = unpackRows n bits := by
  cases h
  rfl

theorem readout_same_gaps (high : Bool) (first second : MixedStack) (same : first.gaps = second.gaps)
    (bits : BitVec first.width) :
    first.readout high bits =
      second.readout high (bits.cast (by rw [first.width_eq,second.width_eq,
        first.height_of_gaps,second.height_of_gaps,same])) := by
  let seed := first.place 0 bits
  have heights : first.height = second.height := by rw [height_of_gaps,height_of_gaps,same]
  have widths : first.width = second.width := by rw [width_eq,width_eq,heights]
  let moved := bits.cast widths
  have enc : moved.cast second.width_eq =
      (bits.cast first.width_eq).cast (congrArg (5 * ·) heights) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i inside
    simp only [moved,BitVec.getLsbD_cast]
  have fitsSecond : RowFits seed 0 (unpackRows second.height (moved.cast second.width_eq)) := by
    rw [enc,unpack_transport heights]
    exact layRows_fits _ _
  change first.readout high bits = second.readout high moved
  rw [readout_place high first 0 bits,readout_plane high seed second 0 moved fitsSecond]
  exact planeReadout_same_gaps high seed 0 first second same

end MixedStack

/-- The minimum affine sketch for the physical chain is the number of
    distinct input cells in its five-column causal strip. -/
theorem affineGapChain_sharp (high : Bool) (gaps : List StripGap) (base : Int) (summary : Nat) :
    (∃ encode : BitVec (MixedStack.fromGaps 0 gaps).width → BitVec summary,
      ∃ decode : BitVec summary → Bool,
      (∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0) ∧
      (∀ input, decode (encode input) =
        planeGapChain high ((MixedStack.fromGaps 0 gaps).place base input) gaps base)) ↔
      5*((gaps.map StripGap.distance).sum+5) ≤ summary := by
  have sharp := MixedStack.affineWidth high (MixedStack.fromGaps 0 gaps) summary
  rw [← MixedStack.height_formula,MixedStack.height_of_gaps,MixedStack.gaps_fromGaps,
    List.replicate_zero,List.nil_append] at sharp
  simpa only [MixedStack.fromGaps_readout high gaps base] using sharp

end CVLab.StencilCompletion

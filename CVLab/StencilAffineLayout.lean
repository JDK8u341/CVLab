import CVLab.StencilAffineSharp

namespace CVLab.StencilCompletion

/-- A slot accepts an entire radius-two precursor. Adjacent or distant
    charts use the same input type and the same rule. -/
def placeSquares : (anchors : List Point) → BitVec (25*anchors.length) → Config
  | [], _ => fun _ => false
  | anchor::rest, bits => fun site =>
    if within 2 anchor site then shift anchor (squareSeed (bits.extractLsb' 0 25)) site
    else placeSquares rest (bits.extractLsb' 25 (25*rest.length)) site

def squareLayoutCheck (high : Bool) (anchors : List Point) (state : Config) : Bool :=
  anchors.all fun anchor => timedCode high 1 anchor state == 258

def SquareSeparated (p q : Point) : Prop := ¬ within 4 p q

private theorem translatedCode (high : Bool) (t : Nat) (p : Point) (state : Config) :
    timedCode high t p (shift p state) = timedCode high t (0,0) state := by
  unfold timedCode
  rw [evolve_shift]
  apply congrArg (representative high)
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases bound : i < 9
  · rw [readMask_bit _ _ ⟨i,bound⟩,readMask_bit _ _ ⟨i,bound⟩]
    let index : Fin 9 := ⟨i,bound⟩
    have samePoint : sub (add p offsets[index]) p = add (0,0) offsets[index] := by
      apply Prod.ext <;> simp only [add,sub,Prod.fst,Prod.snd] <;> omega
    exact congrArg (evolve (rule high) t state) samePoint
  · rw [mask_bit_outside _ (by omega : 9 ≤ i),mask_bit_outside _ (by omega : 9 ≤ i)]

/-- The conjunction of independent physical observations has exactly
    the abstract product semantics. A bounded local rule evaluation
    suffices in each chart. -/
theorem squareLayout_exact (high : Bool) (anchors : List Point)
    (separated : anchors.Pairwise SquareSeparated) (bits : BitVec (25*anchors.length)) :
    squareLayoutCheck high anchors (placeSquares anchors bits) =
      allBlocks (acceptsSquare high 258) anchors.length bits := by
  induction anchors with
  | nil => rfl
  | cons anchor rest ih =>
    let seed := placeSquares (anchor::rest) bits
    let lower := bits.extractLsb' 0 25
    let upper := bits.extractLsb' 25 (25*rest.length)
    let tailState := placeSquares rest upper
    have readFirst : timedCode high 1 anchor seed = timedCode high 1 (0,0) (squareSeed lower) := by
      rw [← translatedCode high 1 anchor]
      apply congrArg (representative high)
      apply timed_mask_congr
      intro site near
      simp only [seed,lower,placeSquares,if_pos near]
    have readRest (p : Point) (listed : p ∈ rest) : timedCode high 1 p seed = timedCode high 1 p tailState := by
      apply congrArg (representative high)
      apply timed_mask_congr
      intro site near
      have away := (List.pairwise_cons.mp separated).1 p listed
      have outside : ¬ within 2 anchor site := fun overlap => away (by omega)
      simp only [seed,tailState,upper,placeSquares,if_neg outside]
    have tailCheck : squareLayoutCheck high rest seed = squareLayoutCheck high rest tailState := by
      apply Bool.eq_iff_iff.mpr
      simp only [squareLayoutCheck,List.all_eq_true]
      exact forall_congr' fun p => forall_congr' fun listed => by rw [readRest p listed]
    change ((timedCode high 1 anchor seed == 258) && squareLayoutCheck high rest seed) =
      (allBlocks (acceptsSquare high 258) rest.length upper && acceptsSquare high 258 lower)
    rw [readFirst,tailCheck,ih (List.pairwise_cons.mp separated).2 upper]
    exact Bool.and_comm ..

/-- For any number of separated charts, a single conjunction readout
    still needs all 25 bits per chart when its summary must be affine. -/
theorem squareLayout_affine_lower (high : Bool) (anchors : List Point)
    (separated : anchors.Pairwise SquareSeparated) (width : Nat)
    (encode : BitVec (25*anchors.length) → BitVec width) (decode : BitVec width → Bool)
    (affine : ∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0)
    (readout : ∀ bits, decode (encode bits) = squareLayoutCheck high anchors (placeSquares anchors bits)) :
    25*anchors.length ≤ width := by
  have p : acceptsSquare high 258 (448 : BitVec 25) = true := by
    cases high <;> decide +kernel
  exact no_period_affine_readout_lower _
    (allBlocks_no_period _ (accept258_no_period high) 448 p _) encode affine decode
    (fun bits => (readout bits).trans (squareLayout_exact high anchors separated bits))

end CVLab.StencilCompletion

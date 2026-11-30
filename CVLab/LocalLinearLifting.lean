import CVLab.Locality
import CVLab.Stack

namespace CVLab

universe u v

def configOr (a b : Config) : Config := fun p => a p || b p

/-- If the two live supports are separated horizontally by more than two
    lattice sites, no update stencil sees a live cell from both. -/
theorem step_configOr_separated {r : Rule} (quiet : r false 0 = false)
    {a b : Config} {left right : Int} (gap : left+2 < right)
    (boundA : ∀ p, left < p.1 → a p = false)
    (boundB : ∀ p, p.1 < right → b p = false) :
    step r (configOr a b) = configOr (step r a) (step r b) := by
  funext p
  by_cases before : p.1+1 < right
  · have dead : agreeWithin 1 p b emptyConfig := fun q near => boundB q (by omega)
    have same : agreeWithin 1 p (configOr a b) a := by
      intro q near
      simp [configOr,dead q near,emptyConfig]
    rw [step_local r same]
    have stepDead := step_local r dead
    rw [step_empty r quiet] at stepDead
    simp [configOr,stepDead,emptyConfig]
  · have dead : agreeWithin 1 p a emptyConfig := fun q near => boundA q (by omega)
    have same : agreeWithin 1 p (configOr a b) b := by
      intro q near
      simp [configOr,dead q near,emptyConfig]
    rw [step_local r same]
    have stepDead := step_local r dead
    rw [step_empty r quiet] at stepDead
    simp [configOr,stepDead,emptyConfig]

def fieldXor {Site : Type u} (first second : Site → Bool) : Site → Bool :=
  fun site => Bool.xor (first site) (second site)

/-- Both linear and affine GF(2) maps preserve equality of pairwise sums. -/
def PreservesPairXor {Source : Type u} {Target : Type v}
    (f : (Source → Bool) → (Target → Bool)) : Prop :=
  ∀ a b c d, fieldXor a b = fieldXor c d → fieldXor (f a) (f b) = fieldXor (f c) (f d)

theorem preservesPairXor_of_linear {Source : Type u} {Target : Type v}
    (f : (Source → Bool) → (Target → Bool))
    (linear : ∀ a b, f (fieldXor a b) = fieldXor (f a) (f b)) : PreservesPairXor f :=
  fun a b c d same => (linear a b).symm.trans ((congrArg f same).trans (linear c d))

theorem preservesPairXor_of_affine {Source : Type u} {Target : Type v}
    (linear : (Source → Bool) → (Target → Bool)) (offset : Target → Bool)
    (additive : ∀ a b, linear (fieldXor a b) = fieldXor (linear a) (linear b)) :
    PreservesPairXor (fun x => fieldXor (linear x) offset) := by
  intro a b c d same
  have unchanged (x y : Source → Bool) :
      fieldXor (fieldXor (linear x) offset) (fieldXor (linear y) offset) =
        fieldXor (linear x) (linear y) := by
    funext site
    have cancel : ∀ x y z : Bool, Bool.xor (Bool.xor x z) (Bool.xor y z) = Bool.xor x y := by decide
    exact cancel (linear x site) (linear y site) (offset site)
  rw [unchanged,unchanged]
  exact preservesPairXor_of_linear linear additive a b c d same

def UniformLocalEncoding {Channel : Type u} (radius : Nat)
    (encode : Config → (Channel × Point → Bool)) : Prop :=
  ∀ a b (coordinate : Channel × Point), agreeWithin radius coordinate.2 a b →
    encode a coordinate = encode b coordinate

theorem localEncoding_separated {Channel : Type u} {radius : Nat}
    {encode : Config → (Channel × Point → Bool)} (locality : UniformLocalEncoding radius encode)
    {a b : Config} {left right : Int} (gap : left+2*(radius : Int) < right)
    (boundA : ∀ p, left < p.1 → a p = false)
    (boundB : ∀ p, p.1 < right → b p = false) :
    fieldXor (encode emptyConfig) (encode (configOr a b)) = fieldXor (encode a) (encode b) := by
  funext coordinate
  unfold fieldXor
  by_cases before : coordinate.2.1+(radius : Int) < right
  · have dead : agreeWithin radius coordinate.2 b emptyConfig := fun q near => boundB q (by omega)
    have same : agreeWithin radius coordinate.2 (configOr a b) a := by
      intro q near
      simp [configOr,dead q near,emptyConfig]
    rw [locality _ _ _ same,← locality _ _ _ dead,Bool.xor_comm]
  · have dead : agreeWithin radius coordinate.2 a emptyConfig := fun q near => boundA q (by omega)
    have same : agreeWithin radius coordinate.2 (configOr a b) b := by
      intro q near
      simp [configOr,dead q near,emptyConfig]
    rw [locality _ _ _ same,← locality _ _ _ dead]

/-- Two independently toggled sites yield a zero mixed difference whenever
    no feature window can see both, even in a shared background. -/
theorem localEncoding_two_toggles {Channel : Type u} {radius : Nat}
    {encode : Config → (Channel × Point → Bool)} (locality : UniformLocalEncoding radius encode)
    (input : Bool → Bool → Config) (first second : Point)
    (one : ∀ b q, q ≠ first → input false b q = input true b q)
    (two : ∀ b q, q ≠ second → input b false q = input b true q)
    (apart : ∀ p, ¬ (within radius p first ∧ within radius p second)) :
    fieldXor (encode (input false false)) (encode (input true true)) =
      fieldXor (encode (input true false)) (encode (input false true)) := by
  funext coordinate
  unfold fieldXor
  by_cases seesFirst : within radius coordinate.2 first
  · have seesSecond : ¬ within radius coordinate.2 second :=
      fun near => apart coordinate.2 ⟨seesFirst,near⟩
    have same (flag : Bool) : encode (input flag false) coordinate = encode (input flag true) coordinate := by
      apply locality
      intro site near
      exact two flag site (fun equal => seesSecond (equal ▸ near))
    rw [← same true,← same false,Bool.xor_comm]
  · have same (flag : Bool) : encode (input false flag) coordinate = encode (input true flag) coordinate := by
      apply locality
      intro site near
      exact one flag site (fun equal => seesFirst (equal ▸ near))
    rw [same false,← same true]

/-- In a fixed-radius lift with affine evolution and readout, two inputs
    separated beyond that radius can never produce a mixed parity term. -/
theorem localLinearLifting_separated {Channel : Type u} {r : Rule} {radius : Nat}
    (encode : Config → (Channel × Point → Bool))
    (advance : (Channel × Point → Bool) → (Channel × Point → Bool))
    (read : (Channel × Point → Bool) → Config)
    (locality : UniformLocalEncoding radius encode)
    (advanceParity : PreservesPairXor advance) (readParity : PreservesPairXor read)
    (intertwines : ∀ input, encode (step r input) = advance (encode input))
    (reads : ∀ input, read (encode input) = input)
    {a b : Config} {left right : Int} (gap : left+2*(radius : Int) < right)
    (boundA : ∀ p, left < p.1 → a p = false)
    (boundB : ∀ p, p.1 < right → b p = false) (time : Nat) :
    fieldXor (evolve r time emptyConfig) (evolve r time (configOr a b)) =
      fieldXor (evolve r time a) (evolve r time b) := by
  have invariant (t : Nat) :
      fieldXor (encode (evolve r t emptyConfig)) (encode (evolve r t (configOr a b))) =
        fieldXor (encode (evolve r t a)) (encode (evolve r t b)) := by
    induction t with
    | zero => exact localEncoding_separated locality gap boundA boundB
    | succ t previous =>
      simpa only [evolve,intertwines] using advanceParity _ _ _ _ previous
  simpa only [reads] using readParity _ _ _ _ (invariant time)

end CVLab

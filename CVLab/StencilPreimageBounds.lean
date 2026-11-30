import CVLab.StencilPreimageExamples
import CVLab.PlanarCutLowerBounds
import CVLab.OddSupportLinearLower

namespace CVLab.StencilCompletion

def timedCode (high : Bool) (time : Nat) (center : Point) (seed : Config) : Mask :=
  representative high (readMask center (evolve (rule high) time seed))

private theorem rule_supported (high : Bool) : rule high = life ∨ rule high = highLife := by
  cases high
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem update_representative (high : Bool) (raw : Mask) :
    update high (representative high raw) = update high raw := by
  simpa only [join_zero] using representative_sound high raw 0

theorem timedCode_step (high : Bool) (time : Nat) (center : Point) (seed : Config) :
    update high (timedCode high time center seed) = evolve (rule high) (time+1) seed center := by
  rw [timedCode,update_representative,update_readMask]
  rfl

def ExactCodeProjection (high : Bool) (time : Nat) (center : Point) (reads : Point → Prop) : Prop :=
  ∀ a b : Config, (∀ site, reads site → a site = b site) →
    timedCode high time center a = timedCode high time center b

/-- Retaining the full backwards square suffices for the entire label. -/
theorem timedCode_square (high : Bool) (time : Nat) (center : Point) :
    ExactCodeProjection high time center (within (time+1) center) := by
  intro a b same
  exact congrArg (representative high) (timed_mask_congr (rule high) time center a b same)

/-- Live output at the next time is itself a function of the label.
    Every point on its leading perimeter is therefore essential for
    a coordinate projection that preserves all labels. -/
theorem timedCode_perimeter (high : Bool) (time : Nat) (center site : Point) (kept : Point → Prop)
    (exactCut : ExactCodeProjection high time center kept) (near : within (time+1) center site)
    (edge : site.1 = center.1+(time+1 : Nat) ∨ site.1 = center.1-(time+1 : Nat) ∨
      site.2 = center.2+(time+1 : Nat) ∨ site.2 = center.2-(time+1 : Nat)) :
    kept site := by
  apply Classical.byContradiction
  intro missing
  obtain ⟨a,b,same,live,dead⟩ := planar_perimeter_essential (rule high) (rule_supported high) (time+1) center site near edge
  have label := exactCut a b (fun p read => same p (fun eq => missing (eq ▸ read)))
  have result := congrArg (update high) label
  rw [timedCode_step,timedCode_step,live,dead] at result
  cases result

theorem timedCode_initial_cells_lower (high : Bool) (time : Nat) (center : Point) (reads : List Point)
    (exactCut : ExactCodeProjection high time center (· ∈ reads)) :
    8*(time+1) ≤ reads.length := by
  have sufficient : SufficientCut (rule high) [(time+1,center)] (· ∈ reads) := by
    intro a b agree target listed
    rw [List.mem_singleton.mp listed]
    simpa only [timedCode_step] using congrArg (update high) (exactCut a b agree)
  simpa only [Nat.succ_ne_zero,if_false] using
    planar_singleCut_size_lower (rule high) (rule_supported high) (time+1) center reads sufficient

/-- The same lower bound controls the maximum interaction degree of any
    Boolean family containing the readout through a time-varying stencil. -/
theorem timedCode_degree_lower (high : Bool) (time : Nat) (center : Point) (degree : Nat)
    (small : degree < 2*(time+1)+1) :
    ¬ SlotDegree (Index := Point) degree (fun seed => update high (timedCode high time center seed)) := by
  simpa only [timedCode_step] using
    planar_evolve_degree_lower (rule high) (rule_supported high) (time+1) degree center small

def squareSeed (bits : BitVec 25) : Config := fun p =>
  if within 2 (0,0) p then bits.getLsbD ((p.2+2).toNat*5+(p.1+2).toNat) else false

def acceptsSquare (high : Bool) (code : Mask) (bits : BitVec 25) : Bool :=
  timedCode high 1 (0,0) (squareSeed bits) == code

/-- An odd acceptance count for one fixed label suffices for a 25-bit
    lower bound even when the encoder may mix arbitrary input coordinates. -/
theorem square_affine_lower_of_odd (high : Bool) (code : Mask) (width : Nat)
    (odd : (acceptingInputs (acceptsSquare high code)).length % 2 = 1)
    (encode : BitVec 25 → BitVec width)
    (affine : ∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0)
    (decode : BitVec width → Bool)
    (valid : ∀ bits, decode (encode bits) = acceptsSquare high code bits) : 25 ≤ width :=
  odd_support_affine_readout_lower _ odd encode affine decode valid

end CVLab.StencilCompletion

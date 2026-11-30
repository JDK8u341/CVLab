import CVLab.LocalLinearLifting
import CVLab.Examples
import CVLab.QuadrantExamples
import CVLab.SlotInteraction

namespace CVLab

private theorem neighborCount_finitePattern_le (cells : List Point) (p : Point) :
    neighborCount (finitePattern cells) p ≤ cells.length := by
  let active := moore.filter fun d => finitePattern cells (add p d)
  change active.length ≤ _
  rw [← List.length_map (f := add p)]
  apply nodup_length_of_subset
  · apply List.pairwise_map.mpr
    apply (List.Pairwise.filter _ (by decide : moore.Nodup)).imp
    intro a b different same
    apply different
    apply Prod.ext
    · have first := congrArg Prod.fst same
      simp only [add] at first
      omega
    · have second := congrArg Prod.snd same
      simp only [add] at second
      omega
  · intro q listed
    obtain ⟨d,live,rfl⟩ := List.mem_map.mp listed
    exact List.contains_iff_mem.mp (List.mem_filter.mp live).2

private theorem highLife_step_small (cells : List Point) (small : cells.length < 6) :
    step highLife (finitePattern cells) = step life (finitePattern cells) := by
  funext p
  have fewer := neighborCount_finitePattern_le cells p
  have unequal : neighborCount (finitePattern cells) p ≠ 6 := by omega
  simp [step,highLife,unequal]

private theorem supported_quiet {rule : Rule} (supported : rule = life ∨ rule = highLife) :
    rule false 0 = false := by
  rcases supported with rfl | rfl <;> decide

private theorem shared_glider_steps {rule : Rule} (supported : rule = life ∨ rule = highLife) :
    step rule (finitePattern glider0) = finitePattern glider1 ∧
    step rule (finitePattern glider1) = finitePattern glider2 ∧
    step rule (finitePattern glider2) = finitePattern glider3 ∧
    step rule (finitePattern glider3) = shift (1,1) (finitePattern glider0) := by
  have last := gliderStep3.trans (translate_finitePattern glider0 (1,1))
  rcases supported with rfl | rfl
  · exact ⟨gliderStep0,gliderStep1,gliderStep2,last⟩
  · exact ⟨(highLife_step_small _ (by decide)).trans gliderStep0,
      (highLife_step_small _ (by decide)).trans gliderStep1,
      (highLife_step_small _ (by decide)).trans gliderStep2,
      (highLife_step_small _ (by decide)).trans last⟩

private def approachGlider (distance : Nat) (cells : List Point) : Config :=
  shift (-(distance : Int),-(distance : Int)) (finitePattern cells)

private def approachBlock : Config := shift (5,2) unitBlock

private theorem approachGlider_dead_right (distance : Nat) {cells : List Point} {limit : Int}
    (bounded : cells.all (fun p => decide (p.1 ≤ limit)) = true) (p : Point)
    (after : limit-(distance : Int) < p.1) : approachGlider distance cells p = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  have inside : sub p (-(distance : Int),-(distance : Int)) ∈ cells := List.contains_iff_mem.mp live
  have edge := of_decide_eq_true (List.all_eq_true.mp bounded _ inside)
  simp only [sub] at edge
  omega

private theorem approachBlock_dead_left (p : Point) (before : p.1 < 5) : approachBlock p = false := by
  change finitePattern [(0,0),(1,0),(0,1),(1,1)] (sub p (5,2)) = false
  apply finitePattern_dead_outside (origin := (0,0)) (w := 2) (h := 2) (by decide)
  intro inside
  simp only [sub] at inside
  omega

private theorem approachBlock_fixed {rule : Rule} (supported : rule = life ∨ rule = highLife) :
    step rule approachBlock = approachBlock := by
  unfold approachBlock
  rw [step_shift]
  rcases supported with rfl | rfl
  · rw [unitBlock_step_life]
  · rw [unitBlock_step_highLife]

private theorem approachGlider_step {rule : Rule} (distance : Nat) {source next : List Point}
    (moves : step rule (finitePattern source) = finitePattern next) :
    step rule (approachGlider distance source) = approachGlider distance next := by
  simp only [approachGlider,step_shift,moves]

private theorem approachGlider_last {rule : Rule} (distance : Nat)
    (moves : step rule (finitePattern glider3) = shift (1,1) (finitePattern glider0)) :
    step rule (approachGlider (distance+1) glider3) = approachGlider distance glider0 := by
  simp only [approachGlider,step_shift,moves,← shift_add]
  have same : add (-((distance+1 : Nat) : Int),-((distance+1 : Nat) : Int)) (1,1) =
      (-(distance : Int),-(distance : Int)) := by
    apply Prod.ext <;> simp [add] <;> omega
  rw [same]

private theorem approach_separated_step {rule : Rule} (supported : rule = life ∨ rule = highLife)
    (distance : Nat) {cells : List Point} (limit : Int)
    (bounded : cells.all (fun p => decide (p.1 ≤ limit)) = true)
    (gap : limit-(distance : Int)+2 < 5) :
    step rule (configOr (approachGlider distance cells) approachBlock) =
      configOr (step rule (approachGlider distance cells)) approachBlock := by
  rw [step_configOr_separated (supported_quiet supported) gap
    (approachGlider_dead_right distance bounded) approachBlock_dead_left,approachBlock_fixed supported]

private theorem approach_cycle {rule : Rule} (supported : rule = life ∨ rule = highLife)
    (distance : Nat) :
    evolve rule 4 (configOr (approachGlider (distance+1) glider0) approachBlock) =
      configOr (approachGlider distance glider0) approachBlock := by
  obtain ⟨s0,s1,s2,s3⟩ := shared_glider_steps supported
  have separated (cells : List Point) (bounded : cells.all (fun p => decide (p.1 ≤ 3)) = true) :=
    approach_separated_step supported (distance+1) 3 (cells := cells) bounded (by omega)
  simp only [evolve,separated glider0 (by decide),approachGlider_step _ s0,
    separated glider1 (by decide),approachGlider_step _ s1,
    separated glider2 (by decide),approachGlider_step _ s2,
    separated glider3 (by decide),approachGlider_last _ s3]

private theorem approach_cycle_alone {rule : Rule} (supported : rule = life ∨ rule = highLife)
    (distance : Nat) :
    evolve rule 4 (approachGlider (distance+1) glider0) = approachGlider distance glider0 := by
  obtain ⟨s0,s1,s2,s3⟩ := shared_glider_steps supported
  simp only [evolve,approachGlider_step _ s0,approachGlider_step _ s1,approachGlider_step _ s2,
    approachGlider_last _ s3]

private theorem evolve_countdown (rule : Rule) (period : Nat) (pattern : Nat → Config)
    (cycle : ∀ n, evolve rule period (pattern (n+1)) = pattern n) (distance : Nat) :
    evolve rule (period*distance) (pattern distance) = pattern 0 := by
  induction distance with
  | zero => simp [evolve]
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,evolve_add,cycle,ih]

private theorem evolve_fixed (rule : Rule) (pattern : Config)
    (fixed : step rule pattern = pattern) (time : Nat) : evolve rule time pattern = pattern := by
  induction time with
  | zero => rfl
  | succ t previous => simp only [evolve,previous,fixed]

private theorem approach_first_three {rule : Rule} (supported : rule = life ∨ rule = highLife) :
    evolve rule 3 (configOr (approachGlider 0 glider0) approachBlock) =
      configOr (approachGlider 0 glider3) approachBlock := by
  obtain ⟨s0,s1,s2,_⟩ := shared_glider_steps supported
  have separated (cells : List Point) (bounded : cells.all (fun p => decide (p.1 ≤ 2)) = true) :=
    approach_separated_step supported 0 2 (cells := cells) bounded (by decide)
  simp only [evolve,separated glider0 (by decide),approachGlider_step _ s0,
    separated glider1 (by decide),approachGlider_step _ s1,separated glider2 (by decide),approachGlider_step _ s2]

set_option maxRecDepth 20000 in
private theorem approach_contact {rule : Rule} (supported : rule = life ∨ rule = highLife) :
    step rule (configOr (approachGlider 0 glider3) approachBlock) (4,2) = true ∧
    step rule (approachGlider 0 glider3) (4,2) = false ∧ approachBlock (4,2) = false := by
  rcases supported with rfl | rfl <;> decide +kernel

/-- Four inputs consisting of the empty plane, a glider, a block, and their
    overlay expose a mixed interaction after an arbitrarily long delay. -/
theorem plane_glider_block_delayed_interaction {rule : Rule}
    (supported : rule = life ∨ rule = highLife) (distance : Nat) :
    ∃ glider block : Config,
    (∀ p, 2-(distance : Int) < p.1 → glider p = false) ∧
    (∀ p, p.1 < 5 → block p = false) ∧
    (evolve rule (4*distance+4) emptyConfig (4,2) = false) ∧
    (evolve rule (4*distance+4) glider (4,2) = false) ∧
    (evolve rule (4*distance+4) block (4,2) = false) ∧
    (evolve rule (4*distance+4) (configOr glider block) (4,2) = true) := by
  refine ⟨approachGlider distance glider0,approachBlock,approachGlider_dead_right distance (by decide),approachBlock_dead_left,?_,?_,?_,?_⟩
  · rw [evolve_fixed rule emptyConfig (step_empty rule (supported_quiet supported))]
    rfl
  · obtain ⟨s0,s1,s2,_⟩ := shared_glider_steps supported
    rw [evolve_add,evolve_countdown rule 4 (fun n => approachGlider n glider0) (approach_cycle_alone supported)]
    simpa only [evolve,approachGlider_step _ s0,approachGlider_step _ s1,approachGlider_step _ s2]
      using (approach_contact supported).2.1
  · rw [evolve_fixed rule approachBlock (approachBlock_fixed supported)]
    exact (approach_contact supported).2.2
  · rw [evolve_add,evolve_countdown rule 4 (fun n => configOr (approachGlider n glider0) approachBlock)
      (approach_cycle supported)]
    change step rule (evolve rule 3 (configOr (approachGlider 0 glider0) approachBlock)) (4,2) = true
    rw [approach_first_three supported]
    exact (approach_contact supported).1

/-- Even one future time can force an encoding radius to grow. An affine
    readout of the initial local features cannot recover the indicated layer. -/
theorem plane_no_localAffine_readout {Channel : Type u} {rule : Rule}
    (supported : rule = life ∨ rule = highLife) (radius distance : Nat)
    (gap : 2*radius < distance+3)
    (encode : Config → (Channel × Point → Bool)) (observe : (Channel × Point → Bool) → Config)
    (locality : UniformLocalEncoding radius encode) (affineRead : PreservesPairXor observe)
    (reads : ∀ input, observe (encode input) = evolve rule (4*distance+4) input) : False := by
  obtain ⟨glider,obstacle,left,right,empty,alone,block,together⟩ :=
    plane_glider_block_delayed_interaction supported distance
  have separated := localEncoding_separated locality (a := glider) (b := obstacle)
    (left := 2-(distance : Int)) (right := 5) (by omega) left right
  have same := affineRead _ _ _ _ separated
  have atContact := congrFun same (4,2)
  simp only [fieldXor,reads,empty,alone,block,together] at atContact
  contradiction

/-- No exact planar Life or HighLife lift can have a uniform finite encoder
    radius and affine GF(2) evolution and cell readout. The channel type and
    the spatial dependence of the evolution and readout are unrestricted. -/
theorem plane_no_uniformLocal_affineLift {Channel : Type u} {rule : Rule}
    (supported : rule = life ∨ rule = highLife) (radius : Nat)
    (encode : Config → (Channel × Point → Bool))
    (advance : (Channel × Point → Bool) → (Channel × Point → Bool))
    (read : (Channel × Point → Bool) → Config)
    (locality : UniformLocalEncoding radius encode)
    (advanceParity : PreservesPairXor advance) (readParity : PreservesPairXor read)
    (intertwines : ∀ input, encode (step rule input) = advance (encode input))
    (reads : ∀ input, read (encode input) = input) : False := by
  obtain ⟨glider,obstacle,left,right,empty,alone,block,together⟩ := plane_glider_block_delayed_interaction supported (2*radius)
  have same := localLinearLifting_separated encode advance read locality advanceParity readParity
    intertwines reads (a := glider) (b := obstacle) (by omega)
    left right (4*(2*radius)+4)
  have atContact := congrFun same (4,2)
  simp only [fieldXor,empty,alone,block,together] at atContact
  contradiction

end CVLab

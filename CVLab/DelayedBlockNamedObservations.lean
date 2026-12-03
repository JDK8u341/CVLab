import CVLab.DelayedBlockNamedPrograms
import CVLab.NamedTreeRestrictions

namespace CVLab.DelayedBlocks.Dense.Named

open IndexedStrips

structure Observation where
  time : Nat
  site : Point
  value : Bool
  deriving Repr

private def Mask.ofTest (permits : Glyph → Bool) : Mask :=
  ⟨permits Glyph.blank,permits Named.low,permits Named.up,permits Named.both⟩

private theorem Mask.ofTest_exact (permits : Glyph → Bool) (g : Glyph) :
    (Mask.ofTest permits).allows g = permits g := by
  rcases g with ⟨a,b⟩
  cases a <;> cases b <;> rfl

/-- A point affects one name. A point with no name either already agrees
    with the requested bit or makes construction fail immediately. -/
private abbrev Effect (n : Nat) := Sum Bool (Fin n × Mask)

private def Effect.Holds (pick : Fin n → Glyph) : Effect n → Prop
  | .inl accepted => accepted = true
  | .inr request => request.2.allows (pick request.1) = true

private def Observation.effect {high : Bool} (obs : Observation) (atlas : Atlas high)
    (problem : Problem n) : Effect n :=
  let localFrame := atlas.atTime obs.time
  let selected := Tight2.select (dx high) (dy high) localFrame.left (bottomAt high obs.time) obs.site
  let site := sub obs.site (Tight2.translation (dx high) (dy high) selected)
  let check := fun g => localFrame.read g site == obs.value
  match problem.placements.get none selected with
  | none => .inl (check Glyph.blank)
  | some name => .inr (name,Mask.ofTest check)

def Problem.Observes (problem : Problem n) (high : Bool) (pick : Fin n → Glyph)
    (requests : List Observation) : Prop :=
  ∀ obs ∈ requests, forecast high (problem.glyphs pick) obs.time obs.site = obs.value

private theorem Observation.effect_exact {high : Bool} (obs : Observation) (atlas : Atlas high)
    (problem : Problem n) (pick : Fin n → Glyph) :
    (obs.effect atlas problem).Holds pick ↔ forecast high (problem.glyphs pick) obs.time obs.site = obs.value := by
  let localFrame := atlas.atTime obs.time
  let selected := Tight2.select (dx high) (dy high) localFrame.left (bottomAt high obs.time) obs.site
  let site := sub obs.site (Tight2.translation (dx high) (dy high) selected)
  let target := fun g => localFrame.read g site == obs.value
  change (match problem.placements.get none selected with
    | none => Sum.inl (target Glyph.blank)
    | some name => Sum.inr (name,Mask.ofTest target) : Effect n).Holds pick ↔
    frame high obs.time (problem.glyphs pick selected) site = obs.value
  have semantic : localFrame.read (problem.glyphs pick selected) site =
      frame high obs.time (problem.glyphs pick selected) site :=
    congrFun (atlas.atTime_read obs.time (problem.glyphs pick selected)) site
  rw [← semantic]
  change _ ↔ localFrame.read (Placement.render pick (problem.placements.get none selected)) site = obs.value
  cases stored : problem.placements.get none selected <;>
    simp [Effect.Holds,Mask.ofTest_exact,Placement.render,target,beq_iff_eq]

private def collect : List (Effect n) → Option (List (Fin n × Mask))
  | [] => some []
  | .inl true :: rest => collect rest
  | .inl false :: _ => none
  | .inr request :: rest => (collect rest).map (request :: ·)

private def permits (pick : Fin n → Glyph) (requests : List (Fin n × Mask)) : Prop :=
  ∀ request ∈ requests, request.2.allows (pick request.1) = true

private theorem collect_exact (effects : List (Effect n)) (pick : Fin n → Glyph) :
    (∃ pins, collect effects = some pins ∧ permits pick pins) ↔
      ∀ effect ∈ effects, effect.Holds pick := by
  induction effects with
  | nil => simp [collect,permits]
  | cons item rest prior =>
    cases item with
    | inl checked =>
      cases checked
      · simp [collect,Effect.Holds]
      · simpa [collect,Effect.Holds] using prior
    | inr request =>
      constructor
      · rintro ⟨pins,good,rules⟩ effect belongs
        change (collect rest).map (request :: ·) = some pins at good
        cases done : collect rest with
        | none => simp [done] at good
        | some tail =>
          have same : request :: tail = pins := by simpa [done] using good
          subst pins
          rcases List.mem_cons.mp belongs with rfl|listed
          · exact rules request List.mem_cons_self
          · exact (prior.mp ⟨tail,done,fun r member => rules r (List.mem_cons_of_mem _ member)⟩) effect listed
      · intro all
        obtain ⟨pins,found,safe⟩ := prior.mpr (fun e seen => all e (List.mem_cons_of_mem _ seen))
        refine ⟨request::pins,by simp [collect,found],?_⟩
        intro r member
        rcases List.mem_cons.mp member with rfl|later
        · exact all (.inr r) List.mem_cons_self
        · exact safe r later

private def Problem.effects (problem : Problem n) (atlas : Atlas high) (requests : List Observation) :
    List (Effect n) := requests.map fun obs => obs.effect atlas problem

private theorem effects_exact (problem : Problem n) (atlas : Atlas high) (requests : List Observation)
    (pick : Fin n → Glyph) :
    (∃ pins, collect (problem.effects atlas requests) = some pins ∧ permits pick pins) ↔
      problem.Observes high pick requests := by
  rw [collect_exact]
  constructor
  · intro all obs listed
    apply (obs.effect_exact atlas problem pick).mp
    exact all _ (List.mem_map_of_mem listed)
  · intro all effect listed
    obtain ⟨obs,member,rfl⟩ := List.mem_map.mp listed
    exact (obs.effect_exact atlas problem pick).mpr (all obs member)

/-- Intersect all reads of one logical name before solving or counting.
    A failed read of an unoccupied slot rejects the request list. -/
def Problem.observationMasks (problem : Problem n) (atlas : Atlas high) (requests : List Observation) :
    Option (Vector Mask n) :=
  (collect (problem.effects atlas requests)).map mergePins

theorem Problem.observationMasks_exact (problem : Problem n) (atlas : Atlas high) (requests : List Observation)
    (pick : Fin n → Glyph) :
    (match problem.observationMasks atlas requests with
      | none => False
      | some masks => ∀ i, (masks.get i).allows (pick i) = true) ↔ problem.Observes high pick requests := by
  rw [← effects_exact problem atlas requests pick]
  unfold observationMasks
  cases selected : collect (problem.effects atlas requests) with
  | none => simp [selected]
  | some pins => simpa [selected,permits] using mergePins_exact pins pick

private def pushMask (masks : Option (Vector Mask n)) (effect : Effect n) : Option (Vector Mask n) :=
  match masks,effect with
  | none,_ => none
  | some _,.inl false => none
  | some masks,.inl true => some masks
  | some masks,.inr (i,mask) =>
    some (masks.set i.val ((masks.get i).meet mask) i.isLt)

private theorem collect_append (before after : List (Effect n)) :
    collect (before ++ after) = (do
      let head ← collect before
      let tail ← collect after
      pure (head ++ tail)) := by
  induction before with
  | nil =>
    cases h : collect after <;> simp [collect,h]
  | cons effect rest prior =>
    rcases effect with valid|query
    · cases valid
      · rfl
      · exact prior
    · simp only [List.cons_append,collect,prior]
      cases collect rest <;> cases collect after <;> rfl

/-- Append one physical read to already compiled masks. -/
def Problem.pushObservation (problem : Problem n) (atlas : Atlas high) (masks : Option (Vector Mask n))
    (new : Observation) : Option (Vector Mask n) :=
  pushMask masks (new.effect atlas problem)

/-- Recognize reads of a particular logical name, including its repeated physical placements. -/
def Observation.maskAt (obs : Observation) (atlas : Atlas high) (problem : Problem n) (name : Fin n) :
    Option Mask :=
  match obs.effect atlas problem with
  | .inr (i,mask) => if i = name then some mask else none
  | .inl _ => none

theorem Observation.push_at (obs : Observation) (atlas : Atlas high) (problem : Problem n)
    (base : Vector Mask n) (name : Fin n) (mask : Mask) (hit : obs.maskAt atlas problem name = some mask) :
    problem.pushObservation atlas (some base) obs =
      some (base.set name.val ((base.get name).meet mask) name.isLt) := by
  unfold maskAt at hit
  cases resolved : obs.effect atlas problem with
  | inl ok => simp [resolved] at hit
  | inr request =>
    rcases request with ⟨i,value⟩
    by_cases same : i = name
    · subst i
      have eq : value = mask := by simpa [resolved] using hit
      subst value
      simp [Problem.pushObservation,pushMask,resolved]
    · simp [resolved,same] at hit

theorem Problem.observationMasks_push (problem : Problem n) (atlas : Atlas high) (prior : List Observation)
    (new : Observation) :
    problem.observationMasks atlas (prior ++ [new]) =
      problem.pushObservation atlas (problem.observationMasks atlas prior) new := by
  unfold Problem.pushObservation
  unfold Problem.observationMasks Problem.effects
  rw [List.map_append,collect_append]
  cases accepted : collect (List.map (fun obs => obs.effect atlas problem) prior)
  · simp [pushMask]
  · cases resolved : new.effect atlas problem with
    | inl valid =>
      cases valid <;> simp [resolved,collect,pushMask]
    | inr request =>
      obtain ⟨i,mask⟩ := request
      simp [resolved,collect,pushMask,mergePins,List.foldl_append]
      rfl

def Program.Matches {problem : Problem n} {high : Bool} (program : Program problem high)
    (requests : List Observation) : Prop :=
  ∀ obs ∈ requests, evolve (rule high) obs.time program.decode obs.site = obs.value

theorem Program.matches_iff {problem : Problem n} {high : Bool} (program : Program problem high)
    (requests : List Observation) :
    program.Matches requests ↔ problem.Observes high program.values.get requests := by
  constructor <;> intro holds obs listed
  · exact (congrFun (evolve_forecast high program.glyphs program.legal obs.time) obs.site).symm.trans
      (holds obs listed)
  · exact (congrFun (evolve_forecast high program.glyphs program.legal obs.time) obs.site).trans
      (holds obs listed)

structure ObservedProgram (problem : Problem n) (high : Bool) (requests : List Observation) where
  program : Program problem high
  correct : ∀ obs ∈ requests, evolve (rule high) obs.time program.decode obs.site = obs.value

private def Problem.withPins (problem : Problem n) (extra : List (Fin n × Mask)) : Problem n :=
  ⟨problem.placements,problem.pins ++ extra⟩

def Problem.solveObserved (problem : Problem n) (atlas : Atlas high) (requests : List Observation) :
    Option (ObservedProgram problem high requests) :=
  match ready : collect (problem.effects atlas requests) with
  | none => none
  | some pins =>
    ((problem.withPins pins).solve high).map fun found =>
      let program : Program problem high := ⟨found.values,
        fun request listed => found.pins request (List.mem_append_left _ listed),found.legal⟩
      have observed : problem.Observes high program.values.get requests := (effects_exact problem atlas requests program.values.get).mp
        ⟨pins,ready,fun request listed => found.pins request (List.mem_append_right _ listed)⟩
      ⟨program,fun obs listed => (congrFun (evolve_forecast high program.glyphs program.legal obs.time) obs.site).trans
        (observed obs listed)⟩

/-- Construction is complete for all finite lists of physical reads
    in the declared all-time factorized class, with one shared assignment. -/
theorem Problem.solveObserved_exact (problem : Problem n) (atlas : Atlas high) (requests : List Observation) :
    (∃ found, problem.solveObserved atlas requests = some found) ↔
      ∃ pick, problem.PinsHold pick ∧ Legal high (problem.glyphs pick) ∧ problem.Observes high pick requests := by
  constructor
  · rintro ⟨found,_⟩
    refine ⟨found.program.values.get,found.program.pins,found.program.legal,?_⟩
    intro obs listed
    have actual := found.correct obs listed
    rw [Program.decode,evolve_forecast high found.program.glyphs found.program.legal] at actual
    exact actual
  · rintro ⟨pick,pinned,legal,reads⟩
    obtain ⟨extra,accepted,safe⟩ := (effects_exact problem atlas requests pick).mpr reads
    have all : (problem.withPins extra).PinsHold pick := by
      intro request listed
      rcases List.mem_append.mp listed with old|new
      · exact pinned request old
      · exact safe request new
    obtain ⟨found,solved⟩ := ((problem.withPins extra).solve_exact high).mpr
      ⟨pick,all,evolve_forecast high _ legal⟩
    unfold Problem.solveObserved
    split
    · rename_i unavailable
      rw [accepted] at unavailable
      contradiction
    · rename_i pins ready
      have same : extra = pins := Option.some.inj (accepted.symm.trans ready)
      subst pins
      rw [solved]
      exact ⟨_,rfl⟩

open NamedTreeCounts (Counted)

def AllAllowed (masks : Vector Mask n) (pick : Fin n → Glyph) : Prop :=
  ∀ i, (masks.get i).allows (pick i) = true

theorem rejectedMasks {W : Type} {problem : Problem n} {high : Bool}
    (physical : W → Program problem high) (atlas : Atlas high) (requests : List Observation)
    (compiled : problem.observationMasks atlas requests = none) :
    {w : W // (physical w).Matches requests} → False := by
  intro w
  have data := ((physical w.val).matches_iff requests).mp w.property
  have invalid := (problem.observationMasks_exact atlas requests _).mpr data
  rw [compiled] at invalid
  exact invalid

theorem compiledMasks {W : Type} {problem : Problem n} {high : Bool}
    (physical : W → Program problem high) (atlas : Atlas high) (requests : List Observation)
    {masks : Vector Mask n} (compiled : problem.observationMasks atlas requests = some masks) (w : W) :
    AllAllowed masks (physical w).values.get ↔ (physical w).Matches requests := by
  have accepted := problem.observationMasks_exact atlas requests (physical w).values.get
  rw [compiled] at accepted
  exact accepted.trans ((physical w).matches_iff requests).symm

def withObservations {W : Type} {problem : Problem n} {high : Bool}
    (physical : W → Program problem high) (atlas : Atlas high) (requests : List Observation)
    (certify : (masks : Vector Mask n) → Counted {w : W // AllAllowed masks (physical w).values.get}) :
    Counted {w : W // (physical w).Matches requests} :=
  match compiled : problem.observationMasks atlas requests with
  | none => Counted.empty (rejectedMasks physical atlas requests compiled)
  | some masks =>
    (certify masks).transportWhere id id (fun _ => rfl) (fun _ => rfl)
      (compiledMasks physical atlas requests compiled)

end CVLab.DelayedBlocks.Dense.Named

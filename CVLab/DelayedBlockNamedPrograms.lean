import CVLab.DelayedBlockNamedGraph
import CVLab.DelayedBlockDensePrograms

namespace CVLab.DelayedBlocks.Dense.Named

open IndexedStrips
open IndexedStrips.Tight2 (Block)

namespace Placement

def positions (matrix : Matrix α) : List Block :=
  (List.finRange matrix.rows).flatMap fun j =>
    (List.finRange matrix.cols).map fun i => ((j.val : Int),(i.val : Int))

theorem mem_positions (matrix : Matrix α) (b : Block) : b ∈ positions matrix ↔ matrix.Inside b := by
  constructor
  · intro present
    obtain ⟨j,_,line⟩ := List.mem_flatMap.mp present
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp line
    have row := j.isLt
    have col := i.isLt
    change 0 ≤ (j.val : Int) ∧ (j.val : Int) < (matrix.rows : Int) ∧
      0 ≤ (i.val : Int) ∧ (i.val : Int) < (matrix.cols : Int)
    omega
  · rintro ⟨loJ,hiJ,loI,hiI⟩
    let j : Fin matrix.rows := ⟨b.1.toNat,by omega⟩
    let i : Fin matrix.cols := ⟨b.2.toNat,by omega⟩
    have coords : ((j.val : Int),(i.val : Int)) = b := Prod.ext (by dsimp [j]; omega) (by dsimp [i]; omega)
    exact List.mem_flatMap.mpr ⟨j,mem_finRange j,List.mem_map.mpr ⟨i,mem_finRange i,coords⟩⟩

private def atEdge (matrix : Matrix (Option (Fin n))) (next : Block → Block) (b : Block) :
    Option (Fin n × Fin n) := do
  let a ← matrix.get none b
  let c ← matrix.get none (next b)
  pure (a,c)

def edges (matrix : Matrix (Option (Fin n))) (next : Block → Block) : List (Fin n × Fin n) :=
  (positions matrix).filterMap (atEdge matrix next)

private theorem atEdge_exact (matrix : Matrix (Option (Fin n))) (next : Block → Block) (b : Block)
    (edge : Fin n × Fin n) :
    atEdge matrix next b = some edge ↔ matrix.get none b = some edge.1 ∧
      matrix.get none (next b) = some edge.2 := by
  rcases edge with ⟨a,c⟩
  cases x : matrix.get none b <;> cases y : matrix.get none (next b) <;>
    simp [atEdge,x,y,Option.bind]

theorem mem_edges (matrix : Matrix (Option (Fin n))) (next : Block → Block) (edge : Fin n × Fin n) :
    edge ∈ edges matrix next ↔ ∃ b, matrix.get none b = some edge.1 ∧ matrix.get none (next b) = some edge.2 := by
  constructor
  · intro present
    obtain ⟨b,_,fits⟩ := List.mem_filterMap.mp present
    exact ⟨b,(atEdge_exact matrix next b edge).mp fits⟩
  · rintro ⟨b,a,c⟩
    have fits : matrix.Inside b := by
      by_cases here : matrix.Inside b
      · exact here
      · rw [matrix.get_outside none b here] at a
        contradiction
    exact List.mem_filterMap.mpr ⟨b,(mem_positions matrix b).mpr fits,
      (atEdge_exact matrix next b edge).mpr ⟨a,c⟩⟩

def render (pick : Fin n → Glyph) : Option (Fin n) → Glyph
  | none => Glyph.blank
  | some i => pick i

def glyphs (matrix : Matrix (Option (Fin n))) (pick : Fin n → Glyph) (b : Block) : Glyph :=
  render pick (matrix.get none b)

theorem edges_exact (matrix : Matrix (Option (Fin n))) (next : Block → Block)
    (relation : Glyph → Glyph → Bool) (pick : Fin n → Glyph)
    (left : ∀ a, relation Glyph.blank a = true) (right : ∀ a, relation a Glyph.blank = true) :
    (∀ edge ∈ edges matrix next, relation (pick edge.1) (pick edge.2) = true) ↔
      ∀ b, relation (glyphs matrix pick b) (glyphs matrix pick (next b)) = true := by
  constructor
  · intro checks b
    unfold glyphs
    cases a : matrix.get none b with
    | none => exact left _
    | some i =>
      cases c : matrix.get none (next b) with
      | none => exact right _
      | some j => exact checks (i,j) ((mem_edges matrix next (i,j)).mpr ⟨b,a,c⟩)
  · intro checks e listed
    obtain ⟨b,a,c⟩ := (mem_edges matrix next e).mp listed
    simpa only [glyphs,a,c,render] using checks b

end Placement

/-- Restrictions are on logical names. Multiple restrictions on one name
    are intersected, even if the name appears in distant slots. -/
structure Problem (n : Nat) where
  placements : Matrix (Option (Fin n))
  pins : List (Fin n × Mask)

private def pin (domains : Vector Mask n) (request : Fin n × Mask) : Vector Mask n :=
  domains.set request.1.val ((domains.get request.1).meet request.2) request.1.isLt

private theorem pin_exact (domains : Vector Mask n) (request : Fin n × Mask) (i : Fin n) (glyph : Glyph) :
    ((pin domains request).get i).allows glyph = true ↔
    (domains.get i).allows glyph = true ∧ (request.1 = i → request.2.allows glyph = true) := by
  by_cases here : request.1 = i
  · have found : (pin domains request).get i = (domains.get i).meet request.2 := by
      rw [← here]
      exact Vector.getElem_set_self request.1.isLt
    rw [found,Mask.meet_allows,Bool.and_eq_true_iff]
    simp [here]
  · have found : (pin domains request).get i = domains.get i :=
      Vector.getElem_set_ne request.1.isLt i.isLt (fun h => here (Fin.ext h))
    rw [found]
    simp [here]

private theorem pins_exact (domains : Vector Mask n) (requests : List (Fin n × Mask)) (i : Fin n) (glyph : Glyph) :
    ((requests.foldl pin domains).get i).allows glyph = true ↔
      (domains.get i).allows glyph = true ∧
        ∀ request ∈ requests, request.1 = i → request.2.allows glyph = true := by
  induction requests generalizing domains with
  | nil => simp
  | cons head rest prior =>
    rw [List.foldl_cons,prior,pin_exact]
    constructor
    · rintro ⟨⟨initial,atHead⟩,others⟩
      refine ⟨initial,?_⟩
      intro request present same
      rcases List.mem_cons.mp present with rfl|later
      · exact atHead same
      · exact others request later same
    · rintro ⟨initial,all⟩
      exact ⟨⟨initial,all head List.mem_cons_self⟩,fun r mem => all r (List.mem_cons_of_mem _ mem)⟩

private def east (b : Block) : Block := (b.1,b.2+1)
private def north (b : Block) : Block := (b.1+1,b.2)

def mergePins (requests : List (Fin n × Mask)) : Vector Mask n :=
  requests.foldl pin (Vector.replicate n Mask.all)

theorem mergePins_read (requests : List (Fin n × Mask)) (i : Fin n) (g : Glyph) :
    ((mergePins requests).get i).allows g = true ↔
      ∀ request ∈ requests, request.1 = i → request.2.allows g = true := by
  unfold mergePins
  rw [pins_exact,show (Vector.replicate n Mask.all).get i = Mask.all from Vector.getElem_replicate i.isLt]
  have allowed (g : Glyph) : Mask.all.allows g = true := by
    rcases g with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  simp only [allowed,true_and]

theorem mergePins_exact (requests : List (Fin n × Mask)) (pick : Fin n → Glyph) :
    (∀ i, ((mergePins requests).get i).allows (pick i) = true) ↔
      ∀ request ∈ requests, request.2.allows (pick request.1) = true := by
  constructor
  · intro all request listed
    exact (mergePins_read requests request.1 _).mp (all request.1) request listed rfl
  · intro all i
    exact (mergePins_read requests i _).mpr (fun r listed same => same ▸ all r listed)

def Problem.compile (problem : Problem n) : Graph n :=
  ⟨mergePins problem.pins,
    Placement.edges problem.placements east,Placement.edges problem.placements north⟩

def Problem.PinsHold (problem : Problem n) (pick : Fin n → Glyph) : Prop :=
  ∀ request ∈ problem.pins, request.2.allows (pick request.1) = true

def Problem.glyphs (problem : Problem n) (pick : Fin n → Glyph) : Block → Glyph :=
  Placement.glyphs problem.placements pick

private theorem blankHorizontal (high : Bool) (a : Glyph) :
    horizontal high Glyph.blank a = true ∧ horizontal high a Glyph.blank = true := by
  rcases a with ⟨l,u⟩
  cases high <;> cases l <;> cases u <;> decide

private theorem blankVertical (high : Bool) (a : Glyph) :
    vertical high Glyph.blank a = true ∧ vertical high a Glyph.blank = true := by
  rcases a with ⟨l,u⟩
  cases high <;> cases l <;> cases u <;> decide

theorem Problem.compile_exact (problem : Problem n) (high : Bool) (pick : Fin n → Glyph) :
    problem.compile.Solution high pick ↔ problem.PinsHold pick ∧ Legal high (problem.glyphs pick) := by
  have domain (i : Fin n) :
      (problem.compile.domains.get i).allows (pick i) = true ↔
      ∀ request ∈ problem.pins, request.1 = i → request.2.allows (pick i) = true := by
    exact mergePins_read problem.pins i (pick i)
  have hor := Placement.edges_exact problem.placements east (horizontal high) pick
    (fun g => (blankHorizontal high g).1) (fun g => (blankHorizontal high g).2)
  have ver := Placement.edges_exact problem.placements north (vertical high) pick
    (fun g => (blankVertical high g).1) (fun g => (blankVertical high g).2)
  constructor
  · rintro ⟨legalDomain,legalEast,legalNorth⟩
    refine ⟨fun r member => (domain r.1).mp (legalDomain r.1) r member rfl,?_⟩
    intro j i
    exact ⟨hor.mp legalEast (j,i),ver.mp legalNorth (j,i)⟩
  · rintro ⟨pinSafe,legal⟩
    exact ⟨fun i => (domain i).mpr (fun r member equal => equal ▸ pinSafe r member),
      hor.mpr (fun p => (legal p.1 p.2).1),ver.mpr (fun p => (legal p.1 p.2).2)⟩

structure Program (problem : Problem n) (high : Bool) where
  values : Vector Glyph n
  pins : problem.PinsHold values.get
  legal : Legal high (problem.glyphs values.get)

def Problem.solve (problem : Problem n) (high : Bool) : Option (Program problem high) :=
  (problem.compile.solve high).map fun found =>
    let sound := (problem.compile_exact high found.values.get).mp found.valid
    ⟨found.values,sound.1,sound.2⟩

/-- Completeness is for the specified template family and its all-time
    independent trajectories. A successful decode retains the name table. -/
theorem Problem.solve_exact (problem : Problem n) (high : Bool) :
    (∃ result, problem.solve high = some result) ↔
      ∃ pick, problem.PinsHold pick ∧
        ∀ time, evolve (rule high) time (forecast high (problem.glyphs pick) 0) =
          forecast high (problem.glyphs pick) time := by
  constructor
  · rintro ⟨result,_⟩
    exact ⟨result.values.get,result.pins,evolve_forecast high _ result.legal⟩
  · rintro ⟨pick,pinned,physical⟩
    have legal := (exact_iff_legal high (problem.glyphs pick)).mp physical
    obtain ⟨found,accepted⟩ := (problem.compile.solve_exact high).mpr
      ⟨pick,(problem.compile_exact high pick).mpr ⟨pinned,legal⟩⟩
    unfold Problem.solve
    rw [accepted]
    exact ⟨_,rfl⟩

variable {problem : Problem n} {high : Bool}

def Program.glyphs (program : Program problem high) : Block → Glyph := problem.glyphs program.values.get

def Program.decode (program : Program problem high) : Config := forecast high program.glyphs 0

def Program.readWindow (program : Program problem high) (atlas : Atlas high) (time : Nat)
    (sites : List Point) : List Bool :=
  let localFrame := atlas.atTime time
  let future := Tight2.view (dx high) (dy high) localFrame.left (bottomAt high time)
    (fun b => localFrame.read (program.glyphs b))
  sites.map future

theorem Program.readWindow_exact (program : Program problem high) (atlas : Atlas high) (time : Nat)
    (sites : List Point) :
    program.readWindow atlas time sites = sites.map (evolve (rule high) time program.decode) := by
  rw [Program.decode,evolve_forecast high program.glyphs program.legal]
  change sites.map (Tight2.view (dx high) (dy high) (leftAt high time) (bottomAt high time)
    (fun b => (atlas.atTime time).read (program.glyphs b))) = sites.map (forecast high program.glyphs time)
  unfold forecast
  congr 1
  apply congrArg (Tight2.view (dx high) (dy high) (leftAt high time) (bottomAt high time))
  funext b
  exact atlas.atTime_read time _

def Program.inlinePatch (program : Program problem high) : Patch :=
  problem.placements.map (Placement.render program.values.get)

theorem Program.inline_glyphs (program : Program problem high) : program.inlinePatch.glyphs = program.glyphs := by
  funext b
  exact problem.placements.get_map (Placement.render program.values.get) none b

def Program.inline (program : Program problem high) : Dense.Program high :=
  ⟨program.inlinePatch,by rw [inline_glyphs]; exact program.legal⟩

theorem Program.inline_decode (program : Program problem high) : program.inline.decode = program.decode := by
  change forecast high program.inlinePatch.glyphs 0 = forecast high program.glyphs 0
  rw [program.inline_glyphs]

theorem Program.seam_two (program : Program problem high) (b : Block) :
    evolve (rule high) 2 program.decode (outputSite high b) =
      ((program.glyphs b).below && (program.glyphs b).above) := by
  rw [← program.inline_decode,program.inline.seam_two]
  change ((program.inlinePatch.glyphs b).below && (program.inlinePatch.glyphs b).above) = _
  rw [program.inline_glyphs]

theorem Program.same_name (program : Program problem high) {a b : Block} {i : Fin n}
    (left : problem.placements.get none a = some i) (right : problem.placements.get none b = some i) :
    program.glyphs a = program.glyphs b := by
  simp [Program.glyphs,Problem.glyphs,Placement.glyphs,left,right,Placement.render]

theorem Program.same_name_seam_two (program : Program problem high) {a b : Block} {i : Fin n}
    (left : problem.placements.get none a = some i) (right : problem.placements.get none b = some i) :
    evolve (rule high) 2 program.decode (outputSite high a) =
      evolve (rule high) 2 program.decode (outputSite high b) := by
  rw [program.seam_two,program.seam_two,program.same_name left right]

end CVLab.DelayedBlocks.Dense.Named

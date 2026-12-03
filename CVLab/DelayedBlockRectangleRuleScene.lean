import CVLab.DelayedBlockRectangleCanonical

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

/-- Both rule tables permit every pair of glyphs consisting solely of upper templates. -/
theorem lanes_legal_rule (high : Bool) (a : Slice n) : Legal high (lanes a) := by
  have off (b : IndexedStrips.Tight2.Block) : (lanes a b).below = false := by
    unfold lanes
    split
    · unfold outputGlyph
      split <;> rfl
    · rfl
  intro j i
  simp [horizontal,vertical,off]

/-- Evaluate one phase before queries at any number of plane locations. -/
def renderRule {high : Bool} (atlas : Atlas high) (a : Slice n) (time : Nat) : Config :=
  let phase := atlas.atTime time
  IndexedStrips.Tight2.view (dx high) (dy high) phase.left (bottomAt high time)
    fun b => phase.read (lanes a b)

theorem renderRule_exact {high : Bool} (atlas : Atlas high) (a : Slice n) (time : Nat) :
    renderRule atlas a time = forecast high (lanes a) time := by
  apply congrArg (IndexedStrips.Tight2.view (dx high) (dy high) (leftAt high time) (bottomAt high time))
  funext b
  exact atlas.atTime_read time _

theorem renderRule_life (atlas : Atlas false) (a : Slice n) (time : Nat) :
    renderRule atlas a time = render atlas a time := rfl

theorem renderRule_advance {high : Bool} (atlas : Atlas high) (a : Slice n) (time steps : Nat) :
    renderRule atlas a (time+steps) = evolve (rule high) steps (renderRule atlas a time) := by
  rw [renderRule_exact,renderRule_exact,← evolve_forecast high _ (lanes_legal_rule high a) (time+steps),
    ← evolve_forecast high _ (lanes_legal_rule high a) time]
  exact evolve_add _ _ _ _

def Scene.decodeRule {high : Bool} (atlas : Atlas high) (p : Scene n) : Config :=
  renderRule atlas (p.expr.eval (Value := Value) interpret .nil) p.time

def windowRuleAxis {high : Bool} (atlas : Atlas high) (a : Slice n) (time : Nat) (sites : List Point) : List Bool :=
  let phase := atlas.atTime time
  let future := IndexedStrips.Tight2.view (dx high) (dy high) phase.left (bottomAt high time)
    (fun b => phase.read (lanes a b))
  sites.map future

theorem windowRuleAxis_exact {high : Bool} (atlas : Atlas high) (a : Slice n) (time : Nat) (sites : List Point) :
    windowRuleAxis atlas a time sites = sites.map (renderRule atlas a time) := rfl

def Scene.windowRule {high : Bool} (atlas : Atlas high) (p : Scene n) (sites : List Point) : List Bool :=
  windowRuleAxis atlas (p.expr.eval (Value := Value) interpret .nil) p.time sites

theorem Scene.windowRule_exact {high : Bool} (atlas : Atlas high) (p : Scene n) (sites : List Point) :
    p.windowRule atlas sites = sites.map (p.decodeRule atlas) := rfl

theorem Scene.decodeRule_life (atlas : Atlas false) (p : Scene n) :
    p.decodeRule atlas = p.decode atlas := rfl

theorem Scene.windowRule_life (atlas : Atlas false) (p : Scene n) (sites : List Point) :
    p.windowRule atlas sites = p.window atlas sites := rfl

theorem Scene.advance_rule {high : Bool} (atlas : Atlas high) (p : Scene n) (steps : Nat) :
    (p.advance steps).decodeRule atlas = evolve (rule high) steps (p.decodeRule atlas) :=
  renderRule_advance atlas _ p.time steps

/-- The upper template occupies (1,2) after one step and (0,2) at all other times. -/
def localMarker : Nat → Point
  | 0 => (0,2)
  | 1 => (1,2)
  | _+2 => (0,2)

private theorem upper_marker {high : Bool} (atlas : Atlas high) (time : Nat) :
    (atlas.atTime time).read up (localMarker time) = true := by
  cases time with
  | zero => rfl
  | succ t => cases t <;> rfl

/-- Place the observation point in the same block as the requested input identity. -/
def markerSite (high : Bool) (time : Nat) (i : Fin n) : Point :=
  add (localMarker time) (IndexedStrips.Tight2.translation (dx high) (dy high) (3*(i.val : Int),0))

theorem renderRule_marker {high : Bool} (atlas : Atlas high) (a : Slice n) (time : Nat) (i : Fin n) :
    renderRule atlas a time (markerSite high time i) = member a i := by
  have lit : evolve (rule high) time up.seed (localMarker time) = true := by
    rw [← atlas.atTime_read]
    exact upper_marker atlas time
  unfold renderRule markerSite
  change IndexedStrips.Tight2.view (dx high) (dy high) (leftAt high time) (bottomAt high time)
    (fun b => (atlas.atTime time).read (lanes a b))
    (add (localMarker time) (IndexedStrips.Tight2.translation (dx high) (dy high) (3*(i.val : Int),0))) = _
  rw [IndexedStrips.Tight2.view_local _ _ (bandWidth high) (bandHeight high)
    (by cases high <;> decide) (by cases high <;> decide)
    (by cases high <;> decide) (by cases high <;> decide) _ _ _ _ _
    (live_in_strip high up time _ lit) (live_in_row high up time _ lit)]
  simp only [lane_name]
  cases member a i with
  | false => rfl
  | true => exact upper_marker atlas time

theorem Scene.decodeRule_marker {high : Bool} (atlas : Atlas high) (p : Scene n) (i : Fin n) :
    p.decodeRule atlas (markerSite high p.time i) = trace p.expr i :=
  renderRule_marker atlas _ p.time i

/-- Equality of full planes at any common clock is equivalent to equality of named bits. -/
theorem renderRule_eq_iff {high : Bool} (atlas : Atlas high) (a b : Slice n) (time : Nat) :
    renderRule atlas a time = renderRule atlas b time ↔ ∀ i, member a i = member b i := by
  constructor
  · intro same i
    simpa only [renderRule_marker] using congrFun same (markerSite high time i)
  · intro same
    have eq : lanes a = lanes b := by
      funext block
      unfold lanes
      split
      · rw [same]
      · rfl
    simp only [renderRule,eq]

theorem renderRule_congr {high : Bool} (atlas : Atlas high) (a b : Slice n) (time : Nat)
    (same : ∀ i, member a i = member b i) : renderRule atlas a time = renderRule atlas b time :=
  (renderRule_eq_iff atlas a b time).mpr same

theorem renderRule_normalize {high : Bool} (atlas : Atlas high) (a : Slice n) (time : Nat) :
    renderRule atlas (normalize a) time = renderRule atlas a time :=
  renderRule_congr atlas _ _ time (normalize_correct a).2

theorem renderRule_eq_iff_normalize {high : Bool} (atlas : Atlas high) (a b : Slice n) (time : Nat) :
    renderRule atlas a time = renderRule atlas b time ↔ normalize a = normalize b :=
  (renderRule_eq_iff atlas a b time).trans (normalize_eq_iff a b).symm

open CausalColumnSeam.ExteriorCut.MovingBand

/-- The only local patterns used by the rectangle output channel. -/
def laneCells : Nat → List Point
  | 0 => DelayedProbe.upper
  | 1 => DelayedProbe.upperNext
  | _+2 => DelayedProbe.upperFixed

private theorem read_up {high : Bool} (atlas : Atlas high) (t : Nat) :
    (atlas.atTime t).read up = finitePattern (laneCells t) := by
  cases t with
  | zero => rfl
  | succ t => cases t <;> rfl

/-- Translate a local offset to a named lane. -/
def lanePoint (high : Bool) (i : Fin n) (q : Point) : Point :=
  add q (IndexedStrips.Tight2.translation (dx high) (dy high) (3*(i.val : Int),0))

private theorem renderRule_lit {high : Bool} (atlas : Atlas high) (a : Slice n) (t : Nat) (p : Point) :
    renderRule atlas a t p = true ↔
      ∃ (i : Fin n) (q : Point), member a i = true ∧ finitePattern (laneCells t) q = true ∧ p = lanePoint high i q := by
  constructor
  · intro live
    let b := IndexedStrips.Tight2.select (dx high) (dy high) (leftAt high t) (bottomAt high t) p
    let q := sub p (IndexedStrips.Tight2.translation (dx high) (dy high) b)
    change (atlas.atTime t).read (lanes a b) q = true at live
    unfold lanes at live
    split at live
    next h =>
      let i : Fin n := ⟨b.1.toNat/3,h.2.2.2⟩
      have hb : b = (3*(i.val : Int),0) := by
        apply Prod.ext _ h.1
        dsimp only [i]
        omega
      change (atlas.atTime t).read (outputGlyph (member a i)) q = true at live
      cases bit : member a i with
      | false => rw [bit] at live; contradiction
      | true =>
        have pos : (atlas.atTime t).read up q = true := by simpa only [bit,outputGlyph,if_true] using live
        refine ⟨i,q,bit,(congrFun (read_up atlas t) q).symm.trans pos,?_⟩
        simp [lanePoint,q,hb,add,sub]
    next => contradiction
  · rintro ⟨i,q,bit,lit,rfl⟩
    have live : evolve (rule high) t up.seed q = true := by
      rw [← atlas.atTime_read,read_up]
      exact lit
    change IndexedStrips.Tight2.view (dx high) (dy high) (leftAt high t) (bottomAt high t)
      (fun b => (atlas.atTime t).read (lanes a b))
      (add q (IndexedStrips.Tight2.translation (dx high) (dy high) (3*(i.val : Int),0))) = true
    rw [IndexedStrips.Tight2.view_local _ _ (bandWidth high) (bandHeight high)
      (by cases high <;> decide) (by cases high <;> decide)
      (by cases high <;> decide) (by cases high <;> decide) _ _ _ _ _
      (live_in_strip high up t _ live) (live_in_row high up t _ live)]
    simpa only [lane_name,bit,outputGlyph,if_true,read_up] using lit

private def lanePitch (high : Bool) : Int := 3 * (dy high : Int)

private theorem lane_height (t : Nat) (q : Point) (lit : finitePattern (laneCells t) q = true) :
    1 ≤ q.2 ∧ q.2 ≤ 3 := by
  have valid : (laneCells t).all (fun p => decide (1 ≤ p.2 ∧ p.2 ≤ 3)) = true := by
    cases t with
    | zero => decide
    | succ t => cases t <;> dsimp only [laneCells] <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp valid q (List.contains_iff_mem.mp lit))

private theorem lanePoint_coords (high : Bool) (i : Fin n) (q : Point) :
    (lanePoint high i q).1 = q.1 ∧ (lanePoint high i q).2 = q.2 + lanePitch high * (i.val : Int) := by
  simp [lanePoint,IndexedStrips.Tight2.translation,add,lanePitch,Int.mul_left_comm,Int.mul_assoc]

private theorem lanePoint_index (high : Bool) (i : Fin n) (q : Point) (small : 1 ≤ q.2 ∧ q.2 ≤ 3) :
    (lanePoint high i q).2 / lanePitch high = (i.val : Int) ∧ (lanePoint high i q).2 % lanePitch high = q.2 := by
  rw [(lanePoint_coords high i q).2]
  cases high <;> dsimp [lanePitch,dy] <;> omega

/-- Decode a plane cell directly from the lane quotient, its local remainder,
    the three upper-template phases, and at most one finite-axis query. -/
def readNamed (high : Bool) (bits : Fin n → Bool) (time : Nat) (p : Point) : Bool :=
  let stride := lanePitch high
  let j := p.2 / stride
  if h : 0 ≤ j ∧ j.toNat < n then
    finitePattern (laneCells time) (p.1,p.2 % stride) && bits ⟨j.toNat,h.2⟩
  else false

def readLane (high : Bool) (a : Slice n) : Nat → Config := readNamed high (member a)

theorem readLane_exact {high : Bool} (atlas : Atlas high) (a : Slice n) (time : Nat) :
    readLane high a time = renderRule atlas a time := by
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [renderRule_lit]
  constructor
  · intro lit
    dsimp only [readLane,readNamed] at lit
    split at lit
    next h =>
      obtain ⟨localLive,bit⟩ := Bool.and_eq_true_iff.mp lit
      let i : Fin n := ⟨(p.2 / lanePitch high).toNat,h.2⟩
      let q : Point := (p.1,p.2 % lanePitch high)
      refine ⟨i,q,bit,localLive,Prod.ext (lanePoint_coords high i q).1.symm ?_⟩
      rw [(lanePoint_coords high i q).2]
      dsimp only [i,q]
      rw [Int.toNat_of_nonneg h.1]
      cases high <;> dsimp [lanePitch,dy] at * <;> omega
    next => contradiction
  · rintro ⟨i,q,bit,lit,rfl⟩
    have idx := lanePoint_index high i q (lane_height time q lit)
    unfold readLane readNamed
    simp [idx.1,idx.2,(lanePoint_coords high i q).1,i.isLt,lit,bit]

theorem renderRule_settled {high : Bool} (atlas : Atlas high) (a : Slice n) (t : Nat) (late : 2 ≤ t) :
    renderRule atlas a t = renderRule atlas a 2 := by
  obtain ⟨k,rfl⟩ : ∃ k, t = k+2 := ⟨t-2,by omega⟩
  rw [← readLane_exact,← readLane_exact]
  rfl

private theorem read_offset {high : Bool} (atlas : Atlas high) (a : Slice n) (t : Nat) (i : Fin n)
    (q : Point) (inside : 1 ≤ q.2 ∧ q.2 ≤ 3) :
    renderRule atlas a t (lanePoint high i q) = (finitePattern (laneCells t) q && member a i) := by
  have idx := lanePoint_index high i q inside
  rw [← readLane_exact]
  dsimp only [readLane,readNamed]
  simp [idx.1,idx.2,(lanePoint_coords high i q).1,i.isLt]

private theorem probe_pair (time : Nat) :
    (finitePattern (laneCells time) (0,2) || finitePattern (laneCells time) (1,2)) = true := by
  rcases time with _ | (_ | time) <;> rfl

private theorem probes_tell_time (s t : Nat)
    (f : finitePattern (laneCells s) (0,2) = finitePattern (laneCells t) (0,2))
    (g : finitePattern (laneCells s) (1,2) = finitePattern (laneCells t) (1,2)) :
    min s 2 = min t 2 := by
  rcases s with _ | (_ | s) <;> rcases t with _ | (_ | t) <;> first | contradiction | omega

/-- Two fixed points recover a lane bit when the clock is unknown. -/
theorem read_two_probes {high : Bool} (atlas : Atlas high) (a : Slice n) (time : Nat) (i : Fin n) :
    (renderRule atlas a time (lanePoint high i (0,2)) || renderRule atlas a time (lanePoint high i (1,2))) =
      member a i := by
  rw [read_offset _ _ _ _ _ (by decide),read_offset _ _ _ _ _ (by decide)]
  cases member a i <;> simp [probe_pair]

private theorem renderRule_cap {high : Bool} (atlas : Atlas high) (a : Slice n) (time : Nat) :
    renderRule atlas a time = renderRule atlas a (min time 2) := by
  by_cases late : 2 ≤ time
  · rw [Nat.min_eq_right late]
    exact renderRule_settled atlas a time late
  · rw [Nat.min_eq_left (by omega)]

/-- A nonempty output channel distinguishes exactly three phases, even when
    comparing different input syntax and clocks. Empty channels have one phase. -/
theorem renderRule_crossTime_eq_iff {high : Bool} (atlas : Atlas high) (a b : Slice n) (s t : Nat) :
    renderRule atlas a s = renderRule atlas b t ↔
      normalize a = normalize b ∧ (min s 2 = min t 2 ∨ ∀ i, member a i = false) := by
  constructor
  · intro same
    have bits (i : Fin n) : member a i = member b i := by
      rw [← read_two_probes atlas a s i,same,read_two_probes]
    refine ⟨(normalize_eq_iff a b).mpr bits,?_⟩
    by_cases empty : ∀ i, member a i = false
    · exact Or.inr empty
    · obtain ⟨i,hi⟩ := Classical.not_forall.mp empty
      have yes : member a i = true := by cases h : member a i <;> simp_all
      have eq (q : Point) (inside : 1 ≤ q.2 ∧ q.2 ≤ 3) :
          finitePattern (laneCells s) q = finitePattern (laneCells t) q := by
        have h := congrFun same (lanePoint high i q)
        simpa only [read_offset _ _ _ _ q inside,← bits i,yes,Bool.and_true] using h
      exact Or.inl (probes_tell_time s t (eq _ (by decide)) (eq _ (by decide)))
  · rintro ⟨norm,times|dark⟩
    · exact (renderRule_cap atlas a s).trans (times ▸
        (renderRule_congr atlas a b (min t 2) ((normalize_eq_iff a b).mp norm)).trans (renderRule_cap atlas b t).symm)
    · have also (i : Fin n) : member b i = false := ((normalize_eq_iff a b).mp norm i).symm.trans (dark i)
      funext p
      rw [← readLane_exact,← readLane_exact]
      dsimp only [readLane,readNamed]
      split <;> simp [dark,also]

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

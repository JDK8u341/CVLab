import CVLab.MovingBandDelayedProbe
import CVLab.PackedPlanarReplay
import CVLab.IndexedStrips

namespace CVLab.DelayedBlocks

open CVLab.CausalColumnSeam.ExteriorCut.MovingBand

section Orbits

structure Glyph where
  below : Bool
  above : Bool
  deriving DecidableEq, Repr

def Glyph.blank : Glyph := ⟨false,false⟩

def Glyph.cells (glyph : Glyph) : List Point :=
  (if glyph.below then DelayedProbe.lower else []) ++
    (if glyph.above then DelayedProbe.upper else [])

def Glyph.seed (glyph : Glyph) : Config := finitePattern glyph.cells

abbrev rule := PlanarRaster.rasterRule

theorem quiescent (high : Bool) : rule high false 0 = false := by cases high <;> decide

/-- The two live halves together have reached a fixed point by this time. -/
def settles (high : Bool) : Nat := if high then 39 else 30

def bandWidth (high : Bool) : Nat := if high then 12 else 10

private def starts : (high : Bool) → Vector Int (settles high+1)
  | false => ⟨#[0,1,0,0,0,-1,-2,-1,-1,-2,-1,-2,-2,-3,-3,-4,-4,-5,-5,-5,-5,
      -6,-6,-6,-5,-6,-5,-4,-4,-5,0],rfl⟩
  | true => ⟨#[0,1,0,0,0,-1,-2,-1,-1,-2,-1,-2,-2,-3,-3,-3,-3,-4,-4,-5,-5,
      -6,-6,-6,-6,-5,-5,-4,-4,-3,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2],rfl⟩

def phase (high : Bool) (time : Nat) : Fin (settles high+1) :=
  ⟨min time (settles high),Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

def leftAt (high : Bool) (time : Nat) : Int := (starts high).get (phase high time)

theorem leftAt_bounds (high : Bool) (time : Nat) :
    -6 ≤ leftAt high time ∧ leftAt high time ≤ 1 :=
  (by decide +kernel : ∀ h : Bool, ∀ t : Fin (settles h+1),
    -6 ≤ (starts h).get t ∧ (starts h).get t ≤ 1) high (phase high time)

private def box : PlanarRaster := ⟨(-8,-6),19,16⟩

private def joint : Glyph := ⟨true,true⟩

def jointFixed (high : Bool) : List Point :=
  if high then [(-2,4),(-2,5),(-1,4),(-1,5)] else []

set_option maxHeartbeats 4000000 in
private theorem jointReplay (high : Bool) :
    box.checksEvolution high (settles high) joint.cells (jointFixed high) = true := by
  cases high <;> decide +kernel

theorem joint_settles (high : Bool) :
    evolve (rule high) (settles high) joint.seed = finitePattern (jointFixed high) :=
  PlanarRaster.checksEvolution_sound (jointReplay high)

private theorem joint_fixed (high : Bool) :
    step (rule high) (finitePattern (jointFixed high)) = finitePattern (jointFixed high) := by
  have checked : box.checksEvolution high 1 (jointFixed high) (jointFixed high) = true := by
    cases high <;> decide +kernel
  exact PlanarRaster.checksEvolution_sound checked

private theorem fixed_runs (r : Rule) (config : Config) (fixed : step r config = config)
    (t : Nat) : evolve r t config = config := by
  induction t with
  | zero => rfl
  | succ t prior => rw [evolve,prior,fixed]

private theorem empty_runs (high : Bool) (t : Nat) : evolve (rule high) t emptyConfig = emptyConfig :=
  fixed_runs _ _ (step_empty _ (quiescent high)) t

private def lowerCells (t : Nat) : List Point :=
  if t%2 = 0 then DelayedProbe.lower else DelayedProbe.lowerNext

private def upperCells (t : Nat) : List Point :=
  match t with
  | 0 => DelayedProbe.upper
  | 1 => DelayedProbe.upperNext
  | _+2 => DelayedProbe.upperFixed

private theorem lower_exact (high : Bool) (t : Nat) :
    evolve (rule high) t (finitePattern DelayedProbe.lower) = finitePattern (lowerCells t) := by
  induction t with
  | zero => rfl
  | succ t previous =>
    rw [evolve,previous]
    have next := DelayedProbe.small_orbits high
    by_cases even : t%2 = 0
    · rw [lowerCells,if_pos even,lowerCells,if_neg (by omega)]
      exact next.1
    · rw [lowerCells,if_neg even,lowerCells,if_pos (by omega)]
      exact next.2.1

private theorem upper_exact (high : Bool) (t : Nat) :
    evolve (rule high) t (finitePattern DelayedProbe.upper) = finitePattern (upperCells t) := by
  have orbit := DelayedProbe.small_orbits high
  cases t with
  | zero => rfl
  | succ u =>
    cases u with
    | zero => exact orbit.2.2.1
    | succ u =>
      change evolve (rule high) (u+2) (finitePattern DelayedProbe.upper) = finitePattern DelayedProbe.upperFixed
      rw [show u+2 = 2+u by omega,evolve_add]
      have atTwo : evolve (rule high) 2 (finitePattern DelayedProbe.upper) = finitePattern DelayedProbe.upperFixed := by
        change step (DelayedProbe.rule high) (step (DelayedProbe.rule high) (finitePattern DelayedProbe.upper)) = _
        rw [orbit.2.2.1,orbit.2.2.2.1]
      rw [atTwo]
      exact fixed_runs _ _ orbit.2.2.2.2 u

private def interval (high : Bool) (t : Fin (settles high+1)) (p : Point) : Bool :=
  decide (IndexedStrips.InStrip (bandWidth high) ((starts high).get t) p)

set_option maxHeartbeats 8000000 in
private theorem prefixChecked (high : Bool) (glyph : Glyph) :
    box.checksPhaseContained high (settles high) glyph.cells (Nat.zero_lt_succ _) (interval high) = true := by
  obtain ⟨below,above⟩ := glyph
  cases high <;> cases below <;> cases above <;> decide +kernel

private theorem insidePrefix (high : Bool) (glyph : Glyph) (t : Nat) (early : t ≤ settles high)
    (p : Point) (lit : evolve (rule high) t glyph.seed p = true) :
    IndexedStrips.InStrip (bandWidth high) (leftAt high t) p := by
  have inside := PlanarRaster.checksPhaseContained_sound (prefixChecked high glyph) t early p lit
  have mod : t%(settles high+1) = t := Nat.mod_eq_of_lt (by omega)
  have minimum : min t (settles high) = t := Nat.min_eq_left early
  have same : (⟨t%(settles high+1),Nat.mod_lt _ (Nat.zero_lt_succ _)⟩ : Fin (settles high+1)) =
      phase high t := Fin.ext (mod.trans minimum.symm)
  rw [same] at inside
  exact of_decide_eq_true inside

private theorem insideTail (high : Bool) (glyph : Glyph) (t : Nat) (late : settles high ≤ t)
    (p : Point) (lit : evolve (rule high) t glyph.seed p = true) :
    IndexedStrips.InStrip (bandWidth high) (leftAt high t) p := by
  have clock : leftAt high t = leftAt high (settles high) := by
    unfold leftAt
    congr 1
    apply Fin.ext
    simp [phase,Nat.min_eq_right late]
  rw [clock]
  have observed (cells : List Point) (inside : cells.all
      (fun q => decide (IndexedStrips.InStrip (bandWidth high) (leftAt high (settles high)) q)) = true)
      (active : finitePattern cells p = true) : IndexedStrips.InStrip (bandWidth high) (leftAt high (settles high)) p :=
    of_decide_eq_true (List.all_eq_true.mp inside p (List.contains_iff_mem.mp active))
  obtain ⟨below,above⟩ := glyph
  cases below <;> cases above
  · change evolve (rule high) t emptyConfig p = true at lit
    rw [empty_runs] at lit
    contradiction
  · change evolve (rule high) t (finitePattern DelayedProbe.upper) p = true at lit
    rw [upper_exact] at lit
    have large : 2 ≤ t := by cases high <;> simp [settles] at late <;> omega
    have shape : upperCells t = DelayedProbe.upperFixed := by
      obtain ⟨u,rfl⟩ : ∃ u, t = u+2 := ⟨t-2,by omega⟩
      rfl
    rw [shape] at lit
    exact observed _ (by cases high <;> decide) lit
  · change evolve (rule high) t (finitePattern DelayedProbe.lower) p = true at lit
    rw [lower_exact] at lit
    unfold lowerCells at lit
    split at lit
    · exact observed _ (by cases high <;> decide) lit
    · exact observed _ (by cases high <;> decide) lit
  · change evolve (rule high) t joint.seed p = true at lit
    have splitTime : t = settles high+(t-settles high) := by omega
    rw [splitTime,evolve_add,joint_settles,fixed_runs _ _ (joint_fixed high)] at lit
    exact observed _ (by cases high <;> decide) lit

theorem live_in_strip (high : Bool) (glyph : Glyph) (time : Nat) (p : Point)
    (lit : evolve (rule high) time glyph.seed p = true) :
    IndexedStrips.InStrip (bandWidth high) (leftAt high time) p := by
  by_cases early : time ≤ settles high
  · exact insidePrefix high glyph time early p lit
  · exact insideTail high glyph time (by omega) p lit

/-- At most one local pattern is needed at each point, for any integral payload. -/
theorem evolve_layout (high : Bool) (glyphs : Int → Glyph) (time : Nat) :
    evolve (rule high) time
      (IndexedStrips.view (bandWidth high) (leftAt high 0) (fun i => (glyphs i).seed)) =
    IndexedStrips.view (bandWidth high) (leftAt high time) (fun i => evolve (rule high) time (glyphs i).seed) :=
  IndexedStrips.evolve_view _ (quiescent high) _ _ _ (fun i => live_in_strip high (glyphs i)) time

/-- With both halves installed the seam produces a live bit at generation two. -/
theorem Glyph.seam_two (high : Bool) (glyph : Glyph) :
    evolve (rule high) 2 glyph.seed (1,0) = (glyph.below && glyph.above) := by
  unfold Glyph.seed
  rw [← sparsePlaneRun_exact _ (quiescent high)]
  obtain ⟨below,above⟩ := glyph
  cases high <;> cases below <;> cases above <;> decide +kernel

private def jointWord (high : Bool) (tick : Fin (settles high+1)) : BitVec box.capacity :=
  (box.replay high tick.val (box.encode joint.cells)).getD 0

private theorem jointWord_exact (high : Bool) (tick : Fin (settles high+1)) :
    box.read (jointWord high tick) = evolve (rule high) tick.val joint.seed := by
  have fits : ∀ p ∈ joint.cells, box.contains p := by
    intro p member
    exact of_decide_eq_true (List.all_eq_true.mp (show joint.cells.all
      (fun q => decide (box.contains q)) = true by decide) p member)
  have last : box.replay high (settles high) (box.encode joint.cells) = some (box.encode (jointFixed high)) := by
    have check := jointReplay high
    simp only [PlanarRaster.checksEvolution,Bool.and_eq_true_iff,beq_iff_eq] at check
    exact check.2
  obtain ⟨word,ok⟩ := box.replay_prefix high (show tick.val ≤ settles high by have := tick.isLt; omega) last
  unfold jointWord
  rw [ok]
  have replayed : evolve (rule high) tick.val (box.read (box.encode joint.cells)) = box.read word :=
    box.replay_exact high _ _ _ ok
  rw [box.encode_exact joint.cells fits] at replayed
  exact replayed.symm

private theorem joint_phase (high : Bool) (time : Nat) :
    evolve (rule high) (phase high time).val joint.seed = evolve (rule high) time joint.seed := by
  by_cases early : time ≤ settles high
  · simp [phase,Nat.min_eq_left early]
  · have phaseAt : (phase high time).val = settles high := Nat.min_eq_right (by omega)
    have timeAt : time = settles high+(time-settles high) := by omega
    rw [phaseAt,joint_settles]
    conv => rhs; rw [timeAt,evolve_add,joint_settles,fixed_runs _ _ (joint_fixed high)]

/-- Once the joint orbit settles, the same two time residues cover all four
    payloads, including the isolated blinker. -/
theorem Glyph.evolve_tail_phase (high : Bool) (glyph : Glyph) (t : Nat) (late : settles high ≤ t) :
    evolve (rule high) t glyph.seed =
      evolve (rule high) (settles high+(t-settles high)%2) glyph.seed := by
  let cycle := settles high+(t-settles high)%2
  have cycleBound : settles high ≤ cycle := by dsimp [cycle]; omega
  have threshold : 2 ≤ settles high := by cases high <;> decide
  obtain ⟨below,above⟩ := glyph
  cases below <;> cases above
  · exact (empty_runs high t).trans (empty_runs high cycle).symm
  · change evolve (rule high) t (finitePattern DelayedProbe.upper) =
      evolve (rule high) cycle (finitePattern DelayedProbe.upper)
    rw [upper_exact,upper_exact]
    have fixed (n : Nat) (large : 2 ≤ n) : upperCells n = DelayedProbe.upperFixed := by
      obtain ⟨u,rfl⟩ : ∃ u, n = u+2 := ⟨n-2,by omega⟩
      rfl
    rw [fixed t (by omega),fixed cycle (by omega)]
  · change evolve (rule high) t (finitePattern DelayedProbe.lower) =
      evolve (rule high) cycle (finitePattern DelayedProbe.lower)
    rw [lower_exact,lower_exact]
    have parity : t%2 = cycle%2 := by dsimp [cycle]; omega
    simp only [lowerCells,parity]
  · change evolve (rule high) t joint.seed = evolve (rule high) cycle joint.seed
    rw [← joint_phase high t,← joint_phase high cycle]
    simp [phase,Nat.min_eq_right late,Nat.min_eq_right cycleBound]

/-- The table is shared by every site and every layout using the same rule. -/
structure Atlas (high : Bool) where
  words : Vector (BitVec box.capacity) (settles high+1)
  valid : ∀ tick, words.get tick = jointWord high tick

def Atlas.build (high : Bool) : Atlas high :=
  ⟨Vector.ofFn (jointWord high),fun tick => by
    change (Vector.ofFn (jointWord high))[tick.val] = jointWord high tick
    exact Vector.getElem_ofFn tick.isLt⟩

structure Frame where
  left : Int
  lowerCells : List Point
  upperCells : List Point
  jointWord : BitVec box.capacity

def Atlas.atTime {high : Bool} (atlas : Atlas high) (time : Nat) : Frame :=
  let tick := phase high time
  ⟨(starts high).get tick,lowerCells time,upperCells time,atlas.words.get tick⟩

def Frame.read (frame : Frame) (glyph : Glyph) : Config :=
  match glyph.below,glyph.above with
  | false,false => emptyConfig
  | true,false => finitePattern frame.lowerCells
  | false,true => finitePattern frame.upperCells
  | true,true => box.read frame.jointWord

theorem Atlas.atTime_read {high : Bool} (atlas : Atlas high) (time : Nat) (glyph : Glyph) :
    (atlas.atTime time).read glyph = evolve (rule high) time glyph.seed := by
  obtain ⟨below,above⟩ := glyph
  cases below <;> cases above
  · exact (empty_runs high time).symm
  · exact (upper_exact high time).symm
  · exact (lower_exact high time).symm
  · change box.read (atlas.words.get (phase high time)) = evolve (rule high) time joint.seed
    rw [atlas.valid,jointWord_exact,joint_phase]

/-- All live cells of the verified local orbit lie in the same bounded
    vertical band, including when the horizontal strip boundary changes. -/
theorem Atlas.atTime_rows {high : Bool} (atlas : Atlas high) (time : Nat) (glyph : Glyph)
    (p : Point) (live : (atlas.atTime time).read glyph p = true) :
    -6 ≤ p.2 ∧ p.2 < 10 := by
  have rows (cells : List Point) (checked : cells.all (fun q => decide (-6 ≤ q.2 ∧ q.2 < 10)) = true)
      (on : finitePattern cells p = true) : -6 ≤ p.2 ∧ p.2 < 10 :=
    of_decide_eq_true (List.all_eq_true.mp checked p (List.contains_iff_mem.mp on))
  obtain ⟨lo,hi⟩ := glyph
  cases lo <;> cases hi
  · contradiction
  · apply rows (upperCells time) _ live
    match time with
    | 0 | 1 | _+2 => simp only [upperCells]; decide
  · apply rows (lowerCells time) _ live
    unfold lowerCells
    split <;> decide
  · have inside := (Bool.and_eq_true_iff.mp live).1
    have bounds : box.contains p := of_decide_eq_true inside
    exact bounds.2.2

end Orbits

end CVLab.DelayedBlocks

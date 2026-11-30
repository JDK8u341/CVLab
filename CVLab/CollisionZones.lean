import CVLab.PeriodicContact
import CVLab.TransverseBands

namespace CVLab.CollisionZones

open PeriodicContact

private abbrev rule := PlanarRaster.rasterRule

private theorem supported (high : Bool) : rule high = life ∨ rule high = highLife := by cases high <;> simp [rule,PlanarRaster.rasterRule]

/-- A periodic track has its own small verification raster. Its anchor can
    be arbitrarily far from any other track. -/
structure PlacedTrack where
  anchor : Point
  box : PlanarRaster
  localTrack : PeriodicPieceCertificate

def PlacedTrack.world (track : PlacedTrack) : PeriodicPieceCertificate :=
  ⟨⟨track.localTrack.piece.cells.map (fun p => add p track.anchor),track.localTrack.piece.drift⟩,
    fun phase => (track.localTrack.phaseCells phase).map (fun p => add p track.anchor)⟩

def PlacedTrack.checked (high : Bool) (period : Nat) (track : PlacedTrack) : Bool :=
  track.localTrack.checked track.box high period

def PlacedTrack.frame (period : Nat) (clock : Nat) (track : PlacedTrack) : List Point :=
  (track.world.phaseCells (clock%period)).map (PeriodicPiece.view track.world.piece.drift (clock/period))

def placedSeed (tracks : List PlacedTrack) : Config :=
  overlay (tracks.map fun track => finitePattern track.world.piece.cells)

def PlacedTrack.seed (track : PlacedTrack) : Config := finitePattern track.world.piece.cells

theorem PlacedTrack.evolve_frame {track : PlacedTrack} {high : Bool} {period : Nat}
    (valid : track.checked high period = true) (positive : 0 < period) (clock : Nat) :
    evolve (rule high) clock track.seed = finitePattern (track.frame period clock) := by
  unfold PlacedTrack.seed
  change evolve (rule high) clock (finitePattern (track.localTrack.piece.cells.map (fun p => add p track.anchor))) = _
  rw [translate_finitePattern,evolve_shift,period_frame valid positive,← translate_finitePattern]
  unfold PlacedTrack.frame PlacedTrack.world
  simp only [List.map_map,Function.comp_def]
  apply congrArg finitePattern
  apply List.map_congr_left
  intro p _
  apply Prod.ext <;> simp only [PeriodicPiece.view,add,Prod.fst,Prod.snd] <;> omega

private instance (a b : Point) : Decidable (UnsafePair a b) := by
  unfold UnsafePair
  infer_instance

/-- Test the stencil geometry using only the finite supports supplied at
    this clock. The returned bit means a potentially mixed update. -/
def mayMix (left right : List Point) : Bool :=
  left.any fun a => right.any fun b => decide (UnsafePair a b)

theorem mayMix_iff (left right : List Point) :
    mayMix left right = true ↔ ∃ p ∈ left, ∃ q ∈ right, UnsafePair p q := by
  simp only [mayMix,List.any_eq_true,decide_eq_true_eq]

theorem clear_iff (left right : List Point) :
    mayMix left right = false ↔ OppositeCorners (finitePattern left) (finitePattern right) := by
  rw [Bool.eq_false_iff]
  change (¬ mayMix left right = true) ↔ _
  rw [mayMix_iff]
  constructor
  · intro clear p q a b close
    exact Classical.byContradiction fun bad =>
      clear ⟨p,List.contains_iff_mem.mp a,q,List.contains_iff_mem.mp b,close,bad⟩
  · rintro clear ⟨p,a,q,b,close,bad⟩
    exact bad (clear p q (List.contains_iff_mem.mpr a) (List.contains_iff_mem.mpr b) close)

theorem mayMix_symm (left right : List Point) : mayMix left right = mayMix right left := by
  apply Bool.eq_iff_iff.mpr
  constructor <;> intro yes
  all_goals
    obtain ⟨p,a,q,b,close,bad⟩ := (mayMix_iff _ _).mp yes
    exact (mayMix_iff _ _).mpr ⟨q,b,p,a,by omega,by intro both; apply bad; omega⟩

private theorem frame_overlay {α : Type} (tracks : List α) (frame : α → List Point) :
    finitePattern (tracks.flatMap frame) = overlay (tracks.map (fun track => finitePattern (frame track))) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [overlay_live]
  constructor
  · intro present
    obtain ⟨track,there,atPoint⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp present)
    exact ⟨_,List.mem_map.mpr ⟨track,there,rfl⟩,List.contains_iff_mem.mpr atPoint⟩
  · rintro ⟨cfg,member,present⟩
    obtain ⟨track,there,rfl⟩ := List.mem_map.mp member
    exact List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨track,there,List.contains_iff_mem.mp present⟩)

/-- A finite connected region claims a local origin, finite transient
    states and a collection of periodic exits in the same coordinates. -/
structure Zone where
  anchor : Point
  box : PlanarRaster
  incoming : List PlacedTrack
  transient : List (List Point)
  exits : List PeriodicPieceCertificate

def Zone.cut (zone : Zone) (period clock : Nat) : List Point :=
  (zone.incoming.flatMap (PlacedTrack.frame period clock)).map (fun p => sub p zone.anchor)

private def recorded (start : List Point) (frames : List (List Point)) : Nat → List Point
  | 0 => start
  | n+1 => frames[n]?.getD []

def Zone.localFrame (zone : Zone) (period clock age : Nat) : List Point :=
  recorded (zone.cut period clock) zone.transient age

def Zone.worldFrame (zone : Zone) (period clock age : Nat) : List Point :=
  (zone.localFrame period clock age).map (fun p => add p zone.anchor)

def Zone.outgoing (zone : Zone) : List PlacedTrack :=
  zone.exits.map fun track => ⟨zone.anchor,zone.box,track⟩

private def checksSteps (box : PlanarRaster) (high : Bool) (start : List Point) : List (List Point) → Bool
  | [] => true
  | head::tail => box.checksEvolution high 1 start head && checksSteps box high head tail

private theorem checksSteps_exact {box : PlanarRaster} {high : Bool} {start : List Point} {frames : List (List Point)}
    (valid : checksSteps box high start frames = true) (n : Nat) (inside : n ≤ frames.length) :
    evolve (rule high) n (finitePattern start) = finitePattern (recorded start frames n) := by
  induction frames generalizing start n with
  | nil =>
    have zero : n = 0 := by simpa using inside
    subst n
    rfl
  | cons head tail ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have ⟨edge,rest⟩ := Bool.and_eq_true_iff.mp valid
      rw [show n+1 = 1+n by omega,evolve_add,PlanarRaster.checksEvolution_sound edge,ih rest n (by simpa using inside)]
      rw [show 1+n = n+1 by omega]
      cases n <;> rfl

/-- A bounded event stage may start from nonperiodic data. In particular,
    two zones can merge while one is still in its collision transient. -/
structure Replay where
  anchor : Point
  box : PlanarRaster
  input : List Point
  transient : List (List Point)

def Replay.frame (replay : Replay) (age : Nat) : List Point :=
  (recorded replay.input replay.transient age).map (fun p => add p replay.anchor)

def Replay.checked (high : Bool) (horizon : Nat) (replay : Replay) : Bool :=
  (replay.transient.length == horizon) && checksSteps replay.box high replay.input replay.transient

theorem Replay.exact {high : Bool} {horizon : Nat} {replay : Replay}
    (good : replay.checked high horizon = true) (age : Nat) (inside : age ≤ horizon) :
    evolve (rule high) age (finitePattern (replay.frame 0)) = finitePattern (replay.frame age) := by
  obtain ⟨length,steps⟩ := Bool.and_eq_true_iff.mp good
  unfold Replay.frame
  rw [translate_finitePattern,translate_finitePattern,evolve_shift]
  exact congrArg (shift replay.anchor) (checksSteps_exact steps age (by rw [beq_iff_eq.mp length]; exact inside))

def Zone.replay (zone : Zone) (period clock : Nat) : Replay :=
  ⟨zone.anchor,zone.box,zone.cut period clock,zone.transient⟩

def sameSupport (a b : List Point) : Bool := a.all b.contains && b.all a.contains

theorem sameSupport_sound {a b : List Point} (same : sameSupport a b = true) :
    finitePattern a = finitePattern b := by
  obtain ⟨ab,ba⟩ := Bool.and_eq_true_iff.mp same
  funext p
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => List.all_eq_true.mp ab p (List.contains_iff_mem.mp h),
    fun h => List.all_eq_true.mp ba p (List.contains_iff_mem.mp h)⟩

def Zone.checked (high : Bool) (period clock horizon after : Nat) (zone : Zone) : Bool :=
  (zone.replay period clock).checked high horizon &&
    sameSupport (zone.localFrame period clock horizon) (zone.exits.flatMap (·.piece.cells)) &&
    zone.exits.all (fun track => track.checked zone.box high after)

theorem Zone.replay_exact {zone : Zone} {high : Bool} {period clock horizon after : Nat}
    (checked : zone.checked high period clock horizon after = true) (age : Nat) (inside : age ≤ horizon) :
    evolve (rule high) age (finitePattern (zone.worldFrame period clock 0)) =
      finitePattern (zone.worldFrame period clock age) :=
  Replay.exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1 age inside

theorem Zone.exit_checked {zone : Zone} {high : Bool} {period clock horizon after : Nat}
    (checked : zone.checked high period clock horizon after = true) {track : PlacedTrack} (member : track ∈ zone.outgoing) :
    track.checked high after = true := by
  obtain ⟨part,present,rfl⟩ := List.mem_map.mp member
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 part present

theorem Zone.exit_exact {zone : Zone} {high : Bool} {period clock horizon after : Nat}
    (checked : zone.checked high period clock horizon after = true) :
    finitePattern (zone.worldFrame period clock horizon) = placedSeed zone.outgoing := by
  have terminal := sameSupport_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  unfold Zone.worldFrame
  rw [translate_finitePattern,terminal,← translate_finitePattern]
  unfold placedSeed Zone.outgoing
  simp only [List.map_map,Function.comp_def]
  rw [← frame_overlay]
  simp [PlacedTrack.world,List.map_flatMap]

private theorem overlay_evolves {high : Bool} {α : Type} (parts : List α) (start : α → Config) (time : Nat)
    (apart : ∀ tick < time, (parts.map fun part => evolve (rule high) tick (start part)).Pairwise OppositeCorners) :
    evolve (rule high) time (overlay (parts.map start)) =
      overlay (parts.map fun part => evolve (rule high) time (start part)) := by
  induction time with
  | zero => rfl
  | succ t ih =>
    rw [evolve,ih (fun tick early => apart tick (by omega)),
      step_overlay_oppositeCorners (supported high) _ (apart t (by omega)),List.map_map]
    rfl

private theorem contact_geometry (period clock : Nat) (a b : PlacedTrack) :
    UnsafeAt period a.world b.world clock ↔ mayMix (a.frame period clock) (b.frame period clock) = true := by
  rw [mayMix_iff]
  simp only [PlacedTrack.frame,List.mem_map,UnsafeAt]
  constructor
  · rintro ⟨p,here,q,there,encounter⟩
    exact ⟨_,⟨p,here,rfl⟩,_,⟨q,there,rfl⟩,encounter⟩
  · rintro ⟨_,⟨p,here,rfl⟩,_,⟨q,there,rfl⟩,encounter⟩
    exact ⟨p,here,q,there,encounter⟩

private theorem quiet_at {tracks : List PlacedTrack} {high : Bool} {period clock : Nat}
    (valid : ∀ track ∈ tracks, track.checked high period = true) (positive : 0 < period)
    (clear : ¬ GroupUnsafeAt period (tracks.map PlacedTrack.world) clock) :
    (tracks.map fun track => evolve (rule high) clock track.seed).Pairwise OppositeCorners := by
  induction tracks with
  | nil => exact .nil
  | cons head tail ih =>
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,ih (fun a member => valid a (List.mem_cons_of_mem _ member)) ?_⟩
    · rintro _ member
      obtain ⟨other,inside,rfl⟩ := List.mem_map.mp member
      rw [PlacedTrack.evolve_frame (valid head List.mem_cons_self) positive,
        PlacedTrack.evolve_frame (valid other (List.mem_cons_of_mem _ inside)) positive,← clear_iff]
      apply Bool.eq_false_iff.mpr
      intro hit
      exact clear (Or.inl ⟨other.world,List.mem_map.mpr ⟨other,inside,rfl⟩,(contact_geometry period clock head other).mpr hit⟩)
    · exact fun unsafeTail => clear (Or.inr unsafeTail)

def contactClock (period : Nat) (tracks : List PlacedTrack) : Option Nat :=
  firstGroup period (tracks.map PlacedTrack.world)

/-- Jump to the geometric collision cut with independent certificates
    for the individual tracks, rather than a shared enclosing raster. -/
theorem placed_cut {tracks : List PlacedTrack} {high : Bool} {period clock : Nat}
    (valid : ∀ track ∈ tracks, track.checked high period = true) (positive : 0 < period)
    (within : ∀ limit, contactClock period tracks = some limit → clock ≤ limit) :
    evolve (rule high) clock (placedSeed tracks) =
      finitePattern (tracks.flatMap (PlacedTrack.frame period clock)) := by
  have all := firstGroup_spec period positive (tracks.map PlacedTrack.world)
  rw [frame_overlay]
  change evolve (rule high) clock (overlay (tracks.map PlacedTrack.seed)) = _
  rw [overlay_evolves tracks PlacedTrack.seed clock (fun tick early => by
    apply quiet_at valid positive
    cases hit : contactClock period tracks with
    | none =>
      change First _ (contactClock period tracks) at all
      rw [hit] at all
      exact all tick
    | some limit =>
      change First _ (contactClock period tracks) at all
      rw [hit] at all
      exact all.2 tick (Nat.lt_of_lt_of_le early (within limit hit)))]
  exact congrArg overlay (List.map_congr_left fun track mem => track.evolve_frame (valid track mem) positive clock)

def incoming (zones : List Zone) : List PlacedTrack := zones.flatMap Zone.incoming

def outgoing (zones : List Zone) : List PlacedTrack := zones.flatMap Zone.outgoing

def view (period clock age : Nat) (zones : List Zone) : Config :=
  overlay (zones.map fun zone => finitePattern (zone.worldFrame period clock age))

theorem view_at_cut (period clock : Nat) (zones : List Zone) :
    view period clock 0 zones = finitePattern ((incoming zones).flatMap (PlacedTrack.frame period clock)) := by
  have trace (zone : Zone) : zone.worldFrame period clock 0 = zone.incoming.flatMap (PlacedTrack.frame period clock) := by
    simp only [Zone.worldFrame,Zone.localFrame,recorded,Zone.cut,List.map_map,Function.comp_def]
    apply List.map_id''
    intro p
    apply Prod.ext <;> simp only [add,sub,Prod.fst,Prod.snd] <;> omega
  unfold view incoming
  rw [← frame_overlay,List.flatMap_assoc]
  apply congrArg finitePattern
  induction zones with
  | nil => rfl
  | cons head tail ih => simp only [List.flatMap_cons,trace,ih]

private def noCross {CellGroup : Type} (frame : CellGroup → List Point) : List CellGroup → Bool
  | [] => true
  | group::rest => rest.all (fun other => !mayMix (frame group) (frame other)) && noCross frame rest

private theorem noCross_iff {CellGroup : Type} (frame : CellGroup → List Point) (groups : List CellGroup) :
    noCross frame groups = true ↔
      (groups.map fun group => finitePattern (frame group)).Pairwise OppositeCorners := by
  induction groups with
  | nil => simp [noCross]
  | cons head tail ih =>
    simp only [noCross,Bool.and_eq_true_iff,List.all_eq_true,Bool.not_eq_true',List.map_cons,List.pairwise_cons,ih]
    apply and_congr_left'
    rw [List.forall_mem_map]
    exact forall_congr' fun other => forall_congr' fun _ => clear_iff _ _

private def separation {CellGroup : Type} (frame : CellGroup → Nat → List Point) (horizon : Nat)
    (groups : List CellGroup) : Bool :=
  (List.range horizon).all fun tick => noCross (fun group => frame group tick) groups

private theorem separation_iff {CellGroup : Type} (frame : CellGroup → Nat → List Point) (horizon : Nat)
    (groups : List CellGroup) :
    separation frame horizon groups = true ↔
      ∀ tick < horizon, (groups.map fun group => finitePattern (frame group tick)).Pairwise OppositeCorners := by
  simp only [separation,List.all_eq_true,List.mem_range,noCross_iff]

def replayView (replays : List Replay) (age : Nat) : Config :=
  overlay (replays.map fun replay => finitePattern (replay.frame age))

theorem replayView_cells (replays : List Replay) (age : Nat) :
    replayView replays age = finitePattern (replays.flatMap (fun replay => replay.frame age)) :=
  (frame_overlay replays (fun replay => replay.frame age)).symm

def checkHandoff (first : List Replay) (clock : Nat) (next : List Replay) : Bool :=
  sameSupport (first.flatMap (fun replay => replay.frame clock)) (next.flatMap (fun replay => replay.frame 0))

theorem checkHandoff_exact (first : List Replay) (clock : Nat) (next : List Replay) :
    checkHandoff first clock next = true ↔ replayView first clock = replayView next 0 := by
  rw [replayView_cells,replayView_cells]
  constructor
  · exact sameSupport_sound
  · intro same
    change (List.all _ _ && List.all _ _) = true
    apply Bool.and_eq_true_iff.mpr
    constructor <;> apply List.all_eq_true.mpr <;> intro p mem
    · exact (congrFun same p).symm.trans (List.contains_iff_mem.mpr mem)
    · exact (congrFun same p).trans (List.contains_iff_mem.mpr mem)

/-- Check the per-zone transitions and their geometric compatibility
    at each intermediate layer of a stage. -/
def checkStage (high : Bool) (horizon : Nat) (replays : List Replay) : Bool :=
  replays.all (Replay.checked high horizon) && separation Replay.frame horizon replays

private theorem replay_overlay {high : Bool} {horizon : Nat} {replays : List Replay}
    (valid : replays.all (Replay.checked high horizon) = true) (age : Nat) (inside : age ≤ horizon)
    (apart : ∀ tick < age,
      (replays.map fun replay => finitePattern (replay.frame tick)).Pairwise OppositeCorners) :
    evolve (rule high) age (replayView replays 0) = replayView replays age := by
  have exactReplay (replay : Replay) (mem : replay ∈ replays) (tick : Nat) (early : tick ≤ horizon) :
      evolve (rule high) tick (finitePattern (replay.frame 0)) = finitePattern (replay.frame tick) :=
    Replay.exact (List.all_eq_true.mp valid replay mem) tick early
  unfold replayView
  rw [overlay_evolves replays _ age (fun tick before => by
    rw [List.map_congr_left (fun replay mem => exactReplay replay mem tick (by omega))]
    exact apart tick before)]
  exact congrArg overlay (List.map_congr_left fun replay mem => exactReplay replay mem age inside)

theorem stage_exact {high : Bool} {horizon : Nat} {replays : List Replay}
    (checked : checkStage high horizon replays = true) (age : Nat) (inside : age ≤ horizon) :
    evolve (rule high) age (replayView replays 0) = replayView replays age := by
  obtain ⟨valid,apart⟩ := Bool.and_eq_true_iff.mp checked
  exact replay_overlay valid age inside fun tick early =>
    (separation_iff Replay.frame horizon replays).mp apart tick (by omega)

private def scanFirst (test : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | remaining+1, age => if test age then some age else scanFirst test remaining (age+1)

private theorem scanFirst_spec (test : Nat → Bool) (remaining age : Nat) :
    First (fun t => age ≤ t ∧ t < age+remaining ∧ test t = true) (scanFirst test remaining age) := by
  induction remaining generalizing age with
  | zero => intro t hit; omega
  | succ remaining ih =>
    by_cases hit : test age = true
    · rw [scanFirst,if_pos hit]
      exact ⟨⟨by omega,by omega,hit⟩,fun t early found => by omega⟩
    · rw [scanFirst,if_neg hit]
      have later := ih (age+1)
      have same (t : Nat) :
          (age ≤ t ∧ t < age+(remaining+1) ∧ test t = true) ↔
          (age+1 ≤ t ∧ t < age+1+remaining ∧ test t = true) := by
        constructor
        · rintro ⟨lo,hi,yes⟩
          have strict : age < t := by
            by_cases eq : t = age
            · exact (hit (eq ▸ yes)).elim
            · omega
          exact ⟨by omega,by omega,yes⟩
        · rintro ⟨lo,hi,yes⟩
          exact ⟨by omega,by omega,yes⟩
      cases answer : scanFirst test remaining (age+1) with
      | none =>
        rw [answer] at later
        exact fun t found => later t ((same t).mp found)
      | some t =>
        rw [answer] at later
        exact ⟨(same t).mpr later.1,fun u early found => later.2 u early ((same u).mp found)⟩

def firstCross (horizon : Nat) (replays : List Replay) : Option Nat :=
  scanFirst (fun tick => !noCross (fun replay => replay.frame tick) replays) horizon 0

/-- Diagnose the first age at which the recorded partition loses its
    geometric isolation. The failure can occur after a clean initial cut. -/
theorem firstCross_spec (horizon : Nat) (replays : List Replay) :
    First (fun tick => tick < horizon ∧
      ¬ (replays.map fun replay => finitePattern (replay.frame tick)).Pairwise OppositeCorners)
      (firstCross horizon replays) := by
  have spec := scanFirst_spec (fun tick => !noCross (fun replay => replay.frame tick) replays) horizon 0
  have same (tick : Nat) :
      (0 ≤ tick ∧ tick < 0+horizon ∧ (!noCross (fun replay => replay.frame tick) replays) = true) ↔
      (tick < horizon ∧ ¬ (replays.map fun replay => finitePattern (replay.frame tick)).Pairwise OppositeCorners) := by
    simp only [Nat.zero_le,Nat.zero_add,true_and,Bool.not_eq_true',← noCross_iff,Bool.eq_false_iff]
  change First _ (firstCross horizon replays) at spec
  cases h : firstCross horizon replays with
  | none =>
    rw [h] at spec
    exact fun t hit => spec t ((same t).mpr hit)
  | some t =>
    rw [h] at spec
    exact ⟨(same t).mp spec.1,fun u early hit => spec.2 u early ((same u).mpr hit)⟩

theorem checkStage_iff (high : Bool) (horizon : Nat) (replays : List Replay) :
    checkStage high horizon replays = true ↔
      replays.all (Replay.checked high horizon) = true ∧ firstCross horizon replays = none := by
  rw [checkStage,Bool.and_eq_true_iff,separation_iff]
  apply and_congr_right'
  have diag := firstCross_spec horizon replays
  cases found : firstCross horizon replays with
  | none =>
    rw [found] at diag
    exact ⟨fun _ => rfl,fun _ tick early =>
      Classical.byContradiction fun close => diag tick ⟨early,close⟩⟩
  | some limit =>
    rw [found] at diag
    exact ⟨fun apart => (diag.1.2 (apart limit diag.1.1)).elim,fun impossible => by cases impossible⟩

/-- The supplied local replays remain exact up to and including the first
    cross-zone candidate. Their recorded suffix need not be jointly valid. -/
theorem stage_until_cross {high : Bool} {horizon : Nat} {replays : List Replay}
    (valid : replays.all (Replay.checked high horizon) = true) (age : Nat) (inside : age ≤ horizon)
    (within : ∀ limit, firstCross horizon replays = some limit → age ≤ limit) :
    evolve (rule high) age (replayView replays 0) = replayView replays age := by
  apply replay_overlay valid age inside
  intro tick early
  apply Classical.byContradiction
  intro close
  have diag := firstCross_spec horizon replays
  cases found : firstCross horizon replays with
  | none =>
    rw [found] at diag
    exact diag tick ⟨by omega,close⟩
  | some limit =>
    rw [found] at diag
    have bound := within limit found
    exact diag.2 tick (by omega) ⟨by omega,close⟩

/-- A diagnosed contact can change the partition at the exact physical
    state, regardless of whether any of the affected zones are periodic. -/
theorem splice_at_cross {high : Bool} {horizon cut afterHorizon : Nat} {first after : List Replay}
    (valid : first.all (Replay.checked high horizon) = true) (cross : firstCross horizon first = some cut)
    (late : checkStage high afterHorizon after = true) (handoff : checkHandoff first cut after = true)
    (age : Nat) (inside : age ≤ afterHorizon) :
    evolve (rule high) (cut+age) (replayView first 0) = replayView after age := by
  have diag := firstCross_spec horizon first
  rw [cross] at diag
  rw [evolve_add,stage_until_cross valid cut (Nat.le_of_lt diag.1.1)
    (fun limit hit => by rw [cross,Option.some.injEq] at hit; omega),
    (checkHandoff_exact first cut after).mp handoff,stage_exact late age inside]

/-- Consecutive stages may use different partitions. The common finite
    configuration is the only information passed at their boundary. -/
theorem splice_stages {high : Bool} {firstHorizon afterHorizon : Nat} {first after : List Replay}
    (early : checkStage high firstHorizon first = true) (late : checkStage high afterHorizon after = true)
    (handoff : replayView first firstHorizon = replayView after 0)
    (age : Nat) (inside : age ≤ afterHorizon) :
    evolve (rule high) (firstHorizon+age) (replayView first 0) = replayView after age := by
  rw [evolve_add,stage_exact early firstHorizon (Nat.le_refl _),handoff,stage_exact late age inside]

/-- Complete for the geometric isolation predicate on the supplied finite
    transcripts. It checks every concurrent frame before the endpoint. -/
def checkSeparation (period clock horizon : Nat) (zones : List Zone) : Bool :=
  separation (fun zone => zone.worldFrame period clock) horizon zones

theorem checkSeparation_iff (period clock horizon : Nat) (zones : List Zone) :
    checkSeparation period clock horizon zones = true ↔
      ∀ tick < horizon, (zones.map fun zone => finitePattern (zone.worldFrame period clock tick)).Pairwise OppositeCorners := by
  exact separation_iff (fun zone => zone.worldFrame period clock) horizon zones

/-- All read and write boundaries of a collision batch are checked with
    local transcripts. The scheduler handles the variable flight time. -/
def checked (high : Bool) (period clock horizon after : Nat) (zones : List Zone) : Bool :=
  ((contactClock period (incoming zones)) == some clock) &&
    (incoming zones).all (PlacedTrack.checked high period) &&
    zones.all (Zone.checked high period clock horizon after) &&
    checkSeparation period clock horizon zones

theorem evolve_through_batch {high : Bool} {period clock horizon after : Nat} {zones : List Zone}
    (good : checked high period clock horizon after zones = true) (positive : 0 < period)
    (age : Nat) (inside : age ≤ horizon) :
    evolve (rule high) (clock+age) (placedSeed (incoming zones)) = view period clock age zones := by
  obtain ⟨previous,apart⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨before,localGood⟩ := Bool.and_eq_true_iff.mp previous
  obtain ⟨event,valid⟩ := Bool.and_eq_true_iff.mp before
  have exactZone (zone : Zone) (mem : zone ∈ zones) (tick : Nat) (early : tick ≤ horizon) :
      evolve (rule high) tick (finitePattern (zone.worldFrame period clock 0)) =
        finitePattern (zone.worldFrame period clock tick) :=
    Zone.replay_exact (List.all_eq_true.mp localGood zone mem) tick early
  have cut := placed_cut (List.all_eq_true.mp valid) positive (clock := clock) (fun t hit => by
    rw [beq_iff_eq.mp event,Option.some.injEq] at hit
    omega)
  rw [evolve_add,cut,← view_at_cut]
  unfold view
  rw [overlay_evolves zones _ age (fun tick before => by
    have frames := (checkSeparation_iff period clock horizon zones).mp apart tick (by omega)
    rw [List.map_congr_left (fun zone mem => exactZone zone mem tick (by omega))]
    exact frames)]
  exact congrArg overlay (List.map_congr_left fun zone mem => exactZone zone mem age inside)

theorem outgoing_checked {high : Bool} {period clock horizon after : Nat} {zones : List Zone}
    (good : checked high period clock horizon after zones = true) {track : PlacedTrack} (listed : track ∈ outgoing zones) :
    track.checked high after = true := by
  obtain ⟨zone,present,inside⟩ := List.mem_flatMap.mp listed
  have localGood := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2
  exact Zone.exit_checked (List.all_eq_true.mp localGood zone present) inside

/-- The endpoint of the simultaneous bounded replay is a new list of
    periodic certificates on the same physical plane. -/
theorem batch_exit {high : Bool} {period clock horizon after : Nat} {zones : List Zone}
    (good : checked high period clock horizon after zones = true) (positive : 0 < period) :
    evolve (rule high) (clock+horizon) (placedSeed (incoming zones)) = placedSeed (outgoing zones) := by
  rw [evolve_through_batch good positive horizon (Nat.le_refl _)]
  unfold view placedSeed outgoing
  rw [List.flatMap_def,overlay_groups]
  apply congrArg overlay
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro zone mem
  exact Zone.exit_exact (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2 zone mem)

theorem batch_then_flight {high : Bool} {period clock horizon after : Nat} {zones : List Zone}
    (good : checked high period clock horizon after zones = true) (positive : 0 < period) (nextPositive : 0 < after)
    (age : Nat) (within : ∀ limit, contactClock after (outgoing zones) = some limit → age ≤ limit) :
    evolve (rule high) (clock+horizon+age) (placedSeed (incoming zones)) =
      finitePattern ((outgoing zones).flatMap (PlacedTrack.frame after age)) := by
  rw [evolve_add,batch_exit good positive]
  exact placed_cut (fun _ => outgoing_checked good) nextPositive within

/-- The exit of a verified batch is an exact read boundary for the next
    batch. No assumptions on the intervening absolute clock are needed. -/
theorem batch_then_batch {high : Bool} {period clock horizon after nextClock nextHorizon endPeriod : Nat}
    {first next : List Zone}
    (good : checked high period clock horizon after first = true) (positive : 0 < period)
    (joined : placedSeed (outgoing first) = placedSeed (incoming next))
    (second : checked high after nextClock nextHorizon endPeriod next = true) (nextPositive : 0 < after) :
    evolve (rule high) ((clock+horizon)+(nextClock+nextHorizon)) (placedSeed (incoming first)) =
      placedSeed (outgoing next) := by
  rw [evolve_add,batch_exit good positive,joined,batch_exit second nextPositive]

end CVLab.CollisionZones

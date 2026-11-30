import CVLab.MovingCutCertificate
import CVLab.StencilCorners

namespace CVLab.PeriodicContact

/-- A result gives the first witness, or certifies that there is none. -/
def First (test : Nat → Prop) : Option Nat → Prop
  | none => ∀ k, ¬ test k
  | some k => test k ∧ ∀ earlier, earlier < k → ¬ test earlier

private structure Window where
  lower : Int
  upper : Option Int

private def Window.contains (window : Window) (k : Int) : Prop :=
  window.lower ≤ k ∧ (window.upper.elim True fun hi => k ≤ hi)

private def axis (radius origin velocity : Int) : Window :=
  if 0 < velocity then ⟨-((radius+origin)/velocity),some ((radius-origin)/velocity)⟩
  else if velocity < 0 then ⟨-((radius-origin)/(-velocity)),some ((radius+origin)/(-velocity))⟩
  else if -radius ≤ origin ∧ origin ≤ radius then ⟨0,none⟩ else ⟨1,some 0⟩

private theorem positive_axis {radius origin velocity k : Int} (forward : 0 < velocity) :
    (⟨-((radius+origin)/velocity),some ((radius-origin)/velocity)⟩ : Window).contains k ↔
      -radius ≤ origin+k*velocity ∧ origin+k*velocity ≤ radius := by
  change -((radius+origin)/velocity) ≤ k ∧ k ≤ (radius-origin)/velocity ↔ _
  have lower : -((radius+origin)/velocity) ≤ k ↔ (-k)*velocity ≤ radius+origin := by
    rw [← Int.le_ediv_iff_mul_le forward]
    omega
  rw [lower,Int.le_ediv_iff_mul_le forward,Int.neg_mul]
  omega

private theorem axis_spec (radius origin velocity : Int) (k : Nat) :
    (axis radius origin velocity).contains k ↔ -radius ≤ origin+k*velocity ∧ origin+k*velocity ≤ radius := by
  unfold axis
  by_cases forward : 0 < velocity
  · rw [if_pos forward]
    exact positive_axis forward
  · rw [if_neg forward]
    by_cases backward : velocity < 0
    · rw [if_pos backward]
      have rising : 0 < -velocity := by omega
      have reflected := positive_axis (radius := radius) (origin := -origin) (k := (k : Int)) rising
      simp only [Int.add_neg_eq_sub,Int.mul_neg,show radius-(-origin) = radius+origin by omega] at reflected
      rw [reflected]
      constructor <;> intro h <;> omega
    · rw [if_neg backward,show velocity = 0 by omega]
      by_cases inside : -radius ≤ origin ∧ origin ≤ radius
      · simp [inside,Window.contains]
      · rw [if_neg inside]
        change ((1 : Int) ≤ (k : Int) ∧ (k : Int) ≤ 0) ↔
          -radius ≤ origin+(k : Int)*0 ∧ origin+(k : Int)*0 ≤ radius
        simp only [Int.mul_zero,Int.add_zero]
        constructor
        · intro h
          omega
        · intro hits
          exact (inside hits).elim

private def Window.permits (window : Window) (k : Int) : Bool :=
  window.upper.elim true (fun hi => decide (k ≤ hi))

private theorem Window.permits_spec (window : Window) (k : Int) :
    window.permits k = true ↔ window.upper.elim True (fun hi => k ≤ hi) := by
  cases window with
  | mk lo hi => cases hi <;> simp [Window.permits]

private def rectangle (rx ry : Int) (origin velocity : Point) : Option Nat :=
  let x := axis rx origin.1 velocity.1
  let y := axis ry origin.2 velocity.2
  let age := (max x.lower y.lower).toNat
  if x.permits age && y.permits age then some age else none

private theorem rectangle_spec (rx ry : Int) (origin velocity : Point) :
    First (fun k => (-rx ≤ origin.1+(k : Int)*velocity.1 ∧ origin.1+(k : Int)*velocity.1 ≤ rx) ∧
      (-ry ≤ origin.2+(k : Int)*velocity.2 ∧ origin.2+(k : Int)*velocity.2 ≤ ry))
      (rectangle rx ry origin velocity) := by
  let x := axis rx origin.1 velocity.1
  let y := axis ry origin.2 velocity.2
  let age := (max x.lower y.lower).toNat
  let fits := fun k : Nat => x.contains k ∧ y.contains k
  have reading (k : Nat) : fits k ↔
      (-rx ≤ origin.1+(k : Int)*velocity.1 ∧ origin.1+(k : Int)*velocity.1 ≤ rx) ∧
      (-ry ≤ origin.2+(k : Int)*velocity.2 ∧ origin.2+(k : Int)*velocity.2 ≤ ry) :=
    and_congr (axis_spec _ _ _ _) (axis_spec _ _ _ _)
  have xlo := Int.le_max_left x.lower y.lower
  have ylo := Int.le_max_right x.lower y.lower
  have less {k : Nat} (inside : fits k) : age ≤ k := by
    have lo := inside.1.1
    have hi := inside.2.1
    change (max x.lower y.lower).toNat ≤ k
    rw [Int.max_def]
    split <;> omega
  have permits {k : Nat} (inside : fits k) :
      (x.permits age && y.permits age) = true := by
    have before := less inside
    have inX := inside.1.2
    have inY := inside.2.2
    apply Bool.and_eq_true_iff.mpr
    refine ⟨(x.permits_spec _).mpr ?_,(y.permits_spec _).mpr ?_⟩
    · cases equal : x.upper with
      | none => trivial
      | some upper =>
        rw [equal] at inX
        change (age : Int) ≤ upper
        change (k : Int) ≤ upper at inX
        omega
    · cases equal : y.upper with
      | none => trivial
      | some upper =>
        rw [equal] at inY
        change (age : Int) ≤ upper
        change (k : Int) ≤ upper at inY
        omega
  change First _ (if x.permits age && y.permits age then some age else none)
  by_cases allowed : (x.permits age && y.permits age) = true
  · rw [if_pos allowed]
    obtain ⟨allowedX,allowedY⟩ := Bool.and_eq_true_iff.mp allowed
    have atAge : fits age := ⟨⟨by unfold age; omega,(x.permits_spec _).mp allowedX⟩,
      ⟨by unfold age; omega,(y.permits_spec _).mp allowedY⟩⟩
    exact ⟨(reading age).mp atAge,fun k earlier tick => by have h := less ((reading k).mpr tick); omega⟩
  · rw [if_neg allowed]
    exact fun k inside => allowed (permits ((reading k).mpr inside))

def earliest : Option Nat → Option Nat → Option Nat
  | none, b => b
  | some a, none => some a
  | some a, some b => some (min a b)

theorem earliest_spec {A B : Nat → Prop} {a b : Option Nat} (left : First A a) (right : First B b) :
    First (fun k => A k ∨ B k) (earliest a b) := by
  cases a with
  | none =>
    cases b with
    | none => exact fun k hit => hit.elim (left k) (right k)
    | some b => exact ⟨Or.inr right.1,fun k h hit => hit.elim (left k) (right.2 k h)⟩
  | some a =>
    cases b with
    | none => exact ⟨Or.inl left.1,fun k h hit => hit.elim (left.2 k h) (right k)⟩
    | some b =>
      change (A (min a b) ∨ B (min a b)) ∧ _
      have beforeA := Nat.min_le_left a b
      have beforeB := Nat.min_le_right a b
      refine ⟨?_,fun k earlier hit => hit.elim (left.2 k (by omega)) (right.2 k (by omega))⟩
      by_cases h : a ≤ b
      · rw [Nat.min_eq_left h]; exact Or.inl left.1
      · rw [Nat.min_eq_right (by omega)]; exact Or.inr right.1

/-- Two sites could mix a Moore update unless they are opposite corners. -/
def UnsafePair (a b : Point) : Prop :=
  within 2 a b ∧ ¬ ((a.1-b.1 = 2 ∨ a.1-b.1 = -2) ∧ (a.2-b.2 = 2 ∨ a.2-b.2 = -2))

/-- First unsafe encounter of two tracks, by intersecting integer flight
    intervals. Opposite corners are allowed by Life and HighLife. -/
def firstPair (a b d e : Point) : Option Nat :=
  earliest (rectangle 1 2 (sub a b) (sub d e)) (rectangle 2 1 (sub a b) (sub d e))

private theorem first_iff {A B : Nat → Prop} {value : Option Nat} (same : ∀ k, A k ↔ B k) :
    First A value → First B value := by
  cases value with
  | none => exact fun h k seen => h k ((same k).mpr seen)
  | some k => exact fun h => ⟨(same k).mp h.1,fun j past seen => h.2 j past ((same j).mpr seen)⟩

theorem firstPair_spec (a b d e : Point) :
    First (fun k => UnsafePair (PeriodicPiece.view d k a) (PeriodicPiece.view e k b)) (firstPair a b d e) := by
  apply first_iff _ (earliest_spec (rectangle_spec 1 2 (sub a b) (sub d e)) (rectangle_spec 2 1 (sub a b) (sub d e)))
  intro k
  simp only [UnsafePair,PeriodicPiece.view,PeriodicPiece.displacement,add,sub,Prod.fst,Prod.snd,Int.mul_sub]
  omega

private def firstAmong {α : Type} (search : α → Option Nat) : List α → Option Nat
  | [] => none
  | head::tail => earliest (search head) (firstAmong search tail)

private theorem firstAmong_spec {α : Type} {search : α → Option Nat} {test : α → Nat → Prop}
    (indices : List α) (each : ∀ a ∈ indices, First (test a) (search a)) :
    First (fun k => ∃ a ∈ indices, test a k) (firstAmong search indices) := by
  induction indices with
  | nil => simp [First,firstAmong]
  | cons head tail ih =>
    apply first_iff _ (earliest_spec (each head List.mem_cons_self)
      (ih fun a mem => each a (List.mem_cons_of_mem _ mem)))
    intro k
    constructor
    · rintro (now | ⟨a,here,later⟩)
      · exact ⟨head,List.mem_cons_self,now⟩
      · exact ⟨a,List.mem_cons_of_mem _ here,later⟩
    · rintro ⟨a,here,later⟩
      rcases List.mem_cons.mp here with rfl | inTail
      · exact Or.inl later
      · exact Or.inr ⟨a,inTail,later⟩

private theorem phaseFirst_spec {test : Nat → Prop} {answer : Option Nat}
    (period phase : Nat) (first : First test answer) :
    First (fun t => ∃ k, t = period*k+phase ∧ test k) (answer.map fun k => period*k+phase) := by
  cases answer with
  | none => rintro _ ⟨k,_,here⟩; exact first k here
  | some k =>
    refine ⟨⟨k,rfl,first.1⟩,?_⟩
    rintro t early ⟨j,rfl,occurs⟩
    apply first.2 j _ occurs
    by_cases before : j < k
    · exact before
    · have monotone := Nat.mul_le_mul_left period (by omega : k ≤ j)
      change period*j+phase < period*k+phase at early
      omega

/-- Search the recorded phase supports. The search enumerates stencil
    vertex pairs, with no iteration over the time until their encounter. -/
def firstContact (period : Nat) (a b : PeriodicPieceCertificate) : Option Nat :=
  firstAmong (fun phase => firstAmong (fun p => firstAmong (fun q =>
    (firstPair p q a.piece.drift b.piece.drift).map fun k => period*k+phase) (b.phaseCells phase))
    (a.phaseCells phase)) (List.range period)

def UnsafeAt (period : Nat) (a b : PeriodicPieceCertificate) (time : Nat) : Prop :=
  ∃ p ∈ a.phaseCells (time%period), ∃ q ∈ b.phaseCells (time%period),
    UnsafePair (PeriodicPiece.view a.piece.drift (time/period) p) (PeriodicPiece.view b.piece.drift (time/period) q)

theorem firstContact_spec (period : Nat) (positive : 0 < period) (a b : PeriodicPieceCertificate) :
    First (UnsafeAt period a b) (firstContact period a b) := by
  have all : First (fun t => ∃ phase ∈ List.range period, ∃ p ∈ a.phaseCells phase, ∃ q ∈ b.phaseCells phase,
      ∃ k, t = period*k+phase ∧ UnsafePair (PeriodicPiece.view a.piece.drift k p) (PeriodicPiece.view b.piece.drift k q))
      (firstContact period a b) :=
    firstAmong_spec _ fun phase _ => firstAmong_spec _ fun p _ => firstAmong_spec _ fun q _ =>
      phaseFirst_spec period phase (firstPair_spec p q a.piece.drift b.piece.drift)
  apply first_iff _ all
  intro time
  constructor
  · rintro ⟨phase,inRange,p,hasP,q,hasQ,k,rfl,encounter⟩
    have small := List.mem_range.mp inRange
    have div : (period*k+phase)/period = k := by
      rw [Nat.mul_add_div (by omega : 0 < period),Nat.div_eq_of_lt small,Nat.add_zero]
    have mod : (period*k+phase)%period = phase := by simp [Nat.add_mod,Nat.mod_eq_of_lt small]
    unfold UnsafeAt
    rw [mod,div]
    exact ⟨p,hasP,q,hasQ,encounter⟩
  · rintro ⟨p,hasP,q,hasQ,encounter⟩
    exact ⟨time%period,List.mem_range.mpr (Nat.mod_lt _ positive),p,hasP,q,hasQ,time/period,
      by have elapsed := Nat.mod_add_div time period; omega,encounter⟩

theorem period_frame {a : PeriodicPieceCertificate} {box : PlanarRaster} {high : Bool} {period : Nat}
    (checked : a.checked box high period = true) (periodPositive : 0 < period) (time : Nat) :
    evolve (PlanarRaster.rasterRule high) time (finitePattern a.piece.cells) =
      finitePattern ((a.phaseCells (time%period)).map (PeriodicPiece.view a.piece.drift (time/period))) := by
  have quiet : PlanarRaster.rasterRule high false 0 = false := by cases high <;> decide
  let k := time/period
  let phase := time%period
  have still : phase < period := Nat.mod_lt _ periodPositive
  have run := evolve_periodic_overlay quiet period [a.piece]
    (fun piece member => by simpa only [List.mem_singleton.mp member] using a.checked_returns checked)
    (fun _ _ _ => by simp) k phase (Nat.le_of_lt still)
  have single (cfg : Config) : overlay [cfg] = cfg := by funext p; simp [overlay,configOr,emptyConfig]
  simp only [List.map_cons,List.map_nil,single] at run
  have elapsed : period*k+phase = time := by
    dsimp [k,phase]
    have clock := Nat.mod_add_div time period
    omega
  rw [elapsed,PeriodicPiece.atPhase,a.checked_phase checked still,← translate_finitePattern] at run
  exact run

/-- Until the first potentially mixed stencil, the two actual plane
    evolutions can be computed independently. At the boundary itself,
    the current layers are still exact and can seed a local collision. -/
theorem evolve_until_contact {a b : PeriodicPieceCertificate} {box : PlanarRaster} {high : Bool} {period : Nat}
    (goodA : a.checked box high period = true) (goodB : b.checked box high period = true) (positive : 0 < period)
    (time : Nat) (early : ∀ limit, firstContact period a b = some limit → time ≤ limit) :
    let rule := PlanarRaster.rasterRule high
    evolve rule time (configOr (finitePattern a.piece.cells) (finitePattern b.piece.cells)) =
      configOr (evolve rule time (finitePattern a.piece.cells)) (evolve rule time (finitePattern b.piece.cells)) := by
  have supported : PlanarRaster.rasterRule high = life ∨ PlanarRaster.rasterRule high = highLife := by
    cases high
    · exact Or.inl rfl
    · exact Or.inr rfl
  apply evolve_configOr_until_oppositeCorners supported
  intro tick before p q hp hq close
  rw [period_frame goodA positive] at hp
  rw [period_frame goodB positive] at hq
  obtain ⟨first,listedA,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hp)
  obtain ⟨second,listedB,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hq)
  have clear : ¬ UnsafeAt period a b tick := by
    have correct := firstContact_spec period positive a b
    cases hit : firstContact period a b with
    | none => rw [hit] at correct; exact correct tick
    | some limit =>
      rw [hit] at correct
      exact correct.2 tick (Nat.lt_of_lt_of_le before (early limit hit))
  exact Classical.byContradiction fun incompatible => clear ⟨first,listedA,second,listedB,close,incompatible⟩

/-- Schedule the first candidate across a finite family of certified tracks. -/
def firstGroup (period : Nat) : List PeriodicPieceCertificate → Option Nat
  | [] => none
  | head::tail => earliest (firstAmong (firstContact period head) tail) (firstGroup period tail)

def GroupUnsafeAt (period : Nat) : List PeriodicPieceCertificate → Nat → Prop
  | [], _ => False
  | head::tail, tick => (∃ other ∈ tail, UnsafeAt period head other tick) ∨ GroupUnsafeAt period tail tick

theorem firstGroup_spec (period : Nat) (positive : 0 < period) (pieces : List PeriodicPieceCertificate) :
    First (GroupUnsafeAt period pieces) (firstGroup period pieces) := by
  induction pieces with
  | nil => exact fun _ => id
  | cons head tail later =>
    exact earliest_spec (firstAmong_spec tail fun other _ => firstContact_spec period positive head other) later

private theorem clear_before {W : Nat → Prop} {answer : Option Nat} (sound : First W answer)
    (time tick : Nat) (before : tick < time) (early : ∀ limit, answer = some limit → time ≤ limit) : ¬ W tick := by
  cases answer with
  | none => exact sound tick
  | some limit => exact sound.2 tick (Nat.lt_of_lt_of_le before (early limit rfl))

private theorem frames_are_compatible {box : PlanarRaster} {high : Bool} {period : Nat}
    (pieces : List PeriodicPieceCertificate) (valid : ∀ a ∈ pieces, a.checked box high period = true)
    (positive : 0 < period) (tick : Nat) (clear : ¬ GroupUnsafeAt period pieces tick) :
    (pieces.map fun a => evolve (PlanarRaster.rasterRule high) tick (finitePattern a.piece.cells)).Pairwise OppositeCorners := by
  induction pieces with
  | nil => exact .nil
  | cons head tail ih =>
    rw [List.pairwise_map,List.pairwise_cons]
    refine ⟨?_,List.pairwise_map.mp (ih (fun a member => valid a (List.mem_cons_of_mem _ member))
      (fun unsafeTail => clear (Or.inr unsafeTail)))⟩
    intro other inTail p q liveP liveQ close
    rw [period_frame (valid head List.mem_cons_self) positive] at liveP
    rw [period_frame (valid other (List.mem_cons_of_mem _ inTail)) positive] at liveQ
    obtain ⟨a,hasA,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp liveP)
    obtain ⟨b,hasB,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp liveQ)
    exact Classical.byContradiction fun bad => clear (Or.inl ⟨other,inTail,a,hasA,b,hasB,close,bad⟩)

/-- The group scheduler admits a simultaneous cut of all component
    histories, even for different integer drift vectors. -/
theorem evolve_group_until_contact {box : PlanarRaster} {high : Bool} {period : Nat}
    (pieces : List PeriodicPieceCertificate) (valid : ∀ a ∈ pieces, a.checked box high period = true)
    (positive : 0 < period) (time : Nat) (early : ∀ limit, firstGroup period pieces = some limit → time ≤ limit) :
    let rule := PlanarRaster.rasterRule high
    evolve rule time (overlay (pieces.map fun a => finitePattern a.piece.cells)) =
      overlay (pieces.map fun a => evolve rule time (finitePattern a.piece.cells)) := by
  have supported : PlanarRaster.rasterRule high = life ∨ PlanarRaster.rasterRule high = highLife := by
    cases high
    · exact Or.inl rfl
    · exact Or.inr rfl
  induction time with
  | zero => rfl
  | succ tick previous =>
    have compatible := frames_are_compatible pieces valid positive tick
      (clear_before (firstGroup_spec period positive pieces) (tick+1) tick (by omega) early)
    dsimp only
    rw [evolve,previous (fun limit hit => by have bound := early limit hit; omega),
      step_overlay_oppositeCorners supported _ compatible,List.map_map]
    rfl

/-- Materialize the finite supports at a proposed collision cut. -/
def cutCells (period : Nat) (pieces : List PeriodicPieceCertificate) (clock : Nat) : List Point :=
  pieces.flatMap fun part =>
    (part.phaseCells (clock%period)).map (PeriodicPiece.view part.piece.drift (clock/period))

private theorem cutCells_overlay (period : Nat) (pieces : List PeriodicPieceCertificate) (clock : Nat) :
    finitePattern (cutCells period pieces clock) =
      overlay (pieces.map fun part =>
        finitePattern ((part.phaseCells (clock%period)).map (PeriodicPiece.view part.piece.drift (clock/period)))) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [overlay_live]
  simp only [cutCells,finitePattern,List.contains_iff_mem,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨part,found,active⟩
    exact ⟨_,⟨part,found,rfl⟩,List.contains_iff_mem.mpr (List.mem_map.mpr active)⟩
  · rintro ⟨_,⟨part,found,rfl⟩,active⟩
    exact ⟨part,found,List.mem_map.mp (List.contains_iff_mem.mp active)⟩

/-- The first scheduled cut feeds a checked local continuation. Its finite
    replay and outgoing periodic phases give an exact later point query. -/
theorem resume_after_contact {box continuationBox : PlanarRaster} {high : Bool} {period clock : Nat}
    (pieces : List PeriodicPieceCertificate) (valid : ∀ a ∈ pieces, a.checked box high period = true)
    (positive : 0 < period) (event : firstGroup period pieces = some clock)
    (continuation : MovingCutCertificate) (passed : continuation.checked continuationBox high (cutCells period pieces clock) = true)
    (nextPeriod : 0 < continuation.period) (age : Nat) :
    evolve (PlanarRaster.rasterRule high) (clock+age) (overlay (pieces.map fun a => finitePattern a.piece.cells)) =
      continuation.frame continuationBox high (cutCells period pieces clock) age := by
  have cut := evolve_group_until_contact pieces valid positive clock (fun limit atLimit => by
    rw [event,Option.some.injEq] at atLimit
    omega)
  rw [evolve_add,cut,← MovingCutCertificate.frame_exact passed nextPeriod]
  apply congrArg (evolve (PlanarRaster.rasterRule high) age)
  rw [cutCells_overlay]
  apply congrArg overlay
  exact List.map_congr_left fun part member => period_frame (valid part member) positive clock

end CVLab.PeriodicContact

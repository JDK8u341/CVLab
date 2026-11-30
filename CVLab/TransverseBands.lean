import CVLab.DiagonalGliderLanes
import CVLab.MovingCutCertificate
import CVLab.StencilCorners

namespace CVLab

structure TransverseBand where
  lo : Int
  hi : Int

def TransverseBand.contains (band : TransverseBand) (p : Point) : Prop :=
  band.lo ≤ transverse p ∧ transverse p ≤ band.hi

instance (band : TransverseBand) (p : Point) : Decidable (band.contains p) := by
  unfold TransverseBand.contains
  infer_instance

def TransverseBand.Bounded (band : TransverseBand) (input : Config) : Prop :=
  ∀ p, input p = true → band.contains p

def TransverseBand.move (band : TransverseBand) (amount : Int) : TransverseBand :=
  ⟨band.lo+amount,band.hi+amount⟩

theorem TransverseBand.weaken {a b : TransverseBand} {p : Point} (lo : b.lo ≤ a.lo) (hi : a.hi ≤ b.hi)
    (inside : a.contains p) : b.contains p :=
  ⟨Int.le_trans lo inside.1,Int.le_trans inside.2 hi⟩

theorem TransverseBand.Bounded.union {band : TransverseBand} {a b : Config}
    (left : band.Bounded a) (right : band.Bounded b) : band.Bounded (configOr a b) := fun p live =>
  (Bool.or_eq_true_iff.mp live).elim (left p) (right p)

theorem TransverseBand.move_iff (band : TransverseBand) (delta p : Point) :
    (band.move (transverse delta)).contains p ↔ band.contains (sub p delta) := by
  simp only [TransverseBand.contains,TransverseBand.move,transverse,sub,Prod.fst,Prod.snd]
  omega

theorem TransverseBand.Bounded.translate {band : TransverseBand} {input : Config} (bound : band.Bounded input) (delta : Point) :
    (band.move (transverse delta)).Bounded (shift delta input) := fun p live =>
  (band.move_iff delta p).mpr (bound _ live)

theorem TransverseBand.Bounded.shiftDiagonal {band : TransverseBand} {input : Config}
    (bound : band.Bounded input) (offset : Int) : band.Bounded (shift (offset,offset) input) := by
  have moved := bound.translate (offset,offset)
  have same : band.move (transverse (offset,offset)) = band := by
    cases band
    simp [TransverseBand.move,transverse]
  rw [same] at moved
  exact moved

/-- Fixed finite check for supports whose displacement has no transverse component. -/
def MovingCutCertificate.tracksFit (tracks : List PeriodicPieceCertificate)
    (period : Nat) (band : TransverseBand) : Bool :=
  tracks.all fun part => (part.piece.drift.1 == part.piece.drift.2) &&
    (List.range period).all fun phase => (part.phaseCells phase).all fun p => decide (band.contains p)

theorem MovingCutCertificate.layer_bounded {tracks : List PeriodicPieceCertificate} {band : TransverseBand}
    {cycles phase period : Nat} (within : phase < period) (checked : MovingCutCertificate.tracksFit tracks period band = true) :
    band.Bounded (finitePattern (tracks.flatMap fun part =>
      (part.phaseCells phase).map (PeriodicPiece.view part.piece.drift cycles))) := by
  intro p live
  obtain ⟨part,kept,cells⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp live)
  obtain ⟨base,present,rfl⟩ := List.mem_map.mp cells
  obtain ⟨direction,frames⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked part kept)
  have bound := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp frames phase (List.mem_range.mpr within)) base present)
  have same : transverse (PeriodicPiece.view part.piece.drift cycles base) = transverse base := by
    simp only [transverse,PeriodicPiece.view,PeriodicPiece.displacement,add,Prod.fst,Prod.snd,beq_iff_eq.mp direction]
    omega
  simpa only [TransverseBand.contains,same] using bound

theorem MovingCutCertificate.tracksFit_sublist {tracks subset : List PeriodicPieceCertificate}
    (chosen : subset.Sublist tracks) {period : Nat} {band : TransverseBand}
    (checked : tracksFit tracks period band = true) : tracksFit subset period band = true :=
  List.all_eq_true.mpr fun item present => List.all_eq_true.mp checked item (chosen.subset present)

theorem TransverseBand.oppositeCorners {a b : TransverseBand} {left right : Config}
    (lo : a.hi+4 ≤ b.lo) (lhs : a.Bounded left) (rhs : b.Bounded right) : OppositeCorners left right := by
  intro p q liveP liveQ near
  have pBound := (lhs p liveP).2
  have qBound := (rhs q liveQ).1
  unfold transverse at pBound qBound
  omega

/-- Different components may use different bands at every clock tick.
    Only the concurrent bands are compared when composing the traces. -/
theorem evolve_overlay_bands {α : Type} {rule : Rule} (supported : rule = life ∨ rule = highLife)
    (parts : List α) (initial : α → Config) (band : α → Nat → TransverseBand)
    (bounds : ∀ a ∈ parts, ∀ tick, (band a tick).Bounded (evolve rule tick (initial a)))
    (apart : ∀ tick, parts.Pairwise (fun a b => (band a tick).hi+4 ≤ (band b tick).lo))
    (tick : Nat) :
    evolve rule tick (overlay (parts.map initial)) = overlay (parts.map fun a => evolve rule tick (initial a)) := by
  induction tick with
  | zero => rfl
  | succ tick ih =>
    have separated : (parts.map fun a => evolve rule tick (initial a)).Pairwise OppositeCorners :=
      List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {a b} memA memB gap =>
        TransverseBand.oppositeCorners gap (bounds a memA tick) (bounds b memB tick)) (apart tick))
    rw [evolve,ih,step_overlay_oppositeCorners supported _ separated,List.map_map] <;> rfl

/-- A read within one unit of its assigned band cannot see a different
    component when the bands pass the composition check. -/
theorem read_overlay_bands {n : Nat} (views : Fin n → Config) (bands : Fin n → TransverseBand)
    (bounds : ∀ i, (bands i).Bounded (views i))
    (ahead : ∀ i j : Fin n, i.val < j.val → (bands i).hi+4 ≤ (bands j).lo)
    (i : Fin n) (p : Point) (lo : (bands i).lo-1 ≤ transverse p) (hi : transverse p ≤ (bands i).hi+1) :
    overlay ((List.finRange n).map views) p = views i p := by
  apply Bool.eq_iff_iff.mpr
  rw [overlay_live]
  constructor
  · rintro ⟨config,mem,live⟩
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    by_cases same : j.val = i.val
    · rw [Fin.ext same] at live
      exact live
    · have here := bounds j p live
      by_cases earlier : j.val < i.val
      · have gap := ahead j i earlier
        exact False.elim (by have h := here.2; omega)
      · have gap := ahead i j (by omega)
        exact False.elim (by have h := here.1; omega)
  · intro active
    have member : i ∈ List.finRange n := List.mem_iff_getElem.mpr
      ⟨i.val,by simp,by simp⟩
    exact ⟨views i,List.mem_map.mpr ⟨i,member,rfl⟩,active⟩

theorem overlay_groups {α : Type} (groups : List (List α)) (view : α → Config) :
    overlay (groups.flatten.map view) = overlay (groups.map fun group => overlay (group.map view)) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [overlay_live,overlay_live]
  constructor
  · rintro ⟨_,member,live⟩
    obtain ⟨a,found,rfl⟩ := List.mem_map.mp member
    obtain ⟨group,inGroups,inGroup⟩ := List.mem_flatten.mp found
    exact ⟨_,List.mem_map.mpr ⟨group,inGroups,rfl⟩,
      overlay_live.mpr ⟨_,List.mem_map.mpr ⟨a,inGroup,rfl⟩,live⟩⟩
  · rintro ⟨_,member,live⟩
    obtain ⟨group,inGroups,rfl⟩ := List.mem_map.mp member
    obtain ⟨_,inside,here⟩ := overlay_live.mp live
    obtain ⟨a,inGroup,rfl⟩ := List.mem_map.mp inside
    exact ⟨_,List.mem_map.mpr ⟨a,List.mem_flatten.mpr ⟨group,inGroups,inGroup⟩,rfl⟩,here⟩

/-- Nested grouping does not change the plane trace. Inside each group
    the same pairwise checks certify its separately computed evolution. -/
theorem evolve_grouped_bands {α : Type} {rule : Rule} (supported : rule = life ∨ rule = highLife)
    (groups : List (List α)) (initial : α → Config) (band : α → Nat → TransverseBand)
    (bounds : ∀ a ∈ groups.flatten, ∀ tick, (band a tick).Bounded (evolve rule tick (initial a)))
    (apart : ∀ tick, groups.flatten.Pairwise (fun a b => (band a tick).hi+4 ≤ (band b tick).lo))
    (tick : Nat) :
    evolve rule tick (overlay (groups.map fun group => overlay (group.map initial))) =
      overlay (groups.map fun group => evolve rule tick (overlay (group.map initial))) := by
  rw [← overlay_groups groups initial,evolve_overlay_bands supported groups.flatten initial band bounds apart,
    overlay_groups]
  apply congrArg overlay
  apply List.map_congr_left
  intro group mem
  symm
  have included := List.sublist_flatten_of_mem mem
  exact evolve_overlay_bands supported group initial band (fun a seen => bounds a (included.subset seen))
    (fun t => (apart t).sublist included) tick

end CVLab

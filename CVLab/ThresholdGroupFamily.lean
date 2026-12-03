import CVLab.ThresholdGroupCompression

namespace CVLab.ThresholdSeamClosure.GroupBudget

open EndpointSignatures
open Fiber (Geometry)
open Projection (Range)
open IndependentChainConditionalBudget (Port Layout)
open IndependentGliderQueries (Thresholds)

variable {m : Nat} {widths : Fin m → Nat}

/-- A group carries its spacing and the index of a widest bracket. Its admission is checked against the seams. -/
structure Group (widths : Fin m → Nat) where
  lane : Fin m
  piece : Range
  cap : piece.hi ≤ widths lane+1
  gaps : Nat
  place : Placement piece gaps
  widest : Fin gaps
  maximal : ∀ j, (place.gapAt j).gap ≤ (place.gapAt widest).gap

namespace Group

def port (a : Group widths) (i : Fin (a.gaps+1)) : Port widths :=
  ⟨a.lane,⟨a.place.coord i.val,by
    have next := (a.place.inside i.val (Nat.le_of_lt_succ i.isLt)).2
    have limit := a.cap
    omega⟩⟩

def markers (a : Group widths) : List (Port widths) := (List.finRange (a.gaps+1)).map a.port

def ends (a : Group widths) : List (Port widths) := [a.port 0,a.port (Fin.last a.gaps)]

def constraints (a : Group widths) : List (Seam widths) :=
  [⟨a.lane,(a.port a.widest.castSucc).2,a.lane,(a.port 0).2⟩,
   ⟨a.lane,(a.port (Fin.last a.gaps)).2,a.lane,(a.port a.widest.succ).2⟩]

/-- Build a balanced group from its two endpoints and quota, with direct ordinal readout. -/
def fromEnds (lane : Fin m) (r : Range) (cap : r.hi ≤ widths lane+1) (gaps first last : Nat)
    (positive : 0 < gaps) (fits : gaps ≤ last-first)
    (left : EndpointSignatures.Range.Internal r first) (right : EndpointSignatures.Range.Internal r last) :
    Group widths :=
  ⟨lane,r,cap,gaps,balanced gaps first last positive fits left right,⟨0,positive⟩,fun i => by
    have upper := balanced_gap gaps first last positive fits left right i
    have attained := first_gap_max gaps first last positive fits left right
    omega⟩

def balance (a : Group widths) : Group widths :=
  fromEnds a.lane a.piece a.cap a.gaps (a.place.coord 0) (a.place.coord a.gaps)
    (Nat.lt_of_le_of_lt (Nat.zero_le _) a.widest.isLt) a.place.quota_fits
    (a.place.inside 0 (Nat.zero_le _)) (a.place.inside a.gaps (Nat.le_refl _))

@[simp] theorem balance_lane (a : Group widths) : a.balance.lane = a.lane := rfl

@[simp] theorem balance_piece (a : Group widths) : a.balance.piece = a.piece := rfl

def Separate (a b : Group widths) : Prop := a.lane ≠ b.lane ∨ a.piece.hi ≤ b.piece.lo ∨ b.piece.hi ≤ a.piece.lo

theorem Separate.symm {a b : Group widths} (h : a.Separate b) : b.Separate a := by
  rcases h with lane | before | after
  · exact .inl (Ne.symm lane)
  · exact .inr (.inr before)
  · exact .inr (.inl after)

theorem outside_coord (a b : Group widths) (apart : a.Separate b) (i : Fin (b.gaps+1))
    (same : (b.port i).1 = a.lane) : ¬ EndpointSignatures.Range.Internal a.piece (b.port i).2.val := by
  intro middle
  obtain ⟨lo,hi⟩ := middle
  obtain ⟨otherLo,otherHi⟩ := b.place.inside i.val (Nat.le_of_lt_succ i.isLt)
  change a.piece.lo ≤ b.place.coord i.val at lo
  change b.place.coord i.val+1 < a.piece.hi at hi
  rcases apart with lane | before | after
  · exact lane same.symm
  · omega
  · omega

theorem outside_markers (a b : Group widths) (apart : a.Separate b) :
    OutsidePorts a.lane a.piece b.markers := by
  intro p listed same
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp listed
  exact outside_coord a b apart i same

theorem outside_ends (a b : Group widths) (apart : a.Separate b) :
    OutsidePorts a.lane a.piece b.ends := by
  intro p listed
  simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl
  · exact outside_coord a b apart _
  · exact outside_coord a b apart _

private theorem constraint_endpoints (a b : Group widths) (apart : a.Separate b) (e : Seam widths)
    (listed : e ∈ b.constraints) :
    (e.src = a.lane → ¬ EndpointSignatures.Range.Internal a.piece e.trigger.val) ∧
    (e.dst = a.lane → ¬ EndpointSignatures.Range.Internal a.piece e.target.val) := by
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl
  · exact ⟨outside_coord a b apart _,outside_coord a b apart _⟩
  · exact ⟨outside_coord a b apart _,outside_coord a b apart _⟩

theorem survives (seams : List (Seam widths)) (a b : Group widths) (apart : a.Separate b)
    (validA : a.piece ∈ supported seams [] a.lane) (validB : b.piece ∈ supported seams [] b.lane) :
    a.piece ∈ supported (seams ++ b.constraints) [] a.lane := by
  have stays (x : Nat) (found : x ∈ Projection.cuts b.constraints a.lane 0 (widths a.lane+1)) :
      x ≤ a.piece.lo ∨ a.piece.hi ≤ x := by
    obtain ⟨e,listed,edge⟩ := Projection.mem_cut_endpoint _ _ found
    have readings := constraint_endpoints a b apart e listed
    rcases edge with source | target
    · have excluded := readings.1 source.1
      unfold EndpointSignatures.Range.Internal at excluded
      omega
    · have excluded := readings.2 target.1
      unfold EndpointSignatures.Range.Internal at excluded
      omega
  have nonempty := (supported_range seams [] validA).1
  have oldseg : a.piece ∈ Projection.segments seams a.lane 0 (widths a.lane+1) := by
    simpa [pieces,augmented] using supported_piece seams [] validA
  have newseg := Projection.segments_append seams b.constraints a.lane (Nat.zero_le _) oldseg nonempty stays
  have newPiece : a.piece ∈ pieces (seams++b.constraints) [] a.lane := by
    simpa [pieces,augmented] using newseg
  obtain ⟨t,legal,initial⟩ := (supported_exact seams [] a.lane a.piece.lo).mp
    ⟨a.piece,validA,Nat.le_refl _,nonempty⟩
  have found : ∃ u, Legal (seams ++ b.constraints) u ∧ (u a.lane).val = a.piece.lo := by
    by_cases eligible : Legal b.constraints t
    · exact ⟨t,(legal_append ..).mpr ⟨legal,eligible⟩,initial⟩
    have split := gapSeams_exact b.place b.lane validB b.widest t
    change Legal b.constraints t ↔ _ at split
    have notFirst : ¬ (t b.lane).val ≤ b.place.coord 0 := fun low => eligible (split.mpr (.inl low))
    have notLast : ¬ b.place.coord b.gaps < (t b.lane).val := fun hi => eligible (split.mpr (.inr (.inr hi)))
    have firstIn := b.place.inside 0 (Nat.zero_le _)
    have lastIn := b.place.inside b.gaps (Nat.le_refl _)
    have before : b.piece.Has (t b.lane).val :=
      ⟨Nat.le_trans firstIn.1 (Nat.le_of_lt (Nat.lt_of_not_ge notFirst)),
        Nat.lt_of_le_of_lt (Nat.le_of_not_gt notLast) (Nat.lt_of_succ_lt lastIn.2)⟩
    have different : a.lane ≠ b.lane := by
      intro same
      rw [← same,initial] at before
      rcases apart with other | left | right
      · exact other same
      · have := before.1
        omega
      · have := before.2
        omega
    let moved : Fin (widths b.lane+1) :=
      ⟨b.place.coord 0,by have cap := b.cap; have upper := firstIn.2; omega⟩
    let u := setThreshold t b.lane moved
    have value : (u b.lane).val = b.place.coord 0 := by unfold u; rw [set_at]
    have fits : b.piece.Has moved.val := ⟨firstIn.1,Nat.lt_of_succ_lt firstIn.2⟩
    have good := (moveWithin seams [] b.lane (supported_piece seams [] validB) t moved before fits legal).1
    have permitted : Legal b.constraints u :=
      (gapSeams_exact b.place b.lane validB b.widest u).mpr (.inl (Nat.le_of_eq value))
    exact ⟨u,(legal_append ..).mpr ⟨good,permitted⟩,by
      change (setThreshold t b.lane moved a.lane).val = _
      rw [set_other _ _ _ _ different,initial]⟩
  obtain ⟨s,existsS,atS⟩ := (supported_exact (seams++b.constraints) [] a.lane a.piece.lo).mpr found
  have same := pieces_unique (seams++b.constraints) [] a.lane newPiece (supported_piece _ [] existsS)
    a.piece.lo ⟨Nat.le_refl _,nonempty⟩ atS
  rwa [← same] at existsS

end Group

def admitted (seams : List (Seam widths)) (groups : List (Group widths)) : Prop :=
  ∀ a ∈ groups, a.piece ∈ supported seams [] a.lane

def separatedFrom (groups : List (Group widths)) (outer : List (Port widths)) : Prop :=
  ∀ a ∈ groups, OutsidePorts a.lane a.piece outer

private theorem portSet_width (seams : List (Seam widths)) (layout : Layout widths)
    (xs ys : List (Port widths)) (same : ∀ p, p ∈ xs ↔ p ∈ ys) :
    width seams xs = width seams ys := by
  have equal (t u : Thresholds widths) : Fiber.Matches (readPorts xs t) u ↔ Fiber.Matches (readPorts ys t) u := by
    have describe (xs : List (Port widths)) :
        Fiber.Matches (readPorts xs t) u ↔ ∀ p ∈ xs, SingleProbe.bit u p = SingleProbe.bit t p := by
      constructor
      · intro seen p listed
        exact seen _ (List.mem_map_of_mem listed)
      · intro seen o listed
        obtain ⟨p,found,rfl⟩ := List.mem_map.mp listed
        exact seen p found
    rw [describe,describe]
    exact ⟨fun all p listed => all p ((same p).mpr listed),fun all p listed => all p ((same p).mp listed)⟩
  have bounded (budget : Nat) : width seams xs ≤ budget ↔ width seams ys ≤ budget := by
    rw [width_le_iff_keys seams layout,width_le_iff_keys seams layout]
    exact ⟨fun all t legal =>
      (fiberBound_congr _ _ _ _ (fun u => by rw [equal t u]) budget).mp (all t legal),
      fun all t legal =>
      (fiberBound_congr _ _ _ _ (fun u => by rw [equal t u]) budget).mpr (all t legal)⟩
  exact Nat.le_antisymm ((bounded _).mpr (Nat.le_refl _)) ((bounded _).mp (Nat.le_refl _))

/-- Add two seams and keep two reads per group. -/
def compress (seams : List (Seam widths)) (groups : List (Group widths))
    (outer : List (Port widths)) : List (Seam widths) × List (Port widths) :=
  groups.foldl (fun (state : List (Seam widths) × List (Port widths)) a =>
    (state.1 ++ a.constraints,a.ends ++ state.2)) (seams,outer)

theorem compress_length (seams : List (Seam widths)) (groups : List (Group widths))
    (outer : List (Port widths)) :
    (compress seams groups outer).1.length = seams.length+2*groups.length ∧
      (compress seams groups outer).2.length = outer.length+2*groups.length := by
  induction groups generalizing seams outer with
  | nil => simp [compress]
  | cons a tail ih =>
    change (compress (seams++a.constraints) tail (a.ends++outer)).1.length = _ ∧
      (compress (seams++a.constraints) tail (a.ends++outer)).2.length = _
    rw [(ih (seams++a.constraints) (a.ends++outer)).1,(ih (seams++a.constraints) (a.ends++outer)).2]
    simp [Group.constraints,Group.ends]
    omega

def compressedWidth (seams : List (Seam widths)) (groups : List (Group widths)) (outer : List (Port widths)) : Nat :=
  let result := compress seams groups outer
  width result.1 result.2

theorem compressedWidth_exact (seams : List (Seam widths)) (layout : Layout widths) (groups : List (Group widths))
    (outer : List (Port widths)) (valid : admitted seams groups) (apart : groups.Pairwise Group.Separate)
    (outside : separatedFrom groups outer) :
    compressedWidth seams groups outer = width seams (groups.flatMap Group.markers ++ outer) := by
  induction groups generalizing seams outer with
  | nil => rfl
  | cons a tail ih =>
    obtain ⟨clear,tailClear⟩ := List.pairwise_cons.mp apart
    have aValid := valid a List.mem_cons_self
    have rest (b : Group widths) (used : b ∈ tail) := valid b (List.mem_cons_of_mem _ used)
    let nextSeams := seams ++ a.constraints
    have nextValid : admitted nextSeams tail := fun b used => Group.survives _ b a (clear b used).symm (rest b used) aValid
    have nextOutside : separatedFrom tail (a.ends ++ outer) := by
      intro b used p listed
      rcases List.mem_append.mp listed with atEnd | fromOuter
      · exact b.outside_ends a (clear b used).symm p atEnd
      · exact outside b (List.mem_cons_of_mem _ used) p fromOuter
    have clearTail : OutsidePorts a.lane a.piece (tail.flatMap Group.markers ++ outer) := by
      intro p listed
      rcases List.mem_append.mp listed with inGroup | fromOuter
      · obtain ⟨b,used,inside⟩ := List.mem_flatMap.mp inGroup
        exact a.outside_markers b (clear b used) p inside
      · exact outside a List.mem_cons_self p fromOuter
    have firstEq := width_compress (Fiber.geometry seams) layout a.lane aValid a.place a.widest a.maximal
      (tail.flatMap Group.markers ++ outer) clearTail
    have reordered : width nextSeams (tail.flatMap Group.markers ++ (a.ends ++ outer)) =
        width nextSeams (a.ends ++ (tail.flatMap Group.markers ++ outer)) :=
      portSet_width nextSeams layout _ _ (fun p => by simp only [List.mem_append,or_left_comm])
    change compressedWidth nextSeams tail (a.ends ++ outer) =
      width seams ((a.markers ++ tail.flatMap Group.markers) ++ outer)
    rw [ih nextSeams _ nextValid tailClear nextOutside,reordered,List.append_assoc]
    exact firstEq

/-- Balancing every group simultaneously is optimal for their assigned quotas and endpoints. -/
theorem family_balance (seams : List (Seam widths)) (layout : Layout widths) (groups : List (Group widths))
    (outer : List (Port widths)) (valid : admitted seams groups) (apart : groups.Pairwise Group.Separate)
    (outside : separatedFrom groups outer) :
    width seams ((groups.map Group.balance).flatMap Group.markers ++ outer) ≤
      width seams (groups.flatMap Group.markers ++ outer) := by
  induction groups generalizing outer with
  | nil => exact Nat.le_refl _
  | cons a tail ih =>
    let g := Fiber.geometry seams
    obtain ⟨clear,tailClear⟩ := List.pairwise_cons.mp apart
    have aValid := valid a List.mem_cons_self
    have clearTail : OutsidePorts a.lane a.piece (tail.flatMap Group.markers ++ outer) := by
      intro p listed
      rcases List.mem_append.mp listed with inGroup | fromOuter
      · obtain ⟨b,used,inside⟩ := List.mem_flatMap.mp inGroup
        exact a.outside_markers b (clear b used) p inside
      · exact outside a List.mem_cons_self p fromOuter
    have single : width seams (a.balance.markers ++ (tail.flatMap Group.markers ++ outer)) ≤
        width seams (a.markers ++ (tail.flatMap Group.markers ++ outer)) :=
      width_balance g layout a.lane aValid a.place (Nat.lt_of_le_of_lt (Nat.zero_le _) a.widest.isLt) _ clearTail
    have clearHead : separatedFrom tail (a.balance.markers ++ outer) := by
      intro b used p listed
      rcases List.mem_append.mp listed with inHead | fromOuter
      · have sep : b.Separate a.balance := (clear b used).symm
        exact b.outside_markers a.balance sep p inHead
      · exact outside b (List.mem_cons_of_mem _ used) p fromOuter
    have child := ih (a.balance.markers ++ outer) (fun b used => valid b (List.mem_cons_of_mem _ used)) tailClear clearHead
    change width seams ((a.balance.markers ++ (tail.map Group.balance).flatMap Group.markers) ++ outer) ≤
      width seams ((a.markers ++ tail.flatMap Group.markers) ++ outer)
    simp only [List.append_assoc]
    exact Nat.le_trans (Nat.le_of_eq (portSet_width seams layout _ _ (fun p => by simp only [List.mem_append,or_left_comm])))
      (Nat.le_trans child (Nat.le_trans (Nat.le_of_eq (portSet_width seams layout _ _ (fun p => by
        simp only [List.mem_append,or_left_comm]))) single))

theorem balance_admitted {seams : List (Seam widths)} {groups : List (Group widths)}
    (valid : admitted seams groups) : admitted seams (groups.map Group.balance) := by
  intro a used
  obtain ⟨b,old,rfl⟩ := List.mem_map.mp used
  exact valid b old

theorem balance_outside {groups : List (Group widths)} {outer : List (Port widths)}
    (outside : separatedFrom groups outer) : separatedFrom (groups.map Group.balance) outer := by
  intro a used
  obtain ⟨b,old,rfl⟩ := List.mem_map.mp used
  exact outside b old

/-- The measured optimum uses only a constant number of ports and seams per assigned group. -/
theorem compressed_balance (seams : List (Seam widths)) (layout : Layout widths) (groups : List (Group widths))
    (outer : List (Port widths)) (valid : admitted seams groups) (apart : groups.Pairwise Group.Separate)
    (outside : separatedFrom groups outer) :
    compressedWidth seams (groups.map Group.balance) outer ≤ width seams (groups.flatMap Group.markers ++ outer) := by
  rw [compressedWidth_exact seams layout _ _ (balance_admitted valid)
    (List.pairwise_map.mpr apart) (balance_outside outside)]
  exact family_balance seams layout groups outer valid apart outside

end CVLab.ThresholdSeamClosure.GroupBudget

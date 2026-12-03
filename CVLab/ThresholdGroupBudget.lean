import CVLab.ThresholdConditionalBracket
import CVLab.ThresholdManyProbe

namespace CVLab.ThresholdSeamClosure.GroupBudget

open EndpointSignatures
open Fiber (Geometry Matches)
open Projection (Range)
open IndependentChainConditionalBudget (Port Layout)
open IndependentGliderQueries (Thresholds)
open ManySpacing (Budget)
open ConditionalBracket (Bracket)

variable {m : Nat} {widths : Fin m → Nat} {seams : List (Seam widths)} {n k : Nat}

/-- n is the number of gaps in the placement of n+1 markers. -/
structure Placement (r : Range) (n : Nat) where
  coord : Nat → Nat
  inside : ∀ i ≤ n, EndpointSignatures.Range.Internal r (coord i)
  adjacent : ∀ i < n, coord i < coord (i+1)

namespace Placement

def port {r : Range} (a : Placement r n) (lane : Fin m) (valid : r ∈ supported seams [] lane)
    (i : Fin (n+1)) : Port widths :=
  SingleProbe.interiorPort lane r valid (a.coord i.val) (a.inside i.val (Nat.le_of_lt_succ i.isLt))

def markers {r : Range} (a : Placement r n) (lane : Fin m) (valid : r ∈ supported seams [] lane) :
    List (Port widths) := (List.finRange (n+1)).map (a.port lane valid)

def ends {r : Range} (a : Placement r n) (lane : Fin m) (valid : r ∈ supported seams [] lane) :
    Port widths × Port widths := (a.port lane valid 0,a.port lane valid (Fin.last n))

def gapAt {r : Range} (a : Placement r n) (i : Fin n) : Bracket r :=
  ⟨a.coord i.val,a.coord (i.val+1),a.inside i.val (Nat.le_of_lt i.isLt),a.inside _ i.isLt,a.adjacent _ i.isLt⟩

theorem bits_mono {r : Range} (a : Placement r n) (lane : Fin m) (valid : r ∈ supported seams [] lane) :
    ManySpacing.bitsMono (a.port lane valid) := by
  intro t i j order h
  have sorted := ManySpacing.adjacent_mono a.coord n a.adjacent i.val j.val order (Nat.le_of_lt_succ j.isLt)
  exact TwoProbe.observed_order lane (a.port lane valid i).2 (a.port lane valid j).2 sorted t h

end Placement

def readPorts (source : List (Port widths)) (t : Thresholds widths) : List (Fiber.Observation widths) :=
  source.map (fun p => (p,SingleProbe.bit t p))

theorem readPorts_matches (source : List (Port widths)) (t u : Thresholds widths) :
    Matches (readPorts source t) u ↔ readPorts source u = readPorts source t := by
  constructor
  · intro seen
    apply List.map_congr_left
    intro p present
    exact Prod.ext rfl (seen _ (List.mem_map_of_mem present))
  · intro same
    intro o found
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp found
    exact congrArg Prod.snd (List.map_inj_left.mp same p h)

theorem width_le_iff (g : Geometry seams) (layout : Layout widths) (source : List (Port widths)) (b : Nat) :
    width seams source ≤ b ↔ ∀ t, Legal seams t → Budget g b (readPorts source t) := by
  let index (p : Port widths) := Classical.choose (layout.covers p)
  have addressed (p : Port widths) : layout.port (index p) = p := Classical.choose_spec (layout.covers p)
  have mapped : (source.map index).map layout.port = source := by
    rw [List.map_map]
    simp [Function.comp_def,addressed]
  have reads (t : Thresholds widths) :
      (source.map index).map (fun i => (layout.port i,layout.values t i)) = readPorts source t := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    have bit : layout.values t (index p) = SingleProbe.bit t (layout.port (index p)) := rfl
    simp [Function.comp_def,bit,addressed]
  have spec := g.width_le_iff_counts layout (source.map index) b
  simp only [mapped,reads] at spec
  exact spec

def OutsidePorts (lane : Fin m) (r : Range) (source : List (Port widths)) : Prop :=
  ∀ p ∈ source, p.1 = lane → ¬ EndpointSignatures.Range.Internal r p.2.val

theorem outside_readPorts {lane : Fin m} {r : Range} {source : List (Port widths)}
    (outside : OutsidePorts lane r source) (t : Thresholds widths) :
    ConditionalBracket.Outside lane r (readPorts source t) := by
  intro o present
  obtain ⟨p,found,rfl⟩ := List.mem_map.mp present
  exact outside p found

def EndBudget (g : Geometry seams) (b : Nat) {r : Range} (a : Placement r n)
    (lane : Fin m) (valid : r ∈ supported seams [] lane) (obs : List (Fiber.Observation widths)) : Prop :=
  Budget g b (((a.ends lane valid).1,true)::obs) ∧ Budget g b (((a.ends lane valid).2,false)::obs)

def GapBudget (g : Geometry seams) (b : Nat) {r : Range} (a : Placement r n)
    (lane : Fin m) (valid : r ∈ supported seams [] lane) (obs : List (Fiber.Observation widths)) (i : Fin n) : Prop :=
  Budget g b (ConditionalBracket.transcript lane valid (a.gapAt i) obs)

theorem width_ends_gaps (g : Geometry seams) (layout : Layout widths) (lane : Fin m)
    {r : Range} (valid : r ∈ supported seams [] lane) (a : Placement r n) (outer : List (Port widths)) (b : Nat) :
    width seams (a.markers lane valid ++ outer) ≤ b ↔
      ∀ t, Legal seams t →
        EndBudget g b a lane valid (readPorts outer t) ∧
        ∀ i : Fin n, GapBudget g b a lane valid (readPorts outer t) i := by
  let p := a.port lane valid
  have decode (t : Thresholds widths) :
      readPorts (a.markers lane valid ++ outer) t = ManySpacing.transcript p t ++ readPorts outer t := by
    rw [readPorts,List.map_append]
    simp only [Placement.markers,List.map_map,ManySpacing.transcript,Function.comp_def,p,readPorts]
  rw [width_le_iff g layout]
  simp only [decode]
  constructor
  · intro all t _
    let obs := readPorts outer t
    have spec := ManySpacing.transcript_budget_append g p (a.bits_mono lane valid) b obs
    obtain ⟨first,last,gaps⟩ := spec.mp (fun v legal agrees => by
      have agreed := (readPorts_matches outer t v).mp agrees
      change Budget g b (ManySpacing.transcript p v ++ readPorts outer t)
      rw [← agreed]
      exact all v legal)
    exact ⟨⟨first,last⟩,gaps⟩
  · intro all t legal
    let obs := readPorts outer t
    have spec := ManySpacing.transcript_budget_append g p (a.bits_mono lane valid) b obs
    obtain ⟨⟨first,last⟩,gaps⟩ := all t legal
    exact spec.mpr ⟨first,last,gaps⟩ t legal ((readPorts_matches outer t t).mpr rfl)

/-- For each actual outside response, one widest bracket accounts for every legal mixed response. -/
theorem width_ends_widest (g : Geometry seams) (layout : Layout widths) (lane : Fin m)
    {r : Range} (valid : r ∈ supported seams [] lane) (a : Placement r n) (outer : List (Port widths))
    (outside : OutsidePorts lane r outer) (widest : Fin n)
    (maximal : ∀ i, (a.gapAt i).gap ≤ (a.gapAt widest).gap) (b : Nat) :
    width seams (a.markers lane valid ++ outer) ≤ b ↔
      ∀ t, Legal seams t →
        EndBudget g b a lane valid (readPorts outer t) ∧ GapBudget g b a lane valid (readPorts outer t) widest := by
  rw [width_ends_gaps g layout]
  constructor
  · exact fun all t h => ⟨(all t h).1,(all t h).2 widest⟩
  · intro all t legal
    obtain ⟨edges,largest⟩ := all t legal
    refine ⟨edges,fun i plan compiled => ?_⟩
    obtain ⟨other,found,le⟩ := ConditionalBracket.count_dominated g lane valid (readPorts outer t)
      (outside_readPorts outside t) (a.gapAt i) (a.gapAt widest) (maximal i) compiled
    exact Nat.le_trans le (largest other found)

/-- Replacement of a whole group may use different coordinates and counts.
    Keeping its ends and not increasing its widest gap is sufficient in every outside context. -/
theorem width_replace (g : Geometry seams) (layout : Layout widths) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) (a : Placement r n) (b : Placement r k)
    (outer : List (Port widths)) (outside : OutsidePorts lane r outer)
    (same : a.ends lane valid = b.ends lane valid)
    (w : Fin n) (bounded : ∀ i : Fin k, (b.gapAt i).gap ≤ (a.gapAt w).gap) :
    width seams (b.markers lane valid ++ outer) ≤ width seams (a.markers lane valid ++ outer) := by
  let budget := width seams (a.markers lane valid ++ outer)
  have old := (width_ends_gaps g layout lane valid a outer budget).mp (Nat.le_refl _)
  apply (width_ends_gaps g layout lane valid b outer budget).mpr
  intro t legal
  obtain ⟨edges,all⟩ := old t legal
  refine ⟨?_,fun i plan compiled => ?_⟩
  · unfold EndBudget at edges ⊢
    rwa [← same]
  · obtain ⟨other,found,le⟩ := ConditionalBracket.count_dominated g lane valid (readPorts outer t)
      (outside_readPorts outside t) (b.gapAt i) (a.gapAt w) (bounded i) compiled
    exact Nat.le_trans le (all w other found)

end CVLab.ThresholdSeamClosure.GroupBudget

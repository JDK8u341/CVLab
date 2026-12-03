import CVLab.ThresholdProbeTransport
import CVLab.ThresholdTwoProbeProfile

namespace CVLab.ThresholdSeamClosure.ConditionalBracket

open EndpointSignatures
open Fiber (Geometry Matches Plan)
open Projection (Range)
open IndependentGliderQueries (Thresholds)

variable {m : Nat} {widths : Fin m → Nat} {seams : List (Seam widths)}

structure Bracket (r : Range) where
  left : Nat
  right : Nat
  atLeft : EndpointSignatures.Range.Internal r left
  atRight : EndpointSignatures.Range.Internal r right
  ordered : left < right

def Bracket.gap {r : Range} (p : Bracket r) : Nat := p.right-(p.left+1)

def Outside (lane : Fin m) (r : Range) (obs : List (Fiber.Observation widths)) : Prop :=
  ∀ o ∈ obs, o.1.1 = lane → ¬ EndpointSignatures.Range.Internal r o.1.2.val

def transcript (lane : Fin m) {r : Range} (valid : r ∈ supported seams [] lane)
    (p : Bracket r) (obs : List (Fiber.Observation widths)) : List (Fiber.Observation widths) :=
  (SingleProbe.interiorPort lane r valid p.left p.atLeft,false)::
    (SingleProbe.interiorPort lane r valid p.right p.atRight,true)::obs

theorem transcript_exact (lane : Fin m) {r : Range} (valid : r ∈ supported seams [] lane)
    (p : Bracket r) (obs : List (Fiber.Observation widths)) (t : Thresholds widths) :
    Matches (transcript lane valid p obs) t ↔
      (p.left < (t lane).val ∧ (t lane).val ≤ p.right) ∧ Matches obs t := by
  unfold transcript
  rw [ProbeTransport.matches_cons,ProbeTransport.matches_cons]
  change (decide ((t lane).val ≤ p.left) = false ∧ decide ((t lane).val ≤ p.right) = true ∧ Matches obs t) ↔ _
  simp [and_assoc,Nat.not_le]

private theorem relocate (lane : Fin m) {r : Range} (valid : r ∈ supported seams [] lane)
    (obs : List (Fiber.Observation widths)) (outside : Outside lane r obs)
    (p q : Bracket r) (t : Thresholds widths) (legal : Legal seams t)
    (seen : Matches (transcript lane valid p obs) t) (k : Nat) (within : q.left < k ∧ k ≤ q.right) :
    ∃ u, Legal seams u ∧ Matches (transcript lane valid q obs) u ∧ (u lane).val = k ∧ ∀ i, i ≠ lane → u i = t i := by
  obtain ⟨⟨lower,upper⟩,matched⟩ := (transcript_exact ..).mp seen
  have inPiece : r.Has (t lane).val :=
    ⟨Nat.le_trans p.atLeft.1 (Nat.le_of_lt lower),
      Nat.lt_of_le_of_lt upper (Nat.lt_of_succ_lt p.atRight.2)⟩
  have nextIn : r.Has k :=
    ⟨Nat.le_trans q.atLeft.1 (Nat.le_of_lt within.1),
      Nat.lt_of_le_of_lt within.2 (Nat.lt_of_succ_lt q.atRight.2)⟩
  let next : Fin (widths lane+1) := ⟨k,Nat.lt_of_lt_of_le nextIn.2 (supported_range seams [] valid).2⟩
  let u := setThreshold t lane next
  have value : (u lane).val = k := by unfold u; rw [set_at]
  exact ⟨u,(moveWithin seams [] lane (supported_piece seams [] valid) t next inPiece nextIn legal).1,
    (transcript_exact ..).mpr ⟨by rwa [value],ProbeTransport.keeps_outer lane obs outside t next inPiece nextIn matched⟩,
    value,fun i unequal => set_other _ _ _ _ unequal⟩

theorem compile_other (g : Geometry seams) (lane : Fin m) {r : Range} (valid : r ∈ supported seams [] lane)
    (obs : List (Fiber.Observation widths)) (outside : Outside lane r obs)
    (p q : Bracket r) {plan : Plan seams} (compiled : g.compile (transcript lane valid p obs) = some plan) :
    ∃ other, g.compile (transcript lane valid q obs) = some other := by
  have witness := (Fiber.prepare_exact _ _ (g.compile_exact _ compiled).1).1
  obtain ⟨u,legal,seen,_,_⟩ := relocate lane valid obs outside p q _ witness.1 witness.2 (q.left+1)
    ⟨Nat.lt_succ_self _,q.ordered⟩
  exact Option.isSome_iff_exists.mp ((g.compile_some _).mpr ⟨u,legal,seen⟩)

private theorem extrema_here (g : Geometry seams) (lane : Fin m) {r : Range} (valid : r ∈ supported seams [] lane)
    (obs : List (Fiber.Observation widths)) (outside : Outside lane r obs) (p : Bracket r)
    {plan : Plan seams} (compiled : g.compile (transcript lane valid p obs) = some plan) :
    (plan.ends.least lane).val = p.left+1 ∧ (plan.ends.greatest lane).val = p.right := by
  obtain ⟨low,high,all⟩ := Fiber.prepare_exact _ _ (g.compile_exact _ compiled).1
  obtain ⟨u,legalU,seenU,uValue,_⟩ := relocate lane valid obs outside p p _ low.1 low.2 (p.left+1)
    ⟨Nat.lt_succ_self _,p.ordered⟩
  obtain ⟨v,legalV,seenV,vValue,_⟩ := relocate lane valid obs outside p p _ high.1 high.2 p.right
    ⟨p.ordered,Nat.le_refl _⟩
  have minLower := ((transcript_exact ..).mp low.2).1.1
  have maxUpper := ((transcript_exact ..).mp high.2).1.2
  have minUpper := (all u legalU seenU lane).1
  have maxLower := (all v legalV seenV lane).2
  rw [uValue] at minUpper
  rw [vValue] at maxLower
  exact ⟨Nat.le_antisymm minUpper minLower,Nat.le_antisymm maxUpper maxLower⟩

private theorem extrema_away (g : Geometry seams) (lane : Fin m) {r : Range} (valid : r ∈ supported seams [] lane)
    (obs : List (Fiber.Observation widths)) (outside : Outside lane r obs) (p q : Bracket r)
    {a b : Plan seams} (compiledA : g.compile (transcript lane valid p obs) = some a)
    (compiledB : g.compile (transcript lane valid q obs) = some b) (i : Fin m) (other : i ≠ lane) :
    a.ends.least i = b.ends.least i ∧ a.ends.greatest i = b.ends.greatest i := by
  obtain ⟨aLo,aHi,aBounds⟩ := Fiber.prepare_exact _ _ (g.compile_exact _ compiledA).1
  obtain ⟨bLo,bHi,bBounds⟩ := Fiber.prepare_exact _ _ (g.compile_exact _ compiledB).1
  have direction (p q : Bracket r) (t u : Thresholds widths)
      (legal : Legal seams t) (seen : Matches (transcript lane valid p obs) t)
      (lowHigh : ∀ v, Legal seams v → Matches (transcript lane valid q obs) v →
        (u i).val ≤ (v i).val) : (u i).val ≤ (t i).val := by
    obtain ⟨v,good,matched,_,held⟩ := relocate lane valid obs outside p q t legal seen (q.left+1)
      ⟨Nat.lt_succ_self _,q.ordered⟩
    rw [← held i other]
    exact lowHigh v good matched
  have upper (p q : Bracket r) (t u : Thresholds widths)
      (legal : Legal seams t) (seen : Matches (transcript lane valid p obs) t)
      (lowHigh : ∀ v, Legal seams v → Matches (transcript lane valid q obs) v →
        (v i).val ≤ (u i).val) : (t i).val ≤ (u i).val := by
    obtain ⟨v,good,matched,_,held⟩ := relocate lane valid obs outside p q t legal seen (q.left+1)
      ⟨Nat.lt_succ_self _,q.ordered⟩
    rw [← held i other]
    exact lowHigh v good matched
  exact ⟨Fin.ext (Nat.le_antisymm
      (direction q p _ _ bLo.1 bLo.2 (fun v h j => (aBounds v h j i).1))
      (direction p q _ _ aLo.1 aLo.2 (fun v h j => (bBounds v h j i).1))),
    Fin.ext (Nat.le_antisymm
      (upper p q _ _ aHi.1 aHi.2 (fun v h j => (bBounds v h j i).2))
      (upper q p _ _ bHi.1 bHi.2 (fun v h j => (aBounds v h j i).2)))⟩

/-- For a fixed outside transcript, moving a bracket changes cost only by its gap. -/
theorem count_balance (g : Geometry seams) (lane : Fin m) {r : Range} (valid : r ∈ supported seams [] lane)
    (obs : List (Fiber.Observation widths)) (outside : Outside lane r obs) (p q : Bracket r)
    {a b : Plan seams} (compiledA : g.compile (transcript lane valid p obs) = some a)
    (compiledB : g.compile (transcript lane valid q obs) = some b) :
    Fiber.count a.runs + q.gap = Fiber.count b.runs + p.gap := by
  obtain ⟨aLo,aHi⟩ := extrema_here g lane valid obs outside p compiledA
  obtain ⟨bLo,bHi⟩ := extrema_here g lane valid obs outside q compiledB
  have eq (name : MarkerInterface.Name m) : TwoProbe.outside lane a.ends name = TwoProbe.outside lane b.ends name := by
    by_cases own : name.1 = lane
    · simp [TwoProbe.outside,own]
    · obtain ⟨lo,hi⟩ := extrema_away g lane valid obs outside p q compiledA compiledB _ own
      simp [TwoProbe.outside,Fiber.free,lo,hi]
  rw [TwoProbe.count_within_split g lane valid p.atLeft p.atRight _ compiledA aLo aHi,
    TwoProbe.count_within_split g lane valid q.atLeft q.atRight _ compiledB bLo bHi,funext eq]
  unfold Bracket.gap
  omega

/-- If one bracket closes, every smaller bracket closes at no greater cost under the same outside transcript. -/
theorem count_dominated (g : Geometry seams) (lane : Fin m) {r : Range} (valid : r ∈ supported seams [] lane)
    (obs : List (Fiber.Observation widths)) (outside : Outside lane r obs) (p q : Bracket r)
    (size : p.gap ≤ q.gap) {a : Plan seams} (compiledA : g.compile (transcript lane valid p obs) = some a) :
    ∃ b, g.compile (transcript lane valid q obs) = some b ∧ Fiber.count a.runs ≤ Fiber.count b.runs := by
  obtain ⟨b,compiledB⟩ := compile_other g lane valid obs outside p q compiledA
  have eq := count_balance g lane valid obs outside p q compiledA compiledB
  exact ⟨b,compiledB,by omega⟩

end CVLab.ThresholdSeamClosure.ConditionalBracket

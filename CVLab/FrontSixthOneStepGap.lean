import CVLab.FrontSixthGapKeys
import CVLab.FrontSixthAgeSupplement

namespace CVLab.FrontSixth.History.ActionRank.AgeTransfer.Universal.OneStep

open FrontFifth.History (phaseOf baseAge ShortCode SegmentForm)
open FrontFifth.History.Segment (bitBlocks)
open FrontFifth.History.ShortTail (profile output)

/-- Use distance from saturation to carry the five examples to every
    age in the same phase. -/
def distance (high : Bool) (i : Fin 5) := 2*GapKeys.age high - GapKeys.run high i

def bits (high : Bool) (i : Fin 5) := List.replicate (GapKeys.gap high i - 1) false

def padding (high : Bool) (i : Fin 5) := 20+distance high i-GapKeys.gap high i

private theorem facts (high : Bool) (i : Fin 5) :
    distance high i ≤ 29 ∧ 8 ≤ padding high i ∧ (bits high i).length ≤ 6 ∧
    padding high i + (1 + FrontStream.span (bitBlocks (bits high i))) =
      20+distance high i := by
  revert high i
  decide +kernel

def word (high : Bool) (t : Nat) (i : Fin 5) : Input :=
  ⟨false,padding high i⟩ ::
    (SegmentForm.mixed (2*t-distance high i) (bitBlocks (bits high i))).blocks

theorem span (high : Bool) (late : 60 ≤ t) (i : Fin 5) :
    FrontStream.span (word high t i) = 2*t+20 := by
  obtain ⟨d,_,_,w⟩ := facts high i
  change padding high i + (2*t-distance high i + (1 + FrontStream.span (bitBlocks (bits high i)))) = _
  omega

private def responseCode (high : Bool) (i : Fin 5) (step : Nat) : ShortCode :=
  output (profile (bits high i) (facts high i).2.2.1) (distance high i+2*step-1)

private theorem endpoints (high : Bool) (i : Fin 5) :
    responseCode high i 0 = GapKeys.source high i ∧ responseCode high i 1 = GapKeys.target high i := by
  have which : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide
  cases high <;> rcases which with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

private theorem effect (early : 60 ≤ t) (q : BlockProgram high (t+r)) (late : 60 ≤ t+r)
    (i : Fin 5) (code : CompactCode high (t+r)) :
    q.advance late code (word high t i) = .inr (q.catalog.index (responseCode high i r)) := by
  obtain ⟨d,pad,short,_⟩ := facts high i
  let zeros : Input := [⟨false,padding high i⟩]
  let base := q.advance late code zeros
  have dark : finalLive zeros = 0 := by simp [finalLive,zeros]
  have dead : finalLive zeros < FrontStream.span zeros := by
    rw [dark]
    simpa [zeros,FrontStream.span] using (show 0 < padding high i by omega)
  have zero := suffix_after_dead q late zeros dead code
  rw [dark,Nat.min_zero] at zero
  have answer := six_wide_prefix_phase q late (2*t-distance high i) (by omega) (bits high i) short base
  dsimp only [base] at answer
  rw [zero,Nat.zero_add,
    show 2*(t+r)-1-(2*t-distance high i) = distance high i+2*r-1 by omega] at answer
  exact answer

variable {p : BlockProgram high t} {early : 60 ≤ t}
  {q : BlockProgram high (t+1)} {late : 60 ≤ t+1}

theorem same (before : Directory p early) (phase : phaseOf t = GapKeys.phase high) (i : Fin 5) :
    before.encode (word high t i) = before.encode (word high t 0) := by
  apply before.extensional
  intro code
  rw [before.encode_exact,before.encode_exact,effect (r := 0) early p early,
    effect (r := 0) early p early,(endpoints high i).1,(endpoints high 0).1]
  apply congrArg Sum.inr
  apply p.catalog.entry_injective
  rw [p.catalog.entry_index,p.catalog.entry_index,phase]
  exact GapKeys.same high i


private theorem next_phase (early : 60 ≤ t) (phase : phaseOf t = GapKeys.phase high) :
    phaseOf (t+1) = GapKeys.phase high + 1 := by
  rw [← phase]
  apply Fin.ext
  change (t+1-28)%4 = ((t-28)%4+1)%4
  omega

private theorem early_read (p : BlockProgram high t) (late : 60 ≤ t) (c : ShortCode)
    (future : Int → Bool) (j : Fin 7) (active : j.val < 7-c.1.val) :
    p.catalog.decode late (.inr (p.catalog.index c)) future j.val =
      (key high (baseAge (phaseOf t)) c).2[j.val] := by
  change p.catalog.decode late (p.catalog.compress (.inr c)) future j.val = _
  rw [p.catalog.decode_compress,← key_reduce high (t := t) (by omega),key_at high t c j.val active]
  obtain ⟨n,run⟩ := c
  change j.val < 7-n.val at active
  simp only [History.decode,FrontFifth.History.decode,if_pos active,signature,Vector.getElem_ofFn]

private theorem reads (after : Directory q late) (early : 60 ≤ t)
    (phase : phaseOf t = GapKeys.phase high) (past future : Int → Bool) (i : Fin 5) (j : Fin 7) :
    read high (t+1) (word high t i) past future j.val =
      (key high (baseAge (GapKeys.phase high+1)) (GapKeys.target high i)).2[j.val] := by
  have zero : (GapKeys.target high i).1.val = 0 := by
    unfold GapKeys.target GapKeys.endpoint
    dsimp only
    split <;> rfl
  rw [← after.correct,Directory.decode,after.encode_exact,effect early q late,(endpoints high i).2,
    early_read q late _ future j (by rw [zero]; exact j.isLt),next_phase early phase]

/-- Three specific physical cells already separate the five words for
    every choice of the same external past and future. -/
theorem visible (after : Directory q late) (early : 60 ≤ t) (phase : phaseOf t = GapKeys.phase high)
    (past future : Int → Bool) (i : Fin 5) :
    GapKeys.sample high (read high (t+1) (word high t i) past future 0)
      (read high (t+1) (word high t i) past future 1) = GapKeys.patternAt high i := by
  have a := reads after early phase past future i 0
  have b := reads after early phase past future i 1
  change read high (t+1) (word high t i) past future 0 = _ at a
  change read high (t+1) (word high t i) past future 1 = _ at b
  rw [a,b]
  exact GapKeys.observed high i

/-- The fixed three-cell task itself needs at least five symbols even
    if the old rank, the span, and the two external streams are free. -/
theorem sample_lower (before : Directory p early) (after : Directory q late)
    (phase : phaseOf t = GapKeys.phase high) (past future : Int → Bool)
    (store : Input → Fin k) (decode : Fin (count p early) → Nat → Fin k → Bool × Bool × Bool)
    (valid : ∀ input, decode (before.encode input) (FrontStream.span input) (store input) =
      GapKeys.sample high (read high (t+1) input past future 0) (read high (t+1) input past future 1)) :
    5 ≤ k := by
  let tag := fun i => store (word high t i)
  have separate (i j : Fin 5) (eq : tag i = tag j) : i = j := by
    apply GapKeys.unique high
    change store (word high t i) = store (word high t j) at eq
    rw [← visible after early phase past future i,← visible after early phase past future j,
      ← valid,← valid,same before phase i,same before phase j,span high early,span high early,eq]
  have unique : ((List.finRange _).map tag).Nodup :=
    List.pairwise_map.mpr ((finRange_distinct _).imp (fun away eq => away (separate _ _ eq)))
  simpa only [List.length_map,List.length_finRange] using
    nodup_length_of_subset _ (List.finRange k) unique (fun i _ => mem_finRange i)

private theorem need_three (low : 5 ≤ (2 : Nat)^w) : 3 ≤ w := by
  apply Nat.le_of_not_lt
  intro small
  have bound : 2^w ≤ (4 : Nat) := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ 2 by omega)
  omega

private def packThree (code : Bool × Bool × Bool) : Fin 8 :=
  let val := 4*code.1.toNat + 2*code.2.1.toNat + code.2.2.toNat
  ⟨val,by
    obtain ⟨a,b,c⟩ := code
    cases a <;> cases b <;> cases c <;> decide⟩

private def unpackThree (n : Nat) : Bool × Bool × Bool :=
  (n.testBit 2,n.testBit 1,n.testBit 0)

private theorem unpackThree_packThree (x : Bool × Bool × Bool) :
    unpackThree (packThree x).val = x := by
  obtain ⟨a,b,c⟩ := x
  cases a <;> cases b <;> cases c <;> decide

/-- Exact fixed-width cost for the three sampled cells, with the
    external streams fixed before coding. The upper bound sends the
    three answers and does not serve any other query. -/
theorem sample_bit_budget_iff (before : Directory p early) (after : Directory q late)
    (phase : phaseOf t = GapKeys.phase high) (past future : Int → Bool) (w : Nat) :
    (∃ (store : Input → BitVec w)
       (decode : Fin (count p early) → Nat → BitVec w → Bool × Bool × Bool),
       ∀ input, decode (before.encode input) (FrontStream.span input) (store input) =
         GapKeys.sample high (read high (t+1) input past future 0) (read high (t+1) input past future 1))
    ↔ 3 ≤ w := by
  constructor
  · rintro ⟨store,decode,valid⟩
    apply need_three
    exact sample_lower before after phase past future (fun input => (store input).toFin)
      (fun old width tag => decode old width (BitVec.ofFin tag)) valid
  · intro enough
    have fits : 8 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) enough
    let answer := fun input => GapKeys.sample high (read high (t+1) input past future 0)
      (read high (t+1) input past future 1)
    exact ⟨fun input => BitVec.ofFin (Fin.castLE fits (packThree (answer input))),
      fun _ _ tag => unpackThree tag.toNat,fun input => unpackThree_packThree (answer input)⟩

/-- A one-generation request needs at least five symbols on these phases. The
    saturated family alone would only require three. -/
theorem necessary (before : Directory p early) (after : Directory q late)
    (phase : phaseOf t = GapKeys.phase high) (possible : Suffices before high (t+1) k) : 5 ≤ k := by
  obtain ⟨store,decode,valid⟩ := possible
  let blank : Int → Bool := fun _ => false
  apply sample_lower before after phase blank blank store
    (fun old width tag => GapKeys.sample high
      (decode old width tag blank blank 0) (decode old width tag blank blank 1))
  intro input
  rw [valid,valid]

theorem three_bits (before : Directory p early) (after : Directory q late)
    (phase : phaseOf t = GapKeys.phase high) (store : Input → BitVec w)
    (decode : Fin (count p early) → Nat → BitVec w → (Int → Bool) → (Int → Bool) → Nat → Response)
    (valid : Reads before high (t+1) store decode) : 3 ≤ w := by
  have low := necessary (k := 2^w) before after phase
    ⟨fun input => (store input).toFin,fun i width j => decode i width (BitVec.ofFin j),
      fun input past future offset => valid input past future offset⟩
  exact need_three low

end CVLab.FrontSixth.History.ActionRank.AgeTransfer.Universal.OneStep

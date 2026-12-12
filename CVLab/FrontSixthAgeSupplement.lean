import CVLab.FrontSixthAgeTransfer
import CVLab.FrontProfileRank

namespace CVLab.FrontSixth.History.ActionRank.AgeTransfer.Universal

open FrontFifth.History (phaseOf SegmentForm)
open FrontFifth.History.Segment (bitBlocks blockBits blockBits_length)
open FrontFifth.History.ShortTail
open FrontFifth.History.OrdinalAction (uniform_run)

/-- Supplement for *any* finite sparse input. The incoming rank distinguishes
    terminal runs of at least seven from the remaining cases, so their
    number ranges can overlap. Only the target rule affects this budget. -/
def capacity (rule : Bool) (t u : Nat) : Nat :=
  max (2*(u-t)+1) (shortCount rule (phaseOf u)+29)

private inductive Small (s : Nat)
  | live
  | tip (shape : Profile)
  | reset (value : Fin s)

private def Small.number : Small s → Nat
  | .live => 0
  | .tip shape => 1+(profileNumber shape).val
  | .reset value => 29+value.val

private theorem Small.bound (a : Small s) : a.number < s+29 := by
  cases a <;> simp only [number] <;> omega

private def unpack (s n : Nat) : Small s :=
  if n = 0 then .live
  else if h : n-1 < 28 then .tip (profileByNumber ⟨n-1,h⟩)
  else if h : n-29 < s then .reset ⟨n-29,h⟩
  else .live

private theorem unpack_number (a : Small s) : unpack s a.number = a := by
  cases a with
  | live => rfl
  | tip shape =>
    simp only [Small.number,unpack,if_neg (by omega : 1+(profileNumber shape).val ≠ 0),
      Nat.add_sub_cancel_left,dif_pos (Fin.isLt _),Fin.eta,profileByNumber_number]
  | reset value =>
    rw [Small.number,unpack,if_neg (by omega),dif_neg (by omega)]
    simp only [Nat.add_sub_cancel_left,dif_pos (Fin.isLt _),Fin.eta]

private def classify (q : BlockProgram rule u) (late : 60 ≤ u) (input : Input) :
    Small (shortCount rule (phaseOf u)) :=
  match SegmentForm.ofBlocks input with
  | .live _ => .live
  | .mixed _ tail =>
    if fits : FrontStream.span tail ≤ 6 then
      .tip (profile (blockBits tail) (by rwa [blockBits_length]))
    else
      match q.advance late (.inl ⟨0,by omega⟩) input with
      | .inr j => .reset j
      | .inl _ => .live

/-- Once the incoming rank identifies a short live suffix, at most eight
    blocks are needed to reconstruct the action, even for enormous spans. -/
private def smallRank {q : BlockProgram rule u} {late : 60 ≤ u}
    (after : Directory q late) (width : Nat) :
    Small (shortCount rule (phaseOf u)) → Fin (count q late)
  | .live => shiftRank q late width
  | .tip shape =>
    after.encode (SegmentForm.mixed (width-1-shape.1.val) (bitBlocks shape.bits)).blocks
  | .reset j => constantRank q late (.inr j)

private def residual (rule : Bool) (t u n : Nat) : Fin (capacity rule t u) :=
  ⟨min (2*(u-t)) (n-2*t),by unfold capacity; omega⟩

/-- The encoder sees the original sparse input and the requested target. -/
def store (t : Nat) (q : BlockProgram rule u) (late : 60 ≤ u) (input : Input) :
    Fin (capacity rule t u) :=
  let n := finalLive input
  if 7 ≤ n then
    residual rule t u n
  else
    let a := classify q late input
    ⟨a.number,Nat.lt_of_lt_of_le a.bound (Nat.le_max_right _ _)⟩

private def firstLong (rule : Bool) (age : 60 ≤ u) : CompactCode rule u :=
  .inl ⟨0,by omega⟩

variable {p : BlockProgram high t} {q : BlockProgram rule u}
  {early : 60 ≤ t} {late : 60 ≤ u}

/-- The decoder has no access to the block list. It works across rules. -/
def recover (before : Directory p early) (after : Directory q late)
    (i : Fin (count p early)) (width : Nat) (tag : Fin (capacity rule t u)) :
    Fin (count q late) :=
  let n := p.liveLength early (before.get i).run
  if 7 ≤ n then terminalRank q late width (n+tag.val)
  else smallRank after width (unpack _ tag.val)

private theorem classify_exact (after : Directory q late) (input : Input) (short : finalLive input < 7) :
    smallRank after (FrontStream.span input) (classify q late input) = after.encode input := by
  have span := SegmentForm.ofBlocks_span input
  have original (code : CompactCode rule u) :
      (SegmentForm.ofBlocks input).runWith (q.guarded late) code = q.advance late code input :=
    SegmentForm.ofBlocks_runWith _ code input
  unfold classify
  cases form : SegmentForm.ofBlocks input with
  | live n =>
    rw [form] at span
    have width : FrontStream.span input = n := by simpa [SegmentForm.blocks,FrontStream.span] using span.symm
    apply after.extensional
    intro code
    have exactForm := original code
    rw [form] at exactForm
    rw [smallRank,width,after.shift_exact,after.encode_exact,← exactForm]
    rfl
  | mixed leading tail =>
    rw [form] at span
    have width : leading + (1 + FrontStream.span tail) = FrontStream.span input := span
    dsimp only
    split
    · rename_i fits
      let shape := profile (blockBits tail) (by rwa [blockBits_length])
      have elapsed : shape.1.val = FrontStream.span tail := blockBits_length tail
      have start : FrontStream.span input-1-shape.1.val = leading := by omega
      apply after.extensional
      intro code
      have exactForm := original code
      rw [form] at exactForm
      change (after.get (after.encode (SegmentForm.mixed
        (FrontStream.span input-1-shape.1.val) (bitBlocks shape.bits)).blocks)).run code = _
      rw [start,after.encode_exact,after.encode_exact,← exactForm]
      exact (six_mixed_profile q late leading tail fits code).symm
    · rename_i large
      let base : CompactCode rule u := .inl ⟨0,by omega⟩
      obtain ⟨j,hit⟩ := short_after_dead q late input (by omega) short base
      rw [show q.advance late (.inl ⟨0,by omega⟩) input = .inr j from hit]
      apply after.extensional
      intro code
      have fixed := SegmentForm.long_tail_constant (q.guarded late) leading tail (by omega) base code
      rw [← form,original,original,hit] at fixed
      rw [after.get_exact,after.encode_exact,← fixed]
      exact (congrArg (fun key : Key rule u => key.run code) (keyAt_constant q late (.inr j))).trans
        (uniform_run _ _)

theorem recover_exact (before : Directory p early) (after : Directory q late)
    (later : t ≤ u) (input : Input) :
    recover before after (before.encode input) (FrontStream.span input) (store t q late input) =
      after.encode input := by
  unfold recover store
  dsimp only
  rw [liveLength_final]
  by_cases long : 7 ≤ finalLive input
  · rw [if_pos (by omega : 7 ≤ min (2*t) (finalLive input)),if_pos long]
    dsimp only [residual]
    rw [show min (2*t) (finalLive input) + min (2*(u-t)) (finalLive input-2*t) =
      min (2*u) (finalLive input) by omega]
    exact terminalRank_exact after (Nat.le_refl _) input long
  · rw [if_neg (by omega : ¬7 ≤ min (2*t) (finalLive input)),if_neg long]
    dsimp only
    rw [unpack_number]
    exact classify_exact after input (by omega)

/-- A physical reader may use the old action and the exact span for free.
    Both rules and both ages are fixed before coding. -/
def Reads (before : Directory p early) (rule : Bool) (u : Nat)
    (saveWord : Input → α)
    (decode : Fin (count p early) → Nat → α → (Int → Bool) → (Int → Bool) → Nat → Response) : Prop :=
  ∀ input past future offset,
    decode (before.encode input) (FrontStream.span input) (saveWord input) past future offset =
      read rule u input past future offset

def Suffices (before : Directory p early) (rule : Bool) (u k : Nat) : Prop :=
  ∃ (saveWord : Input → Fin k)
    (decode : Fin (count p early) → Nat → Fin k → (Int → Bool) → (Int → Bool) → Nat → Response),
    Reads before rule u saveWord decode

theorem correct (before : Directory p early) (after : Directory q late) (later : t ≤ u) :
    Reads before rule u (store t q late)
      (fun i width tag => after.decode (recover before after i width tag)) := by
  intro input past future offset
  dsimp only
  rw [recover_exact before after later]
  exact after.correct input past future offset

/-- At span 2u the old rank is constant on 2(u-t)+1 physically distinct
    outputs, including when the target uses a different rule. -/
theorem necessary (before : Directory p early) (after : Directory q late)
    (later : t ≤ u) (possible : Suffices before rule u k) :
    2*(u-t)+1 ≤ k := by
  obtain ⟨saveWord,decode,valid⟩ := possible
  let source := BlockProgram.prepare (t := t) (Compiled.prepare rule (phaseOf t))
  let dir := Directory.prepare source early
  have bound := finite_lower dir after later (show 2*t ≤ 2*u by omega) saveWord
    (fun _ => decode (label p early (2*t))) (by
      intro input full past future offset
      have last := (full_iff dir input).mp full.2
      have eq := (full_iff before input).mpr last
      have ok := valid input past future offset
      rw [eq] at ok
      exact ok)
  unfold Budget at bound
  omega

theorem sufficient (before : Directory p early) (after : Directory q late)
    (later : t ≤ u) (fits : capacity rule t u ≤ k) : Suffices before rule u k := by
  let widen : Fin (capacity rule t u) → Fin k := Fin.castLE fits
  let narrow := fun j : Fin k =>
    (⟨min j.val (capacity rule t u-1),by unfold capacity; omega⟩ : Fin (capacity rule t u))
  have retract (i : Fin (capacity rule t u)) : narrow (widen i) = i := by
    apply Fin.ext
    change min i.val (capacity rule t u-1) = i.val
    have := i.isLt
    omega
  refine ⟨fun word => widen (store t q late word),
    fun i width tag => after.decode (recover before after i width (narrow tag)),?_⟩
  intro input past future offset
  dsimp only
  rw [retract,recover_exact before after later]
  exact after.correct input past future offset

theorem optimal (before : Directory p early) (after : Directory q late) (later : t ≤ u)
    (room : shortCount rule (phaseOf u)+29 ≤ 2*(u-t)+1) (k : Nat) :
    Suffices before rule u k ↔ 2*(u-t)+1 ≤ k := by
  refine ⟨necessary before after later,fun ok => sufficient before after later ?_⟩
  rwa [capacity,Nat.max_eq_left room]

theorem short_bound (rule : Bool) (phase : Fin 4) : shortCount rule phase ≤ 98 := by
  revert rule phase
  decide +kernel

/-- Uniformly for both rules and all phases, arbitrary deterministic
    decoding has the exact same cost as the saturated subfamily here. -/
theorem optimal_large (before : Directory p early) (after : Directory q late)
    (gap : 63 ≤ u-t) (k : Nat) :
    Suffices before rule u k ↔ 2*(u-t)+1 ≤ k := by
  have := short_bound rule (phaseOf u)
  exact optimal before after (by omega) (by omega) k

/-- Choose a canonical short tag from a target number and a span alone.
    Check shifts and constants directly. A nonconstant mixed action
    needs at most 28 bounded representatives. -/
private def choose (after : Directory q late) (width : Nat) (j : Fin (count q late)) :
    Small (shortCount rule (phaseOf u)) :=
  if shiftRank q late width = j then .live else
    let value := (after.get j).run (firstLong rule late)
    if constantRank q late value = j then
      match value with
      | .inr k => .reset k
      | .inl _ => .live
    else
      match profiles.find? (fun shape => decide (smallRank after width (.tip shape) = j)) with
      | some shape => .tip shape
      | none => .live

private theorem choose_exact (after : Directory q late) (input : Input) (short : finalLive input < 7) :
    smallRank after (FrontStream.span input) (choose after (FrontStream.span input) (after.encode input)) =
      after.encode input := by
  have hit := classify_exact after input short
  let j := after.encode input
  let base := firstLong rule late
  let value := (after.get j).run base
  unfold choose
  split
  · assumption
  · rename_i noShift
    dsimp only
    split
    · rename_i fixed
      change constantRank q late value = j at fixed
      have small : ∃ k, value = .inr k := by
        have len := liveLength_final after input
        change q.liveLength late (after.get j).run = _ at len
        rw [← fixed,after.get_exact,keyAt_constant] at len
        unfold BlockProgram.liveLength at len
        dsimp only at len
        rw [uniform_run] at len
        cases eq : value with
        | inr k => exact ⟨k,rfl⟩
        | inl n =>
          rw [eq] at len
          change n.val+7 = _ at len
          omega
      obtain ⟨k,eq⟩ := small
      rw [eq] at fixed
      rw [show (after.get (after.encode input)).run (firstLong rule late) = .inr k from eq]
      exact fixed
    · rename_i varies
      split
      · rename_i shape found
        have yes := List.find?_some found
        exact of_decide_eq_true yes
      · rename_i missing
        cases h : classify q late input with
        | live =>
          rw [h] at hit
          exact hit
        | tip shape =>
          rw [h] at hit
          exact False.elim (List.find?_eq_none.mp missing shape (profiles_complete shape)
            (decide_eq_true hit))
        | reset k =>
          rw [h] at hit
          change constantRank q late (.inr k) = j at hit
          have eq : value = .inr k := by
            unfold value
            rw [← hit,after.get_exact,keyAt_constant,uniform_run]
          change constantRank q late value ≠ j at varies
          rw [eq] at varies
          exact False.elim (varies hit)

/-- Re-encode a target action after composition, without enumerating the
    horizon or retaining any source blocks. Valid pairs are represented
    by the same word at the two ages. -/
def repack (t : Nat) (after : Directory q late) (width : Nat) (j : Fin (count q late)) :
    Fin (capacity rule t u) :=
  let n := q.liveLength late (after.get j).run
  if 7 ≤ n then
    residual rule t u n
  else
    let a := choose after width j
    ⟨a.number,Nat.lt_of_lt_of_le a.bound (Nat.le_max_right _ _)⟩

theorem recover_repack (before : Directory p early) (after : Directory q late)
    (later : t ≤ u) (input : Input) :
    recover before after (before.encode input) (FrontStream.span input)
      (repack t after (FrontStream.span input) (after.encode input)) = after.encode input := by
  unfold recover repack
  dsimp only
  rw [liveLength_final,liveLength_final]
  by_cases long : 7 ≤ finalLive input
  · rw [if_pos (by omega : 7 ≤ min (2*t) (finalLive input)),
        if_pos (by omega : 7 ≤ min (2*u) (finalLive input))]
    dsimp only [residual]
    rw [show min (2*t) (finalLive input) + min (2*(u-t)) (min (2*u) (finalLive input)-2*t) =
      min (2*u) (finalLive input) by omega]
    exact terminalRank_exact after (Nat.le_refl _) input long
  · rw [if_neg (by omega : ¬7 ≤ min (2*t) (finalLive input)),
        if_neg (by omega : ¬7 ≤ min (2*u) (finalLive input))]
    dsimp only
    rw [unpack_number]
    exact choose_exact after input (by omega)

/-- When both observations are relative to the end of the segment, only
    the first 2u+7 possible increments of its length are significant.
    This quantity cannot place the endpoint in absolute coordinates. -/
def clip (u width : Nat) : Nat := min (2*u+7) width

private theorem smallRank_clip (after : Directory q late) (w : Nat) :
    smallRank after (clip u w) = smallRank after w := by
  funext a
  cases a with
  | live =>
    apply (after.shift_eq_iff _ _).mpr
    unfold clip
    omega
  | reset => rfl
  | tip shape =>
    have shift : shiftRank q late (clip u w-1-shape.1.val) =
        shiftRank q late (w-1-shape.1.val) := by
      apply (after.shift_eq_iff _ _).mpr
      have := shape.1.isLt
      unfold clip
      omega
    have eq (n : Nat) : after.encode [⟨true,n⟩] = shiftRank q late n := by
      apply after.extensional
      intro code
      rw [after.encode_exact,after.shift_exact]
      rfl
    have first (n : Nat) : smallRank after n (.tip shape) =
        after.compose (shiftRank q late (n-1-shape.1.val))
          (after.encode (⟨false,1⟩ :: bitBlocks shape.bits)) := by
      rw [← eq,← after.encode_append]
      rfl
    rw [first,first,shift]

theorem repack_clip (t : Nat) (after : Directory q late) (w : Nat) (j : Fin (count q late)) :
    repack t after (clip u w) j = repack t after w j := by
  have shift := (after.shift_eq_iff (clip u w) w).mpr (by unfold clip; omega)
  have same : choose after (clip u w) j = choose after w j := by
    unfold choose
    rw [shift,smallRank_clip]
  apply Fin.ext
  simp only [repack,apply_ite Fin.val,same]

theorem recover_repack_clip (before : Directory p early) (after : Directory q late)
    (later : t ≤ u) (input : Input) :
    recover before after (before.encode input) (clip u (FrontStream.span input))
      (repack t after (clip u (FrontStream.span input)) (after.encode input)) = after.encode input := by
  rw [repack_clip]
  have exactRank := recover_repack before after later input
  unfold recover at exactRank ⊢
  dsimp only at exactRank ⊢
  rw [liveLength_final] at exactRank ⊢
  by_cases long : 7 ≤ finalLive input
  · have old : 7 ≤ min (2*t) (finalLive input) := by omega
    rw [if_pos old] at exactRank ⊢
    have len : min (2*t) (finalLive input) +
        (repack t after (FrontStream.span input) (after.encode input)).val ≤ 2*u := by
      unfold repack
      rw [liveLength_final,if_pos (by omega : 7 ≤ min (2*u) (finalLive input))]
      dsimp only [residual]
      omega
    unfold terminalRank at exactRank ⊢
    unfold clip
    split <;> split at exactRank <;> first | exact exactRank | omega
  · have old : ¬7 ≤ min (2*t) (finalLive input) := by omega
    rw [if_neg old] at exactRank ⊢
    rwa [smallRank_clip]

end CVLab.FrontSixth.History.ActionRank.AgeTransfer.Universal

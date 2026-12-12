import CVLab.FrontInteriorMixed
import CVLab.FrontSixthSegment

namespace CVLab.FrontFifth.History.ShortTail

open Segment
open PeriodicColumns (liveInterval)

/-- Elapsed cells and the live suffix of a short tail. -/
abbrev Profile := Σ elapsed : Fin 7, Fin (elapsed.val+1)

private def recentLive : List Bool → Nat
  | true :: rest => recentLive rest + 1
  | _ => 0

private theorem recentLive_le (bits : List Bool) : recentLive bits ≤ bits.length := by
  induction bits with
  | nil => decide
  | cons bit rest ih =>
    cases bit
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ ih

private theorem recentLive_true (bits : List Bool) (i : Nat) (within : i < recentLive bits) :
    bits[i]'(Nat.lt_of_lt_of_le within (recentLive_le bits)) = true := by
  induction bits generalizing i with
  | nil => contradiction
  | cons bit rest ih =>
    cases bit with
    | false => contradiction
    | true =>
      cases i with
      | zero => rfl
      | succ i =>
        exact ih i (by simpa only [recentLive,Nat.add_lt_add_iff_right] using within)

private theorem recentLive_false (bits : List Bool) (within : recentLive bits < bits.length) :
    bits[recentLive bits] = false := by
  induction bits with
  | nil => contradiction
  | cons bit rest ih =>
    cases bit with
    | false => rfl
    | true => exact ih (by simpa only [recentLive,List.length_cons,Nat.add_lt_add_iff_right] using within)

def profile (bits : List Bool) (short : bits.length ≤ 6) : Profile :=
  ⟨⟨bits.length,by omega⟩,⟨recentLive bits,by
    change recentLive bits < bits.length+1
    have := recentLive_le bits
    omega⟩⟩

def profiles : List Profile :=
  (List.finRange 7).flatMap fun elapsed => (List.finRange (elapsed.val+1)).map fun k => ⟨elapsed,k⟩

theorem profiles_complete (shape : Profile) : shape ∈ profiles := by
  exact List.mem_flatMap.mpr ⟨shape.1,CVLab.mem_finRange _,List.mem_map.mpr ⟨shape.2,CVLab.mem_finRange _,by
    cases shape
    rfl⟩⟩

theorem profiles_length : profiles.length = 28 := by decide +kernel

/-- A physical representative for each profile, starting at the new cut. -/
def Profile.bits (shape : Profile) : List Bool :=
  List.replicate shape.2.val true ++ List.replicate (shape.1.val-shape.2.val) false

theorem Profile.bits_length (shape : Profile) : shape.bits.length = shape.1.val := by
  have := shape.2.isLt
  simp only [Profile.bits,List.length_append,List.length_replicate]
  omega

private theorem recentLive_rep (live dead : Nat) :
    recentLive (List.replicate live true ++ List.replicate dead false) = live := by
  induction live with
  | zero =>
    cases dead <;> rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,recentLive,ih]

private theorem fin_heq {n m : Nat} (cap : n = m) (a : Fin n) (b : Fin m)
    (value : a.val = b.val) : HEq a b := by
  subst m
  exact heq_of_eq (Fin.ext value)

theorem Profile.realized (shape : Profile) :
    profile shape.bits (by rw [shape.bits_length]; exact Nat.le_of_lt_succ shape.1.isLt) = shape := by
  obtain ⟨elapsed,k⟩ := shape
  have length := Profile.bits_length ⟨elapsed,k⟩
  have live : recentLive (Profile.bits ⟨elapsed,k⟩) = k.val := recentLive_rep _ _
  unfold profile
  apply Sigma.ext (Fin.ext length)
  exact fin_heq (congrArg (·+1) length) _ _ live

/-- The old interval shifts left, and its left endpoint may clip at the new
    horizon. Its right endpoint and the new live suffix are both short. -/
def output (shape : Profile) (offset : Nat) : ShortCode :=
  let h := shape.1.val
  let k := shape.2.val
  have hb := shape.1.isLt
  have kb := shape.2.isLt
  let count : Fin 7 := ⟨k,by omega⟩
  ⟨count,if kept : offset < 15 then
    some (⟨offset-h,by omega⟩,⟨6-h,by change 6-h < 7-k; omega⟩)
  else none⟩

private def pastAfter (t offset : Nat) (bits : List Bool) : Int → Bool :=
  advancePast ((firstDeadCode t offset).representative t) (bitBlocks bits)

private theorem firstDead_rep (t offset : Nat) (z : Int) :
    (firstDeadCode t offset).representative t z =
      if offset < 15 then liveInterval ((offset : Int)-2*(t : Int)) (-2) z else false := by
  have empty : canonical 0 z = false := decide_eq_false (by omega)
  by_cases kept : offset < 15
  · simp only [firstDeadCode,dif_pos kept,Code.representative,if_pos kept]
    change (liveInterval ((offset : Int)-2*(t : Int)) (-2) z || canonical 0 z) = _
    rw [empty,Bool.or_false]
  · simpa only [firstDeadCode,dif_neg kept,Code.representative,if_neg kept,Fin.val_zero] using empty

private theorem oldGap (t offset : Nat) (bits : List Bool) :
    pastAfter t offset bits (-(bits.length : Int)-1) = false := by
  rw [pastAfter,advancePast_bit_before _ bits _ (by omega),
    show (bits.length : Int)+(-(bits.length : Int)-1) = -1 by omega]
  rw [firstDead_rep]
  split
  · exact decide_eq_false (by omega)
  · rfl

private theorem tailFits (t offset : Nat) (bits : List Bool) (late : 12 ≤ t) (short : bits.length ≤ 6) :
    FrontContinuation.Fits (pastAfter t offset bits) 0
      (⟨recentLive bits,by have := recentLive_le bits; omega⟩ : FrontContinuation.State (2*t)) := by
  let k := recentLive bits
  have bound : k ≤ bits.length := recentLive_le bits
  let state : FrontContinuation.State (2*t) := ⟨k,by omega⟩
  have capped : FrontContinuation.jumpLive 0 k = state := by
    apply Fin.ext
    simp only [FrontContinuation.jumpLive,Fin.val_zero,Nat.zero_add,state]
    exact Nat.min_eq_right (by omega)
  change FrontContinuation.Fits (pastAfter t offset bits) 0 state
  rw [← capped]
  apply FrontContinuation.fits_at_dead
  · by_cases inside : k < bits.length
    · rw [show (0 : Int)-(k : Int)-1 = -((k : Int)+1) by omega]
      exact (advancePast_bit _ bits k inside).trans (recentLive_false bits inside)
    · have last : k = bits.length := by omega
      rw [last,Int.zero_sub]
      exact oldGap t offset bits
  · intro z lo hi
    let i := (-z-1).toNat
    have within : i < k := by dsimp [i]; omega
    have coordinate : -((i : Int)+1) = z := by dsimp [i]; omega
    have cell := (advancePast_bit ((firstDeadCode t offset).representative t) bits i (by omega)).trans
      (recentLive_true bits i within)
    rw [coordinate] at cell
    exact cell

private theorem view_before (t offset : Nat) (bits : List Bool)
    (late : 12 ≤ t) (short : bits.length ≤ 6) (z : Int)
    (atOld : z ≤ -(bits.length : Int)-1) :
    olderView t (pastAfter t offset bits) z =
      if offset < 15 then liveInterval (((offset-bits.length : Nat) : Int)-2*(t : Int))
        (-2-(bits.length : Int)) z else false := by
  have past : z < 0 := by omega
  have before : (bits.length : Int)+z < 0 := by omega
  have clipped : ((-8 : Int) - ((2*t-8 : Nat) : Int) ≤ z ∧
    z ≤ (-8 : Int) + ((2*t-8 : Nat) : Int)) ↔ -2*(t : Int) ≤ z := by omega
  unfold olderView FrontStream.clipped
  by_cases within : -2*(t : Int) ≤ z
  · rw [if_pos (clipped.mpr within),FrontPair.join,if_pos past,pastAfter,advancePast_bit_before _ bits z before]
    rw [firstDead_rep]
    split
    · simp only [liveInterval,decide_eq_decide]
      omega
    · rfl
  · rw [if_neg (fun h => within (clipped.mp h))]
    split
    · exact (decide_eq_false (by omega)).symm
    · rfl

/-- Every short tail yields the same raw output on every age in the
    applicable range, before the phase-specific history quotient. -/
theorem prepared (t offset : Nat) (bits : List Bool) (late : 12 ≤ t) (short : bits.length ≤ 6) :
    let past := pastAfter t offset bits
    ∃ (state : FrontContinuation.State (2*t)) (locate : Unit → FrontStream.Located (olderView t past) (-8)),
      FrontContinuation.Fits past 0 state ∧
        encodePrepared t state locate = .inr (output (profile bits short) offset) := by
  let count : Fin 7 := ⟨recentLive bits,by have := recentLive_le bits; omega⟩
  have fit := tailFits t offset bits late short
  by_cases kept : offset < 15
  · let left : Fin 15 := ⟨offset-bits.length,by omega⟩
    let right : Fin (7-count.val) := ⟨6-bits.length,by
      have := recentLive_le bits
      dsimp [count]
      omega⟩
    let lo : Int := (left.val : Int)-2*(t : Int)
    let hi : Int := (right.val : Int)-8
    have upper : hi = -2-(bits.length : Int) := by dsimp [hi,right]; omega
    have inside : lo ≤ -8 ∧ -8 ≤ hi := by dsimp [lo,left]; omega
    have agrees (z : Int) (before : z ≤ hi+1) :
        olderView t (pastAfter t offset bits) z = liveInterval lo hi z := by
      rw [view_before t offset bits late short z (by omega),if_pos kept,← upper]
    let run : FrontPair.Run (olderView t (pastAfter t offset bits)) :=
      ⟨lo,hi,fun z le ge => (agrees z (by omega)).trans (decide_eq_true ⟨le,ge⟩),
        (agrees (lo-1) (by omega)).trans (decide_eq_false (by omega)),
        (agrees (hi+1) (by omega)).trans (decide_eq_false (by omega))⟩
    refine ⟨⟨count.val,by have := count.isLt; omega⟩,fun _ => .live run inside,fit,?_⟩
    rw [encodePrepared_known_run t count (by have := count.isLt; omega) left right run inside rfl rfl]
    simp only [output,profile,dif_pos kept]
    rfl
  · have dark : olderView t (pastAfter t offset bits) (-8) = false := by
      rw [view_before t offset bits late short (-8) (by omega),if_neg kept]
    refine ⟨⟨count.val,by have := count.isLt; omega⟩,fun _ => .dead dark,fit,?_⟩
    rw [encodePrepared_dark t count (by have := count.isLt; omega) dark]
    simp only [output,profile,dif_neg kept]
    rfl

private theorem encode_of_reads (compiled : Compiled high (phaseOf t)) (late : 28 ≤ t)
    (past : Int → Bool) (raw : Code t)
    (correct : ∀ future i, decode high t raw future i =
      Obs high t ((i : Int)-t) (FrontPair.join past future)) :
    compiled.encode past = compiled.compress raw := by
  apply compiled.observational_injective late
  intro future i
  rw [← compiled.expand_exact late,← compiled.expand_exact late,compiled.exact late,compiled.decode_compress late]
  exact (correct future i).symm

/-- A short tail's sixteen output labels depend on its profile and phase. -/
theorem five_sample (program : BlockProgram high t) (late : 28 ≤ t) (bits : List Bool)
    (short : bits.length ≤ 6) (j : Fin 16) :
    InteriorMixed.sample (fiveOrdinal program late) (bitBlocks bits) j =
      .inr (program.catalog.index (output (profile bits short) (15-j.val))) := by
  let offset := 15-j.val
  let raw := firstDeadCode t offset
  let past := raw.representative t
  have initial : program.catalog.encode past = program.catalog.compress raw :=
    encode_of_reads program.catalog late past raw (fun future i => raw.representative_exact (by omega) high future i)
  change program.advance late (program.catalog.compress raw) (bitBlocks bits) = _
  rw [← initial,program.advance_encode late]
  obtain ⟨state,locate,fits,result⟩ := prepared t offset bits (by omega) short
  have exactAt (future : Int → Bool) (i : Nat) :=
    prepared_exact high (by omega) fits locate future i
  rw [result] at exactAt
  exact encode_of_reads program.catalog late _ _ exactAt

/-- Prepare the age-independent output vector using any short catalog indexer. -/
def phaseResponses (index : ShortCode → α) (shape : Profile) : Vector α 16 :=
  Vector.ofFn (fun j => index (output shape (15-j.val)))

@[nospecialize] def phasePrepared [DecidableEq α] (index : ShortCode → α) (shape : Profile) : InteriorMixed.Prepared α :=
  InteriorMixed.prepareResponses (phaseResponses index shape)

theorem five_prepare (program : BlockProgram high t) (late : 28 ≤ t) (bits : List Bool)
    (short : bits.length ≤ 6) :
    InteriorMixed.prepare (fiveOrdinal program late) (bitBlocks bits) =
      (phasePrepared program.catalog.index (profile bits short)).map Sum.inr := by
  have answers : Vector.ofFn (InteriorMixed.sample (fiveOrdinal program late) (bitBlocks bits)) =
      (phaseResponses program.catalog.index (profile bits short)).map Sum.inr := by
    apply Vector.ext
    intro i within
    simp only [Vector.getElem_ofFn,Vector.getElem_map,phaseResponses]
    exact five_sample program late bits short ⟨i,within⟩
  rw [InteriorMixed.prepare,answers,InteriorMixed.prepareResponses_map Sum.inr (fun _ _ => Sum.inr.inj)]
  rfl

private theorem prepare_bits (ordinal : OrdinalAdvance s t) (tail : List FrontStream.Block) :
    InteriorMixed.prepare ordinal tail = InteriorMixed.prepare ordinal (bitBlocks (blockBits tail)) := by
  unfold InteriorMixed.prepare
  apply congrArg InteriorMixed.prepareResponses
  apply Vector.ext
  intro j inside
  simp only [Vector.getElem_ofFn,InteriorMixed.sample]
  exact (ordinal.machine.advance_bits _ tail).symm

/-- Only the 28 physical short profiles are needed for every nonconstant
    interior key. Tails longer than six cells are absorbed by the guard. -/
theorem moving_key_iff (ordinal : OrdinalAdvance s t)
    (templates : Profile → InteriorMixed.Prepared (OrdinalCode s t))
    (verified : ∀ bits short, InteriorMixed.prepare ordinal (bitBlocks bits) = templates (profile bits short))
    (key : InteriorMixed.Key (OrdinalCode s t)) (moving : key.lastChange.isSome = true) :
    (∃ (leading : InteriorMixed.Leading t) (tail : List FrontStream.Block),
      InteriorMixed.compile ordinal leading tail = key) ↔
    (∃ (leading : InteriorMixed.Leading t) (shape : Profile), (templates shape).atLeading leading = key) := by
  constructor
  · rintro ⟨leading,tail,exactKey⟩
    have short : FrontStream.span tail ≤ 6 := by
      apply Classical.byContradiction
      intro wide
      let base : OrdinalCode s t := .inl ⟨0,by have := ordinal.late; omega⟩
      have constant : (InteriorMixed.prepare ordinal tail).lastInWindow = none := by
        apply (InteriorMixed.constant_iff ordinal leading tail).mp
        refine ⟨(InteriorMixed.compile ordinal leading tail).run base,fun code => ?_⟩
        simp only [InteriorMixed.compile_exact]
        exact SegmentForm.long_tail_constant ordinal.machine leading.val tail (by omega) code base
      have placed : (InteriorMixed.compile ordinal leading tail).lastChange = none := by
        simp only [InteriorMixed.compile,InteriorMixed.Prepared.atLeading,constant,Option.map]
      rw [exactKey] at placed
      simp [placed] at moving
    let bits := blockBits tail
    have fits : bits.length ≤ 6 := by simpa only [bits,blockBits_length] using short
    refine ⟨leading,profile bits fits,?_⟩
    unfold InteriorMixed.compile at exactKey
    rw [prepare_bits ordinal tail,verified bits fits] at exactKey
    exact exactKey
  · rintro ⟨leading,shape,same⟩
    have fits : shape.bits.length ≤ 6 := by rw [shape.bits_length]; exact Nat.le_of_lt_succ shape.1.isLt
    refine ⟨leading,bitBlocks shape.bits,?_⟩
    unfold InteriorMixed.compile
    rw [verified shape.bits fits,shape.realized]
    exact same

end CVLab.FrontFifth.History.ShortTail

namespace CVLab.FrontSixth.History

open FrontFifth.History (phaseOf)
open FrontFifth.History.ShortTail (profile output prepared phaseResponses phasePrepared)
open FrontFifth.History.Segment (bitBlocks)

private theorem encode_of_reads (compiled : Compiled high (phaseOf t)) (late : 60 ≤ t)
    (past : Int → Bool) (raw : Code t)
    (correct : ∀ future i, decode high t late raw future i =
      Obs high t ((i : Int)-t) (FrontPair.join past future)) :
    compiled.encode past = compiled.compress raw := by
  apply compiled.observational_injective late
  intro future i
  rw [← compiled.expand_exact late,← compiled.expand_exact late,compiled.exact late,compiled.decode_compress late]
  exact (correct future i).symm

theorem six_sample (program : BlockProgram high t) (late : 60 ≤ t) (bits : List Bool)
    (short : bits.length ≤ 6) (j : Fin 16) :
    FrontFifth.History.InteriorMixed.sample (program.ordinal late) (bitBlocks bits) j =
      .inr (program.catalog.index (output (profile bits short) (15-j.val))) := by
  let offset := 15-j.val
  let raw := FrontFifth.History.firstDeadCode t offset
  let past := raw.representative t
  have initial : program.catalog.encode past = program.catalog.compress raw :=
    encode_of_reads program.catalog late past raw (fun future i => representative_exact high late raw future i)
  change program.advance late (program.catalog.compress raw) (bitBlocks bits) = _
  rw [← initial,program.advance_encode late]
  obtain ⟨state,locate,fits,result⟩ := prepared t offset bits (by omega) short
  have exactAt (future : Int → Bool) (i : Nat) :=
    prepared_exact high late fits locate future i
  rw [result] at exactAt
  exact encode_of_reads program.catalog late _ _ exactAt

theorem six_prepare (program : BlockProgram high t) (late : 60 ≤ t) (bits : List Bool)
    (short : bits.length ≤ 6) :
    FrontFifth.History.InteriorMixed.prepare (program.ordinal late) (bitBlocks bits) =
      (phasePrepared program.catalog.index (profile bits short)).map Sum.inr := by
  have answers : Vector.ofFn (FrontFifth.History.InteriorMixed.sample (program.ordinal late) (bitBlocks bits)) =
      (phaseResponses program.catalog.index (profile bits short)).map Sum.inr := by
    apply Vector.ext
    intro i within
    simp only [Vector.getElem_ofFn,Vector.getElem_map,phaseResponses]
    exact six_sample program late bits short ⟨i,within⟩
  rw [FrontFifth.History.InteriorMixed.prepare,answers,
    FrontFifth.History.InteriorMixed.prepareResponses_map Sum.inr (fun _ _ => Sum.inr.inj)]
  rfl

end CVLab.FrontSixth.History

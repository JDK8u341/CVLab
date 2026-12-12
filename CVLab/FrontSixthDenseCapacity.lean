import CVLab.FrontSixthDenseEquiv
import CVLab.FrontSixthDenseCode
import CVLab.FrontSixthTrackCounts
import CVLab.FrontSixthAllAgesBits

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

open FrontFifth.History (phaseOf)

theorem rank_exact {a b : Word} (len : a.width = b.width) :
    (rank a).val = (rank b).val ↔ a.Eqv b := by
  rw [rank_slot len,eqv_slot]
  exact ⟨fun h => ⟨len,h⟩,And.right⟩

theorem get_rank (a : Word) : (get a.width (rank a)).Eqv a :=
  (eqv_slot _ _).mpr ⟨rfl,slot_get_rank a⟩

theorem decode_rank (a : Word) (q : BlockProgram rule t) (late : 60 ≤ t)
    (past future : Int → Bool) (offset : Nat) :
    (get a.width (rank a)).decode q late past future offset = a.decode q late past future offset :=
  ((Word.eqv_iff _ _).mp (get_rank a)).2 rule t q late past future offset

/-- One field for all inputs of this exact width, with arbitrarily
    different decoding algorithms per rule and age. -/
def Alphabet (width k : Nat) : Prop :=
  ∃ save : Input → Fin k, ∀ rule v, 60 ≤ v →
    ∃ decode : Fin k → (Int → Bool) → (Int → Bool) → Nat → Response,
      ∀ input, FrontStream.span input = width → ∀ past future offset,
        decode (save input) past future offset = read rule v input past future offset

theorem count_pos (width : Nat) : 0 < count width := by
  cases width with
  | zero => rw [count_small (by decide)]; decide
  | succ n => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (count_increases n)

theorem alphabet_upper (fits : count width ≤ k) : Alphabet width k := by
  let save := fun input => (⟨min (rank (encode input)).val (count width-1),by
    have := count_pos width
    omega⟩ : Fin k)
  refine ⟨save,?_⟩
  intro rule v late
  let q := BlockProgram.prepare (t := v) (Compiled.prepare rule (phaseOf v))
  let pick := fun i : Fin k => (⟨min i.val (count width-1),by have := count_pos width; omega⟩ :
    Fin (count width))
  refine ⟨fun i => (get width (pick i)).decode q late,?_⟩
  intro input len past future offset
  subst width
  have eq : pick (save input) = rank (encode input) := by
    apply Fin.ext
    have bound : (rank (encode input)).val < count (FrontStream.span input) := (rank (encode input)).isLt
    dsimp only [pick,save]
    omega
  dsimp only
  rw [eq]
  exact (decode_rank (encode input) q late past future offset).trans (decode_encode q late _ _ _ _)

/-- Decode each rank into an actual sparse word of the given width.
    No two of these words can collide under any adequate encoder. -/
theorem alphabet_lower (ok : Alphabet width k) : count width ≤ k := by
  obtain ⟨save,serve⟩ := ok
  let tag := fun i : Fin (count width) => save (get width i).replay
  have distinct (i j : Fin (count width)) (hit : tag i = tag j) : i = j := by
    have eq : (get width i).Eqv (get width j) := by
      refine (Word.eqv_iff _ _).mpr ⟨rfl,?_⟩
      intro rule v q late past future offset
      obtain ⟨decode,valid⟩ := serve rule v late
      rw [Word.decode_replay,Word.decode_replay,
        ← valid _ (Word.span (get width i)),← valid _ (Word.span (get width j))]
      exact congrArg (fun z => decode z past future offset) hit
    have ranked := (rank_exact (a := get width i) (b := get width j) rfl).mpr eq
    rw [rank_get,rank_get] at ranked
    exact Fin.ext ranked
  have unique : ((List.finRange _).map tag).Nodup :=
    List.pairwise_map.mpr ((finRange_distinct _).imp (fun away hit => away (distinct _ _ hit)))
  simpa only [List.length_map,List.length_finRange] using
    nodup_length_of_subset _ (List.finRange k) unique (fun i _ => mem_finRange i)

theorem alphabet_iff (width k : Nat) : Alphabet width k ↔ count width ≤ k :=
  ⟨alphabet_lower,alphabet_upper⟩

def decodeBits (width : Nat) (q : BlockProgram rule v) (late : 60 ≤ v)
    (bits : BitVec w) : (Int → Bool) → (Int → Bool) → Nat → Response :=
  fun past future offset =>
    (parse width bits).elim blank (fun item => item.decode q late past future offset)

theorem decode_pack (a : Word) (fits : count a.width ≤ 2^w) (q : BlockProgram rule v)
    (late : 60 ≤ v) (past future : Int → Bool) (offset : Nat) :
    decodeBits a.width q late (pack w a) past future offset = a.decode q late past future offset := by
  exact (congrArg (fun o : Option Word => o.elim blank
    (fun x => x.decode q late past future offset)) (parse_pack a fits)).trans
      (decode_rank a q late past future offset)

/-- Exact for every width, including the empty word at zero bits. -/
theorem width_bits_iff (width w : Nat) : WidthBits width w ↔ count width ≤ 2^w := by
  constructor
  · rintro ⟨save,serve⟩
    apply alphabet_lower
    refine ⟨fun input => (save input).toFin,?_⟩
    intro rule v late
    obtain ⟨decode,valid⟩ := serve rule v late
    exact ⟨fun i => decode (BitVec.ofFin i),fun input len => valid input len⟩
  · intro fits
    refine ⟨fun input => pack w (encode input),?_⟩
    intro rule v late
    let q := BlockProgram.prepare (t := v) (Compiled.prepare rule (phaseOf v))
    refine ⟨decodeBits width q late,?_⟩
    intro input len past future offset
    subst width
    exact (decode_pack (encode input) fits q late past future offset).trans (decode_encode q late _ _ _ _)

theorem bits_fast (width w : Nat) : WidthBits width w ↔ countFast width ≤ 2^w := by
  rw [countFast_exact,width_bits_iff]

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

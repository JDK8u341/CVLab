import CVLab.FrontSixthCatalog
import CVLab.FrontFifthBlockProgram

namespace CVLab.FrontSixth.History

open FrontFifth.History (afterSegment prependSegment join_afterSegment concatSegment advancePast phaseOf)

theorem afterSegment_exact (high : Bool) (t : Nat) (past future : Int → Bool)
    (segment : Nat → Bool) (length offset : Nat) :
    Obs high t ((offset : Int)-t) (FrontPair.join (afterSegment past segment length) future) =
      Obs high t (((offset+length : Nat) : Int)-t) (FrontPair.join past (prependSegment segment length future)) := by
  apply Prod.ext (FrontFifth.History.afterSegment_exact high t past future segment length offset)
  simp only [Obs,join_afterSegment,translated]
  rw [show (length : Int)+((offset : Int)-t) = ((offset+length : Nat) : Int)-t by omega]

theorem equivalent_afterSegment {high : Bool} {t : Nat} {a b : Int → Bool}
    (same : Equivalent high t a b) (segment : Nat → Bool) (length : Nat) :
    Equivalent high t (afterSegment a segment length) (afterSegment b segment length) := by
  intro future offset
  rw [afterSegment_exact,afterSegment_exact]
  exact same (prependSegment segment length future) (offset+length)

theorem appendRaw_exact (high : Bool) {t : Nat} (late : 60 ≤ t)
    (code : Code t) (bit : Bool) (length : Nat) (future : Int → Bool) (offset : Nat) :
    decode high t late (code.appendBlock (by omega) bit length) future offset =
      Obs high t ((offset : Int)-t) (FrontPair.join
        (afterSegment (code.representative t) (fun _ => bit) length) future) := by
  by_cases zero : length = 0
  · subst length
    rw [show code.appendBlock (by omega) bit 0 = code from rfl,representative_exact high late]
    congr 1
    funext z
    by_cases past : z < 0 <;> simp [FrontPair.join,afterSegment,past]
  · obtain ⟨_,locate,fits,h⟩ := code.appendBlock_prepared (by omega) bit length (by omega)
    rw [h]
    exact prepared_exact high late fits locate future offset

/-- Cache a physical endpoint representative for each short label. -/
structure BlockProgram (high : Bool) (t : Nat) where
  catalog : Compiled high (phaseOf t)
  witnesses : Vector (Code t) (shortCount high (phaseOf t))
  witness_exact : ∀ i : Fin (shortCount high (phaseOf t)),
    witnesses[i.val] = catalog.expand (.inr i)

def BlockProgram.prepare (catalog : Compiled high (phaseOf t)) : BlockProgram high t :=
  ⟨catalog,catalog.witnesses,catalog.witnesses_exact⟩

def BlockProgram.witness (program : BlockProgram high t) : CompactCode high t → Code t
  | .inl long => .inl long
  | .inr short => program.witnesses[short.val]

private theorem BlockProgram.witness_eq (program : BlockProgram high t) (code : CompactCode high t) :
    program.witness code = program.catalog.expand code := by
  cases code with
  | inl _ => rfl
  | inr i => exact program.witness_exact i

/-- A long constant input is handled by endpoint arithmetic and a bounded
    recompilation of the short signature, if needed. -/
def BlockProgram.appendBlock (program : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (bit : Bool) (length : Nat) : CompactCode high t :=
  if length = 0 then code else
    program.catalog.compress ((program.witness code).appendBlock (by omega) bit length)

theorem BlockProgram.appendBlock_exact (program : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (bit : Bool) (length : Nat) (future : Int → Bool) (offset : Nat) :
    program.catalog.decode late (program.appendBlock late code bit length) future offset =
      Obs high t ((offset : Int)-t)
        (FrontPair.join (afterSegment ((program.witness code).representative t) (fun _ => bit) length) future) := by
  unfold BlockProgram.appendBlock
  split
  · rename_i eq
    subst length
    rw [program.witness_eq,program.catalog.expand_exact late]
    congr 1
    funext x
    by_cases past : x < 0 <;> simp [FrontPair.join,afterSegment,past]
  · rw [program.catalog.decode_compress late]
    exact appendRaw_exact high late _ bit length future offset

theorem BlockProgram.encode_witness (program : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) :
    program.catalog.encode ((program.witness code).representative t) = code := by
  rw [program.witness_eq]
  apply program.catalog.observational_injective late
  exact program.catalog.equivalent_encode late _

theorem BlockProgram.appendBlock_encode (program : BlockProgram high t) (late : 60 ≤ t)
    (past : Int → Bool) (bit : Bool) (length : Nat) :
    program.appendBlock late (program.catalog.encode past) bit length =
      program.catalog.encode (afterSegment past (fun _ => bit) length) := by
  apply program.catalog.observational_injective late
  intro future offset
  rw [← program.catalog.expand_exact late,← program.catalog.expand_exact late,
    program.appendBlock_exact late,program.catalog.exact late,program.witness_eq]
  exact equivalent_afterSegment (program.catalog.equivalent_encode late past) (fun _ => bit) length future offset

theorem BlockProgram.appendBlock_merge (program : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (bit : Bool) (m n : Nat) :
    program.appendBlock late (program.appendBlock late code bit m) bit n =
      program.appendBlock late code bit (m+n) := by
  have same : concatSegment (fun _ => bit) m (fun _ => bit) = fun _ => bit := by
    funext i
    simp [concatSegment]
  rw [← program.encode_witness late code,program.appendBlock_encode,program.appendBlock_encode,
    program.appendBlock_encode,FrontFifth.History.afterSegment_append,same]

theorem BlockProgram.appendBlock_dead (program : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) {length : Nat} (long : 8 ≤ length) :
    program.appendBlock late code false length = program.catalog.compress (.inr ⟨0,none⟩) := by
  unfold BlockProgram.appendBlock
  rw [if_neg (by omega),FrontFifth.History.Code.appendBlock_dead _ _ long]

theorem BlockProgram.appendBlock_live (program : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) {length : Nat} (long : 7 ≤ length) :
    ∃ i, program.appendBlock late code true length = .inl i ∧
      i.val+7 = min (2*t) (((program.witness code).suffix (by omega)).val+length) := by
  unfold BlockProgram.appendBlock
  rw [if_neg (by omega),FrontFifth.History.Code.appendBlock_live _ _ long]
  refine ⟨_,rfl,?_⟩
  let count := ((program.witness code).suffix (by omega)).val
  change min (2*t) (count+length)-7+7 = min (2*t) (count+length)
  omega

def BlockProgram.advance (program : BlockProgram high t) (late : 60 ≤ t) (code : CompactCode high t)
    (blocks : List FrontStream.Block) : CompactCode high t :=
  blocks.foldl (fun state block => program.appendBlock late state block.value block.length) code

theorem BlockProgram.advance_encode (program : BlockProgram high t) (late : 60 ≤ t)
    (past : Int → Bool) (blocks : List FrontStream.Block) :
    program.advance late (program.catalog.encode past) blocks = program.catalog.encode (advancePast past blocks) := by
  induction blocks generalizing past with
  | nil => rfl
  | cons head tail ih =>
    simp only [BlockProgram.advance,advancePast,List.foldl_cons]
    rw [program.appendBlock_encode late]
    exact ih _

theorem BlockProgram.advance_append (program : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (left right : List FrontStream.Block) :
    program.advance late code (left++right) =
      program.advance late (program.advance late code left) right :=
  List.foldl_append

theorem BlockProgram.advance_forget (program : BlockProgram high t)
    (five : FrontFifth.History.BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (blocks : List FrontStream.Block) :
    program.catalog.forget five.catalog (program.advance late code blocks) =
      five.advance (by omega) (program.catalog.forget five.catalog code) blocks := by
  let row := (program.witness code).representative t
  have start : program.catalog.encode row = code := program.encode_witness late code
  rw [← start,program.advance_encode late,program.catalog.forget_encode _ late,
    program.catalog.forget_encode _ late,five.advance_encode]

end CVLab.FrontSixth.History

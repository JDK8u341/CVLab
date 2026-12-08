import CVLab.FrontFifthCatalog
import CVLab.FrontFifthBlocks

namespace CVLab.FrontFifth.History

/-- Cache one sparse witness per short history class. The long branch already
    carries its witness as a length. -/
structure BlockProgram (high : Bool) (t : Nat) where
  catalog : Compiled high (phaseOf t)
  witnesses : Vector (Code t) (6+correction high (phaseOf t))
  witness_exact : ∀ i : Fin (6+correction high (phaseOf t)),
    witnesses[i.val] = catalog.expand (.inr i)

def BlockProgram.prepare (catalog : Compiled high (phaseOf t)) : BlockProgram high t :=
  ⟨catalog,Vector.ofFn (fun i => catalog.expand (.inr i)),by intro i; simp⟩

def BlockProgram.witness (program : BlockProgram high t) : CompactCode high t → Code t
  | .inl long => .inl long
  | .inr short => program.witnesses[short.val]

private theorem BlockProgram.witness_eq (program : BlockProgram high t) (code : CompactCode high t) :
    program.witness code = program.catalog.expand code := by
  cases code with
  | inl _ => rfl
  | inr i => exact program.witness_exact i

/-- No iteration over the length of the appended block is required. -/
def BlockProgram.appendBlock (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) (bit : Bool) (length : Nat) : CompactCode high t :=
  if length = 0 then code else
    program.catalog.compress (Code.appendBlock (program.witness code) (by omega) bit length)

theorem BlockProgram.appendBlock_exact (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) (bit : Bool) (length : Nat) (future : Int → Bool) (offset : Nat) :
    program.catalog.decode (program.appendBlock late code bit length) future offset =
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
    exact Code.appendBlock_exact _ (by omega) high bit length future offset

theorem BlockProgram.encode_witness (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) :
    program.catalog.encode ((program.witness code).representative t) = code := by
  rw [program.witness_eq]
  apply program.catalog.observational_injective late
  exact program.catalog.equivalent_encode late _

theorem BlockProgram.appendBlock_encode (program : BlockProgram high t) (late : 28 ≤ t)
    (past : Int → Bool) (bit : Bool) (length : Nat) :
    program.appendBlock late (program.catalog.encode past) bit length =
      program.catalog.encode (afterSegment past (fun _ => bit) length) := by
  apply program.catalog.observational_injective late
  intro future offset
  rw [← program.catalog.expand_exact late,← program.catalog.expand_exact late,
    program.appendBlock_exact late,program.catalog.exact late,program.witness_eq]
  exact equivalent_afterSegment (program.catalog.equivalent_encode late past) (fun _ => bit) length future offset

theorem BlockProgram.appendBlock_merge (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) (bit : Bool) (m n : Nat) :
    program.appendBlock late (program.appendBlock late code bit m) bit n =
      program.appendBlock late code bit (m+n) := by
  have same : concatSegment (fun _ => bit) m (fun _ => bit) = fun _ => bit := by
    funext i
    simp [concatSegment]
  rw [← program.encode_witness late code,program.appendBlock_encode,program.appendBlock_encode,
    program.appendBlock_encode,afterSegment_append,same]

theorem BlockProgram.appendBlock_dead (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) {length : Nat} (long : 8 ≤ length) :
    program.appendBlock late code false length = program.catalog.compress (.inr ⟨0,none⟩) := by
  unfold BlockProgram.appendBlock
  rw [if_neg (by omega),Code.appendBlock_dead _ _ long]

theorem BlockProgram.appendBlock_live (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) {length : Nat} (long : 7 ≤ length) :
    ∃ i, program.appendBlock late code true length = .inl i ∧
      i.val+7 = min (2*t) (((program.witness code).suffix (by omega)).val+length) := by
  unfold BlockProgram.appendBlock
  rw [if_neg (by omega),Code.appendBlock_live _ _ long]
  refine ⟨_,rfl,?_⟩
  let count := ((program.witness code).suffix (by omega)).val
  change min (2*t) (count+length)-7+7 = min (2*t) (count+length)
  omega

def BlockProgram.advance (program : BlockProgram high t) (late : 28 ≤ t) (code : CompactCode high t)
    (blocks : List FrontStream.Block) : CompactCode high t :=
  blocks.foldl (fun state block => program.appendBlock late state block.value block.length) code

def advancePast (past : Int → Bool) (blocks : List FrontStream.Block) : Int → Bool :=
  blocks.foldl (fun state block => afterSegment state (fun _ => block.value) block.length) past

theorem BlockProgram.advance_encode (program : BlockProgram high t) (late : 28 ≤ t)
    (past : Int → Bool) (blocks : List FrontStream.Block) :
    program.advance late (program.catalog.encode past) blocks = program.catalog.encode (advancePast past blocks) := by
  induction blocks generalizing past with
  | nil => rfl
  | cons head tail ih =>
    simp only [BlockProgram.advance,advancePast,List.foldl_cons]
    rw [program.appendBlock_encode late]
    exact ih _

theorem BlockProgram.advance_append (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) (left right : List FrontStream.Block) :
    program.advance late code (left++right) =
      program.advance late (program.advance late code left) right :=
  List.foldl_append

theorem BlockProgram.advance_eq_iff (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) (left right : List FrontStream.Block)
    : program.advance late code left = program.advance late code right ↔
      Equivalent high t (advancePast ((program.witness code).representative t) left)
        (advancePast ((program.witness code).representative t) right) := by
  conv =>
    lhs
    lhs
    rw [← program.encode_witness late code,program.advance_encode late]
  conv =>
    lhs
    rhs
    rw [← program.encode_witness late code,program.advance_encode late]
  exact program.catalog.encode_eq_iff late _ _

private theorem advancePast_covers (row past : Int → Bool) (edge : Int) (blocks : List FrontStream.Block)
    (initial : ∀ x, x < 0 → past x = row (edge+x)) (covers : FrontStream.Covers row edge blocks) :
    ∀ x, x < 0 → advancePast past blocks x = row (edge+(FrontStream.span blocks : Int)+x) := by
  induction blocks generalizing past edge with
  | nil => simpa [advancePast,FrontStream.span] using initial
  | cons block rest ih =>
    have shifted (x : Int) (before : x < 0) :
        afterSegment past (fun _ => block.value) block.length x = row (edge+(block.length : Int)+x) := by
      unfold afterSegment
      dsimp only
      split
      · rename_i old
        rw [initial _ old,Int.add_assoc]
      · rename_i new
        exact (covers.1 _ (by omega) (by omega)).symm
    simpa only [advancePast,List.foldl_cons,FrontStream.span,List.map_cons,List.sum_cons,
      Int.natCast_add,Int.add_assoc] using ih _ _ shifted covers.2

private theorem covers_join (past input : Int → Bool) (edge : Int) (nonneg : 0 ≤ edge)
    (blocks : List FrontStream.Block) (covers : FrontStream.Covers input edge blocks) :
    FrontStream.Covers (FrontPair.join past input) edge blocks := by
  induction blocks generalizing edge with
  | nil => trivial
  | cons block rest ih =>
    refine ⟨fun x lower upper => ?_,ih _ (by omega) covers.2⟩
    rw [FrontPair.join,if_neg (by omega)]
    exact covers.1 x lower upper

/-- Equal-length covers of the same finite input may be exchanged at any
    reachable or supplied history number. -/
theorem BlockProgram.advance_replace (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) (input : Int → Bool) (left right : List FrontStream.Block)
    (leftCover : FrontStream.Covers input 0 left) (rightCover : FrontStream.Covers input 0 right)
    (sameLength : FrontStream.span left = FrontStream.span right) :
    program.advance late code left = program.advance late code right := by
  let past := (program.witness code).representative t
  let row := FrontPair.join past input
  have initial (x : Int) (early : x < 0) : past x = row (0+x) := by
    simp only [row,Int.zero_add,FrontPair.join,if_pos early]
  have leftRead := advancePast_covers row past 0 left initial (covers_join past input 0 (by omega) left leftCover)
  have rightRead := advancePast_covers row past 0 right initial (covers_join past input 0 (by omega) right rightCover)
  apply (program.advance_eq_iff late code left right).mpr
  intro future offset
  congr 1
  funext x
  by_cases before : x < 0
  · simp only [FrontPair.join,if_pos before]
    rw [leftRead x before,rightRead x before,sameLength]
  · simp only [FrontPair.join,if_neg before]

theorem BlockProgram.advance_read (program : BlockProgram high t) (late : 28 ≤ t)
    (past row : Int → Bool) (edge : Int) (blocks : List FrontStream.Block)
    (initial : ∀ x, x < 0 → past x = row (edge+x)) (covers : FrontStream.Covers row edge blocks)
    (offset : Nat) :
    let cut := edge+(FrontStream.span blocks : Int)
    program.catalog.decode (program.advance late (program.catalog.encode past) blocks) (fun x => row (cut+x)) offset =
      Obs high t ((offset : Int)-t) (fun x => row (cut+x)) := by
  dsimp only
  rw [program.advance_encode late,program.catalog.exact late]
  congr 1
  funext x
  by_cases before : x < 0
  · simp only [FrontPair.join,if_pos before]
    exact advancePast_covers row past edge blocks initial covers x before
  · simp only [FrontPair.join,if_neg before]

end CVLab.FrontFifth.History

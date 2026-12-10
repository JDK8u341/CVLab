import CVLab.FrontFifthBlockProgram

namespace CVLab.FrontFifth.History

theorem fits_dead_then_live (past : Int → Bool) (cap d n : Nat) (dead : 0 < d) :
    FrontContinuation.Fits (afterSegment (afterSegment past (fun _ => false) d) (fun _ => true) n)
      0 (FrontContinuation.jumpLive (0 : FrontContinuation.State cap) n) := by
  apply FrontContinuation.fits_at_dead
  · change (if (n : Int)+(0-(n : Int)-1) < 0 then
      afterSegment past (fun _ => false) d ((n : Int)+(0-(n : Int)-1)) else true) = false
    rw [show (n : Int)+(0-(n : Int)-1) = -1 by omega]
    simp [afterSegment,show ¬ (d : Int)+(-1) < 0 by omega]
  · intro z lo hi
    exact if_neg (by omega : ¬ (n : Int)+z < 0)

/-- A nonempty dead block followed by at least seven live cells resets the
    history to the known long suffix. -/
theorem BlockProgram.append_dead_live (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) (d n : Nat) (dead : 0 < d) (wide : 7 ≤ n) :
    program.appendBlock late (program.appendBlock late code false d) true n =
      .inl ⟨min (2*t) n-7,by omega⟩ := by
  let i : Fin (2*t-6) := ⟨min (2*t) n-7,by omega⟩
  change _ = (Sum.inl i : CompactCode high t)
  rw [← program.encode_witness late code,program.appendBlock_encode,program.appendBlock_encode]
  conv =>
    rhs
    rw [← program.encode_witness late (.inl i)]
  apply (program.catalog.encode_eq_iff late _ _).mpr
  apply (equivalent_iff high (by omega) (fits_dead_then_live _ _ _ _ dead)
    (Code.representative_fits (.inl i) (by omega))).mpr
  refine ⟨Fin.ext ?_,?_⟩
  · simp only [FrontContinuation.jumpLive,Fin.val_zero,Nat.zero_add,Code.suffix]
    dsimp [i]
    omega
  · intro j within
    simp only [FrontContinuation.jumpLive,Fin.val_zero,Nat.zero_add] at within
    omega

/-- A right-aligned segment. A dead bit separates each pair of live runs.
    Exhausting the budget discards everything to its left. -/
inductive Segment : Nat → Type
  | stop : Segment 0
  | live (length : Nat) : Segment (budget+1)
  | dead (length : Nat) (older : Segment budget) : Segment (budget+1)
  deriving Repr

namespace Segment

/-- Specification only. The most recent bit comes first. -/
def bits : Segment budget → List Bool
  | .stop => []
  | .live n => List.replicate n true
  | .dead n p => List.replicate n true ++ false :: p.bits

private def clip : List Bool → Nat → List Bool
  | _, 0 => []
  | [], _+1 => []
  | true :: xs, k+1 => true :: clip xs (k+1)
  | false :: xs, k+1 => false :: clip xs k

@[simp] private theorem clip_zero (xs : List Bool) : clip xs 0 = [] := by
  cases xs with
  | nil => rfl
  | cons bit _ => cases bit <;> rfl

private theorem replicate_add (n m : Nat) (a : α) :
    List.replicate (n+m) a = List.replicate n a ++ List.replicate m a := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.succ_add,List.replicate_succ,List.cons_append,ih]

private theorem clip_live (n : Nat) (xs : List Bool) (k : Nat) :
    clip (List.replicate n true ++ xs) (k+1) = List.replicate n true ++ clip xs (k+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.cons_append,clip,ih]

private theorem clip_clip (xs : List Bool) (m n : Nat) (le : m ≤ n) :
    clip (clip xs n) m = clip xs m := by
  induction xs generalizing m n with
  | nil => cases m <;> cases n <;> simp [clip]
  | cons bit xs ih =>
    cases m with
    | zero => simp
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        cases bit
        · simp only [clip,List.cons.injEq,true_and]
          exact ih _ _ (by omega)
        · simp only [clip,List.cons.injEq,true_and]
          exact ih _ _ le

private theorem clip_append (xs ys : List Bool) (k : Nat) :
    clip (clip xs k ++ ys) k = clip (xs++ys) k := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      cases x <;> simp only [clip,List.cons_append,List.cons.injEq,true_and] <;> exact ih _

private theorem clip_append_right (xs ys : List Bool) (m n : Nat) (le : m ≤ n) :
    clip (xs ++ clip ys n) m = clip (xs ++ ys) m := by
  induction xs generalizing m with
  | nil => simpa only [List.nil_append] using clip_clip ys m n le
  | cons bit xs ih =>
    cases m with
    | zero => simp
    | succ m =>
      cases bit
      · simp only [List.cons_append,clip,ih _ (by omega : m ≤ n)]
      · simp only [List.cons_append,clip,ih _ le]

private theorem clip_guard (xs : List Bool) (k : Nat) :
    clip xs (k+1) = xs ∨ ∃ kept dropped : List Bool,
      clip xs (k+1) = kept ++ [false] ∧ xs = (kept ++ [false]) ++ dropped ∧ k+1 ≤ kept.length+1 := by
  induction xs generalizing k with
  | nil => exact Or.inl rfl
  | cons bit xs ih =>
    cases bit
    · cases k with
      | zero => exact Or.inr ⟨[],xs,by simp [clip],rfl,by decide⟩
      | succ k =>
        rcases ih k with exactTail | ⟨kept,dropped,equal,prefixKept,long⟩
        · exact Or.inl (congrArg (List.cons false) exactTail)
        · refine Or.inr ⟨false :: kept,dropped,?_,?_,?_⟩
          · simp only [clip,List.cons_append,equal]
          · exact congrArg (List.cons false) prefixKept
          · simp only [List.length_cons]; omega
    · rcases ih k with exactTail | ⟨kept,dropped,equal,prefixKept,long⟩
      · exact Or.inl (congrArg (List.cons true) exactTail)
      · refine Or.inr ⟨true :: kept,dropped,?_,?_,?_⟩
        · simp only [clip,List.cons_append,equal]
        · exact congrArg (List.cons true) prefixKept
        · simp only [List.length_cons]; omega

def shorten (budget : Nat) : Segment (budget+1) → Segment budget :=
  match budget with
  | 0 => fun _ => .stop
  | k+1 => fun
    | .live n => .live n
    | .dead n p => .dead n (shorten k p)

private theorem bits_shorten (k : Nat) (p : Segment (k+1)) :
    (shorten k p).bits = clip p.bits k := by
  induction k with
  | zero => simp [shorten,bits]
  | succ k ih =>
    cases p with
    | live n => simpa [shorten,bits,clip] using (clip_live n [] k).symm
    | dead n p => simp only [shorten,bits,clip_live,clip,ih]

def extend (length : Nat) : Segment budget → Segment budget
  | .stop => .stop
  | .live n => .live (length+n)
  | .dead n older => .dead (length+n) older

private theorem bits_extend (length : Nat) (p : Segment (k+1)) :
    (extend length p).bits = List.replicate length true ++ p.bits := by
  cases p <;> simp only [extend,bits,replicate_add,List.append_assoc]

/-- Concatenate without unfolding any run lengths. The right operand is
    the later input. -/
def append (budget : Nat) : Segment budget → Segment budget → Segment budget :=
  match budget with
  | 0 => fun _ _ => .stop
  | k+1 => fun left right =>
    match right with
    | .live n => extend n left
    | .dead n older => .dead n (append k (shorten k left) older)

private theorem clip_self (p : Segment k) : clip p.bits k = p.bits := by
  induction p with
  | stop => rfl
  | live n => simpa [bits,clip] using clip_live n [] _
  | dead n older ih => simp only [bits,clip_live,clip,ih]

private theorem bits_append (k : Nat) (left right : Segment k) :
    (append k left right).bits = clip (right.bits ++ left.bits) k := by
  induction k with
  | zero => simp [append,bits]
  | succ k ih =>
    cases right with
    | live n => simp only [append,bits_extend,bits,clip_live,clip_self]
    | dead n older =>
      simp only [append,bits,List.append_assoc,List.cons_append,clip_live,clip,ih,bits_shorten,
        clip_append_right _ _ _ _ (Nat.le_refl _)]

private theorem bits_injective {k : Nat} (p q : Segment k) (same : p.bits = q.bits) : p = q := by
  have first (n : Nat) (xs : List Bool) :
      (List.replicate n true ++ false :: xs).takeWhile id = List.replicate n true := by
    simp [List.takeWhile_append,List.takeWhile_replicate]
  induction p with
  | stop => cases q; rfl
  | live n =>
    cases q with
    | live m =>
      have len := congrArg List.length same
      simp only [bits,List.length_replicate] at len
      rw [len]
    | dead m older =>
      have take := congrArg (fun xs : List Bool => (xs.takeWhile id).length) same
      simp only [bits,List.takeWhile_replicate,id,if_true,first,List.length_replicate] at take
      have len := congrArg List.length same
      simp only [bits,List.length_append,List.length_replicate,List.length_cons] at len
      omega
  | dead n older ih =>
    cases q with
    | live m =>
      have take := congrArg (fun xs : List Bool => (xs.takeWhile id).length) same
      simp only [bits,List.takeWhile_replicate,id,if_true,first,List.length_replicate] at take
      have len := congrArg List.length same
      simp only [bits,List.length_append,List.length_replicate,List.length_cons] at len
      omega
    | dead m tail =>
      have take := congrArg (fun xs : List Bool => (xs.takeWhile id).length) same
      simp only [bits,first,List.length_replicate] at take
      subst m
      have finish : older.bits = tail.bits := by simpa only [bits,List.append_cancel_left_eq,List.cons.injEq,true_and] using same
      rw [ih _ finish]

theorem append_assoc (k : Nat) (a b c : Segment k) :
    append k (append k a b) c = append k a (append k b c) := by
  apply bits_injective
  simp only [bits_append,clip_append_right _ _ _ _ (Nat.le_refl _),clip_append,List.append_assoc]

/-- All of the reserved dead bits have been found. -/
def saturated : Segment k → Bool
  | .stop => true
  | .live _ => false
  | .dead _ older => older.saturated

theorem append_saturated (left right : Segment k) (full : right.saturated = true) :
    append k left right = right := by
  induction right with
  | stop => rfl
  | live n => contradiction
  | dead n older ih =>
    change older.saturated = true at full
    simp only [append,ih (shorten _ left) full]

def deadCount : Segment k → Nat
  | .stop | .live _ => 0
  | .dead _ older => older.deadCount+1

theorem deadCount_le (p : Segment k) : p.deadCount ≤ k := by
  induction p with
  | stop => decide
  | live n => exact Nat.zero_le _
  | dead n older ih => exact Nat.succ_le_succ ih

theorem saturated_iff (p : Segment k) : p.saturated = true ↔ p.deadCount = k := by
  induction p with
  | stop => simp [saturated,deadCount]
  | live n => simp [saturated,deadCount]
  | dead n older ih => simp only [saturated,deadCount,Nat.add_right_cancel_iff,ih]

private theorem deadCount_shorten (k : Nat) (p : Segment (k+1)) :
    (shorten k p).deadCount = min k p.deadCount := by
  induction k with
  | zero => simp [shorten,deadCount]
  | succ k ih =>
    cases p with
    | live n => simp [shorten,deadCount]
    | dead n older => simp only [shorten,deadCount,ih]; omega

theorem deadCount_append (k : Nat) (left right : Segment k) :
    (append k left right).deadCount = min k (left.deadCount+right.deadCount) := by
  induction k with
  | zero => simp [append,deadCount]
  | succ k ih =>
    cases right with
    | live n =>
      have bound := left.deadCount_le
      cases left <;> simp only [append,extend,deadCount,Nat.add_zero] <;> (simp only [deadCount] at bound; omega)
    | dead n older =>
      simp only [append,deadCount,ih,deadCount_shorten]
      omega

private theorem deadCount_le_length (p : Segment k) : p.deadCount ≤ p.bits.length := by
  induction p with
  | stop => decide
  | live n => exact Nat.zero_le _
  | dead n older ih =>
    simp only [bits,deadCount,List.length_append,List.length_replicate,List.length_cons]
    omega

private theorem full_ends_dead (k : Nat) (p : Segment (k+1)) (full : p.saturated = true) :
    ∃ xs, p.bits = xs++[false] := by
  induction k with
  | zero =>
    cases p with
    | live _ => contradiction
    | dead n older => cases older; exact ⟨List.replicate n true,rfl⟩
  | succ k ih =>
    cases p with
    | live _ => contradiction
    | dead n older =>
      obtain ⟨xs,same⟩ := ih older full
      exact ⟨List.replicate n true ++ false :: xs,by simp only [bits,same,List.append_assoc,List.cons_append]⟩

def empty : (budget : Nat) → Segment budget
  | 0 => .stop
  | _+1 => .live 0

private theorem bits_empty (k : Nat) : (empty k).bits = [] := by cases k <;> rfl

def block (budget : Nat) (value : Bool) (length : Nat) : Segment budget :=
  match budget with
  | 0 => .stop
  | k+1 => if value then .live length else
    match length with
    | 0 => .live 0
    | n+1 => .dead 0 (block k false n)

private theorem bits_block (k : Nat) (value : Bool) (n : Nat) :
    (block k value n).bits = clip (List.replicate n value) k := by
  induction k generalizing n value with
  | zero => simp [block,bits]
  | succ k ih =>
    cases value
    · cases n <;> simp only [block, Bool.false_eq_true,if_false,bits,List.replicate_succ,
        List.replicate_zero,List.nil_append,clip,ih]
    · simpa only [block,if_true] using (clip_self (Segment.live (budget := k) n)).symm

/-- Expand blocks into bits, starting with the most recent cell. -/
def blockBits (blocks : List FrontStream.Block) : List Bool :=
  blocks.reverse.flatMap fun b => List.replicate b.length b.value

private theorem blockBits_append (left right : List FrontStream.Block) :
    blockBits (left++right) = blockBits right ++ blockBits left := by
  simp only [blockBits,List.reverse_append,List.flatMap_append]

private theorem blockBits_one (b : FrontStream.Block) : blockBits [b] = List.replicate b.length b.value := by
  simp [blockBits]

theorem blockBits_length (blocks : List FrontStream.Block) :
    (blockBits blocks).length = FrontStream.span blocks := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
    change (blockBits ([block]++rest)).length = _
    rw [blockBits_append,blockBits_one,List.length_append,List.length_replicate,ih]
    simp only [FrontStream.span,List.map_cons,List.sum_cons,Nat.add_comm]

abbrev Summary := Segment 8

/-- Compile a mixed input once. Each input block costs at most eight
    summary steps, regardless of its length. -/
def compile (blocks : List FrontStream.Block) : Summary :=
  blocks.foldl (fun p b => append 8 p (block 8 b.value b.length)) (empty 8)

private theorem fold_bits (code : Segment k) (blocks : List FrontStream.Block) :
    (blocks.foldl (fun p b => append k p (block k b.value b.length)) code).bits =
      clip (blockBits blocks ++ code.bits) k := by
  induction blocks generalizing code with
  | nil => simpa only [List.foldl_nil,blockBits,List.reverse_nil,List.flatMap_nil,List.nil_append] using (clip_self code).symm
  | cons head tail ih =>
    change _ = clip (blockBits ([head]++tail) ++ code.bits) k
    simp only [List.foldl_cons,ih,bits_append,bits_block,blockBits_append,blockBits_one,
      clip_append_right _ _ _ _ (Nat.le_refl _),clip_append,List.append_assoc]

private theorem compile_bits (blocks : List FrontStream.Block) :
    (compile blocks).bits = clip (blockBits blocks) 8 := by
  simp only [compile,fold_bits,bits_empty,List.append_nil]

theorem compile_append (left right : List FrontStream.Block) :
    compile (left++right) = append 8 (compile left) (compile right) := by
  apply bits_injective
  simp only [compile_bits,blockBits_append,bits_append,clip_append_right _ _ _ _ (Nat.le_refl _),clip_append]

/-- Decode only the retained suffix as a bounded list of blocks. -/
def blocks : Segment budget → List FrontStream.Block
  | .stop => []
  | .live n => [⟨true,n⟩]
  | .dead n p => p.blocks ++ [⟨false,1⟩,⟨true,n⟩]

private theorem blocks_bits (p : Segment k) : blockBits p.blocks = p.bits := by
  induction p with
  | stop => rfl
  | live n => exact blockBits_one _
  | dead n p ih =>
    rw [blocks,blockBits_append,ih]
    simp [blockBits,bits]

theorem blocks_length (p : Segment k) : p.blocks.length ≤ 2*k+1 := by
  induction p with
  | stop => decide
  | live n => simp [blocks]
  | dead n p ih =>
    simp only [blocks,List.length_append,List.length_cons,List.length_nil]
    omega

/-- Convert most-recent-first bits to chronological unit blocks. -/
def bitBlocks (xs : List Bool) : List FrontStream.Block :=
  xs.reverse.map fun value => ⟨value,1⟩

private theorem bitBlocks_append (xs ys : List Bool) :
    bitBlocks (xs++ys) = bitBlocks ys ++ bitBlocks xs := by
  simp [bitBlocks]

private theorem bitBlocks_cons (x : Bool) (xs : List Bool) :
    bitBlocks (x::xs) = bitBlocks xs ++ [⟨x,1⟩] := by
  simp only [bitBlocks,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]

theorem advancePast_bit (past : Int → Bool) (xs : List Bool) (i : Nat) (within : i < xs.length) :
    advancePast past (bitBlocks xs) (-((i : Int)+1)) = xs[i] := by
  induction xs generalizing i with
  | nil => simp at within
  | cons b xs ih =>
    rw [bitBlocks_cons]
    unfold advancePast
    rw [List.foldl_append]
    change afterSegment (advancePast past (bitBlocks xs)) (fun _ => b) 1 (-((i : Int)+1)) = _
    cases i with
    | zero => rfl
    | succ i =>
      simp only [afterSegment,Int.natCast_one]
      rw [if_pos (by omega : (1 : Int)+ -(((i+1 : Nat) : Int)+1) < 0),
        show (1 : Int)+ -(((i+1 : Nat) : Int)+1) = -((i : Int)+1) by omega]
      exact ih i (by simp only [List.length_cons] at within; omega)

theorem advancePast_bit_before (past : Int → Bool) (xs : List Bool) (x : Int)
    (before : (xs.length : Int)+x < 0) :
    advancePast past (bitBlocks xs) x = past ((xs.length : Int)+x) := by
  induction xs generalizing x with
  | nil => simp [bitBlocks,advancePast]
  | cons b xs ih =>
    rw [bitBlocks_cons]
    unfold advancePast
    rw [List.foldl_append]
    change afterSegment (advancePast past (bitBlocks xs)) (fun _ => b) 1 x = _
    have old : 1+x < 0 := by simp only [List.length_cons,Int.natCast_add,Int.natCast_one] at before; omega
    simp only [afterSegment,Int.natCast_one]
    rw [if_pos old,ih (1+x) (by
      simp only [List.length_cons,Int.natCast_add,Int.natCast_one] at before
      omega)]
    congr 1
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one]
    omega

/-- A block interpreter whose history forgets everything before a shared dead
    cell at distance at least eight from the cut. -/
structure GuardedAdvance (α : Type) where
  appendBlock : α → Bool → Nat → α
  zero : ∀ code bit, appendBlock code bit 0 = code
  merge : ∀ code bit m n, appendBlock (appendBlock code bit m) bit n = appendBlock code bit (m+n)
  encode : (Int → Bool) → α
  witness : α → Int → Bool
  roundtrip : ∀ code, encode (witness code) = code
  append_encode : ∀ past bit n,
    appendBlock (encode past) bit n = encode (afterSegment past (fun _ => bit) n)
  guard : ∀ (a b : Int → Bool) (z : Int), z ≤ -8 → a z = false →
    (∀ x, z ≤ x → x < 0 → a x = b x) → encode a = encode b

namespace GuardedAdvance

def advance (machine : GuardedAdvance α) (code : α) (input : List FrontStream.Block) : α :=
  input.foldl (fun state block => machine.appendBlock state block.value block.length) code

theorem advance_append (machine : GuardedAdvance α) (code : α) (left right : List FrontStream.Block) :
    machine.advance code (left++right) = machine.advance (machine.advance code left) right :=
  List.foldl_append

theorem advance_encode (machine : GuardedAdvance α) (past : Int → Bool) (input : List FrontStream.Block) :
    machine.advance (machine.encode past) input = machine.encode (advancePast past input) := by
  induction input generalizing past with
  | nil => rfl
  | cons head tail ih =>
    simp only [advance,advancePast,List.foldl_cons]
    rw [machine.append_encode]
    exact ih _

private theorem advance_replicate (machine : GuardedAdvance α)
    (code : α) (bit : Bool) (length : Nat) :
    machine.advance code (bitBlocks (List.replicate length bit)) =
      machine.appendBlock code bit length := by
  induction length with
  | zero => exact (machine.zero _ _).symm
  | succ length ih =>
    rw [List.replicate_succ,bitBlocks_cons,machine.advance_append,ih]
    exact machine.merge code bit length 1

theorem advance_bits (machine : GuardedAdvance α)
    (code : α) (input : List FrontStream.Block) :
    machine.advance code (bitBlocks (blockBits input)) = machine.advance code input := by
  induction input generalizing code with
  | nil => rfl
  | cons b rest ih =>
    change _ = machine.advance code ([b]++rest)
    change machine.advance code (bitBlocks (blockBits ([b]++rest))) = _
    simp only [blockBits_append,bitBlocks_append,machine.advance_append,blockBits_one,advance_replicate,ih]
    rfl

private theorem independent_at_guard (machine : GuardedAdvance α)
    (a b : α) (xs : List Bool) (long : 8 ≤ xs.length)
    (dead : xs[xs.length-1]'(by omega) = false) :
    machine.advance a (bitBlocks xs) = machine.advance b (bitBlocks xs) := by
  let pa := machine.witness a
  let pb := machine.witness b
  rw [← machine.roundtrip a,← machine.roundtrip b,machine.advance_encode,machine.advance_encode]
  apply machine.guard (advancePast pa (bitBlocks xs)) (advancePast pb (bitBlocks xs))
    (-(xs.length : Int)) (by omega)
  · have h := advancePast_bit pa xs (xs.length-1) (by omega)
    rw [dead,show -(((xs.length-1 : Nat) : Int)+1) = -(xs.length : Int) by omega] at h
    exact h
  · intro z guard negative
    let i := (-z-1).toNat
    have within : i < xs.length := by dsimp [i]; omega
    have atIndex : -((i : Int)+1) = z := by dsimp [i]; omega
    exact (atIndex ▸ advancePast_bit pa xs i within).trans (atIndex ▸ advancePast_bit pb xs i within).symm

/-- One shared dead cell followed by seven arbitrary cells erases the
    preceding history. -/
theorem advance_dead_guard (machine : GuardedAdvance α) (a b : α)
    (tail : List FrontStream.Block) (wide : 7 ≤ FrontStream.span tail) :
    machine.advance (machine.appendBlock a false 1) tail =
      machine.advance (machine.appendBlock b false 1) tail := by
  have same := independent_at_guard machine a b (blockBits tail++[false])
    (by simp only [List.length_append,blockBits_length,List.length_cons,List.length_nil]; omega)
    (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel,
      List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero])
  rw [bitBlocks_append,machine.advance_append,machine.advance_append,machine.advance_bits,machine.advance_bits] at same
  exact same

private theorem advance_clip (machine : GuardedAdvance α)
    (code : α) (xs : List Bool) :
    machine.advance code (bitBlocks (clip xs 8)) = machine.advance code (bitBlocks xs) := by
  rcases clip_guard xs 7 with same | ⟨kept,dropped,suffix,prefixAll,long⟩
  · rw [same]
  · rw [suffix,prefixAll,bitBlocks_append (kept++[false]) dropped,machine.advance_append]
    have enough : 8 ≤ (kept++[false]).length := by simpa using long
    refine independent_at_guard machine _ _ (kept++[false]) enough ?_
    have index : (kept++[false]).length-1 = kept.length := by simp
    rw [List.getElem_append_right (by omega : kept.length ≤ (kept++[false]).length-1)]
    simp only [index,Nat.sub_self,List.getElem_cons_zero]

/-- Apply a compiled segment with at most seventeen bounded block updates. -/
def applySummary (machine : GuardedAdvance α) (summary : Summary)
    (code : α) : α :=
  machine.advance code summary.blocks

/-- A saturated summary performs the same update for every initial code. -/
theorem applySummary_saturated (machine : GuardedAdvance α)
    (summary : Summary) (full : summary.saturated = true) (a b : α) :
    machine.applySummary summary a = machine.applySummary summary b := by
  unfold applySummary
  rw [← advance_bits machine a summary.blocks,← advance_bits machine b summary.blocks,blocks_bits]
  have enough := summary.deadCount_le_length
  rw [(saturated_iff summary).mp full] at enough
  refine independent_at_guard machine a b summary.bits enough ?_
  obtain ⟨xs,endDead⟩ := full_ends_dead 7 summary full
  simp only [endDead,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel]
  simp only [List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero]

theorem applySummary_compile (machine : GuardedAdvance α)
    (code : α) (input : List FrontStream.Block) :
    machine.applySummary (compile input) code = machine.advance code input := by
  unfold applySummary
  rw [← advance_bits machine code (compile input).blocks,blocks_bits,compile_bits,advance_clip,advance_bits]

theorem applySummary_append (machine : GuardedAdvance α)
    (code : α) (left right : Summary) :
    machine.applySummary (append 8 left right) code =
      machine.applySummary right (machine.applySummary left code) := by
  unfold applySummary
  rw [← advance_bits machine code (append 8 left right).blocks,blocks_bits,bits_append,
    advance_clip,bitBlocks_append,machine.advance_append,← blocks_bits left,advance_bits,
    ← blocks_bits right,advance_bits]

end GuardedAdvance

/-- The five-line minimum implements the common guarded block interface. -/
def fiveAdvance (program : BlockProgram high t) (late : 28 ≤ t) :
    GuardedAdvance (CompactCode high t) where
  appendBlock := program.appendBlock late
  zero := by intros; rfl
  merge := program.appendBlock_merge late
  encode := program.catalog.encode
  witness := fun code => (program.witness code).representative t
  roundtrip := program.encode_witness late
  append_encode := program.appendBlock_encode late
  guard := fun _ _ _ behind dead same => (program.catalog.encode_eq_iff late _ _).mpr
    (equivalent_at_guard high (by omega) behind dead same)

/-- Apply a compiled segment with at most seventeen bounded block updates. -/
def applyTo (summary : Summary) (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) : CompactCode high t :=
  program.advance late code summary.blocks

/-- A saturated summary performs the same update for every initial code. -/
theorem applyTo_saturated (program : BlockProgram high t) (late : 28 ≤ t)
    (summary : Summary) (full : summary.saturated = true) (a b : CompactCode high t) :
    summary.applyTo program late a = summary.applyTo program late b :=
  (fiveAdvance program late).applySummary_saturated summary full a b

/-- A reusable action. A saturated summary can cache the resulting ordinal. -/
inductive Action (high : Bool) (t : Nat)
  | constant (code : CompactCode high t)
  | dependent (summary : Summary)

def prepareAction (summary : Summary) (program : BlockProgram high t) (late : 28 ≤ t) :
    Action high t :=
  if summary.saturated then
    .constant (summary.applyTo program late (program.catalog.compress (.inr ⟨0,none⟩)))
  else .dependent summary

def Action.run (program : BlockProgram high t) (late : 28 ≤ t) (code : CompactCode high t) :
    Action high t → CompactCode high t
  | .constant result => result
  | .dependent summary => summary.applyTo program late code

theorem prepareAction_exact (summary : Summary) (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) :
    (summary.prepareAction program late).run program late code = summary.applyTo program late code := by
  unfold prepareAction
  split
  · rename_i full
    exact applyTo_saturated program late summary full _ code
  · rfl

theorem applyTo_compile (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) (input : List FrontStream.Block) :
    (compile input).applyTo program late code = program.advance late code input :=
  (fiveAdvance program late).applySummary_compile code input

/-- The output cut uses the span of the original input, including any discarded prefix. -/
theorem applyTo_read (program : BlockProgram high t) (late : 28 ≤ t)
    (past row : Int → Bool) (edge : Int) (input : List FrontStream.Block)
    (initial : ∀ x, x < 0 → past x = row (edge+x)) (covers : FrontStream.Covers row edge input)
    (offset : Nat) :
    let cut := edge+(FrontStream.span input : Int)
    program.catalog.decode ((compile input).applyTo program late (program.catalog.encode past))
        (fun x => row (cut+x)) offset =
      Obs high t ((offset : Int)-t) (fun x => row (cut+x)) := by
  dsimp only
  rw [applyTo_compile]
  exact program.advance_read late past row edge input initial covers offset

theorem applyTo_append (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) (left right : Summary) :
    (append 8 left right).applyTo program late code =
      right.applyTo program late (left.applyTo program late code) :=
  (fiveAdvance program late).applySummary_append code left right

/-- Form the summary of (2^e) consecutive copies. Once a right factor is
    saturated, further doublings cannot change the summary. -/
def repeatPowTwo : Nat → Summary → Summary
  | 0,p => p
  | e+1,p => if p.saturated then p else repeatPowTwo e (append 8 p p)

theorem repeatPowTwo_saturated (e : Nat) (summary : Summary) (full : summary.saturated = true) :
    repeatPowTwo e summary = summary := by
  cases e
  · rfl
  · simp only [repeatPowTwo,if_pos full]

private theorem repeat_add (n m : Nat) (p : Summary) :
    repeatPowTwo (n+m) p = repeatPowTwo m (repeatPowTwo n p) := by
  induction n generalizing p with
  | zero => simp only [Nat.zero_add,repeatPowTwo]
  | succ n ih =>
    rw [Nat.succ_add,repeatPowTwo,repeatPowTwo]
    split
    · rename_i full
      exact (repeatPowTwo_saturated _ _ full).symm
    · exact ih _

private theorem repeat_three_full (p : Summary) (someDead : 1 ≤ p.deadCount) :
    (repeatPowTwo 3 p).saturated = true := by
  simp only [repeatPowTwo]
  split
  · assumption
  · split
    · assumption
    · split
      · assumption
      · apply (saturated_iff _).mpr
        simp only [deadCount_append]
        omega

/-- A pattern containing a dead bit needs at most three doubling steps,
    even when the exponent is arbitrarily large. -/
theorem repeatPowTwo_at_most_three (p : Summary) (someDead : 1 ≤ p.deadCount) (e : Nat) :
    repeatPowTwo e p = repeatPowTwo (min e 3) p := by
  by_cases small : e ≤ 3
  · rw [Nat.min_eq_left small]
  · rw [Nat.min_eq_right (by omega),show e = 3+(e-3) by omega,repeat_add]
    exact repeatPowTwo_saturated _ _ (repeat_three_full p someDead)

/-- Reference expansion for the denotation of doubling. -/
def repeated : Nat → List FrontStream.Block → List FrontStream.Block
  | 0,input => input
  | e+1,input => repeated e (input++input)

theorem repeated_length (e : Nat) (input : List FrontStream.Block) :
    (repeated e input).length = 2^e*input.length := by
  induction e generalizing input with
  | zero => simp [repeated]
  | succ e ih =>
    simp only [repeated,ih,List.length_append,Nat.pow_succ,Nat.mul_assoc,Nat.two_mul,Nat.mul_add]

theorem repeatPowTwo_compile (e : Nat) (input : List FrontStream.Block) :
    repeatPowTwo e (compile input) = compile (repeated e input) := by
  induction e generalizing input with
  | zero => rfl
  | succ e ih =>
    rw [repeatPowTwo,repeated,← ih (input++input),compile_append]
    split
    · rename_i full
      rw [append_saturated _ _ full,repeatPowTwo_saturated e _ full]
    · rfl

theorem applyTo_repeatPowTwo (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) (e : Nat) (input : List FrontStream.Block) :
    (repeatPowTwo e (compile input)).applyTo program late code =
      program.advance late code (repeated e input) := by
  rw [repeatPowTwo_compile,applyTo_compile]

end Segment

end CVLab.FrontFifth.History

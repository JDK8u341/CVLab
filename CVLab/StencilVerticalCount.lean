import CVLab.StencilVerticalSeam

namespace CVLab.StencilCompletion

attribute [local irreducible] sumRows scanCount

abbrev RowWeights := Row5 → Row5 → Nat

def scanRows (high : Bool) (initial : RowWeights) (word : List Row3) : RowWeights :=
  word.foldl (fun current want => scanCount high want current) initial

theorem scanRows_append (high : Bool) (initial : RowWeights) (a b : List Row3) :
    scanRows high initial (a++b) = scanRows high (scanRows high initial a) b := by
  simp only [scanRows,List.foldl_append]

def weightTotal (weights : RowWeights) : Nat := sumRows fun a => sumRows (weights a)

def rowWordCount (high : Bool) (word : List Row3) : Nat :=
  weightTotal (scanRows high (fun _ _ => 1) word)

def tableStep (high : Bool) (want : Row3) (old : CountTable) : CountTable :=
  Vector.ofFn fun a => Vector.ofFn (scanCount high want (fromTable old) a)

def viaTables (high : Bool) : CountTable → List Row3 → CountTable
  | start, [] => start
  | start, want::tail => viaTables high (tableStep high want start) tail

theorem tableStep_exact (high : Bool) (want : Row3) (old : CountTable) :
    fromTable (tableStep high want old) = scanCount high want (fromTable old) := by
  funext a b
  change (tableStep high want old)[a.val][b.val] = _
  simp only [tableStep,Vector.getElem_ofFn]

theorem viaTables_exact (high : Bool) (start : CountTable) (word : List Row3) :
    fromTable (viaTables high start word) = scanRows high (fromTable start) word := by
  induction word generalizing start with
  | nil => rfl
  | cons want tail ih =>
    rw [viaTables,ih]
    simp only [tableStep_exact,scanRows,List.foldl_cons]

theorem scanRows_checked (high : Bool) (initial : RowWeights) (want : Row3) (final : RowWeights)
    (check : ∀ row, checkTableRow high want initial final row = true) :
    scanRows high initial [want] = final := by
  funext a b
  exact checkTableRow_sound high want initial final a (check a) b

def unpackRows : (count : Nat) → BitVec (5*count) → List Row5
  | 0, _ => []
  | count+1, packed =>
    (packed.extractLsb' 0 5).toFin :: unpackRows count (packed.extractLsb' 5 (5*count))

theorem unpackRows_length (count : Nat) (packed : BitVec (5*count)) :
    (unpackRows count packed).length = count := by
  induction count with
  | zero => rfl
  | succ n ih => simp [unpackRows,ih]

private theorem lowerAppend {n : Nat} (upper : BitVec n) (lower : BitVec 5) :
    (upper ++ lower).extractLsb' 0 5 = lower := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp [BitVec.getLsbD_append,bound]

private theorem upperAppend {n : Nat} (upper : BitVec n) (lower : BitVec 5) :
    (upper ++ lower).extractLsb' 5 n = upper := by
  rw [BitVec.extractLsb'_append_eq_of_le (Nat.le_refl 5),Nat.sub_self]
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp [bound]

theorem unpackRows_append {n : Nat} (upper : BitVec (5*n)) (row : Row5) :
    unpackRows (n+1) (upper ++ rowWord row) = row :: unpackRows n upper := by
  rw [unpackRows]
  rw [lowerAppend,upperAppend]
  rfl

def packRowList : (rows : List Row5) → BitVec (5*rows.length)
  | [] => 0
  | row::rest => packRowList rest ++ rowWord row

theorem unpackRows_pack (rows : List Row5) :
    unpackRows rows.length (packRowList rows) = rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rw [show unpackRows (row::rest).length (packRowList (row::rest)) =
      unpackRows (rest.length+1) (packRowList rest ++ rowWord row) from rfl,unpackRows_append,ih]

private def allPackedRows : (n : Nat) → List (BitVec (5*n))
  | 0 => [0]
  | n+1 => withLowRow (allPackedRows n)

private theorem packed_unique (n : Nat) : (allPackedRows n).Nodup := by
  induction n with
  | zero => simp [allPackedRows]
  | succ n ih => exact withLowRow_nodup ih

private theorem packed_complete (n : Nat) (bits : BitVec (5*n)) :
    bits ∈ allPackedRows n := by
  induction n with
  | zero =>
    have none : bits = (0 : BitVec 0) := BitVec.eq_of_getLsbD_eq (fun _ bound => by omega)
    rw [none]
    exact List.mem_cons_self
  | succ n ih => exact withLowRow_full ih bits

def packedSuccess (high : Bool) (word : List Row3) (input : BitVec (5*(word.length+2))) : Bool :=
  match unpackRows (word.length+2) input with
  | a::b::fill => (playRows high (a,b) fill).1 == word
  | _ => false

private def completions (high : Bool) (seam : RowSeam) : List Row3 → Nat
  | [] => 1
  | want::rest =>
    sumRows fun c => rowFilter high want seam.1 seam.2 c * completions high (seam.2,c) rest

private theorem countCompletionPacked (high : Bool) (word : List Row3) (seam : RowSeam) :
    (allPackedRows word.length).countP
      (fun bits => (playRows high seam (unpackRows word.length bits)).1 == word) =
        completions high seam word := by
  induction word generalizing seam with
  | nil => rfl
  | cons want tail ih =>
    rcases seam with ⟨a,b⟩
    change (withLowRow (allPackedRows tail.length)).countP
        (fun bits => (playRows high (a,b) (unpackRows (tail.length+1) bits)).1 == want::tail) = _
    rw [count_table_view]
    apply congrArg sumRows
    funext row
    have stepCheck (upper : BitVec (5*tail.length)) :
        ((playRows high (a,b) (unpackRows (tail.length+1) (upper ++ rowWord row))).1 == want::tail) =
          ((middleRow high a b row == want) &&
            ((playRows high (b,row) (unpackRows tail.length upper)).1 == tail)) := by
      rw [unpackRows_append upper row]
      exact List.cons_beq_cons
    simp only [stepCheck,completions,rowFilter]
    cases check : middleRow high a b row == want
    · simp only [check,Bool.false_and,bit,Bool.false_eq_true,if_false,Nat.zero_mul]
      exact List.countP_eq_zero.mpr (fun _ _ bad => Bool.noConfusion bad)
    · simpa only [check,Bool.true_and,bit,if_true,Nat.one_mul] using ih (b,row)

private theorem completionTransfer (high : Bool) (start : RowWeights) (word : List Row3) :
    weightTotal (scanRows high start word) =
      sumRows fun a => sumRows fun b => start a b * completions high (a,b) word := by
  induction word generalizing start with
  | nil =>
    simp only [scanRows,List.foldl_nil,weightTotal,completions,Nat.mul_one]
  | cons want tail ih =>
    change weightTotal (scanRows high (scanCount high want start) tail) = _
    rw [ih]
    exact scan_outer high want start (fun a b => completions high (a,b) tail)

/-- The transfer counts all accepted inputs. The enumerated words only
    appear in this specification. Evaluation keeps a pair of rows. -/
theorem rowWordCount_exact (high : Bool) (word : List Row3) :
    (acceptingInputs (packedSuccess high word)).length = rowWordCount high word := by
  rw [count_complete _ (allPackedRows (word.length+2)) (packed_unique _) (packed_complete _)]
  change (withLowRow (withLowRow (allPackedRows word.length))).countP _ = _
  rw [count_table_view]
  apply Eq.trans ?_ (completionTransfer high (fun _ _ => 1) word).symm
  apply congrArg sumRows
  funext a
  rw [count_table_view]
  apply congrArg sumRows
  funext b
  have check (upper : BitVec (5*word.length)) :
      packedSuccess high word ((upper ++ rowWord b) ++ rowWord a) =
        ((playRows high (a,b) (unpackRows word.length upper)).1 == word) := by
    unfold packedSuccess
    rw [unpackRows_append (n := word.length+1) (upper ++ rowWord b) a,unpackRows_append upper b]
  simp only [check,Nat.one_mul]
  exact countCompletionPacked high word (a,b)

end CVLab.StencilCompletion

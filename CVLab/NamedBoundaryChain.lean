import CVLab.NamedTreeRestrictions

namespace CVLab.NamedBoundaryChain

open NamedTreeCounts (Code Counted)
open WeightedChoiceCode (total total_add total_mul_right)

abbrev Table (a b : Nat) := Vector (Vector Nat b) a

def Table.read (table : Table a b) (i : Fin a) (j : Fin b) : Nat :=
  (table.get i).get j

def Table.tabulate (entry : Fin a → Fin b → Nat) : Table a b :=
  .ofFn fun i => .ofFn (entry i)

@[simp] theorem Table.read_tabulate (entry : Fin a → Fin b → Nat) (i : Fin a) (j : Fin b) :
    (tabulate entry).read i j = entry i j := by
  unfold tabulate read
  rw [show (Vector.ofFn fun index => Vector.ofFn (entry index)).get i = Vector.ofFn (entry i) from
    Vector.getElem_ofFn i.isLt]
  exact Vector.getElem_ofFn j.isLt

def Table.join (A : Table a b) (B : Table b c) : Table a c :=
  tabulate fun i k => total b fun j => A.read i j * B.read j k

theorem Table.read_join (A : Table a b) (B : Table b c) (i : Fin a) (k : Fin c) :
    (A.join B).read i k = total b (fun j => A.read i j * B.read j k) :=
  read_tabulate _ _ _

private theorem total_zero (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n h => simp [total,h]

private theorem total_mul_left (n : Nat) (factor : Nat) (term : Fin n → Nat) :
    total n (fun j => factor * term j) = factor * total n term := by
  simpa only [Nat.mul_comm factor] using total_mul_right n term factor

private theorem total_swap (a b : Nat) (family : Fin a → Fin b → Nat) :
    total a (fun i => total b (family i)) = total b (fun j => total a (fun i => family i j)) := by
  induction a with
  | zero => exact (total_zero b).symm
  | succ n prior =>
    rw [total,prior]
    exact (total_add b _ _).symm

private theorem Table.extensional (A B : Table a b) (same : ∀ i j, A.read i j = B.read i j) : A = B := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  exact same ⟨i,hi⟩ ⟨j,hj⟩

theorem Table.join_assoc (A : Table a b) (B : Table b c) (C : Table c d) :
    (A.join B).join C = A.join (B.join C) := by
  apply extensional
  intro i k
  simp only [read_join,← total_mul_right,← total_mul_left,Nat.mul_assoc]
  exact (total_swap b c _).symm

structure Chart (W : Fin a → Fin b → Type) where
  table : Table a b
  code : ∀ i j, Code (W i j) (table.read i j)

def Chart.local (weight : Fin a → Fin b → Nat) : Chart (fun i j => Fin (weight i j)) where
  table := Table.tabulate weight
  code := fun i j => (Table.read_tabulate weight i j).symm ▸ Code.identity (weight i j)

def Joined (W : Fin a → Fin b → Type) (U : Fin b → Fin c → Type) (i : Fin a) (k : Fin c) :=
  (j : Fin b) × (W i j × U j k)

def Chart.join {W : Fin a → Fin b → Type} {U : Fin b → Fin c → Type}
    (A : Chart W) (B : Chart U) : Chart (Joined W U) where
  table := A.table.join B.table
  code := fun i k => (Table.read_join A.table B.table i k).symm ▸
    Code.choice (fun j => (A.code i j).product (B.code j k))

def Chart.close {W : Fin a → Fin a → Type} (A : Chart W) : Counted ((i : Fin a) × W i i) :=
  ⟨total a (fun i => A.table.read i i),Code.choice (fun i => A.code i i)⟩

def joinAssociate {W : Fin a → Fin b → Type} {U : Fin b → Fin c → Type} {V : Fin c → Fin d → Type}
    {i : Fin a} {k : Fin d} :
    Joined (Joined W U) V i k → Joined W (Joined U V) i k
  | ⟨y,⟨x,w,u⟩,v⟩ => ⟨x,w,⟨y,u,v⟩⟩

def joinUnassociate {W : Fin a → Fin b → Type} {U : Fin b → Fin c → Type} {V : Fin c → Fin d → Type}
    {i : Fin a} {k : Fin d} :
    Joined W (Joined U V) i k → Joined (Joined W U) V i k
  | ⟨x,w,⟨y,u,v⟩⟩ => ⟨y,⟨x,w,u⟩,v⟩

@[simp] theorem joinAssociate_roundtrip {W : Fin a → Fin b → Type} {U : Fin b → Fin c → Type}
    {V : Fin c → Fin d → Type} {i : Fin a} {k : Fin d} (w : Joined (Joined W U) V i k) :
    joinUnassociate (joinAssociate w) = w := by rcases w with ⟨y,⟨x,u,v⟩,z⟩; rfl

@[simp] theorem joinUnassociate_roundtrip {W : Fin a → Fin b → Type} {U : Fin b → Fin c → Type}
    {V : Fin c → Fin d → Type} {i : Fin a} {k : Fin d} (w : Joined W (Joined U V) i k) :
    joinAssociate (joinUnassociate w) = w := by rcases w with ⟨x,u,⟨y,v,z⟩⟩; rfl

/-- Rebracketing transports ordinals through the same pair of intermediate states. -/
def Chart.assocCode {W : Fin a → Fin b → Type} {U : Fin b → Fin c → Type} {V : Fin c → Fin d → Type}
    (A : Chart W) (B : Chart U) (C : Chart V) (i : Fin a) (k : Fin d) :
    Code (Fin (((A.join B).join C).table.read i k)) ((A.join (B.join C)).table.read i k) :=
  let left := ((A.join B).join C).code i k
  let right := (A.join (B.join C)).code i k
  right.transport (fun w => left.rank (joinUnassociate w)) (fun key => joinAssociate (left.unrank key))
    (fun w => by dsimp only; rw [left.left_inv,joinUnassociate_roundtrip])
    (fun key => by dsimp only; rw [joinAssociate_roundtrip,left.right_inv])

theorem Chart.assocCode_exact {W : Fin a → Fin b → Type} {U : Fin b → Fin c → Type}
    {V : Fin c → Fin d → Type} (A : Chart W) (B : Chart U) (C : Chart V) (i : Fin a) (k : Fin d)
    (key : Fin (((A.join B).join C).table.read i k)) :
    ((A.join (B.join C)).code i k).unrank ((A.assocCode B C i k).rank key) =
      joinAssociate ((((A.join B).join C).code i k).unrank key) :=
  ((A.join (B.join C)).code i k).left_inv _

def Table.unit (d : Nat) : Table d d :=
  tabulate fun i j => if i = j then 1 else 0

private theorem total_delta (n : Nat) (atIndex : Fin n) (factor : Fin n → Nat) :
    total n (fun i => if i = atIndex then factor i else 0) = factor atIndex := by
  induction n with
  | zero => exact atIndex.elim0
  | succ n prior =>
    cases atIndex using Fin.cases with
    | zero => simp only [total,if_pos rfl,Fin.succ_ne_zero,if_false,total_zero,Nat.add_zero,if_true]
    | succ k =>
      simpa [total,Ne.symm (Fin.succ_ne_zero k)] using prior k (fun i => factor i.succ)

theorem Table.unit_join (A : Table a b) : (unit a).join A = A := by
  apply extensional
  intro i k
  rw [read_join]
  simp only [unit,read_tabulate]
  have evaluate (j : Fin a) : (if i = j then 1 else 0) * A.read j k =
      if j = i then A.read j k else 0 := by by_cases h : j = i <;> simp [h,show (i = j) = (j = i) from propext eq_comm]
  simp only [evaluate,total_delta]

theorem Table.join_unit (A : Table a b) : A.join (unit b) = A := by
  apply extensional
  intro i k
  rw [read_join]
  simp only [unit,read_tabulate]
  have evaluate (j : Fin b) : A.read i j * (if j = k then 1 else 0) =
      if j = k then A.read i j else 0 := by by_cases h : j = k <;> simp [h]
  simp only [evaluate,total_delta]

def Chart.unit (d : Nat) : Chart (fun i j : Fin d => PLift (i = j)) where
  table := Table.unit d
  code := fun i j =>
    have row := Table.read_tabulate (fun p q : Fin d => if p = q then 1 else 0) i j
    row.symm ▸ if equal : i = j then
      (if_pos equal).symm ▸ Code.single.transport
        (fun _ => ⟨equal⟩) (fun _ => ()) (fun _ => rfl) (fun _ => rfl)
    else
      (if_neg equal).symm ▸ (Counted.empty (fun witness : PLift (i = j) => equal witness.down)).code

abbrev LocalWeight (d : Nat) := Fin d → Fin d → Nat

def Path : List (LocalWeight d) → Fin d → Fin d → Type
  | [],i,j => PLift (i = j)
  | w::rest,i,j => Joined (fun i j => Fin (w i j)) (Path rest) i j

def prepare : (weights : List (LocalWeight d)) → Chart (Path weights)
  | [] => Chart.unit d
  | w::rest => (Chart.local w).join (prepare rest)

def capacity (weights : List (LocalWeight d)) : Nat := ((prepare weights).close).count

theorem prepare_append (left right : List (LocalWeight d)) :
    (prepare (left++right)).table = (prepare left).table.join (prepare right).table := by
  induction left with
  | nil => exact (Table.unit_join _).symm
  | cons w rest prior =>
    simp only [List.cons_append,prepare,Chart.join,prior,Table.join_assoc]

/-- The same boundary table preserves capacity in every anchored ring context. -/
theorem replace_segment (before old replacement after : List (LocalWeight d))
    (same : (prepare old).table = (prepare replacement).table) :
    capacity (before ++ old ++ after) = capacity (before ++ replacement ++ after) := by
  change WeightedChoiceCode.total d (fun i => (prepare (before ++ old ++ after)).table.read i i) = _
  change _ = WeightedChoiceCode.total d (fun i => (prepare (before ++ replacement ++ after)).table.read i i)
  simp only [prepare_append,same]

def Table.pow (a : Table d d) : Nat → Table d d
  | 0 => unit d
  | n+1 => a.join (pow a n)

theorem Table.pow_add (a : Table d d) (n m : Nat) :
    a.pow (n+m) = (a.pow n).join (a.pow m) := by
  induction n with
  | zero => simp only [Nat.zero_add,pow,unit_join]
  | succ n prior =>
    rw [Nat.succ_add,pow,pow,prior,join_assoc]

/-- Count homogeneous rings without instantiating the entire path or any witness. -/
def Table.fastPow (a : Table d d) (n : Nat) : Table d d :=
  if positive : 0 < n then
    let half := a.fastPow (n/2)
    let square := half.join half
    if n%2 == 0 then square else a.join square
  else unit d
termination_by n
decreasing_by exact Nat.div_lt_self positive (by decide)

theorem Table.fastPow_exact (a : Table d d) (n : Nat) : a.fastPow n = a.pow n := by
  induction n using Nat.strongRecOn with
  | ind n prior =>
    rw [fastPow]
    split
    · rename_i positive
      rw [prior _ (Nat.div_lt_self positive (by decide))]
      dsimp only
      rw [← pow_add]
      have splitIndex := Nat.div_add_mod n 2
      have remainder := Nat.mod_lt n (by decide : 0 < 2)
      rw [Nat.two_mul] at splitIndex
      by_cases even : n%2 = 0
      · simp only [even,beq_self_eq_true,if_true]
        rw [even,Nat.add_zero] at splitIndex
        exact congrArg a.pow splitIndex
      · have odd : n%2 = 1 := by omega
        rw [odd]
        change a.join (a.pow (n/2+n/2)) = a.pow n
        rw [← pow]
        exact congrArg a.pow (by omega)
    · have zero : n = 0 := by omega
      simp [zero,pow]

def Table.trace (a : Table d d) : Nat := total d (fun i => a.read i i)

theorem repeated_table (w : LocalWeight d) (n : Nat) :
    (prepare (List.replicate n w)).table = (Table.tabulate w).pow n := by
  induction n with
  | zero => rfl
  | succ n prior =>
    simp only [List.replicate_succ,prepare,Chart.join,Chart.local,prior,Table.pow]

theorem repeated_capacity (w : LocalWeight d) (n : Nat) :
    capacity (List.replicate n w) = ((Table.tabulate w).fastPow n).trace := by
  change (prepare (List.replicate n w)).table.trace = _
  rw [repeated_table,Table.fastPow_exact]

def pathStates : {weights : List (LocalWeight d)} → (i j : Fin d) →
    Path weights i j → Fin (weights.length+1) → Fin d
  | [],i,_,_,_ => i
  | _::_,i,j,⟨k,_,rest⟩,position => Fin.cases i (pathStates k j rest) position

def pathMarks : {weights : List (LocalWeight d)} → (i j : Fin d) →
    Path weights i j → Fin weights.length → Nat
  | [],_,_,_,position => position.elim0
  | _::_,_,j,⟨k,mark,rest⟩,position => Fin.cases mark.val (pathMarks k j rest) position

@[simp] theorem pathStates_first {weights : List (LocalWeight d)} (s t : Fin d) (w : Path weights s t) :
    pathStates s t w 0 = s := by
  cases weights with
  | nil => rfl
  | cons edge rest => rcases w with ⟨k,mark,rest⟩; rfl

theorem pathStates_last {weights : List (LocalWeight d)} (s t : Fin d) (w : Path weights s t) :
    pathStates s t w (Fin.last weights.length) = t := by
  induction weights generalizing s t with
  | nil => exact w.down
  | cons edge rest prior =>
    rcases w with ⟨k,mark,trailing⟩
    have last : Fin.last (rest.length+1) = (Fin.last rest.length).succ := Fin.ext rfl
    change Fin.cases s (pathStates k t trailing) (Fin.last (rest.length+1)) = t
    rw [last,Fin.cases_succ]
    exact prior k t trailing

theorem pathMarks_valid {weights : List (LocalWeight d)} (s t : Fin d) (w : Path weights s t)
    (i : Fin weights.length) :
    pathMarks s t w i < weights[i.val] (pathStates s t w i.castSucc) (pathStates s t w i.succ) := by
  induction weights generalizing s t with
  | nil => exact i.elim0
  | cons edge rest prior =>
    rcases w with ⟨k,mark,trailing⟩
    cases i using Fin.cases with
    | zero =>
      change mark.val < edge s (pathStates k t trailing 0)
      rw [pathStates_first]
      exact mark.isLt
    | succ i =>
      have same : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
      rw [same]
      simpa only [pathMarks,pathStates,Fin.cases_succ] using prior k t trailing i

structure Word (weights : List (LocalWeight d)) (s t : Fin d) where
  states : Fin (weights.length+1) → Fin d
  marks : Fin weights.length → Nat
  atStart : states 0 = s
  atEnd : states (Fin.last weights.length) = t
  allowed : ∀ i : Fin weights.length, marks i < weights[i.val] (states i.castSucc) (states i.succ)

def pathWord {weights : List (LocalWeight d)} (s t : Fin d) (w : Path weights s t) : Word weights s t :=
  ⟨pathStates s t w,pathMarks s t w,pathStates_first s t w,pathStates_last s t w,pathMarks_valid s t w⟩

def Word.tail {edge : LocalWeight d} {rest : List (LocalWeight d)} (w : Word (edge::rest) s t) :
    Word rest (w.states 1) t where
  states := fun j => w.states j.succ
  marks := fun j => w.marks j.succ
  atStart := rfl
  atEnd := w.atEnd
  allowed := fun i => w.allowed i.succ

def wordPath : {weights : List (LocalWeight d)} → (s t : Fin d) → Word weights s t → Path weights s t
  | [],_,_,w => ⟨w.atStart.symm.trans w.atEnd⟩
  | edge::rest,s,t,w =>
    let first : Fin (edge::rest).length := (0 : Fin (rest.length+1))
    let start := w.states 1
    have h : w.marks first < edge s start := by
      have bound : w.marks first < edge (w.states 0) start := w.allowed first
      simpa only [w.atStart] using bound
    ⟨start,⟨w.marks first,h⟩,wordPath start t w.tail⟩

theorem Word.extensional {weights : List (LocalWeight d)} {s t : Fin d}
    (a b : Word weights s t) (bits : a.states = b.states) (marks : a.marks = b.marks) : a = b := by
  cases a
  cases b
  cases bits
  cases marks
  rfl

theorem pathWord_wordPath {weights : List (LocalWeight d)} (s t : Fin d)
    (w : Word weights s t) : pathWord s t (wordPath s t w) = w := by
  induction weights generalizing s t with
  | nil =>
    apply Word.extensional
    · funext i
      have zero : i = 0 := Fin.ext (by have bound : i.val < 1 := i.isLt; change i.val = 0; omega)
      subst i
      exact w.atStart.symm
    · funext i
      exact i.elim0
  | cons edge rest prior =>
    have tailExact := prior (w.states 1) t w.tail
    apply Word.extensional
    · funext i
      cases i using Fin.cases with
      | zero => exact w.atStart.symm
      | succ j =>
        have h := congrArg (fun word : Word rest (w.states 1) t => word.states j) tailExact
        simpa only [pathWord,wordPath,pathStates,Fin.cases_succ,Word.tail] using h
    · funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        have h := congrArg (fun word : Word rest (w.states 1) t => word.marks j) tailExact
        simpa only [pathWord,wordPath,pathMarks,Fin.cases_succ,Word.tail] using h

theorem pathWord_injective {weights : List (LocalWeight d)} (s t : Fin d)
    (a b : Path weights s t) (same : pathWord s t a = pathWord s t b) : a = b := by
  induction weights generalizing s t with
  | nil => cases a; cases b; rfl
  | cons edge rest prior =>
    rcases a with ⟨a,amark,afollow⟩
    rcases b with ⟨b,bmark,bfollow⟩
    have sameNext := congrArg (fun word : Word (edge::rest) s t => word.states 1) same
    change pathStates a t afollow 0 = pathStates b t bfollow 0 at sameNext
    simp only [pathStates_first] at sameNext
    subst b
    have sameMark := congrArg (fun word : Word (edge::rest) s t => word.marks (0 : Fin (rest.length+1))) same
    have acceptedMark : amark = bmark := Fin.ext sameMark
    subst bmark
    have sameTail : pathWord a t afollow = pathWord a t bfollow := by
      apply Word.extensional
      · funext j
        have how := congrArg (fun word : Word (edge::rest) s t => word.states j.succ) same
        simpa only [pathWord,pathStates,Fin.cases_succ] using how
      · funext j
        have how := congrArg (fun word : Word (edge::rest) s t => word.marks j.succ) same
        simpa only [pathWord,pathMarks,Fin.cases_succ] using how
    rw [prior _ _ _ _ sameTail]

theorem wordPath_pathWord {weights : List (LocalWeight d)} (s t : Fin d) (w : Path weights s t) :
    wordPath s t (pathWord s t w) = w :=
  pathWord_injective s t _ _ (pathWord_wordPath s t _)

private def emitPath : {weights : List (LocalWeight d)} → (s t : Fin d) → Path weights s t →
    Array (Fin d × Nat) → Array (Fin d × Nat)
  | [],s,_,_,out => out.push (s,0)
  | _::_,s,t,⟨k,mark,rest⟩,out => emitPath k t rest (out.push (s,mark.val))

private theorem emitPath_size {weights : List (LocalWeight d)} (s t : Fin d)
    (w : Path weights s t) (out : Array (Fin d × Nat)) :
    (emitPath s t w out).size = out.size + (weights.length+1) := by
  induction weights generalizing s t out with
  | nil => simp [emitPath]
  | cons head rest prior =>
    rcases w with ⟨k,mark,remaining⟩
    simp only [emitPath,prior,Array.size_push,List.length_cons]
    omega

private theorem emitPath_prefix {weights : List (LocalWeight d)} (s t : Fin d)
    (w : Path weights s t) (out : Array (Fin d × Nat)) (i : Nat) (inside : i < out.size) :
    (emitPath s t w out)[i]'(by rw [emitPath_size]; omega) = out[i] := by
  induction weights generalizing s t out with
  | nil => exact Array.getElem_push_lt inside
  | cons head rest prior =>
    rcases w with ⟨k,mark,tail⟩
    change (emitPath k t tail (out.push (s,mark.val)))[i]'_ = _
    rw [prior,Array.getElem_push_lt inside]

private theorem emitPath_state {weights : List (LocalWeight d)} (s t : Fin d)
    (w : Path weights s t) (out : Array (Fin d × Nat)) (i : Fin (weights.length+1)) :
    ((emitPath s t w out)[out.size+i.val]'(by
      rw [emitPath_size]; exact Nat.add_lt_add_left i.isLt _)).1 = pathStates s t w i := by
  induction weights generalizing s t out with
  | nil =>
    have h : i.val < 1 := i.isLt
    have zero : i.val = 0 := by omega
    simp [emitPath,pathStates,zero]
  | cons head rest prior =>
    rcases w with ⟨k,mark,tail⟩
    cases i using Fin.cases with
    | zero =>
      change ((emitPath k t tail (out.push (s,mark.val)))[out.size]'_).1 = s
      rw [emitPath_prefix]
      · simp
      · simp
    | succ j =>
      simp only [pathStates,Fin.cases_succ,emitPath]
      have index : out.size+j.succ.val = (out.push (s,mark.val)).size+j.val := by
        simp only [Fin.val_succ,Array.size_push]
        omega
      simpa only [index] using prior k t tail (out.push (s,mark.val)) j

private theorem emitPath_mark {weights : List (LocalWeight d)} (s t : Fin d)
    (w : Path weights s t) (out : Array (Fin d × Nat)) (i : Fin weights.length) :
    ((emitPath s t w out)[out.size+i.val]'(by
      rw [emitPath_size]; have := i.isLt; omega)).2 = pathMarks s t w i := by
  induction weights generalizing s t out with
  | nil => exact i.elim0
  | cons head rest prior =>
    rcases w with ⟨k,mark,tail⟩
    cases i using Fin.cases with
    | zero =>
      change ((emitPath k t tail (out.push (s,mark.val)))[out.size]'_).2 = mark.val
      rw [emitPath_prefix]
      · simp
      · simp
    | succ j =>
      simp only [pathMarks,Fin.cases_succ,emitPath]
      have index : out.size+j.succ.val = (out.push (s,mark.val)).size+j.val := by
        simp only [Fin.val_succ,Array.size_push]
        omega
      simpa only [index] using prior k t tail (out.push (s,mark.val)) j

private def pathWordArray {weights : List (LocalWeight d)} (s t : Fin d) (w : Path weights s t) :
    Word weights s t :=
  let out := emitPath s t w #[]
  let states := fun i : Fin (weights.length+1) =>
    (out[i.val]'(by rw [emitPath_size,Array.size_empty,Nat.zero_add]; exact i.isLt)).1
  let marks := fun i : Fin weights.length =>
    (out[i.val]'(by rw [emitPath_size,Array.size_empty,Nat.zero_add]; exact Nat.lt_succ_of_lt i.isLt)).2
  have state_eq : states = pathStates s t w :=
    funext fun i => by simpa only [Array.size_empty,Nat.zero_add] using emitPath_state s t w #[] i
  have mark_eq : marks = pathMarks s t w :=
    funext fun i => by simpa only [Array.size_empty,Nat.zero_add] using emitPath_mark s t w #[] i
  ⟨states,marks,by rw [state_eq,pathStates_first],by rw [state_eq,pathStates_last],
    fun i => by rw [state_eq,mark_eq]; exact pathMarks_valid s t w i⟩

@[csimp] theorem pathWord_compilation : @pathWord = @pathWordArray := by
  funext d weights s t w
  apply Word.extensional
  · funext i
    simpa only [Array.size_empty,Nat.zero_add] using (emitPath_state s t w #[] i).symm
  · funext i
    simpa only [Array.size_empty,Nat.zero_add] using (emitPath_mark s t w #[] i).symm

def ringCatalog (weights : List (LocalWeight d)) : Counted ((s : Fin d) × Word weights s s) :=
  ((prepare weights).close).transport
    (fun ⟨s,path⟩ => ⟨s,pathWord s s path⟩)
    (fun ⟨s,word⟩ => ⟨s,wordPath s s word⟩)
    (fun ⟨s,path⟩ => congrArg (Sigma.mk s) (wordPath_pathWord s s path))
    (fun ⟨s,word⟩ => congrArg (Sigma.mk s) (pathWord_wordPath s s word))

theorem ringCatalog_repeat_count (w : LocalWeight d) (n : Nat) :
    (ringCatalog (List.replicate n w)).count = ((Table.tabulate w).fastPow n).trace :=
  repeated_capacity w n

end CVLab.NamedBoundaryChain

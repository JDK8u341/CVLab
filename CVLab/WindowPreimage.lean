import Std

namespace CVLab

abbrev WindowPair (columns : Nat) := Fin columns × Fin columns
abbrev ColumnWindowConstraint (columns : Nat) := Fin columns → Fin columns → Fin columns → Bool → Bool

/-- A path whose overlapping pair of columns retains exactly what the next window reads. -/
inductive WindowPath {columns : Nat} (accepts : ColumnWindowConstraint columns) :
    WindowPair columns → List Bool → List (Fin columns) → WindowPair columns → Prop
  | done (pair) : WindowPath accepts pair [] [] pair
  | extend {a b c : Fin columns} {label : Bool} {labels : List Bool}
      {amounts : List (Fin columns)} {finish : WindowPair columns} :
      accepts a b c label = true →
      WindowPath accepts (b,c) labels amounts finish →
      WindowPath accepts (a,b) (label :: labels) (c :: amounts) finish

def windowPairs (columns : Nat) : List (WindowPair columns) :=
  (List.finRange columns).flatMap fun a => (List.finRange columns).map fun b => (a,b)

def windowMaskPairs (columns mask : Nat) : List (WindowPair columns) :=
  (windowPairs columns).filter fun p => mask.testBit (columns * p.1.val + p.2.val)

private theorem windowPairs_complete {columns : Nat} (p : WindowPair columns) : p ∈ windowPairs columns := by
  have present (i : Fin columns) : i ∈ List.finRange columns :=
    List.mem_iff_getElem.mpr ⟨i.val, by simp, by simp⟩
  exact List.mem_flatMap.mpr ⟨p.1,present p.1,List.mem_map.mpr ⟨p.2,present p.2,rfl⟩⟩

private def windowPrecedes {columns : Nat} (accepts : ColumnWindowConstraint columns)
    (label : Bool) (next current : WindowPair columns) : Bool :=
  (current.2 == next.1) && accepts current.1 current.2 next.2 label

def windowAdvance {columns : Nat} (accepts : ColumnWindowConstraint columns)
    (pool : List (WindowPair columns)) (label : Bool) : List (WindowPair columns) :=
  (windowPairs columns).filter fun next => pool.any (windowPrecedes accepts label next)

def windowRun {columns : Nat} (accepts : ColumnWindowConstraint columns)
    (pool : List (WindowPair columns)) (labels : List Bool) : List (WindowPair columns) :=
  labels.foldl (windowAdvance accepts) pool

private theorem windowAdvance_member {columns : Nat} (accepts : ColumnWindowConstraint columns)
    (pool : List (WindowPair columns)) (label : Bool) (next : WindowPair columns) :
    next ∈ windowAdvance accepts pool label ↔
      ∃ a, (a,next.1) ∈ pool ∧ accepts a next.1 next.2 label = true := by
  simp only [windowAdvance, windowPrecedes, List.mem_filter, windowPairs_complete, true_and,
    List.any_eq_true, Bool.and_eq_true_iff, beq_iff_eq]
  constructor
  · rintro ⟨⟨a,b⟩, present, equal, edge⟩
    dsimp only at equal edge
    subst b
    exact ⟨a,present,edge⟩
  · rintro ⟨a,present,edge⟩
    exact ⟨(a,next.1),present,rfl,edge⟩

/-- Thread the prefix pools forward and backtrack one accepted column per letter. -/
def windowSolve {columns : Nat} (accepts : ColumnWindowConstraint columns) (finish : WindowPair columns)
    (pool : List (WindowPair columns)) : List Bool → Option (WindowPair columns × List (Fin columns))
  | [] => if pool.contains finish then some (finish,[]) else none
  | label :: rest => do
    let (next, suffix) ← windowSolve accepts finish (windowAdvance accepts pool label) rest
    let current ← pool.find? (windowPrecedes accepts label next)
    pure (current,next.2 :: suffix)

theorem windowSolve_correct {columns : Nat} (accepts : ColumnWindowConstraint columns)
    (finish : WindowPair columns) (pool : List (WindowPair columns)) (letters : List Bool) :
    match windowSolve accepts finish pool letters with
    | none => finish ∉ windowRun accepts pool letters
    | some (start, suffix) => start ∈ pool ∧ WindowPath accepts start letters suffix finish := by
  induction letters generalizing pool with
  | nil =>
    by_cases present : finish ∈ pool
    · simp [windowSolve, present, WindowPath.done]
    · simp [windowSolve, windowRun, present]
  | cons label rest ih =>
    have tail := ih (windowAdvance accepts pool label)
    cases search : windowSolve accepts finish (windowAdvance accepts pool label) rest with
    | none =>
      rw [search] at tail
      exact (by simpa only [windowSolve, search, Option.bind_none] using tail)
    | some nextTail =>
      rcases nextTail with ⟨⟨b,c⟩, suffix⟩
      rw [search] at tail
      have node : (b,c) ∈ windowAdvance accepts pool label := tail.1
      have path := tail.2
      cases found : pool.find? (windowPrecedes accepts label (b,c)) with
      | none =>
        obtain ⟨a,present,edge⟩ := (windowAdvance_member accepts pool label (b,c)).mp node
        have follows : windowPrecedes accepts label (b,c) (a,b) = true := by
          simp [windowPrecedes, edge]
        exact False.elim (List.find?_eq_none.mp found (a,b) present follows)
      | some current =>
        have source := List.mem_of_find?_eq_some found
        have verified := List.find?_some found
        rcases current with ⟨a,b'⟩
        simp only [windowPrecedes, Bool.and_eq_true_iff, beq_iff_eq] at verified
        rcases verified with ⟨same,edge⟩
        subst b'
        have direct : windowSolve accepts finish pool (label::rest) = some ((a,b),c::suffix) := by
          simp [windowSolve, search, found, bind, pure]
        rw [direct]
        exact ⟨source,.extend edge path⟩

theorem WindowPath.end_mem {columns : Nat} {accepts : ColumnWindowConstraint columns}
    {start finish : WindowPair columns} {labels : List Bool} {suffix : List (Fin columns)}
    (path : WindowPath accepts start labels suffix finish) (pool : List (WindowPair columns))
    (source : start ∈ pool) : finish ∈ windowRun accepts pool labels := by
  induction path generalizing pool with
  | done => exact source
  | @extend a b c label labels amounts finish edge path ih =>
    exact ih (windowAdvance accepts pool label)
      ((windowAdvance_member accepts pool label (b,c)).mpr ⟨a,source,edge⟩)

def windowGuard : List Bool := [false,false]

def guardedWindowWord (word : List Bool) : List Bool := windowGuard ++ word ++ windowGuard

def windowPoolsCheck {columns : Nat} (accepts : ColumnWindowConstraint columns) (blank : Fin columns)
    (pools : List (List (WindowPair columns))) : Bool :=
  let zero := (blank,blank)
  pools.contains (windowRun accepts [zero] windowGuard) &&
    pools.all fun pool =>
      (windowRun accepts pool windowGuard).contains zero &&
      pools.contains (windowAdvance accepts pool false) &&
      pools.contains (windowAdvance accepts pool true)

def guardedWindowSolve {columns : Nat} (accepts : ColumnWindowConstraint columns) (blank : Fin columns)
    (word : List Bool) : Option (List (Fin columns)) :=
  (windowSolve accepts (blank,blank) [(blank,blank)] (guardedWindowWord word)).map Prod.snd

/-- Closure and two-guard acceptance of finitely many prefix pools certify all output words. -/
theorem guardedWindowSolve_correct {columns : Nat} (accepts : ColumnWindowConstraint columns) (blank : Fin columns)
    {pools : List (List (WindowPair columns))} (certified : windowPoolsCheck accepts blank pools = true)
    (word : List Bool) :
    ∃ suffix, guardedWindowSolve accepts blank word = some suffix ∧
      WindowPath accepts (blank,blank) (guardedWindowWord word) suffix (blank,blank) := by
  let zero := (blank,blank)
  have checked := certified
  simp only [windowPoolsCheck, Bool.and_eq_true_iff, List.contains_iff_mem] at checked
  have closed (current : List (WindowPair columns)) (listed : current ∈ pools) :
      zero ∈ windowRun accepts current windowGuard ∧
      windowAdvance accepts current false ∈ pools ∧ windowAdvance accepts current true ∈ pools := by
    have verify := List.all_eq_true.mp checked.2 current listed
    simp only [Bool.and_eq_true_iff, List.contains_iff_mem] at verify
    exact ⟨verify.1.1,verify.1.2,verify.2⟩
  have stays (letters : List Bool) (pool : List (WindowPair columns)) (included : pool ∈ pools) :
      windowRun accepts pool letters ∈ pools := by
    induction letters generalizing pool with
    | nil => exact included
    | cons label rest ih =>
      cases label
      · exact ih _ (closed pool included).2.1
      · exact ih _ (closed pool included).2.2
  have ends := (closed _ (stays word _ checked.1)).1
  have full : zero ∈ windowRun accepts [zero] (guardedWindowWord word) := by
    simpa only [windowRun, guardedWindowWord, List.foldl_append] using ends
  have search := windowSolve_correct accepts zero [zero] (guardedWindowWord word)
  cases found : windowSolve accepts zero [zero] (guardedWindowWord word) with
  | none =>
    rw [found] at search
    exact False.elim (search full)
  | some result =>
    rcases result with ⟨beginning,suffix⟩
    rw [found] at search
    have start : beginning = zero := List.mem_singleton.mp search.1
    subst beginning
    exact ⟨suffix,by simp [guardedWindowSolve, found, zero],search.2⟩

theorem WindowPath.amounts_length {columns : Nat} {accepts : ColumnWindowConstraint columns}
    {start finish : WindowPair columns} {labels : List Bool} {suffix : List (Fin columns)}
    (path : WindowPath accepts start labels suffix finish) : suffix.length = labels.length := by
  induction path with
  | done => rfl
  | extend _ _ ih => simp only [List.length_cons, ih]

theorem WindowPath.finish_columns {columns : Nat} {accepts : ColumnWindowConstraint columns}
    {start finish : WindowPair columns} {labels : List Bool} {suffix : List (Fin columns)}
    (path : WindowPath accepts start labels suffix finish) :
    (start.1 :: start.2 :: suffix)[labels.length]? = some finish.1 ∧
      (start.1 :: start.2 :: suffix)[labels.length+1]? = some finish.2 := by
  induction path with
  | done => exact ⟨rfl,rfl⟩
  | extend _ _ ih => simpa only [List.length_cons,List.getElem?_cons_succ] using ih

theorem WindowPath.edge_at {columns : Nat} {accepts : ColumnWindowConstraint columns}
    {start finish : WindowPair columns} {labels : List Bool} {suffix : List (Fin columns)}
    (path : WindowPath accepts start labels suffix finish) (blank : Fin columns)
    {index : Nat} (inside : index < labels.length) :
    let xs := start.1 :: start.2 :: suffix
    accepts (xs[index]?.getD blank) (xs[index+1]?.getD blank) (xs[index+2]?.getD blank)
      (labels[index]?.getD false) = true := by
  induction path generalizing index with
  | done => simp at inside
  | extend edge path ih =>
    cases index with
    | zero => exact edge
    | succ index => exact ih (Nat.lt_of_succ_lt_succ inside)

end CVLab

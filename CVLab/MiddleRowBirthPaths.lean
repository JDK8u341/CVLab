import CVLab.MiddleRowInterface

namespace CVLab

abbrev MiddleColumnHeight := Fin 3
abbrev MiddleBirthPair := MiddleColumnHeight × MiddleColumnHeight

/-- A common transition for Life and HighLife. Count six is excluded so the same word
    and witness work for both rules. -/
def middleBirthEdge (a b c : MiddleColumnHeight) (label : Bool) : Bool :=
  let total := a.val + b.val + c.val
  !(total == 6) && ((total == 3) == label)

theorem middleBirthEdge_plane (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b c : MiddleColumnHeight) (label : Bool) (edge : middleBirthEdge a b c label = true) :
    rule false (a.val + b.val + c.val) = label := by
  rcases supported with rfl | rfl
  · exact (by decide : ∀ (a b c : Fin 3) (label : Bool), middleBirthEdge a b c label = true →
      life false (a.val + b.val + c.val) = label) a b c label edge
  · exact (by decide : ∀ (a b c : Fin 3) (label : Bool), middleBirthEdge a b c label = true →
      highLife false (a.val + b.val + c.val) = label) a b c label edge

inductive MiddleBirthPath : MiddleBirthPair → List Bool → List MiddleColumnHeight → MiddleBirthPair → Prop
  | done (pair) : MiddleBirthPath pair [] [] pair
  | extend {a b c : MiddleColumnHeight} {label : Bool} {labels : List Bool}
      {amounts : List MiddleColumnHeight} {finish : MiddleBirthPair} :
      middleBirthEdge a b c label = true →
      MiddleBirthPath (b,c) labels amounts finish →
      MiddleBirthPath (a,b) (label :: labels) (c :: amounts) finish

private def middlePairIndex (i : Fin 9) : MiddleBirthPair :=
  (⟨i.val / 3, by have := i.isLt; omega⟩, ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)

private def middlePairList (mask : Nat) : List MiddleBirthPair :=
  ((List.finRange 9).filter fun i => mask.testBit i.val).map middlePairIndex

private def middlePairs : List MiddleBirthPair := middlePairList 511

/-- A pool records the last two column heights of all feasible prefixes. -/
def middleBirthAdvance (pool : List MiddleBirthPair) (label : Bool) : List MiddleBirthPair :=
  middlePairs.filter fun next =>
    pool.any fun old => (old.2 == next.1) && middleBirthEdge old.1 old.2 next.2 label

def middleBirthRun (pool : List MiddleBirthPair) (labels : List Bool) : List MiddleBirthPair :=
  labels.foldl middleBirthAdvance pool

private theorem middlePairs_complete (pair : MiddleBirthPair) : pair ∈ middlePairs :=
  (by decide : ∀ a b : Fin 3, (a,b) ∈ middlePairs) pair.1 pair.2

private theorem middleBirthAdvance_member (pool : List MiddleBirthPair) (label : Bool)
    (next : MiddleBirthPair) :
    next ∈ middleBirthAdvance pool label ↔ ∃ a, (a,next.1) ∈ pool ∧
      middleBirthEdge a next.1 next.2 label = true := by
  simp only [middleBirthAdvance, List.mem_filter, middlePairs_complete, true_and, List.any_eq_true,
    Bool.and_eq_true_iff, beq_iff_eq]
  constructor
  · rintro ⟨⟨a,b⟩, present, equal, edge⟩
    dsimp only at equal edge
    subst b
    exact ⟨a,present,edge⟩
  · rintro ⟨a,present,edge⟩
    exact ⟨(a,next.1),present,rfl,edge⟩

private def middleBirthPrecedes (label : Bool) (next current : MiddleBirthPair) : Bool :=
  (current.2 == next.1) && middleBirthEdge current.1 current.2 next.2 label

/-- Thread the bounded prefix pools forward, then recover one column height per letter. -/
def middleBirthSolve (finish : MiddleBirthPair) (pool : List MiddleBirthPair) :
    List Bool → Option (MiddleBirthPair × List MiddleColumnHeight)
  | [] => if pool.contains finish then some (finish,[]) else none
  | label :: rest => do
    let (next, heights) ← middleBirthSolve finish (middleBirthAdvance pool label) rest
    let current ← pool.find? (middleBirthPrecedes label next)
    pure (current,next.2 :: heights)

theorem middleBirthSolve_correct (finish : MiddleBirthPair) (pool : List MiddleBirthPair)
    (letters : List Bool) :
    match middleBirthSolve finish pool letters with
    | none => finish ∉ middleBirthRun pool letters
    | some (start, heights) => start ∈ pool ∧ MiddleBirthPath start letters heights finish := by
  induction letters generalizing pool with
  | nil =>
    by_cases present : finish ∈ pool
    · simp [middleBirthSolve, present, MiddleBirthPath.done]
    · simp [middleBirthSolve, middleBirthRun, present]
  | cons label rest ih =>
    have tail := ih (middleBirthAdvance pool label)
    cases search : middleBirthSolve finish (middleBirthAdvance pool label) rest with
    | none =>
      rw [search] at tail
      exact (by simpa only [middleBirthSolve, search, Option.bind_none] using tail)
    | some nextTail =>
      rcases nextTail with ⟨⟨b,c⟩, heights⟩
      rw [search] at tail
      have node : (b,c) ∈ middleBirthAdvance pool label := tail.1
      have path := tail.2
      cases found : pool.find? (middleBirthPrecedes label (b,c)) with
      | none =>
        obtain ⟨a,present,edge⟩ := (middleBirthAdvance_member pool label (b,c)).mp node
        have follows : middleBirthPrecedes label (b,c) (a,b) = true := by
          simp [middleBirthPrecedes, edge]
        exact False.elim (List.find?_eq_none.mp found (a,b) present follows)
      | some current =>
        have source := List.mem_of_find?_eq_some found
        have verified := List.find?_some found
        rcases current with ⟨a,b'⟩
        simp only [middleBirthPrecedes, Bool.and_eq_true_iff, beq_iff_eq] at verified
        rcases verified with ⟨same,edge⟩
        subst b'
        have direct : middleBirthSolve finish pool (label :: rest) = some ((a,b), c :: heights) := by
          simp [middleBirthSolve, search, found, bind, pure]
        rw [direct]
        exact ⟨source, .extend edge path⟩

private theorem MiddleBirthPath.end_mem {start finish : MiddleBirthPair} {labels : List Bool}
    {amounts : List MiddleColumnHeight} (path : MiddleBirthPath start labels amounts finish)
    (pool : List MiddleBirthPair) (source : start ∈ pool) :
    finish ∈ middleBirthRun pool labels := by
  induction path generalizing pool with
  | done => exact source
  | @extend a b c label labels amounts finish edge path ih =>
    exact ih (middleBirthAdvance pool label)
      ((middleBirthAdvance_member pool label (b,c)).mpr ⟨a,source,edge⟩)

private def zeroPair : MiddleBirthPair := (0,0)

private def birthGuard : List Bool := [false,false]

def guardedMiddleLabels (word : List Bool) : List Bool :=
  birthGuard ++ word ++ birthGuard

private def middleReachesEnd (pool : List MiddleBirthPair) : Bool :=
  (middleBirthRun pool birthGuard).contains zeroPair

private def middleBirthPools : List (List MiddleBirthPair) :=
  [94,126,182,190,222,246,248,250,252,254,351,383,447,504,507,509,511].map middlePairList

private def middlePoolCertified (pool : List MiddleBirthPair) : Bool :=
  middleReachesEnd pool && middleBirthPools.contains (middleBirthAdvance pool false) &&
    middleBirthPools.contains (middleBirthAdvance pool true)

set_option maxRecDepth 20000 in
private theorem middleBirthPools_verified :
    (middleBirthRun [zeroPair] birthGuard) ∈ middleBirthPools ∧
      middleBirthPools.all middlePoolCertified = true := by decide +kernel

private theorem middleBirthRun_pool (word : List Bool) (pool : List MiddleBirthPair)
    (listed : pool ∈ middleBirthPools) : middleBirthRun pool word ∈ middleBirthPools := by
  induction word generalizing pool with
  | nil => exact listed
  | cons label word ih =>
    have checked := List.all_eq_true.mp middleBirthPools_verified.2 pool listed
    simp only [middlePoolCertified, Bool.and_eq_true_iff, List.contains_iff_mem] at checked
    cases label
    · exact ih _ checked.1.2
    · exact ih _ checked.2

def guardedMiddleSolve (word : List Bool) : Option (List MiddleColumnHeight) :=
  (middleBirthSolve zeroPair [zeroPair] (guardedMiddleLabels word)).map Prod.snd

/-- Every binary row word has a common preimage with two dead output guards on each side,
    starting and ending with two zero-height columns. -/
theorem guardedMiddleSolve_correct (word : List Bool) :
    ∃ amounts, guardedMiddleSolve word = some amounts ∧
      MiddleBirthPath (0,0) (guardedMiddleLabels word) amounts (0,0) := by
  have afterWord := middleBirthRun_pool word _ middleBirthPools_verified.1
  have afterGuard := List.all_eq_true.mp middleBirthPools_verified.2 _ afterWord
  have endMem : zeroPair ∈ middleBirthRun (middleBirthRun (middleBirthRun [zeroPair] birthGuard) word) birthGuard :=
    List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp afterGuard).1).1
  have full : zeroPair ∈ middleBirthRun [zeroPair] (guardedMiddleLabels word) := by
    simpa only [guardedMiddleLabels, middleBirthRun, List.foldl_append] using endMem
  have checked := middleBirthSolve_correct zeroPair [zeroPair] (guardedMiddleLabels word)
  cases search : middleBirthSolve zeroPair [zeroPair] (guardedMiddleLabels word) with
  | none =>
    rw [search] at checked
    exact False.elim (checked full)
  | some witness =>
    rcases witness with ⟨start,amounts⟩
    rw [search] at checked
    have same : start = zeroPair := List.mem_singleton.mp checked.1
    subst start
    exact ⟨amounts,by simp [guardedMiddleSolve, search],checked.2⟩

/-- A single born cell cannot be surrounded by just one dead output guard on each side
    when both outermost pairs are zero. -/
theorem middle_single_no_narrow_path (amounts : List MiddleColumnHeight) :
    ¬ MiddleBirthPath (0,0) [false,true,false] amounts (0,0) := by
  intro path
  have impossible : ((0,0) : MiddleBirthPair) ∉ middleBirthRun [(0,0)] [false,true,false] := by decide
  exact impossible (path.end_mem _ (by simp))

end CVLab

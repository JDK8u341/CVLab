import CVLab.TwoRowCollisions

namespace CVLab

/-- A vacuum-normalized observation determined by the next two-row board. -/
structure TwoRowNextObservable (w : Nat) (f : Observation (DoubleRowState w)) : Prop where
  empty : f (deadColumns w) = false
  same_next : ∀ a b, twoRowStep w a = twoRowStep w b → f a = f b

theorem doubleRowFuture_nextObservable {w : Nat} {f : Observation (DoubleRowState w)}
    (future : DoubleRowFuture w f) : TwoRowNextObservable w f :=
  ⟨doubleRowFuture_vacuum future, doubleRowFuture_equal_after_step future⟩

private def adjacentSignal (a b : DoubleColumn) : Bool := decide (3 ≤ columnPopulation a + columnPopulation b)
private def gapSignal (a b : DoubleColumn) : Bool := decide (columnPopulation a + columnPopulation b = 3)

private def pairSignal (gap : Bool) := if gap then gapSignal else adjacentSignal

private def pairDistance (gap : Bool) : Nat := if gap then 2 else 1

private def pairWord (gap : Bool) (a b : DoubleColumn) : List DoubleColumn :=
  if gap then [a, collisionZero, b] else [a, b]

private def pairProbe (w : Nat) (gap : Bool) (start : Nat) : DoubleRowState w :=
  placeColumnWord w start (pairWord gap collisionOne collisionTwo)

private def pairFeature (w : Nat) (gap : Bool) (start : Nat) (state : DoubleRowState w) : Bool :=
  pairSignal gap (extendColumns w state start) (extendColumns w state (start + pairDistance gap : Nat))

private theorem pairSignal_zero (gap : Bool) (a : DoubleColumn) :
    pairSignal gap a collisionZero = false ∧ pairSignal gap collisionZero a = false := by
  obtain ⟨p,q⟩ := a
  cases gap <;> cases p <;> cases q <;> decide

private theorem place_dead (w : Nat) (start : Nat) (columns : List DoubleColumn)
    (all : ∀ c ∈ columns, c = collisionZero) : placeColumnWord w start columns = deadColumns w := by
  funext i
  unfold placeColumnWord columnWord
  split
  · cases looked : columns[(↑↑i - (↑start : Int)).toNat]? with
    | none => rfl
    | some value => exact all value (List.mem_of_getElem? looked)
  · rfl

private theorem pairWord_eval (gap : Bool) (a b : DoubleColumn) (x : Int) :
    columnWord (pairWord gap a b) x =
      if x = 0 then a else if x = (pairDistance gap : Int) then b else collisionZero := by
  have inside (j : Fin 3) :
      columnWord (pairWord gap a b) (j.val : Int) =
        if (j.val : Int) = 0 then a else if (j.val : Int) = (pairDistance gap : Int) then b else collisionZero := by
    cases gap <;> rcases j with ⟨_ | _ | _ | j, valid⟩ <;> first | rfl | omega
  by_cases live : 0 ≤ x ∧ x < 3
  · let j : Fin 3 := ⟨x.toNat, by omega⟩
    have atX : (j.val : Int) = x := Int.toNat_of_nonneg live.1
    simpa only [atX] using inside j
  · have size : (pairWord gap a b).length ≤ 3 := by cases gap <;> simp [pairWord]
    have outside : x < 0 ∨ ((pairWord gap a b).length : Int) ≤ x := by omega
    have distance : (pairDistance gap : Int) ≤ 2 := by cases gap <;> decide
    have distancePositive : 0 < (pairDistance gap : Int) := by cases gap <;> decide
    simp only [columnWord, collisionZero]
    by_cases nonnegative : 0 ≤ x
    · have none : (pairWord gap a b)[x.toNat]? = none := List.getElem?_eq_none (by omega)
      simp only [if_pos nonnegative, none, Option.getD,
        if_neg (show x ≠ 0 by omega), if_neg (show x ≠ (pairDistance gap : Int) by omega)]
    · simp only [if_neg nonnegative, if_neg (show x ≠ 0 by omega),
        if_neg (show x ≠ (pairDistance gap : Int) by omega)]

private theorem pair_sparse_future {w : Nat} {f : Observation (DoubleRowState w)} (next : TwoRowNextObservable w f)
    (start : Nat) (gap : Bool) (fits : start + pairDistance gap < w) (a b : DoubleColumn) :
    f (placeColumnWord w start (pairWord gap a b)) =
      (f (pairProbe w gap start) && pairSignal gap a b) := by
  cases gap
  · have fit : start + 2 ≤ w := by simpa [pairDistance] using Nat.succ_le_of_lt fits
    have step := adjacentPair_step w start fit a b
    have probe := adjacentPair_step w start fit collisionOne collisionTwo
    by_cases active : 3 ≤ columnPopulation a + columnPopulation b
    · have together : twoRowStep w (placeColumnWord w start (pairWord false a b)) =
          twoRowStep w (pairProbe w false start) := by
        change twoRowStep w (placeColumnWord w start [a,b]) =
          twoRowStep w (placeColumnWord w start [collisionOne,collisionTwo])
        rw [step, probe]
        simp only [adjacentPairResult, if_pos active]
        rfl
      rw [next.same_next _ _ together]
      simp [pairSignal, adjacentSignal, active]
    · have empty : twoRowStep w (placeColumnWord w start (pairWord false a b)) = twoRowStep w (deadColumns w) := by
        change twoRowStep w (placeColumnWord w start [a,b]) = _
        rw [step, twoRowStep_vacuum]
        apply place_dead
        simp [adjacentPairResult, active]
      rw [next.same_next _ _ empty, next.empty]
      simp [pairSignal, adjacentSignal, active]
  · have fit : start + 3 ≤ w := by simpa [pairDistance] using Nat.succ_le_of_lt fits
    have step := gapPair_step w start fit a b
    have probe := gapPair_step w start fit collisionOne collisionTwo
    by_cases active : columnPopulation a + columnPopulation b = 3
    · have together : twoRowStep w (placeColumnWord w start (pairWord true a b)) =
          twoRowStep w (pairProbe w true start) := by
        change twoRowStep w (placeColumnWord w start [a,collisionZero,b]) =
          twoRowStep w (placeColumnWord w start [collisionOne,collisionZero,collisionTwo])
        rw [step, probe]
        simp only [gapPairResult, if_pos active]
        rfl
      rw [next.same_next _ _ together]
      simp [pairSignal, gapSignal, active]
    · have empty : twoRowStep w (placeColumnWord w start (pairWord true a b)) = twoRowStep w (deadColumns w) := by
        change twoRowStep w (placeColumnWord w start [a,collisionZero,b]) = _
        rw [step, twoRowStep_vacuum]
        apply place_dead
        simp [gapPairResult, active]
      rw [next.same_next _ _ empty, next.empty]
      simp [pairSignal, gapSignal, active]

private def pairSums (w : Nat) (f : Observation (DoubleRowState w)) (gap : Bool) :
    Observation (DoubleRowState w) := fun s =>
  (List.range (w - pairDistance gap)).foldr
    (fun i rest => Bool.xor (f (pairProbe w gap i) && pairFeature w gap i s) rest) false

private def pairExpansion (w : Nat) (f : Observation (DoubleRowState w)) : Observation (DoubleRowState w) :=
  addObservation (pairSums w f false) (pairSums w f true)

private theorem feature_at {w : Nat} (gap : Bool) (start : Nat) (fits : start + pairDistance gap < w)
    (s : DoubleRowState w) :
    pairFeature w gap start s =
      pairSignal gap (s ⟨start, by omega⟩) (s ⟨start + pairDistance gap, fits⟩) := by
  unfold pairFeature
  rw [show extendColumns w s (start : Int) = s ⟨start, by omega⟩
        from extendColumns_at w s ⟨start, by omega⟩,
      show extendColumns w s (start + pairDistance gap : Nat) = s ⟨start + pairDistance gap, fits⟩
        from extendColumns_at w s ⟨start + pairDistance gap, fits⟩]

private theorem foldXor_agree {α : Type} (items : List α) (f g : α → Bool)
    (localEq : ∀ i ∈ items, f i = g i) :
    items.foldr (fun i rest => Bool.xor (f i) rest) false =
      items.foldr (fun i rest => Bool.xor (g i) rest) false := by
  induction items with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldr_cons, localEq i (by simp), ih (fun j mem => localEq j (List.mem_cons_of_mem _ mem))]

private theorem foldXor_indicator (items : List Nat) (unique : items.Nodup) (marked : Nat) (val : Bool) :
    items.foldr (fun i rest => Bool.xor (if i = marked then val else false) rest) false =
      if marked ∈ items then val else false := by
  induction items with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldr_cons, ih (List.nodup_cons.mp unique).2]
    by_cases equal : i = marked
    · subst i
      simp [(List.nodup_cons.mp unique).1]
    · simp [equal, Ne.symm equal]

private theorem foldXor_zero {α : Type} (items : List α) :
    items.foldr (fun _ rest => Bool.xor false rest) false = false := by
  induction items with
  | nil => rfl
  | cons i rest ih => rw [List.foldr_cons, Bool.false_xor, ih]

private theorem pairSums_degree_two {w : Nat} (f : Observation (DoubleRowState w)) (gap : Bool) :
    SlotDegree 2 (pairSums w f gap) := by
  have localSum (starts : List Nat) (valid : ∀ i ∈ starts, i + pairDistance gap < w) :
      SlotDegree 2 (fun s => starts.foldr
        (fun i rest => Bool.xor (f (pairProbe w gap i) && pairFeature w gap i s) rest) false) := by
    induction starts with
    | nil => exact .zero
    | cons i rest ih =>
      have fit := valid i (by simp)
      have localTerm : SlotDegree 2 (fun s => f (pairProbe w gap i) && pairFeature w gap i s) := by
        let first : Fin w := ⟨i, by omega⟩
        let second : Fin w := ⟨i + pairDistance gap, fit⟩
        apply slotDegree_of_support (slots := [first, second])
        intro a b agrees
        change (f (pairProbe w gap i) && pairFeature w gap i a) =
          (f (pairProbe w gap i) && pairFeature w gap i b)
        rw [feature_at gap i fit, feature_at gap i fit]
        change (f (pairProbe w gap i) && pairSignal gap (a first) (a second)) =
          (f (pairProbe w gap i) && pairSignal gap (b first) (b second))
        rw [agrees first (by simp), agrees second (by simp)]
      exact .add localTerm (ih (fun j mem => valid j (List.mem_cons_of_mem _ mem)))
  exact localSum _ (fun i mem => by have := List.mem_range.mp mem; omega)

private theorem pairExpansion_degree_two {w : Nat} (f : Observation (DoubleRowState w)) :
    SlotDegree 2 (pairExpansion w f) :=
  .add (pairSums_degree_two f false) (pairSums_degree_two f true)

private theorem pairSums_on_sparse {w : Nat} (f : Observation (DoubleRowState w)) (gap : Bool)
    (state : DoubleRowState w) (i j : Fin w) (ascending : i.val < j.val)
    (sparse : ∀ k, k ≠ i → k ≠ j → state k = collisionZero) :
    pairSums w f gap state =
      if j.val = i.val + pairDistance gap then
        f (pairProbe w gap i.val) && pairSignal gap (state i) (state j)
      else false := by
  let d := pairDistance gap
  have positive : 0 < d := by cases gap <;> decide
  let term := fun start : Nat => f (pairProbe w gap start) && pairFeature w gap start state
  let value := f (pairProbe w gap i.val) && pairSignal gap (state i) (state j)
  have featureFormula (start : Nat) (fit : start + d < w) :
      term start = if start = i.val ∧ j.val = i.val + d then value else false := by
    let a : Fin w := ⟨start, by omega⟩
    let b : Fin w := ⟨start + d, fit⟩
    have diff : a.val < b.val := by dsimp [a,b]; omega
    change (f (pairProbe w gap start) && pairFeature w gap start state) = _
    rw [feature_at gap start fit]
    change (f (pairProbe w gap start) && pairSignal gap (state a) (state b)) = _
    by_cases use : start = i.val ∧ j.val = i.val + d
    · have first : a = i := Fin.ext use.1
      have last : b = j := Fin.ext (show start + d = j.val by omega)
      rw [if_pos use, first, last, use.1]
    · rw [if_neg use]
      have missing : (a ≠ i ∧ a ≠ j) ∨ (b ≠ i ∧ b ≠ j) := by
        by_cases ai : a = i
        · have aIndex : start = i.val := congrArg Fin.val ai
          right
          refine ⟨fun bi => (Nat.ne_of_lt diff) (congrArg Fin.val (ai.trans bi.symm)), ?_⟩
          intro bj
          have bIndex : start + d = j.val := congrArg Fin.val bj
          exact use ⟨aIndex, by omega⟩
        · by_cases aj : a = j
          · have aIndex : a.val = j.val := congrArg Fin.val aj
            right
            refine ⟨?_, fun bj => (Nat.ne_of_lt diff) (congrArg Fin.val (aj.trans bj.symm))⟩
            intro bi
            have values := congrArg Fin.val bi
            omega
          · exact Or.inl ⟨ai, aj⟩
      rcases missing with ⟨little, large⟩ | ⟨little, large⟩
      · rw [sparse a little large, (pairSignal_zero gap (state b)).2, Bool.and_false]
      · rw [sparse b little large, (pairSignal_zero gap (state a)).1, Bool.and_false]
  change (List.range (w - d)).foldr (fun start tail => Bool.xor (term start) tail) false = _
  by_cases active : j.val = i.val + d
  · rw [if_pos active]
    have same := foldXor_agree (List.range (w - d)) term (fun start => if start = i.val then value else false)
      (fun start mem => by
        have bound := List.mem_range.mp mem
        simp only [featureFormula start (by omega), active, and_true])
    rw [same, foldXor_indicator _ List.nodup_range]
    have inList : i.val ∈ List.range (w - d) := List.mem_range.mpr (by have := j.isLt; omega)
    rw [if_pos inList]
  · rw [if_neg active]
    have same := foldXor_agree (List.range (w - d)) term (fun _ => false)
      (fun start mem => by
        have bound := List.mem_range.mp mem
        simp only [featureFormula start (by omega), active, and_false, if_false])
    rw [same, foldXor_zero]

private theorem pairExpansion_single_zero {w : Nat} (f : Observation (DoubleRowState w)) (state : DoubleRowState w)
    (only : Option (Fin w)) (sparse : ∀ k, some k ≠ only → state k = collisionZero) :
    pairExpansion w f state = false := by
  have each (gap : Bool) : pairSums w f gap state = false := by
    let d := pairDistance gap
    have positive : 0 < d := by cases gap <;> decide
    unfold pairSums
    rw [foldXor_agree _ _ (fun _ => false), foldXor_zero]
    intro i mem
    have fit : i + d < w := by have := List.mem_range.mp mem; omega
    let a : Fin w := ⟨i, by omega⟩
    let b : Fin w := ⟨i + d, fit⟩
    rw [feature_at gap i fit]
    change (f (pairProbe w gap i) && pairSignal gap (state a) (state b)) = false
    by_cases live : some a = only
    · have different : some b ≠ only := by
        intro equal
        have values : b.val = a.val := congrArg Fin.val (Option.some.inj (equal.trans live.symm))
        dsimp [a,b] at values
        omega
      rw [sparse b different, (pairSignal_zero gap (state a)).1, Bool.and_false]
    · rw [sparse a live, (pairSignal_zero gap (state b)).2, Bool.and_false]
  simp only [pairExpansion, addObservation, each, Bool.false_xor]

private theorem sparse_eq_pairWord {w : Nat} (gap : Bool) (state : DoubleRowState w) (i j : Fin w)
    (placed : j.val = i.val + pairDistance gap)
    (sparse : ∀ k, k ≠ i → k ≠ j → state k = collisionZero) :
    state = placeColumnWord w i.val (pairWord gap (state i) (state j)) := by
  have positive : 0 < pairDistance gap := by cases gap <;> decide
  funext k
  rw [placeColumnWord, pairWord_eval]
  by_cases first : k = i
  · subst k
    rw [Int.sub_self, if_pos rfl]
  · by_cases last : k = j
    · subst k
      have delta : (j.val : Int) - i.val = (pairDistance gap : Int) := by omega
      rw [delta, if_neg (by omega), if_pos rfl]
    · have noFirst : (k.val : Int) - i.val ≠ 0 := by
        intro equal
        exact first (Fin.ext (by omega))
      have noLast : (k.val : Int) - i.val ≠ (pairDistance gap : Int) := by
        intro equal
        exact last (Fin.ext (by omega))
      rw [if_neg noFirst, if_neg noLast, sparse k first last]

private theorem pairExpansion_on_two {w : Nat} {f : Observation (DoubleRowState w)} (next : TwoRowNextObservable w f)
    (state : DoubleRowState w) (i j : Fin w) (ascending : i.val < j.val)
    (sparse : ∀ k, k ≠ i → k ≠ j → state k = collisionZero) :
    f state = pairExpansion w f state := by
  have adjacent := pairSums_on_sparse f false state i j ascending sparse
  have gap := pairSums_on_sparse f true state i j ascending sparse
  change f state = Bool.xor (pairSums w f false state) (pairSums w f true state)
  rw [adjacent, gap]
  by_cases neighbors : j.val = i.val + 1
  · have placed : j.val = i.val + pairDistance false := neighbors
    have fit : i.val + pairDistance false < w := by rw [← placed]; exact j.isLt
    have formula := pair_sparse_future next i.val false fit (state i) (state j)
    have input := sparse_eq_pairWord false state i j placed sparse
    rw [← input] at formula
    simpa [pairDistance, neighbors, show j.val ≠ i.val + 2 by omega] using formula
  · by_cases distanceTwo : j.val = i.val + 2
    · have placed : j.val = i.val + pairDistance true := distanceTwo
      have fit : i.val + pairDistance true < w := by rw [← placed]; exact j.isLt
      have formula := pair_sparse_future next i.val true fit (state i) (state j)
      have input := sparse_eq_pairWord true state i j placed sparse
      rw [← input] at formula
      simpa [pairDistance, neighbors, distanceTwo] using formula
    · have empty := separatedPair_dead state i j (by omega) sparse
      rw [next.same_next state (deadColumns w) (empty.trans (twoRowStep_vacuum w).symm), next.empty]
      simp [pairDistance, neighbors, distanceTwo]

private theorem pairExpansion_on_small_scope {w : Nat} {f : Observation (DoubleRowState w)}
    (next : TwoRowNextObservable w f) (scope : List (Fin w)) (bound : scope.length ≤ 2)
    (state : DoubleRowState w) (supports : ∀ i, i ∉ scope → state i = deadColumns w i) :
    f state = pairExpansion w f state := by
  have empty (zero : state = deadColumns w) : f state = pairExpansion w f state := by
    rw [zero, next.empty]
    exact (pairExpansion_single_zero f (deadColumns w) none (fun _ _ => rfl)).symm
  have one (i : Fin w) (sparse : ∀ k, k ≠ i → state k = collisionZero) :
      f state = pairExpansion w f state := by
    have shape : state = singleDoubleColumn i (state i) := by
      funext j
      by_cases equal : j = i
      · subst j
        exact (setSlot_self i (state i) (deadColumns w)).symm
      · change state j = setSlot i (state i) (deadColumns w) j
        rw [setSlot_other _ _ _ _ equal]
        exact sparse j equal
    have left := (next.same_next _ _ ((twoRowStep_single_dead i (state i)).trans
      (twoRowStep_vacuum w).symm)).trans next.empty
    rw [← shape] at left
    rw [left, pairExpansion_single_zero f state (some i) (fun k ne => sparse k (fun eq => ne (congrArg some eq)))]
  match scope with
  | [] => exact empty (funext fun i => supports i (by simp))
  | [i] => exact one i (fun k ne => supports k (by simpa only [List.mem_singleton] using ne))
  | [i,j] =>
    by_cases same : i = j
    · subst j
      exact one i (fun k ne => supports k (by simp [ne]))
    · have order : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (fun eq => same (Fin.ext eq))
      rcases order with left | right
      · exact pairExpansion_on_two next state i j left (fun k a b => supports k (by simp [a,b]))
      · exact pairExpansion_on_two next state j i right (fun k a b => supports k (by simp [a,b]))
  | _ :: _ :: _ :: _ => simp at bound

private theorem future_degree_two_expansion {w : Nat} {f : Observation (DoubleRowState w)}
    (next : TwoRowNextObservable w f) (degree : SlotDegree 2 f) : f = pairExpansion w f := by
  have vanishes := slotDegree_detected_on_sparse_inputs (deadColumns w) (List.finRange w)
    mem_finRange (finRange_distinct w) (.add degree (pairExpansion_degree_two f))
    (fun scope s bound supports => by
      change (f s ^^ pairExpansion w f s) = false
      rw [pairExpansion_on_small_scope next scope bound s supports, Bool.xor_self])
  funext s
  exact (by decide : ∀ a b : Bool, (a ^^ b) = false → a = b) _ _ (congrFun vanishes s)

private def wordPairFeature (gap : Bool) (columns : List DoubleColumn) (x : Int) : Bool :=
  pairSignal gap (columnWord columns x) (columnWord columns (x + pairDistance gap))

private theorem wordPairFeature_outside (gap : Bool) (columns : List DoubleColumn) (x : Int)
    (outside : x < 0 ∨ (columns.length : Int) ≤ x) : wordPairFeature gap columns x = false := by
  unfold wordPairFeature
  rw [columnWord_outside columns x outside]
  exact (pairSignal_zero gap _).2

private theorem adjacent_word_feature_delta (gap : Bool) (x : Int) :
    Bool.xor (wordPairFeature gap adjacentCollisionA x) (wordPairFeature gap adjacentCollisionB x) =
      (!gap && decide (x = 1)) := by
  by_cases inside : 0 ≤ x ∧ x < 4
  · have table : ∀ g : Bool, ∀ i : Fin 4,
      Bool.xor (wordPairFeature g adjacentCollisionA (i.val : Int))
        (wordPairFeature g adjacentCollisionB (i.val : Int)) =
          (!g && decide ((i.val : Int) = 1)) := by decide +kernel
    let j : Fin 4 := ⟨x.toNat, by omega⟩
    have cast : (j.val : Int) = x := Int.toNat_of_nonneg inside.1
    simpa only [cast] using table gap j
  · have absent : x < 0 ∨ 4 ≤ x := by omega
    have different : x ≠ 1 := by omega
    rw [wordPairFeature_outside gap adjacentCollisionA x absent, wordPairFeature_outside gap adjacentCollisionB x absent]
    simp [different]

private theorem gap_word_feature_delta (gap : Bool) (x : Int) :
    Bool.xor (wordPairFeature gap gapCollisionA x) (wordPairFeature gap gapCollisionB x) =
      (gap && decide (x = 0)) := by
  by_cases inside : 0 ≤ x ∧ x < 3
  · have table : ∀ g : Bool, ∀ i : Fin 3,
      Bool.xor (wordPairFeature g gapCollisionA (i.val : Int))
        (wordPairFeature g gapCollisionB (i.val : Int)) =
          (g && decide ((i.val : Int) = 0)) := by decide +kernel
    let j : Fin 3 := ⟨x.toNat, by omega⟩
    have cast : (j.val : Int) = x := Int.toNat_of_nonneg inside.1
    simpa only [cast] using table gap j
  · have absent : x < 0 ∨ 3 ≤ x := by omega
    have different : x ≠ 0 := by omega
    rw [wordPairFeature_outside gap gapCollisionA x absent, wordPairFeature_outside gap gapCollisionB x absent]
    simp [different]

private theorem feature_placed (w : Nat) (gap : Bool) (i offset : Nat) (word : List DoubleColumn)
    (fits : offset + word.length ≤ w) :
    pairFeature w gap i (placeColumnWord w offset word) = wordPairFeature gap word ((i : Int) - offset) := by
  simp only [pairFeature, wordPairFeature, extend_placeColumnWord w offset word fits, Int.natCast_add]
  rw [show (i : Int) + pairDistance gap - offset = (i : Int) - offset + pairDistance gap by omega]

private theorem pairSums_delta (w : Nat) (f : Observation (DoubleRowState w)) (gap : Bool)
    (a b : DoubleRowState w) :
    Bool.xor (pairSums w f gap a) (pairSums w f gap b) =
      (List.range (w - pairDistance gap)).foldr (fun i tail =>
        Bool.xor (f (pairProbe w gap i) && Bool.xor (pairFeature w gap i a) (pairFeature w gap i b)) tail) false := by
  unfold pairSums
  generalize List.range (w - pairDistance gap) = starts
  induction starts with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldr_cons]
    rw [← ih]
    exact (by decide : ∀ a b c d e : Bool, (((a && b) ^^ d) ^^ ((a && c) ^^ e)) =
      ((a && (b ^^ c)) ^^ (d ^^ e))) _ _ _ _ _

private theorem pairSums_delta_single (w : Nat) (f : Observation (DoubleRowState w)) (gap : Bool)
    (a b : DoubleRowState w) (index : Nat) (toggle : Bool)
    (points : ∀ i, Bool.xor (pairFeature w gap i a) (pairFeature w gap i b) =
      if i = index then toggle else false) :
    Bool.xor (pairSums w f gap a) (pairSums w f gap b) =
      if index < w - pairDistance gap then (f (pairProbe w gap index) && toggle) else false := by
  rw [pairSums_delta]
  rw [foldXor_agree _ _ (fun i => if i = index then f (pairProbe w gap index) && toggle else false)]
  · rw [foldXor_indicator _ List.nodup_range]
    simp only [List.mem_range]
  · intro i _
    rw [points]
    by_cases eq : i = index <;> simp [eq]

private theorem pairExpansion_delta (w : Nat) (f : Observation (DoubleRowState w)) (a b : DoubleRowState w) :
    Bool.xor (pairExpansion w f a) (pairExpansion w f b) =
      Bool.xor (Bool.xor (pairSums w f false a) (pairSums w f false b))
        (Bool.xor (pairSums w f true a) (pairSums w f true b)) :=
  (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d))) _ _ _ _

private theorem interiorAdjacency_coefficient_zero {w : Nat} {f : Observation (DoubleRowState w)}
    (next : TwoRowNextObservable w f) (degree : SlotDegree 2 f) (i : Nat) (inside : 0 < i ∧ i + 2 < w) :
    f (pairProbe w false i) = false := by
  let offset := i - 1
  let a := placeColumnWord w offset adjacentCollisionA
  let b := placeColumnWord w offset adjacentCollisionB
  have fits : offset + 4 ≤ w := by dsimp [offset]; omega
  have agree : f a = f b := next.same_next a b (adjacent_word_collision w offset fits)
  have calculated (gap : Bool) (j : Nat) :
      Bool.xor (pairFeature w gap j a) (pairFeature w gap j b) = if j = i then !gap else false := by
    rw [feature_placed _ _ _ _ adjacentCollisionA fits, feature_placed _ _ _ _ adjacentCollisionB fits,
      adjacent_word_feature_delta]
    by_cases eq : j = i
    · have located : (i : Int) - offset = 1 := by dsimp [offset]; omega
      simp [eq, located]
    · have located : (j : Int) - offset ≠ 1 := by dsimp [offset]; omega
      simp [eq, located]
  have diff : Bool.xor (pairExpansion w f a) (pairExpansion w f b) = false := by
    have expands := future_degree_two_expansion next degree
    exact (by decide : ∀ a b : Bool, a = b → (a ^^ b) = false) _ _
      ((congrFun expands a).symm.trans (agree.trans (congrFun expands b)))
  rw [pairExpansion_delta, pairSums_delta_single w f false a b i (!false) (calculated false),
    pairSums_delta_single w f true a b i (!true) (calculated true)] at diff
  have valid : i < w - pairDistance false := by simp only [pairDistance, Bool.false_eq_true, if_false]; omega
  simpa [valid] using diff

private theorem gap_coefficient_zero {w : Nat} {f : Observation (DoubleRowState w)}
    (next : TwoRowNextObservable w f) (degree : SlotDegree 2 f) (i : Nat) (fits : i + 3 ≤ w) :
    f (pairProbe w true i) = false := by
  let a := placeColumnWord w i gapCollisionA
  let b := placeColumnWord w i gapCollisionB
  have agree : f a = f b := next.same_next a b (gap_word_collision w i fits)
  have calculated (gap : Bool) (j : Nat) :
      Bool.xor (pairFeature w gap j a) (pairFeature w gap j b) = if j = i then gap else false := by
    rw [feature_placed _ _ _ _ gapCollisionA fits, feature_placed _ _ _ _ gapCollisionB fits,
      gap_word_feature_delta]
    by_cases eq : j = i
    · simp [eq]
    · have located : (j : Int) - i ≠ 0 := by omega
      simp [eq, located]
  have diff : Bool.xor (pairExpansion w f a) (pairExpansion w f b) = false := by
    have expands := future_degree_two_expansion next degree
    exact (by decide : ∀ a b : Bool, a = b → (a ^^ b) = false) _ _
      ((congrFun expands a).symm.trans (agree.trans (congrFun expands b)))
  rw [pairExpansion_delta, pairSums_delta_single w f false a b i false (calculated false),
    pairSums_delta_single w f true a b i true (calculated true)] at diff
  have valid : i < w - pairDistance true := by simp only [pairDistance, if_true]; omega
  simpa [valid] using diff

private theorem foldXor_pointwise {α : Type} (items : List α) (a b : α → Bool) :
    items.foldr (fun i tail => Bool.xor (Bool.xor (a i) (b i)) tail) false =
      Bool.xor (items.foldr (fun i tail => Bool.xor (a i) tail) false)
        (items.foldr (fun i tail => Bool.xor (b i) tail) false) := by
  induction items with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldr_cons, ih]
    exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d))) _ _ _ _

private theorem future_expand_ends (w : Nat) {f : Observation (DoubleRowState (w + 3))}
    (next : TwoRowNextObservable (w + 3) f) (degree : SlotDegree 2 f) (s : DoubleRowState (w + 3)) :
    f s = Bool.xor (f (pairProbe (w + 3) false 0) && pairFeature (w + 3) false 0 s)
      (f (pairProbe (w + 3) false (w + 1)) && pairFeature (w + 3) false (w + 1) s) := by
  have expansion := congrFun (future_degree_two_expansion next degree) s
  change f s = Bool.xor (pairSums _ f false s) (pairSums _ f true s) at expansion
  have gaps : pairSums (w + 3) f true s = false := by
    unfold pairSums
    rw [foldXor_agree _ _ (fun _ => false), foldXor_zero]
    intro i mem
    have within := List.mem_range.mp mem
    change i < w + 3 - 2 at within
    rw [gap_coefficient_zero next degree i (by omega), Bool.false_and]
  rw [gaps, Bool.xor_false] at expansion
  rw [expansion]
  let finish := w + 1
  let sumTerm := fun i => f (pairProbe (w + 3) false i) && pairFeature (w + 3) false i s
  change (List.range (w + 2)).foldr (fun i tail => Bool.xor (sumTerm i) tail) false =
    Bool.xor (sumTerm 0) (sumTerm finish)
  have onEnds (i : Nat) (mem : i ∈ List.range (w + 2)) :
      sumTerm i = Bool.xor (if i = 0 then sumTerm 0 else false) (if i = finish then sumTerm finish else false) := by
    have bound := List.mem_range.mp mem
    by_cases beginning : i = 0
    · subst i
      simp [finish]
    · by_cases ending : i = finish
      · subst i
        simp [finish]
      · have inside : 0 < i ∧ i + 2 < w + 3 := by dsimp [finish] at ending; omega
        simp only [sumTerm, if_neg beginning, if_neg ending,
          interiorAdjacency_coefficient_zero next degree i inside, Bool.false_and, Bool.false_xor]
  rw [foldXor_agree _ _ _ onEnds, foldXor_pointwise, foldXor_indicator _ List.nodup_range,
    foldXor_indicator _ List.nodup_range, if_pos (List.mem_range.mpr (by omega)),
    if_pos (List.mem_range.mpr (by dsimp [finish]; omega))]

private theorem stepDoubleColumn_top_at_pair (a b : DoubleColumn) :
    (stepDoubleColumn (columnPopulation a + columnPopulation b) a).1 = adjacentSignal a b := by
  have table : ∀ p q r s : Bool,
      (stepDoubleColumn (columnPopulation (p,q) + columnPopulation (r,s)) (p,q)).1 = adjacentSignal (p,q) (r,s) := by
    decide +kernel
  exact table a.1 a.2 b.1 b.2

private theorem pairFeature_leftEnd (w : Nat) (s : DoubleRowState (w + 3)) :
    pairFeature (w + 3) false 0 s = coordAt (twoRowStep (w + 3)) (doubleRowCoordinate (leftEnd w)) 1 s := by
  have fit : 0 + pairDistance false < w + 3 := by simp [pairDistance]
  rw [feature_at false 0 fit]
  let a : Fin (w + 3) := ⟨0, by omega⟩
  let b : Fin (w + 3) := ⟨1, by omega⟩
  have outside : extendColumns (w + 3) s (-1) = collisionZero := by
    unfold extendColumns
    rw [dif_neg (by omega)]
    rfl
  change adjacentSignal (s a) (s b) = (stepDoubleColumn (columnTotal (extendColumns (w + 3) s) 0) (s a)).1
  rw [columnTotal, show (0 : Int) - 1 = -1 by decide, outside, show (0 : Int) + 1 = 1 by decide]
  rw [show extendColumns (w + 3) s 0 = s a from extendColumns_at _ _ a,
    show extendColumns (w + 3) s 1 = s b from extendColumns_at _ _ b]
  simpa only [show columnPopulation collisionZero = 0 from rfl, Nat.zero_add] using
    (stepDoubleColumn_top_at_pair (s a) (s b)).symm

private theorem pairFeature_rightEnd (w : Nat) (s : DoubleRowState (w + 3)) :
    pairFeature (w + 3) false (w + 1) s =
      coordAt (twoRowStep (w + 3)) (doubleRowCoordinate (rightEnd w)) 1 s := by
  have fit : (w + 1) + pairDistance false < w + 3 := by simp only [pairDistance, Bool.false_eq_true, if_false]; omega
  rw [feature_at false (w + 1) fit]
  let a : Fin (w + 3) := ⟨w + 1, by omega⟩
  let b : Fin (w + 3) := ⟨w + 2, by omega⟩
  have outside : extendColumns (w + 3) s ((w : Int) + 3) = collisionZero := by
    unfold extendColumns
    rw [dif_neg (by omega)]
    rfl
  change adjacentSignal (s a) (s b) =
    (stepDoubleColumn (columnTotal (extendColumns (w + 3) s) ((w : Int) + 2)) (s b)).1
  rw [columnTotal, show (w : Int) + 2 - 1 = (w : Int) + 1 by omega,
    show (w : Int) + 2 + 1 = (w : Int) + 3 by omega, outside]
  rw [show extendColumns (w + 3) s ((w : Int) + 1) = s a from by simpa [a] using extendColumns_at _ s a,
    show extendColumns (w + 3) s ((w : Int) + 2) = s b from by simpa [b] using extendColumns_at _ s b]
  change adjacentSignal (s a) (s b) = (stepDoubleColumn (columnPopulation (s a) + columnPopulation (s b)) (s b)).1
  rw [Nat.add_comm, stepDoubleColumn_top_at_pair]
  simp [adjacentSignal, Nat.add_comm]

/-- For width at least three, every degree-two next-board observation is an
    XOR of the two one-generation endpoint observations. -/
theorem nextObservable_degree_two_end_basis (w : Nat) (f : Observation (DoubleRowState (w + 3)))
    (next : TwoRowNextObservable (w + 3) f) (degree : SlotDegree 2 f) :
    ∃ a b : Bool, f = endObservations w a b := by
  refine ⟨f (pairProbe (w + 3) false 0), f (pairProbe (w + 3) false (w + 1)), ?_⟩
  funext s
  rw [future_expand_ends w next degree s, pairFeature_leftEnd, pairFeature_rightEnd]
  unfold endObservations addObservation
  cases f (pairProbe (w + 3) false 0) <;> cases f (pairProbe (w + 3) false (w + 1)) <;> rfl

theorem nextObservable_degree_two_iff (w : Nat) (f : Observation (DoubleRowState (w + 3))) :
    TwoRowNextObservable (w + 3) f ∧ SlotDegree 2 f ↔ ∃ a b : Bool, f = endObservations w a b := by
  constructor
  · rintro ⟨next, degree⟩
    exact nextObservable_degree_two_end_basis w f next degree
  · rintro ⟨a, b, rfl⟩
    refine ⟨doubleRowFuture_nextObservable ?_, endObservations_degree_two w a b⟩
    unfold endObservations
    apply BoolSpan.add
    · cases a
      · exact .zero
      · exact .generator ⟨leftEnd w, 0, rfl⟩
    · cases b
      · exact .zero
      · exact .generator ⟨rightEnd w, 0, rfl⟩

private theorem degree_at_most_two_of_one {w : Nat} {f : Observation (DoubleRowState w)}
    (degree : SlotDegree 1 f) : SlotDegree 2 f := by
  induction degree with
  | zero => exact .zero
  | generator member =>
    obtain ⟨scope, count, depends⟩ := member
    exact .generator ⟨scope, by omega, depends⟩
  | add _ _ left right => exact .add left right

/-- The second-order orbit consists of the initial coordinates and the two
    endpoint coordinates modulo all degree-one observations. -/
theorem twoRow_second_order_exact (w : Nat) (f : Observation (DoubleRowState (w + 3))) :
    DoubleRowOrbit (w + 3) f ∧ SlotDegree 2 f ↔
      ∃ now a b, DoubleRowPresent (w + 3) now ∧ f = addObservation now (endObservations w a b) := by
  constructor
  · rintro ⟨orbit, degree⟩
    obtain ⟨now, future, first, later, eq⟩ := doubleRow_orbit_decomposition orbit
    have separate : addObservation f now = future := by
      rw [eq]
      funext s
      exact (by decide : ∀ a b : Bool, ((a ^^ b) ^^ a) = b) _ _
    have degreeFuture : SlotDegree 2 future :=
      separate ▸ BoolSpan.add degree (degree_at_most_two_of_one (doubleRowPresent_slotDegree first))
    obtain ⟨a, b, same⟩ := nextObservable_degree_two_end_basis w future
      (doubleRowFuture_nextObservable later) degreeFuture
    exact ⟨now, a, b, first, eq.trans (congrArg (addObservation now) same)⟩
  · rintro ⟨now, a, b, first, rfl⟩
    exact ⟨.add ((doubleRow_first_order_exact _ _).mpr first).1 (endObservations_orbit w a b),
      .add (degree_at_most_two_of_one (doubleRowPresent_slotDegree first)) (endObservations_degree_two w a b)⟩

private theorem endObservations_add (w : Nat) (a b c d : Bool) :
    addObservation (endObservations w a b) (endObservations w c d) =
      endObservations w (Bool.xor a c) (Bool.xor b d) := by
  funext s
  let left := coordAt (twoRowStep (w + 3)) (doubleRowCoordinate (leftEnd w)) 1 s
  let right := coordAt (twoRowStep (w + 3)) (doubleRowCoordinate (rightEnd w)) 1 s
  have applied (l r : Bool) :
      endObservations w l r s = Bool.xor (if l then left else false) (if r then right else false) := by
    cases l <;> cases r <;> rfl
  simp only [addObservation, applied]
  exact (by decide : ∀ a b c d l r : Bool,
    (((if a then l else false) ^^ (if b then r else false)) ^^
      ((if c then l else false) ^^ (if d then r else false))) =
    ((if a ^^ c then l else false) ^^ (if b ^^ d then r else false))) a b c d left right

theorem endObservations_eq_mod_one (w : Nat) (a b c d : Bool) :
    SlotDegree 1 (addObservation (endObservations w a b) (endObservations w c d)) ↔ a = c ∧ b = d := by
  rw [endObservations_add]
  constructor
  · intro low
    have cleared : Bool.xor a c = false ∧ Bool.xor b d = false := by
      cases first : Bool.xor a c <;> cases last : Bool.xor b d
      · exact ⟨rfl, rfl⟩
      · exact (endObservations_independent_mod_one w _ _ (Or.inr last) low).elim
      · exact (endObservations_independent_mod_one w _ _ (Or.inl first) low).elim
      · exact (endObservations_independent_mod_one w _ _ (Or.inl first) low).elim
    exact ⟨(by decide : ∀ p q : Bool, (p ^^ q) = false → p = q) _ _ cleared.1,
      (by decide : ∀ p q : Bool, (p ^^ q) = false → p = q) _ _ cleared.2⟩
  · rintro ⟨rfl, rfl⟩
    rw [Bool.xor_self, Bool.xor_self]
    exact .zero

theorem twoRow_second_order_quotient_representatives (w : Nat)
    (f : Observation (DoubleRowState (w + 3))) (orbit : DoubleRowOrbit (w + 3) f) (degree : SlotDegree 2 f) :
    ∃ (a b : Bool), SlotDegree 1 (addObservation f (endObservations w a b)) ∧
      ∀ c d : Bool, SlotDegree 1 (addObservation f (endObservations w c d)) → a = c ∧ b = d := by
  obtain ⟨now, a, b, present, eq⟩ := (twoRow_second_order_exact w f).mp ⟨orbit, degree⟩
  have cancels : addObservation f (endObservations w a b) = now := by
    rw [eq]
    funext s
    exact (by decide : ∀ x y : Bool, ((x ^^ y) ^^ y) = x) _ _
  have low : SlotDegree 1 (addObservation f (endObservations w a b)) := by
    rw [cancels]
    exact doubleRowPresent_slotDegree present
  refine ⟨a, b, low, fun c d other => (endObservations_eq_mod_one w a b c d).mp ?_⟩
  have together :
      addObservation (addObservation f (endObservations w a b)) (addObservation f (endObservations w c d)) =
        addObservation (endObservations w a b) (endObservations w c d) := by
    funext s
    exact (by decide : ∀ x y z : Bool, ((x ^^ y) ^^ (x ^^ z)) = (y ^^ z)) _ _ _
  rw [← together]
  exact .add low other

end CVLab

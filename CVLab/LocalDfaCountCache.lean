import CVLab.LocalDfaCode

namespace CVLab.LocalDfaCode
namespace Machine

variable {states alphabet : Nat}

structure CountCache (machine : Machine states alphabet) (limit : Nat) where
  rows : Vector (Vector Nat states) (limit+1)
  exactRow : ∀ i : Fin (limit+1), rows.get i = machine.countRow i.val

def prepareCounts (machine : Machine states alphabet) : (limit : Nat) → CountCache machine limit
  | 0 => ⟨#v[machine.countRow 0],fun i => by have e : i = 0 := Fin.ext (by have := i.isLt; omega); subst i; rfl⟩
  | n+1 =>
    let prior := prepareCounts machine n
    let prev := prior.rows[n]
    let next := Vector.ofFn fun s => WeightedChoiceCode.total alphabet fun a => prev[(machine.next s a).val]
    ⟨prior.rows.push next,fun i => by
      by_cases atEnd : i.val = n+1
      · change (prior.rows.push next)[i.val] = machine.countRow i.val
        have exactPrev : prev = machine.countRow n := prior.exactRow ⟨n,by omega⟩
        simp only [atEnd,Vector.getElem_push_eq,next,exactPrev,Machine.countRow]
      · have bound : i.val < n+1 := by have := i.isLt; omega
        change (prior.rows.push next)[i.val] = machine.countRow i.val
        rw [Vector.getElem_push_lt bound]
        exact prior.exactRow ⟨i.val,bound⟩⟩

namespace CountCache

def get {machine : Machine states alphabet} {limit : Nat} (cache : CountCache machine limit)
    (height : Fin (limit+1)) (state : Fin states) : Nat := (cache.rows.get height).get state

theorem get_exact {machine : Machine states alphabet} {limit : Nat} (cache : CountCache machine limit)
    (height : Fin (limit+1)) (state : Fin states) : cache.get height state = machine.count height.val state := by
  unfold get
  rw [cache.exactRow height]
  rfl


private def weights {machine : Machine states alphabet} {limit : Nat} (cache : CountCache machine limit)
    (height : Fin (limit+1)) (state : Fin states) : Fin alphabet → Nat :=
  fun tag => cache.get height (machine.next state tag)

private theorem weights_exact {machine : Machine states alphabet} {limit : Nat} (cache : CountCache machine limit)
    (height : Fin (limit+1)) (state : Fin states) :
    cache.weights height state = fun tag => machine.count height.val (machine.next state tag) :=
  funext fun tag => cache.get_exact height (machine.next state tag)

private def encodeWithWeights {weight reference : Fin alphabet → Nat} (same : weight = reference)
    (tag : Fin alphabet) (index : Fin (reference tag)) : Fin (WeightedChoiceCode.total alphabet reference) :=
  Fin.cast (congrArg (WeightedChoiceCode.total alphabet) same)
    (WeightedChoiceCode.encode weight tag (Fin.cast (congrFun same tag).symm index))

private theorem encodeWithWeights_exact {weight reference : Fin alphabet → Nat} (same : weight = reference)
    (tag : Fin alphabet) (index : Fin (reference tag)) :
    encodeWithWeights same tag index = WeightedChoiceCode.encode reference tag index := by
  cases same
  rfl

def encode {machine : Machine states alphabet} {limit : Nat} (cache : CountCache machine limit) :
    (height : Nat) → height ≤ limit → (state : Fin states) →
    Accepted machine height state → Fin (machine.count height state)
  | 0, _, state, word => machine.encode 0 state word
  | height+1, enough, state, word =>
    let h : Fin (limit+1) := ⟨height,by omega⟩
    let tag := word.val 0
    let tail : Accepted machine height (machine.next state tag) :=
      ⟨fun j => word.val j.succ,word.property⟩
    let code := encode cache height (by omega) (machine.next state tag) tail
    Fin.cast (machine.count_succ height state).symm
      (encodeWithWeights (cache.weights_exact h state) tag code)

theorem encode_exact {machine : Machine states alphabet} {limit : Nat} (cache : CountCache machine limit)
    (height : Nat) (enough : height ≤ limit) (state : Fin states)
    (word : Accepted machine height state) : cache.encode height enough state word = machine.encode height state word := by
  induction height generalizing state with
  | zero => rfl
  | succ height before =>
    rw [encode,encodeWithWeights_exact,before]
    rfl


private def decodeWithWeights {weight reference : Fin alphabet → Nat} (same : weight = reference)
    (i : Fin (WeightedChoiceCode.total alphabet reference)) : (tag : Fin alphabet) × Fin (reference tag) :=
  let shifted : Fin (WeightedChoiceCode.total alphabet weight) :=
    ⟨i.val,(congrArg (WeightedChoiceCode.total alphabet) same).symm ▸ i.isLt⟩
  let selected := WeightedChoiceCode.decode weight shifted
  ⟨selected.1,⟨selected.2.val,congrFun same selected.1 ▸ selected.2.isLt⟩⟩

private theorem decodeWithWeights_exact {weight reference : Fin alphabet → Nat} (same : weight = reference)
    (i : Fin (WeightedChoiceCode.total alphabet reference)) :
    decodeWithWeights same i = WeightedChoiceCode.decode reference i := by
  cases same
  unfold decodeWithWeights
  let shifted : Fin (WeightedChoiceCode.total alphabet weight) := ⟨i.val,i.isLt⟩
  change (let selected := WeightedChoiceCode.decode weight shifted
          (⟨selected.1,⟨selected.2.val,selected.2.isLt⟩⟩ : (tag : Fin alphabet) × Fin (weight tag))) = _
  have sameInput : shifted = i := Fin.ext rfl
  rw [sameInput]

/-- Emit the symbols as they are decoded, in one pass over the prepared counts. -/
def decodeList {machine : Machine states alphabet} {limit : Nat} (cache : CountCache machine limit) :
    (height : Nat) → height ≤ limit → (state : Fin states) →
    Fin (machine.count height state) → List (Fin alphabet)
  | 0, _, _, _ => []
  | height+1, enough, state, code =>
    let h : Fin (limit+1) := ⟨height,by omega⟩
    let branch := decodeWithWeights (cache.weights_exact h state) (Fin.cast (machine.count_succ height state) code)
    branch.1 :: decodeList cache height (by omega) (machine.next state branch.1) branch.2

theorem decodeList_exact {machine : Machine states alphabet} {limit : Nat} (cache : CountCache machine limit)
    (height : Nat) (enough : height ≤ limit) (state : Fin states)
    (code : Fin (machine.count height state)) :
    cache.decodeList height enough state code = List.ofFn (machine.decode height state code).val := by
  induction height generalizing state with
  | zero => rfl
  | succ height before =>
    simp only [decodeList,Machine.decode,List.ofFn_succ,Fin.cases_zero,Fin.cases_succ,decodeWithWeights_exact]
    congr 1
    rw [before]
    have weights := cache.weights_exact (⟨height,by omega⟩ : Fin (limit+1)) state
    let reference := fun tag => machine.count height (machine.next state tag)
    let key : Fin (WeightedChoiceCode.total alphabet reference) := Fin.cast (machine.count_succ height state) code
    let branch := decodeWithWeights weights key
    change List.ofFn (machine.decode height (machine.next state branch.1) branch.2).val = _
    have exactBranch : branch = WeightedChoiceCode.decode reference key := decodeWithWeights_exact weights key
    rw [exactBranch]

end CountCache
end Machine
end CVLab.LocalDfaCode

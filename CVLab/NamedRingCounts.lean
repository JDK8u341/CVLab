import CVLab.NamedBoundaryChain

namespace CVLab.NamedBoundaryChain.Ring

open NamedTreeCounts (Counted)

/-- Names are numbered by their positions around a nonempty ring. -/
def next (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val+1 < n+1 then ⟨i.val+1,h⟩ else 0

/-- The second occurrence of the anchor is mapped back to its original name. -/
private def nameAt (i : Fin (n+1+1)) : Fin (n+1) :=
  if h : i.val < n+1 then ⟨i.val,h⟩ else 0

@[simp] private theorem nameAt_start : nameAt (0 : Fin (n+1+1)) = 0 := by simp [nameAt]

@[simp] private theorem nameAt_last : nameAt (Fin.last (n+1)) = 0 := by simp [nameAt]

@[simp] private theorem nameAt_left (i : Fin (n+1)) : nameAt i.castSucc = i := by
  simp [nameAt,i.isLt]

@[simp] private theorem nameAt_right (i : Fin (n+1)) : nameAt i.succ = next i := rfl

structure Assignment (factor : Fin (n+1) → LocalWeight d) where
  states : Fin (n+1) → Fin d
  marks : Fin (n+1) → Nat
  allowed : ∀ i, marks i < factor i (states i) (states (next i))

theorem Assignment.extensional {factor : Fin (n+1) → LocalWeight d} (a b : Assignment factor)
    (states : a.states = b.states) (marks : a.marks = b.marks) : a = b := by
  cases a
  cases b
  cases states
  cases marks
  rfl

private theorem steps (factor : Fin (n+1) → LocalWeight d) : (List.ofFn factor).length = n+1 :=
  List.length_ofFn

private def fromWord {factor : Fin (n+1) → LocalWeight d}
    (w : (s : Fin d) × Word (List.ofFn factor) s s) : Assignment factor where
  states := fun i => w.2.states (Fin.cast (congrArg Nat.succ (steps factor)).symm i.castSucc)
  marks := fun i => w.2.marks (Fin.cast (steps factor).symm i)
  allowed := fun i => by
    let k := Fin.cast (steps factor).symm i
    have allowed := w.2.allowed k
    rw [List.getElem_ofFn] at allowed
    have edge : Fin.cast (steps factor) k = i := Fin.ext rfl
    have atLeft : k.castSucc = Fin.cast (congrArg Nat.succ (steps factor)).symm i.castSucc := Fin.ext rfl
    change w.2.marks k < factor (Fin.cast (steps factor) k) (w.2.states k.castSucc) (w.2.states k.succ) at allowed
    rw [edge,atLeft] at allowed
    have atRight : w.2.states k.succ =
        w.2.states (Fin.cast (congrArg Nat.succ (steps factor)).symm (next i).castSucc) := by
      by_cases fits : i.val+1 < n+1
      · unfold next
        rw [dif_pos fits]
        rfl
      · have last : k.succ = Fin.last (List.ofFn factor).length := Fin.ext (by
          change i.val+1 = (List.ofFn factor).length
          rw [steps]; have := i.isLt; omega)
        have first : Fin.cast (congrArg Nat.succ (steps factor)).symm (next i).castSucc = 0 := by
          rw [next,dif_neg fits]
          rfl
        rw [last,first,w.2.atStart,w.2.atEnd]
    rw [atRight] at allowed
    exact allowed

private def toWord {factor : Fin (n+1) → LocalWeight d} (a : Assignment factor) :
    (s : Fin d) × Word (List.ofFn factor) s s :=
  ⟨a.states 0,
    { states := fun i => a.states (nameAt (Fin.cast (congrArg Nat.succ (steps factor)) i))
      marks := fun i => a.marks (Fin.cast (steps factor) i)
      atStart := by simp
      atEnd := by
        have shift : Fin.cast (congrArg Nat.succ (steps factor)) (Fin.last (List.ofFn factor).length) =
            Fin.last (n+1) := Fin.ext (steps factor)
        rw [shift,nameAt_last]
      allowed := fun i => by
        rw [List.getElem_ofFn]
        let j := Fin.cast (steps factor) i
        have left : Fin.cast (congrArg Nat.succ (steps factor)) i.castSucc = j.castSucc := Fin.ext rfl
        have right : Fin.cast (congrArg Nat.succ (steps factor)) i.succ = j.succ := Fin.ext rfl
        rw [left,right,nameAt_left,nameAt_right]
        exact a.allowed j }⟩

private theorem fromWord_toWord {factor : Fin (n+1) → LocalWeight d} (a : Assignment factor) :
    fromWord (toWord a) = a := by
  apply Assignment.extensional
  · funext i
    simp [fromWord,toWord]
  · funext i
    rfl

private theorem toWord_fromWord {factor : Fin (n+1) → LocalWeight d}
    (w : (s : Fin d) × Word (List.ofFn factor) s s) : toWord (fromWord w) = w := by
  suffices ∀ (s : Fin d) (word : Word (List.ofFn factor) s s),
      ∀ h : (toWord (fromWord ⟨s,word⟩)).1 = s,
        (toWord (fromWord ⟨s,word⟩)).2 = (h.symm ▸ word) by
    rcases w with ⟨s,word⟩
    have h : (toWord (fromWord ⟨s,word⟩)).1 = s := word.atStart
    have castH {x y : Fin d} (e : x = y) (z : Word (List.ofFn factor) x x) :
        HEq (e ▸ z : Word (List.ofFn factor) y y) z := by cases e; rfl
    exact Sigma.ext h (heq_of_eq (this s word h) |>.trans (castH h.symm word))
  intro s word h
  apply Word.extensional
  · funext i
    have stateCast {s' : Fin d} (e : s = s') :
        (e ▸ word : Word (List.ofFn factor) s' s').states i = word.states i := by cases e; rfl
    rw [stateCast]
    let j := Fin.cast (congrArg Nat.succ (steps factor)) i
    change word.states (Fin.cast (congrArg Nat.succ (steps factor)).symm (nameAt j).castSucc) = word.states i
    by_cases before : j.val < n+1
    · congr 1
      apply Fin.ext
      change i.val < n+1 at before
      simp [nameAt,before,j]
    · have last : i = Fin.last (List.ofFn factor).length := Fin.ext (by
        change i.val = (List.ofFn factor).length
        have b := j.isLt
        change ¬ i.val < n+1 at before
        change i.val < n+1+1 at b
        have len := steps factor
        omega)
      rw [last,word.atEnd]
      simp [nameAt,before,word.atStart]
  · funext i
    have markCast {s' : Fin d} (e : s = s') :
        (e ▸ word : Word (List.ofFn factor) s' s').marks i = word.marks i := by cases e; rfl
    rw [markCast]
    rfl

/-- Every ring label has one state per actual name and one choice per edge. -/
def catalog (factor : Fin (n+1) → LocalWeight d) : Counted (Assignment factor) :=
  (ringCatalog (List.ofFn factor)).transport fromWord toWord toWord_fromWord fromWord_toWord

theorem catalog_homogeneous_count (w : LocalWeight d) (n : Nat) :
    (catalog (fun _ : Fin (n+1) => w)).count = ((Table.tabulate w).fastPow (n+1)).trace := by
  change capacity (List.ofFn (fun _ : Fin (n+1) => w)) = _
  have constant : List.ofFn (fun _ : Fin (n+1) => w) = List.replicate (n+1) w := by
    apply List.ext_getElem
    · simp
    · intro i h g
      rw [List.getElem_ofFn,List.getElem_replicate]
  rw [constant,repeated_capacity]

open NamedTreeCounts (acceptCount localCode)

abbrev Test (factor : Fin (n+1) → LocalWeight d) :=
  (i : Fin (n+1)) → (s t : Fin d) → Fin (factor i s t) → Bool

def Assignment.accepts {factor : Fin (n+1) → LocalWeight d} (a : Assignment factor) (test : Test factor) : Prop :=
  ∀ i, test i (a.states i) (a.states (next i)) ⟨a.marks i,a.allowed i⟩ = true

private def retained {factor : Fin (n+1) → LocalWeight d} (test : Test factor) : Fin (n+1) → LocalWeight d :=
  fun i s t => acceptCount (test i s t)

private def expandTicket {factor : Fin (n+1) → LocalWeight d} (test : Test factor)
    (a : Assignment (retained test)) (i : Fin (n+1)) :
    {j : Fin (factor i (a.states i) (a.states (next i))) // test i (a.states i) (a.states (next i)) j = true} :=
  (localCode (test i (a.states i) (a.states (next i)))).unrank ⟨a.marks i,a.allowed i⟩

private def expand {factor : Fin (n+1) → LocalWeight d} (test : Test factor) (a : Assignment (retained test)) :
    {a : Assignment factor // a.accepts test} :=
  ⟨⟨a.states,fun i => (expandTicket test a i).val.val,fun i => (expandTicket test a i).val.isLt⟩,
    fun i => (expandTicket test a i).property⟩

private def contractTicket {factor : Fin (n+1) → LocalWeight d} (test : Test factor)
    (a : {a : Assignment factor // a.accepts test}) (i : Fin (n+1)) :
    Fin (retained test i (a.val.states i) (a.val.states (next i))) :=
  (localCode (test i (a.val.states i) (a.val.states (next i)))).rank ⟨⟨a.val.marks i,a.val.allowed i⟩,a.property i⟩

private def contract {factor : Fin (n+1) → LocalWeight d} (test : Test factor)
    (a : {a : Assignment factor // a.accepts test}) : Assignment (retained test) :=
  ⟨a.val.states,fun i => (contractTicket test a i).val,fun i => (contractTicket test a i).isLt⟩

private theorem contract_expand {factor : Fin (n+1) → LocalWeight d} (test : Test factor)
    (a : Assignment (retained test)) : contract test (expand test a) = a := by
  refine Assignment.extensional (contract test (expand test a)) a rfl ?_
  funext i
  exact congrArg Fin.val ((localCode (test i (a.states i) (a.states (next i)))).right_inv ⟨a.marks i,a.allowed i⟩)

private theorem expand_contract {factor : Fin (n+1) → LocalWeight d} (test : Test factor)
    (a : {a : Assignment factor // a.accepts test}) : expand test (contract test a) = a := by
  apply Subtype.ext
  refine Assignment.extensional (expand test (contract test a)).val a.val rfl ?_
  funext i
  exact congrArg (fun j => j.val.val)
    ((localCode (test i (a.val.states i) (a.val.states (next i)))).left_inv
      ⟨⟨a.val.marks i,a.val.allowed i⟩,a.property i⟩)

/-- Local weights count only the allowed choices, and each decoded ticket has its original identity. -/
def restrictedCatalog {factor : Fin (n+1) → LocalWeight d} (test : Test factor) :
    Counted {a : Assignment factor // a.accepts test} :=
  (catalog (retained test)).transport (expand test) (contract test) (contract_expand test) (expand_contract test)

end CVLab.NamedBoundaryChain.Ring

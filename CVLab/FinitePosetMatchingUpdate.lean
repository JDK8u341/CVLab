import CVLab.FinitePosetMatching

namespace CVLab.BipartiteAugmentation

variable {n : Nat} {old new : Graph n}

private theorem get_set {α : Type} (v : Vector α n) (r i : Fin n) (x : α) :
    (v.set r x).get i = if i = r then x else v.get i := by
  by_cases same : i = r
  · subst i
    simp [Vector.get]
  · have diff : r.val ≠ i.val := fun eq => same (Fin.ext eq.symm)
    simp [Vector.get,Vector.getElem_set,diff,same]

/-- Delete both copies of a vertex, reconnecting the predecessor and successor of its matching path. -/
private def splicedOwners (m : Matching old) (d : Fin n) : Vector (Option (Fin n)) n :=
  (match m.next d with
    | none => m.owners
    | some r => m.owners.set r (m.owner d)).set d none

private theorem spliced_get (m : Matching old) (d r : Fin n) :
    (splicedOwners m d).get r = if r = d then none else
      if m.owner r = some d then m.owner d else m.owner r := by
  unfold splicedOwners
  rw [get_set]
  by_cases same : r = d
  · simp [same]
  · simp only [same, if_false]
    cases hit : m.next d with
    | none =>
      have no : m.owner r ≠ some d := fun edge => by
        have := (m.next_some d r).mpr edge
        rw [hit] at this
        contradiction
      simp [no]
    | some t =>
      rw [get_set]
      have owner := (m.next_some d t).mp hit
      by_cases eq : r = t
      · subst r
        simp [owner]
      · have notOwner : m.owner r ≠ some d := fun edge => eq (m.unique edge owner)
        simp [eq,notOwner]

private theorem not_self (s : StrictOrder old) (m : Matching old) (d : Fin n) :
    m.owner d ≠ some d := by
  intro hit
  have facts := m.sound d d hit
  exact Bool.noConfusion ((s.irrefl d facts.1).symm.trans facts.2.2)

/-- The new graph removes at most the specified vertex and retains the old order on survivors. -/
structure VertexUpdate (old new : Graph n) (deleted : Fin n) : Prop where
  survives : ∀ i, i ∈ new.vertices ↔ i ∈ old.vertices ∧ i ≠ deleted
  keeps : ∀ {a b}, a ∈ new.vertices → b ∈ new.vertices → old.edge a b = true → new.edge a b = true

def Matching.splice (m : Matching old) (strict : StrictOrder old) (d : Fin n)
    (edit : VertexUpdate old new d) : Matching new := by
  refine ⟨splicedOwners m d, ?_, ?_⟩
  · intro r l hit
    rw [spliced_get] at hit
    by_cases rd : r = d
    · simp [rd] at hit
    rw [if_neg rd] at hit
    by_cases jumped : m.owner r = some d
    · rw [if_pos jumped] at hit
      have rInfo := m.sound r d jumped
      have lInfo := m.sound d l hit
      have ld : l ≠ d := fun eq => not_self strict m d (eq ▸ hit)
      have rNew := (edit.survives r).mpr ⟨rInfo.1,rd⟩
      have lNew := (edit.survives l).mpr ⟨lInfo.2.1,ld⟩
      exact ⟨rNew,lNew,edit.keeps lNew rNew (strict.trans lInfo.2.2 rInfo.2.2)⟩
    · rw [if_neg jumped] at hit
      have ld : l ≠ d := fun eq => jumped (eq ▸ hit)
      have info := m.sound r l hit
      have rNew := (edit.survives r).mpr ⟨info.1,rd⟩
      have lNew := (edit.survives l).mpr ⟨info.2.1,ld⟩
      exact ⟨rNew,lNew,edit.keeps lNew rNew info.2.2⟩
  · intro r t l first second
    rw [spliced_get] at first second
    by_cases rd : r = d
    · simp [rd] at first
    by_cases td : t = d
    · simp [td] at second
    rw [if_neg rd] at first
    rw [if_neg td] at second
    by_cases one : m.owner r = some d <;> by_cases two : m.owner t = some d
    · exact m.unique one two
    · rw [if_pos one] at first
      rw [if_neg two] at second
      exact (td (m.unique second first)).elim
    · rw [if_neg one] at first
      rw [if_pos two] at second
      exact (rd (m.unique first second)).elim
    · rw [if_neg one] at first
      rw [if_neg two] at second
      exact m.unique first second

theorem Matching.splice_owner (m : Matching old) (strict : StrictOrder old) (d : Fin n)
    (edit : VertexUpdate old new d) (r : Fin n) :
    (m.splice strict d edit).owner r = if r = d then none else
      if m.owner r = some d then m.owner d else m.owner r :=
  spliced_get m d r

private def lostSlot (m : Matching old) (d : Fin n) : Option (Fin n) :=
  if (m.owner d).isSome then some d else m.next d

private theorem occupied_after (m : Matching old) (strict : StrictOrder old) (d r : Fin n)
    (edit : VertexUpdate old new d) :
    ((m.splice strict d edit).owner r).isSome = true ↔
      (m.owner r).isSome = true ∧ some r ≠ lostSlot m d := by
  rw [Matching.splice_owner]
  unfold lostSlot
  cases owns : m.owner d with
  | none =>
    simp only [owns,Option.isSome_none,Bool.false_eq_true,if_false,m.next_some]
    by_cases rd : r = d
    · subst r
      simp [owns]
    · by_cases jump : m.owner r = some d
      · rw [if_neg rd,if_pos jump]
        have found := (m.next_some d r).mpr jump
        simp [found]
      · rw [if_neg rd,if_neg jump]
        have absent : some r ≠ m.next d := fun found => jump ((m.next_some d r).mp found.symm)
        simp [absent]
  | some pred =>
    by_cases rd : r = d
    · simp [rd,owns]
    · by_cases jump : m.owner r = some d <;> simp [rd,jump,owns]

private theorem lost_occupied (m : Matching old) (d : Fin n) {r : Fin n} (lost : lostSlot m d = some r) :
    r ∈ old.vertices ∧ (m.owner r).isSome = true := by
  unfold lostSlot at lost
  cases incoming : m.owner d with
  | none =>
    simp only [incoming,Option.isSome_none,Bool.false_eq_true,if_false] at lost
    have matchEdge := (m.next_some d r).mp lost
    exact ⟨(m.sound r d matchEdge).1,by simp [matchEdge]⟩
  | some p =>
    simp only [incoming,Option.isSome_some,if_true,Option.some.injEq] at lost
    subst r
    exact ⟨(m.sound d p incoming).1,by simp [incoming]⟩

/-- The splice loses one edge exactly when the deleted vertex was incident to a matching edge. -/
theorem Matching.splice_count (m : Matching old) (strict : StrictOrder old) (d : Fin n)
    (edit : VertexUpdate old new d) :
    (m.splice strict d edit).used + (lostSlot m d).isSome.toNat = m.used := by
  let before := old.vertices.filter fun r => (m.owner r).isSome
  let after := new.vertices.filter fun r => ((m.splice strict d edit).owner r).isSome
  have membership (i : Fin n) : i ∈ after ↔ i ∈ before ∧ some i ≠ lostSlot m d := by
    simp only [after,before,List.mem_filter,edit.survives,occupied_after]
    constructor
    · exact fun ⟨⟨listed,_⟩,present,notLost⟩ => ⟨⟨listed,present⟩,notLost⟩
    · rintro ⟨⟨listed,present⟩,notLost⟩
      have differs : i ≠ d := by
        intro same
        subst i
        have lost : lostSlot m d = some d := by simp [lostSlot,present]
        exact notLost lost.symm
      exact ⟨⟨listed,differs⟩,present,notLost⟩
  change after.length + (lostSlot m d).isSome.toNat = before.length
  cases lost : lostSlot m d with
  | none =>
    have size := lengths_equal (a := after) (b := before) (new.distinct.filter _) (old.distinct.filter _) (by
      intro i
      simp [membership,lost])
    simpa [lost] using size
  | some r =>
    have lostBefore : r ∈ before := List.mem_filter.mpr (lost_occupied m d lost)
    have lostAfter : r ∉ after := by simp [membership,lost]
    have size := lengths_equal (List.nodup_cons.mpr ⟨lostAfter,new.distinct.filter _⟩) (old.distinct.filter _) (by
      intro i
      simp only [List.mem_cons,membership,lost,Option.some.injEq]
      constructor
      · rintro (rfl | ⟨used,_⟩)
        · exact lostBefore
        · exact used
      · intro before
        by_cases same : i = r
        · exact .inl same
        · exact .inr ⟨before,fun eq => same (Option.some.inj eq)⟩)
    simpa [lost] using size

theorem Matching.splice_loses_at_most_one (m : Matching old) (strict : StrictOrder old) (d : Fin n)
    (edit : VertexUpdate old new d) :
    (m.splice strict d edit).used ≤ m.used ∧ m.used ≤ (m.splice strict d edit).used+1 := by
  have count := m.splice_count strict d edit
  cases seen : lostSlot m d <;> simp [seen] at count <;> omega

end CVLab.BipartiteAugmentation

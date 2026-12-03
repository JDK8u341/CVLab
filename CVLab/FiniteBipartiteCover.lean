import CVLab.FiniteBipartiteAugmentation

namespace CVLab.BipartiteAugmentation

variable {n : Nat} {g : Graph n}

theorem length_partition (items : List α) (test : α → Bool) :
    (items.filter test).length + (items.filter fun i => !test i).length = items.length := by
  induction items with
  | nil => rfl
  | cons i tail ih =>
    cases hit : test i <;> simp [hit] <;> omega

private theorem length_present (items : List α) (f : α → Option β) :
    (items.filterMap f).length = (items.filter fun i => (f i).isSome).length := by
  induction items with
  | nil => rfl
  | cons i tail ih =>
    cases hit : f i <;> simp [hit,ih]

def Matching.next (m : Matching g) (l : Fin n) : Option (Fin n) :=
  g.vertices.find? (fun r => m.owner r == some l)

theorem Matching.next_some (m : Matching g) (l r : Fin n) :
    m.next l = some r ↔ m.owner r = some l := by
  constructor
  · intro found
    exact beq_iff_eq.mp (List.find?_some (p := fun i => m.owner i == some l) found)
  · intro matched
    cases hit : m.next l with
    | none =>
      have none := List.find?_eq_none.mp hit r (m.sound r l matched).1
      exact (none (beq_iff_eq.mpr matched)).elim
    | some b =>
      have owns : m.owner b = some l := beq_iff_eq.mp (List.find?_some (p := fun i => m.owner i == some l) hit)
      exact congrArg some (m.unique owns matched)

theorem Matching.exists_owner_iff (m : Matching g) (l : Fin n) :
    (∃ r ∈ g.vertices, m.owner r = some l) ↔ m.leftFree l = false := by
  unfold Matching.leftFree
  simp [List.any_eq_true,beq_iff_eq]

private theorem owners_nodup {m : Matching g} (rights : List (Fin n)) (unique : rights.Nodup) :
    (rights.filterMap m.owner).Nodup := by
  apply List.pairwise_filterMap.mpr
  exact unique.imp fun {r t} diff a ownsR b ownsT eq => by
    subst b
    exact diff (m.unique (Option.mem_def.mp ownsR) (Option.mem_def.mp ownsT))

theorem lengths_equal {a b : List (Fin n)} (na : a.Nodup) (nb : b.Nodup)
    (same : ∀ i, i ∈ a ↔ i ∈ b) : a.length = b.length :=
  Nat.le_antisymm (nodup_length_of_subset _ _ na (fun i => (same i).mp))
    (nodup_length_of_subset _ _ nb (fun i => (same i).mpr))

theorem Matching.count_left (m : Matching g) :
    (g.vertices.filter fun i => !m.leftFree i).length = m.used := by
  rw [Matching.used,← length_present]
  apply lengths_equal (g.distinct.filter _) (owners_nodup _ g.distinct)
  intro i
  simp only [List.mem_filter,Bool.not_eq_true',List.mem_filterMap,← m.exists_owner_iff]
  exact ⟨fun ⟨_,existsOwner⟩ => existsOwner,fun ⟨r,inGraph,matched⟩ =>
    ⟨(m.sound r i matched).2.1,r,inGraph,matched⟩⟩

def Saturated.right (m : Matching g) (s : Saturated m) : List (Fin n) :=
  g.vertices.filter fun r => s.seen.any fun l => g.edge l r

theorem Saturated.mem_right (m : Matching g) (s : Saturated m) (r : Fin n) :
    r ∈ s.right m ↔ r ∈ g.vertices ∧ ∃ l ∈ s.seen, g.edge l r = true := by
  simp [right,List.any_eq_true]

theorem Saturated.right_matched (m : Matching g) (s : Saturated m) {r : Fin n} (h : r ∈ s.right m) :
    ∃ l ∈ s.seen, m.owner r = some l := by
  obtain ⟨rIn,l,mark,edge⟩ := (s.mem_right m r).mp h
  exact s.follows l mark r rIn edge

theorem Saturated.right_owner (m : Matching g) (s : Saturated m) {r l : Fin n} (matched : m.owner r = some l) :
    r ∈ s.right m ↔ l ∈ s.seen := by
  constructor
  · intro reached
    obtain ⟨a,member,eq⟩ := s.right_matched m reached
    exact (Option.some.inj (eq.symm.trans matched)) ▸ member
  · intro reached
    have edge := m.sound r l matched
    exact (s.mem_right m r).mpr ⟨edge.1,l,reached,edge.2.2⟩

theorem Saturated.count_reached (m : Matching g) (s : Saturated m) :
    (s.seen.filter fun l => !m.leftFree l).length = (s.right m).length := by
  have rightDistinct := g.distinct.filter (fun r => s.seen.any fun l => g.edge l r)
  have same : (s.seen.filter fun l => !m.leftFree l).length = ((s.right m).filterMap m.owner).length := by
    apply lengths_equal (s.distinct.filter _) (owners_nodup _ rightDistinct)
    intro i
    simp only [List.mem_filter,Bool.not_eq_true',List.mem_filterMap,← m.exists_owner_iff]
    exact ⟨fun ⟨reached,r,_,matched⟩ => ⟨r,List.mem_filter.mp ((s.right_owner m matched).mpr reached),matched⟩,
      fun ⟨r,reached,matched⟩ => ⟨(s.right_owner m matched).mp (List.mem_filter.mpr reached),r,(m.sound r i matched).1,matched⟩⟩
  rw [same,length_present,List.filter_eq_self.mpr]
  intro r member
  obtain ⟨a,_,matched⟩ := s.right_matched m member
  simp [matched]

theorem Saturated.count_free (m : Matching g) (s : Saturated m) :
    (s.seen.filter m.leftFree).length = (g.vertices.filter m.leftFree).length :=
  lengths_equal (s.distinct.filter _) (g.distinct.filter _) (by
    intro i
    simp only [List.mem_filter]
    exact ⟨fun ⟨known,free⟩ => ⟨s.inside i known,free⟩,fun ⟨inGraph,free⟩ => ⟨s.roots i inGraph free,free⟩⟩)

theorem Saturated.left_right_count (m : Matching g) (s : Saturated m) :
    s.seen.length = (s.right m).length + (g.vertices.length-m.used) := by
  have sides := length_partition s.seen m.leftFree
  have all := length_partition g.vertices m.leftFree
  rw [s.count_free m,s.count_reached m] at sides
  rw [m.count_left] at all
  omega

theorem Saturated.left_right_cover (m : Matching g) (s : Saturated m) {l r : Fin n}
    (rIn : r ∈ g.vertices) (edge : g.edge l r = true) :
    l ∉ s.seen ∨ r ∈ s.right m := by
  by_cases h : l ∈ s.seen
  · exact .inr ((s.mem_right m r).mpr ⟨rIn,l,h,edge⟩)
  · exact .inl h

/-- An alternating-closed matching has maximum cardinality. -/
theorem Saturated.isMaximum (m : Matching g) (s : Saturated m) (other : Matching g) :
    other.used ≤ m.used := by
  let paired := g.vertices.filter fun i => (other.owner i).isSome
  let marked := paired.filter fun i => (s.right m).contains i
  let unmarked := paired.filter fun i => !(s.right m).contains i
  have partition : marked.length+unmarked.length = paired.length :=
    length_partition paired fun i => (s.right m).contains i
  have a : marked.length ≤ (s.right m).length :=
    nodup_length_of_subset _ _ ((g.distinct.filter _).filter _) (fun i mem =>
      List.contains_iff_mem.mp (List.mem_filter.mp mem).2)
  have b : unmarked.length ≤ (g.vertices.filter fun l => !s.seen.contains l).length := by
    have all : unmarked.filter (fun i => (other.owner i).isSome) = unmarked :=
      List.filter_eq_self.mpr (fun i listed => (List.mem_filter.mp (List.mem_filter.mp listed).1).2)
    rw [← all,← length_present]
    exact nodup_length_of_subset _ _ (owners_nodup unmarked ((g.distinct.filter _).filter _)) (fun l used => by
      obtain ⟨r,inUnmarked,pairedWith⟩ := List.mem_filterMap.mp used
      obtain ⟨rightIn,leftIn,edge⟩ := other.sound r l pairedWith
      have no : r ∉ s.right m := by
        simpa [List.contains_iff_mem] using (List.mem_filter.mp inUnmarked).2
      have away := (s.left_right_cover m rightIn edge).resolve_right no
      exact List.mem_filter.mpr ⟨leftIn,by simpa [List.contains_iff_mem] using away⟩)
  have all := length_partition g.vertices (fun i => s.seen.contains i)
  have occupied : (g.vertices.filter (fun i => s.seen.contains i)).length = s.seen.length := by
    apply lengths_equal (g.distinct.filter _) s.distinct
    intro l
    simp only [List.mem_filter,List.contains_iff_mem]
    exact ⟨fun h => h.2,fun h => ⟨s.inside l h,h⟩⟩
  rw [occupied] at all
  have cardinal := s.left_right_count m
  have within := m.used_le
  change paired.length ≤ m.used
  omega

end CVLab.BipartiteAugmentation

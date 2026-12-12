import CVLab.FrontSixthManyScale

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne

variable {n : Nat}

private def occurrences (cs : List (Clause n)) : List (Fin n) :=
  cs.flatMap fun c => [c.i,c.j,c.k]

/-- Distinct identities in first-occurrence order. Only labels present
    in the clauses are traversed, including when the ambient n is huge. -/
def names (cs : List (Clause n)) := (occurrences cs).eraseDups

theorem names_distinct (cs : List (Clause n)) : (names cs).Nodup :=
  eraseDupsLoop_distinct _ [] List.nodup_nil

theorem mem_names (cs : List (Clause n)) (i : Fin n) :
    i ∈ names cs ↔ ∃ c ∈ cs, c.i = i ∨ c.j = i ∨ c.k = i := by
  simp [names,occurrences,List.eraseDups,eraseDupsLoop_member,eq_comm]

theorem names_size (cs : List (Clause n)) : (names cs).length ≤ 3 * cs.length := by
  have len : (occurrences cs).length = 3 * cs.length := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [occurrences,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
      omega
  rw [← len]
  apply nodup_length_of_subset _ _ (names_distinct cs)
  intro i h
  simpa only [names,List.eraseDups,eraseDupsLoop_member,List.not_mem_nil,or_false] using h

/-- Delete the first occupied label and shift larger labels down by one.
    This cardinality argument also avoids an enumeration of the ambient set. -/
private theorem distinct_bound {n : Nat} (xs : List Nat) (unique : xs.Nodup)
    (bounded : ∀ i ∈ xs, i < n) : xs.length ≤ n := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons a xs =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    have lt := bounded a (by simp)
    let down := fun i : Nat => if i < a then i else i-1
    have away : ∀ i ∈ xs, i ≠ a := fun _ mem eq => fresh (eq ▸ mem)
    have nd : (xs.map down).Nodup := by
      apply List.pairwise_map.mpr
      refine tail.imp_of_mem ?_
      intro i j hi hj ne same
      have := away i hi
      have := away j hj
      unfold down at same
      split at same <;> split at same <;> omega
    have top : ∀ i ∈ xs.map down, i < n-1 := by
      intro i mem
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
      have := bounded j (List.mem_cons_of_mem a hj)
      have neq := away j hj
      unfold down
      split <;> omega
    have h := distinct_bound (xs.map down) nd top
    rw [List.length_map] at h
    rw [List.length_cons]
    omega
termination_by xs.length
decreasing_by subst_vars; simp

theorem names_bound (cs : List (Clause n)) : (names cs).length ≤ n := by
  have nd : ((names cs).map Fin.val).Nodup :=
    List.pairwise_map.mpr ((names_distinct cs).imp fun ne eq => ne (Fin.ext eq))
  rw [← List.length_map (f := Fin.val)]
  apply distinct_bound _ nd
  intro i mem
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
  exact j.isLt

private def index (ids : List (Fin n)) (i : Fin n) (h : i ∈ ids) : Fin ids.length :=
  ⟨ids.idxOf i,List.idxOf_lt_length h⟩

private theorem get_index (ids : List (Fin n)) (i : Fin n) (h : i ∈ ids) :
    ids.get (index ids i h) = i := by
  have ok : ids[ids.idxOf i]? = some i := by
    induction ids with
    | nil => contradiction
    | cons a xs ih =>
      by_cases same : a = i
      · subst a; simp
      · have inside := (List.mem_cons.mp h).resolve_left (Ne.symm same)
        simpa only [List.idxOf_cons,beq_iff_eq,cond_eq_if,if_neg same,List.getElem?_cons_succ]
          using ih inside
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length h)] at ok
  exact Option.some.inj ok

private def rows (cs : List (Clause n)) (ids : List (Fin n))
    (all : ∀ c ∈ cs, c.i ∈ ids ∧ c.j ∈ ids ∧ c.k ∈ ids) : List (Clause ids.length) :=
  cs.attach.map fun c =>
    let h := all c.val c.property
    ⟨index ids c.val.i h.1,index ids c.val.j h.2.1,index ids c.val.k h.2.2⟩

private theorem covers (cs : List (Clause n)) :
    ∀ c ∈ cs, c.i ∈ names cs ∧ c.j ∈ names cs ∧ c.k ∈ names cs := by
  intro c mem
  simp only [mem_names]
  exact ⟨⟨c,mem,.inl rfl⟩,⟨c,mem,.inr (.inl rfl)⟩,⟨c,mem,.inr (.inr rfl)⟩⟩

private def original (ids : List (Fin n)) (c : Clause ids.length) : Clause n :=
  ⟨ids.get c.i,ids.get c.j,ids.get c.k⟩

private theorem restored (cs : List (Clause n)) :
    (rows cs (names cs) (covers cs)).map (original (names cs)) = cs := by
  simp only [rows,List.map_map,Function.comp_def,original,get_index]
  exact List.attach_map_subtype_val _

/-- Run affine elimination only on the active identities, then restore
    the original labels at all three operand positions. -/
def sparse (cs : List (Clause n)) : List (Clause n) :=
  let ids := names cs
  (compress (rows cs ids (covers cs))).map (original ids)

theorem sparse_subset (cs : List (Clause n)) : sparse cs ⊆ cs := by
  intro c mem
  obtain ⟨row,h,rfl⟩ := List.mem_map.mp mem
  have ret := List.mem_map_of_mem (f := original (names cs)) (compress_subset _ h)
  rwa [restored] at ret

theorem sparse_length (cs : List (Clause n)) : (sparse cs).length ≤ (names cs).length := by
  simp only [sparse,List.length_map]
  exact compress_length _

private theorem transfer (cs : List (Clause n)) (P : Clause n → Prop)
    (ok : let ids := names cs
          let rs := rows cs ids (covers cs)
          (∀ c ∈ compress rs, P (original ids c)) ↔ ∀ c ∈ rs, P (original ids c)) :
    (∀ c ∈ sparse cs, P c) ↔ ∀ c ∈ cs, P c := by
  calc
    _ ↔ ∀ c ∈ (rows cs (names cs) (covers cs)).map (original (names cs)), P c := by
      simp only [sparse,List.forall_mem_map]
      exact ok
    _ ↔ _ := by rw [restored]

theorem sparse_bits (cs : List (Clause n)) (b : Fin n → Bool) :
    Satisfies (sparse cs) b ↔ Satisfies cs b := by
  apply transfer cs (fun c => c.TrueAt b)
  exact compress_bits _ (fun i => b ((names cs).get i))

theorem sparse_inputs (cs : List (Clause n)) (x : Fin n → Input) :
    (∀ c ∈ sparse cs, c.request.holds x) ↔ ∀ c ∈ cs, c.request.holds x := by
  simp only [holds]
  apply transfer cs (fun c => FrontStream.span (x c.i) + FrontStream.span (x c.j) +
    FrontStream.span (x c.k) = 25)
  simpa only [holds] using compress_inputs (rows cs (names cs) (covers cs))
    (fun i => x ((names cs).get i))

theorem sparse_joint (cs : List (Clause n)) (z : Fin n → Nat) (x : Fin n → Input) :
    Joint ((sparse cs).map Clause.request) z x ↔ Joint (cs.map Clause.request) z x := by
  simp only [Joint,List.forall_mem_map,sparse_inputs]

theorem sparse_scaled (cs : List (Clause n)) (x : Fin n → Nat) :
    (∀ c ∈ sparse cs, x c.i + x c.j + x c.k = 75) ↔ ∀ c ∈ cs, x c.i + x c.j + x c.k = 75 := by
  apply transfer cs (fun c => x c.i + x c.j + x c.k = 75)
  exact compress_scaled _ (fun i => x ((names cs).get i))

/-- Perturb one coordinate of the universal scaled solution. A repeated
    operand only increases the discrepancy. -/
private theorem detect (i : Fin n) (c : Clause n) :
    let x := fun j => if j = i then 26 else 25
    x c.i + x c.j + x c.k = 75 ↔ ¬(c.i = i ∨ c.j = i ∨ c.k = i) := by
  dsimp only
  split <;> split <;> split <;> simp_all

theorem sparse_support (cs : List (Clause n)) (i : Fin n) :
    (∃ c ∈ sparse cs, c.i = i ∨ c.j = i ∨ c.k = i) ↔
      ∃ c ∈ cs, c.i = i ∨ c.j = i ∨ c.k = i := by
  constructor
  · rintro ⟨c,h,hit⟩
    exact ⟨c,sparse_subset cs h,hit⟩
  · rintro ⟨c,h,hit⟩
    apply Classical.byContradiction
    intro miss
    have same := (sparse_scaled cs (fun j => if j = i then 26 else 25)).mp
      (fun r hr => (detect i r).mpr (fun yes => miss ⟨r,hr,yes⟩))
    exact (detect i c).mp (same c h) hit

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne

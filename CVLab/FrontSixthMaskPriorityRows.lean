import CVLab.FrontSixthMaskPriority

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority

open ContiguousSeam.CountTransfer

variable {xs : Row} {b : Bool} {c d x y : Pair}

theorem summary_snoc (m : List Bool) (b : Bool) : summary (m ++ [b]) = step (summary m) b := by
  simp only [summary,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem mem_single (b : Bool) (c x : Pair) :
    x ∈ single b c ↔ entry (one (test b)) c x = true := by
  have mem : x ∈ seedOptions := by
    rcases x with ⟨l,r⟩
    cases l <;> cases r <;> decide
  simp only [single,List.mem_filter,mem,true_and]

theorem mem_advance (xs : Row) (b : Bool) (x : Pair) :
    x ∈ advance xs b ↔ ∃ c ∈ xs, entry (one (test b)) c x = true := by
  simp only [advance,List.eraseDups,eraseDupsLoop_member,List.not_mem_nil,or_false,List.mem_flatMap,
    mem_single]

theorem advance_nodup (xs : Row) (b : Bool) : (advance xs b).Nodup :=
  eraseDupsLoop_distinct _ [] List.nodup_nil

theorem mem_summary (m : List Bool) (l r : Pair) :
    r ∈ readPair (summary m) l ↔ entry (table m) l r = true := by
  rw [← List.reverse_reverse m]
  generalize m.reverse = xs
  induction xs generalizing r with
  | nil => simp [summary,initial,table_nil,identity,entry,eq_comm]
  | cons b xs ih =>
    simp only [List.reverse_cons,summary_snoc,step,read_tabulate_pairs,mem_advance,ih,
      table_append,table_single,entry,read_join]

theorem summary_nodup (m : List Bool) (l : Pair) : (readPair (summary m) l).Nodup := by
  rw [← List.reverse_reverse m]
  cases m.reverse with
  | nil => simp [summary,initial]
  | cons b xs =>
    rw [List.reverse_cons,summary_snoc,step,read_tabulate_pairs]
    exact advance_nodup _ _

theorem summary_size (m : List Bool) (l : Pair) : (readPair (summary m) l).length ≤ 4 := by
  apply nodup_length_of_subset _ seedOptions (summary_nodup m l)
  rintro ⟨a,b⟩ _
  cases a <;> cases b <;> decide

/-- Earliest position in the prefix row capable of reaching x in one step. -/
def First (xs : Row) (b : Bool) (c x : Pair) :=
  c ∈ xs ∧ entry (one (test b)) c x = true ∧
    ∀ d ∈ xs, entry (one (test b)) d x = true → xs.idxOf c ≤ xs.idxOf d

private theorem idx_cons {a z : Pair} (hne : a ≠ z) (xs : Row) :
    (a :: xs).idxOf z = xs.idxOf z + 1 := by
  simp [List.idxOf_cons,cond_eq_if,hne]

private theorem First.front {a : Pair} (h : First (a::xs) b c x)
    (ok : x ∈ single b a) : c = a := by
  have zero := h.2.2 a List.mem_cons_self ((mem_single ..).mp ok)
  by_cases same : a = c
  · exact same.symm
  · rw [idx_cons same,List.idxOf_cons_self] at zero
    omega

private theorem First.skip {a : Pair} (h : First (a::xs) b c x)
    (miss : x ∉ single b a) : a ≠ c ∧ First xs b c x := by
  have no : ¬entry (one (test b)) a x = true := fun ok => miss ((mem_single ..).mpr ok)
  have ne : a ≠ c := fun eq => no (eq.symm ▸ h.2.1)
  refine ⟨ne,(List.mem_cons.mp h.1).resolve_left (Ne.symm ne),h.2.1,?_⟩
  intro d mem good
  have other : a ≠ d := fun eq => no (eq.symm ▸ good)
  have le := h.2.2 d (List.mem_cons_of_mem a mem) good
  rw [idx_cons ne,idx_cons other] at le
  omega

private theorem single_order (b : Bool) (c x y : Pair) (hx : x ∈ single b c)
    (hy : y ∈ single b c) :
    (single b c).idxOf x ≤ (single b c).idxOf y ↔ pairLE x y = true := by
  revert hx hy
  rcases c with ⟨p,q⟩
  rcases x with ⟨i,j⟩
  rcases y with ⟨s,t⟩
  revert b p q i j s t
  decide +kernel

private theorem flat_order (a : First xs b c x) (e : First xs b d y) :
    (xs.flatMap (single b)).idxOf x ≤ (xs.flatMap (single b)).idxOf y ↔
      if c = d then pairLE x y = true else xs.idxOf c ≤ xs.idxOf d := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil a.1)
  | cons z xs ih =>
    rw [List.flatMap_cons,List.idxOf_append,List.idxOf_append]
    by_cases hx : x ∈ single b z
    · obtain rfl := a.front hx
      rw [if_pos hx]
      by_cases hy : y ∈ single b c
      · obtain rfl := e.front hy
        rw [if_pos hy,if_pos rfl]
        exact single_order b _ _ _ hx hy
      · have ne := (e.skip hy).1
        rw [if_neg hy,if_neg ne,List.idxOf_cons_self]
        have := List.idxOf_lt_length hx
        omega
    · obtain ⟨nc,ax⟩ := a.skip hx
      rw [if_neg hx]
      by_cases hy : y ∈ single b z
      · obtain rfl := e.front hy
        rw [if_pos hy,if_neg (Ne.symm nc),idx_cons nc,List.idxOf_cons_self]
        have := List.idxOf_lt_length hy
        omega
      · obtain ⟨nd,ey⟩ := e.skip hy
        rw [if_neg hy,idx_cons nc,idx_cons nd,Nat.add_le_add_iff_right,ih ax ey,
          Nat.add_le_add_iff_right]

private theorem skip_seen (xs ys : Row) (z x y : Pair) (seen : z ∈ xs) :
    (xs ++ ys).idxOf x ≤ (xs ++ ys).idxOf y ↔
      (xs ++ z :: ys).idxOf x ≤ (xs ++ z :: ys).idxOf y := by
  simp only [List.idxOf_append]
  by_cases hx : x ∈ xs
  · rw [if_pos hx,if_pos hx]
    by_cases hy : y ∈ xs
    · rw [if_pos hy,if_pos hy]
    · rw [if_neg hy,if_neg hy]
      have := List.idxOf_lt_length hx
      omega
  · rw [if_neg hx,if_neg hx]
    by_cases hy : y ∈ xs
    · rw [if_pos hy,if_pos hy]
      have := List.idxOf_lt_length hy
      omega
    · have nx : z ≠ x := fun eq => hx (eq ▸ seen)
      have ny : z ≠ y := fun eq => hy (eq ▸ seen)
      rw [if_neg hy,if_neg hy,idx_cons nx,idx_cons ny]
      omega

/-- Stable deduplication changes positions but preserves their order.
    The reversed accumulator is the already retained prefix. -/
private theorem loop_order (xs seen : Row) (x y : Pair) :
    (List.eraseDups.loop xs seen).idxOf x ≤ (List.eraseDups.loop xs seen).idxOf y ↔
      (seen.reverse ++ xs).idxOf x ≤ (seen.reverse ++ xs).idxOf y := by
  induction xs generalizing seen with
  | nil => simp [List.eraseDups.loop]
  | cons z xs ih =>
    rw [List.eraseDups.loop]
    cases h : seen.elem z
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (z::seen)
    · exact (ih seen).trans (skip_seen seen.reverse xs z x y
        (List.mem_reverse.mpr (List.elem_iff.mp h)))

theorem eraseDups_order (xs : Row) (x y : Pair) :
    xs.eraseDups.idxOf x ≤ xs.eraseDups.idxOf y ↔ xs.idxOf x ≤ xs.idxOf y :=
  loop_order xs [] x y

/-- Earlier arrivals take precedence. Two exits first reached from the
    same intermediate pair are ordered by the one-step extension. -/
theorem advance_compare (a : First xs b c x) (e : First xs b d y) :
    (advance xs b).idxOf x ≤ (advance xs b).idxOf y ↔
      if c = d then pairLE x y = true else xs.idxOf c ≤ xs.idxOf d :=
  (eraseDups_order _ _ _).trans (flat_order a e)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority

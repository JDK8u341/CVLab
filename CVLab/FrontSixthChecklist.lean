import CVLab.FrontSixthSeparator

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

/-- A fixed list of single-cell observations for a known physical width.
    The adaptive separator can choose one of them without building the list. -/
def checklist (width : Nat) : List Question :=
  (List.range width).map (fun i => Question.threshold (i+1)) ++
  (if pos : 0 < width then (List.finRange 5).map (Question.edge width pos) else []) ++
  (List.range ((width-111)/8+1)).flatMap (fun b => (List.finRange 12).map (Question.pulse b))

theorem checklist_length (pos : 0 < width) :
    (checklist width).length = width+5+12*((width-111)/8+1) := by
  have pulses (xs : List Nat) :
      (xs.flatMap (fun b => (List.finRange 12).map (Question.pulse b))).length = 12*xs.length := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_finRange,List.length_cons]
      omega
  rw [checklist,dif_pos pos,List.length_append,List.length_append,pulses,List.length_map,
    List.length_range,List.length_map,List.length_finRange,List.length_range]

theorem mem_checklist {p : Question} :
    p ∈ checklist width ↔
      (∃ n, 0 < n ∧ n ≤ width ∧ Question.threshold n = p) ∨
      (∃ pos : 0 < width, ∃ i, Question.edge width pos i = p) ∨
      (∃ b, b ≤ (width-111)/8 ∧ ∃ i, Question.pulse b i = p) := by
  rw [checklist,List.mem_append,List.mem_append,or_assoc]
  constructor
  · rintro (h|h|h)
    · obtain ⟨i,mem,eq⟩ := List.mem_map.mp h
      exact .inl ⟨i+1,Nat.succ_pos _,List.mem_range.mp mem,eq⟩
    · split at h
      · rename_i pos
        obtain ⟨i,_,eq⟩ := List.mem_map.mp h
        exact .inr (.inl ⟨pos,i,eq⟩)
      · contradiction
    · obtain ⟨b,mem,found⟩ := List.mem_flatMap.mp h
      obtain ⟨i,_,eq⟩ := List.mem_map.mp found
      exact .inr (.inr ⟨b,Nat.le_of_lt_succ (List.mem_range.mp mem),i,eq⟩)
  · rintro (⟨n,pos,fits,rfl⟩|⟨pos,i,rfl⟩|⟨b,fits,i,rfl⟩)
    · exact .inl (List.mem_map.mpr ⟨n-1,List.mem_range.mpr (by omega),by
        rw [Nat.sub_add_cancel pos]⟩)
    · rw [dif_pos pos]
      exact .inr (.inl (List.mem_map.mpr ⟨i,mem_finRange _,rfl⟩))
    · exact .inr (.inr (List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (Nat.lt_succ_of_le fits),
        List.mem_map.mpr ⟨i,mem_finRange _,rfl⟩⟩))

private theorem last_le (valid : Form.Valid width f) : f.last ≤ width := by
  have le := finalLive_le (f.replay width)
  rw [Form.replay_span f valid,Form.replay_last] at le
  exact le

private theorem pick_hit {test : Fin n → Question} {x y : Fin n → Bool}
    (hit : pick test x y = some p) : ∃ i, test i = p := by
  obtain ⟨i,_,rfl⟩ := Option.map_eq_some'.mp hit
  exact ⟨i,rfl⟩

private theorem tip_mem (hit : tipTest? width x y = some p) : p ∈ checklist width := by
  unfold tipTest? at hit
  split at hit
  · rename_i pos
    exact mem_checklist.mpr (.inr (.inl ⟨pos,pick_hit hit⟩))
  · contradiction

private theorem reset_mem (left : (Form.reset m s).Valid width)
    (right : (Form.reset n u).Valid width) (hit : resetTest m n s u = some p) :
    p ∈ checklist width := by
  unfold resetTest at hit
  exact mem_checklist.mpr (.inr (.inr ⟨Reset.batch s.1 u.1 m n,
    Nat.max_le.mpr ⟨peak_le left,peak_le right⟩,pick_hit hit⟩))

theorem separate_mem (left : Form.Valid width f) (right : Form.Valid width g)
    (hit : separate width f g = some p) : p ∈ checklist width := by
  unfold separate at hit
  split at hit
  · cases f <;> cases g <;> first
      | contradiction
      | exact tip_mem hit
      | exact reset_mem left right hit
  · rename_i different
    exact mem_checklist.mpr (.inl ⟨max f.last g.last,by omega,
      Nat.max_le.mpr ⟨last_le left,last_le right⟩,Option.some.inj hit⟩)

/-- Agreement on the same list for all equal-width inputs is exactly
    agreement of their actions under both rules at all supported ages. -/
theorem checklist_iff (a b : Word) (len : a.width = b.width) :
    (∀ p ∈ checklist a.width, p.check a = p.check b) ↔ a.Eqv b := by
  constructor
  · intro agree
    rw [← Token.equal_iff,← separate_none a b len]
    cases hit : separate a.width a.form b.form with
    | none => rfl
    | some p =>
      have valid : b.form.Valid a.width := len.symm ▸ (show b.form.Valid b.width from b.valid)
      exact False.elim (separate_hit a b len hit (agree p (separate_mem a.valid valid hit)))
  · intro same p _
    rw [Question.check_eq,Question.check_eq,Question.value_decode,Question.value_decode,
      ((Word.eqv_iff a b).mp same).2 _ _ p.program p.late]

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

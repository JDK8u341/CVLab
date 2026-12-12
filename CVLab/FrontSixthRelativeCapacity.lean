import CVLab.FrontSixthRelativeShortest
import CVLab.FrontSixthSpanBook

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative

/-- A shift or an open tip has only one valid description across all
    widths. This concerns the analyzed word, not the original blocks. -/
theorem rigid {a b : Word} (same : Equiv a b) (opened : Open.IsOpen a.width a.form) : a = b := by
  have fits := (realizable a b.width).mp ⟨b,rfl,Equiv.symm same⟩
  have len := ((name_fits_iff a b.width).mp fits).2 opened
  apply Open.word_ext len.symm
  have ok : a.form.Valid a.width := a.valid
  have valid : b.form.Valid b.width := b.valid
  unfold Equiv at same
  generalize a.form = f at opened same ok ⊢
  generalize b.form = g at valid same ⊢
  cases f <;> cases g
  · exact congrArg Form.run (Same.run same ok valid).1
  · exact (Same.run_tip same ok valid).elim
  · exact (Same.run_reset same ok valid).elim
  · exact (Same.run_tip (Same.symm same) valid ok).elim
  · obtain ⟨rfl,rfl⟩ := tip_of_three _ _ _ _ _ _ (fun _ _ _ _ q late => same q late _)
    rfl
  · exact (Same.tip_reset same ok valid).elim
  all_goals exact False.elim opened

/-- All reachable relative actions with span at most M. Each action
    attainable at M uses its ordinary dense rank there. The disjoint
    initial interval contains only the smaller rigid descriptions. -/
def capacity (M : Nat) := Open.total M + Dense.countFast M

theorem capacity_eq (M : Nat) : capacity M = Open.total M + Dense.count M := by
  rw [capacity,Dense.countFast_exact]

theorem capacity_large (large : 7 ≤ M) :
    capacity M + 140 = Dense.count M + 29*M := by
  rw [capacity_eq,Open.total_large large]
  omega

theorem capacity_period (M : Nat) : capacity (M+8) = capacity M + 362 ↔ 119 ≤ M := by
  by_cases large : 7 ≤ M
  · have hi := capacity_large (M := M+8) (by omega)
    have lo := capacity_large large
    rw [← Dense.count_add_eight_iff M]
    omega
  · have small : ∀ i : Fin 7, capacity (i.val+8) ≠ capacity i.val + 362 := by decide +kernel
    exact iff_of_false (small ⟨M,by omega⟩) (by omega)

def rank (M : Nat) (a : Word) : Nat :=
  if h : (name a).Fits M then Open.total M + (Dense.rank (place a M h)).val
  else Open.rank a

theorem at_top (a : Word) (eq : a.width = M) :
    rank M a = Open.total M + (Dense.rank a).val := by
  subst M
  rw [rank,dif_pos (name_fits a)]
  have same := Equiv.eqv (place_equiv a _ (name_fits a)) rfl
  exact congrArg _ ((Dense.rank_exact same.1).mpr same)

private theorem smaller (a : Word) (small : a.width ≤ M) (miss : ¬ (name a).Fits M) :
    a.width < M ∧ Open.IsOpen a.width a.form := by
  have bound := Nat.le_trans (shortest_le a) small
  rw [name_fits_iff,and_iff_right bound] at miss
  exact ⟨by omega,Classical.byContradiction fun no => miss (fun yes => (no yes).elim)⟩

theorem rank_lt (a : Word) (small : a.width ≤ M) : rank M a < capacity M := by
  rw [rank,capacity_eq]
  split
  · rename_i h
    exact Nat.add_lt_add_left (Dense.rank (place a M h)).isLt _
  · rename_i miss
    obtain ⟨lt,opened⟩ := smaller a small miss
    exact Nat.lt_of_lt_of_le (Open.rank_lt a lt opened) (Nat.le_add_right _ _)

theorem rank_congr (a b : Word) (small : a.width ≤ M) (same : Equiv a b) : rank M a = rank M b := by
  by_cases hit : (name a).Fits M
  · have other : (name b).Fits M := (name_eq _ _).mpr same ▸ hit
    rw [rank,rank,dif_pos hit,dif_pos other]
    have agree := Equiv.eqv (Equiv.trans (Equiv.trans (place_equiv a _ hit) same)
      (Equiv.symm (place_equiv b _ other))) rfl
    exact congrArg _ ((Dense.rank_exact agree.1).mpr agree)
  · rw [rigid same (smaller a small hit).2]

def get (M : Nat) (i : Fin (capacity M)) : Word :=
  if tiny : i.val < Open.total M then Open.get i.val
  else Dense.get M ⟨i.val-Open.total M,by
    have bound := Nat.lt_of_lt_of_eq i.isLt (capacity_eq M)
    omega⟩

theorem get_le (M : Nat) (i : Fin (capacity M)) : (get M i).width ≤ M := by
  unfold get
  split
  · exact Nat.le_of_lt (Open.get_lt (by assumption))
  · exact Nat.le_refl _

theorem rank_get (M : Nat) (i : Fin (capacity M)) : rank M (get M i) = i.val := by
  unfold get
  split
  · rename_i tiny
    have miss : ¬ (name (Open.get i.val)).Fits M := by
      rw [name_fits_iff]
      intro h
      have eq := h.2 (Open.get_open _)
      have lt := Open.get_lt tiny
      omega
    rw [rank,dif_neg miss,Open.rank_get]
  · rename_i big
    rw [at_top _ (Dense.get_width M _),Dense.rank_get]
    exact Nat.add_sub_of_le (Nat.le_of_not_lt big)

theorem get_rank (a : Word) (small : a.width ≤ M) :
    Equiv (get M ⟨rank M a,rank_lt a small⟩) a := by
  by_cases hit : (name a).Fits M
  · let p := place a M hit
    have eq : rank M a = Open.total M+(Dense.rank p).val := dif_pos hit
    have high : ¬ rank M a < Open.total M := by omega
    have same : get M ⟨rank M a,rank_lt a small⟩ = Dense.get p.width (Dense.rank p) := by
      simp only [get,high,↓reduceDIte]
      apply congrArg (Dense.get M)
      exact Fin.ext (by dsimp only; omega)
    rw [same]
    exact Equiv.trans (of_eqv (Dense.get_rank p)) (place_equiv a M hit)
  · obtain ⟨lt,opened⟩ := smaller a small hit
    have eq : rank M a = Open.rank a := dif_neg hit
    have low : rank M a < Open.total M := eq.symm ▸ Open.rank_lt a lt opened
    have same : get M ⟨rank M a,rank_lt a small⟩ = a := by
      simp only [get,low,↓reduceDIte,eq,Open.get_rank a opened,Open.rank_lt a lt opened]
    rw [same]
    exact Equiv.refl _

def book (M : Nat) : Book false M (capacity M) where
  rank := rank M
  get := get M
  bound := rank_lt
  width := get_le M
  rank_get := rank_get M
  congr a b small _ _ same := rank_congr a b small same
  restore a small := ⟨fun h => by contradiction,get_rank a small⟩

theorem alphabet_iff (M k : Nat) : Service false M (Fin k) ↔ capacity M ≤ k :=
  (book M).alphabet k

theorem bits_iff (M w : Nat) : Service false M (BitVec w) ↔ capacity M ≤ 2^w :=
  (book M).bits w

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative

import CVLab.FrontSixthMaskPriorityRows
import CVLab.FrontSixthMaskCompose

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority

open ContiguousSeam.CountTransfer

variable {m : List Bool}

/-- The operational comparison is specified only on reachable exits. -/
private def Agrees (a : Piece m) : Prop :=
  ∀ l r s, entry (table m) l r = true → entry (table m) l s = true →
    ((readPair (summary m) l).idxOf r ≤ (readPair (summary m) l).idxOf s ↔
      earlier a.order l r s = true)

private theorem first_best {a : Piece m} (ih : Agrees a) (b : Bool) (l r : Pair)
    (ok : entry (table (m ++ [b])) l r = true) :
    First (readPair (summary m) l) b (a.best (Piece.run b 1) l r) r := by
  obtain ⟨left,right,least⟩ := a.best_spec (Piece.run b 1) l r ok
  refine ⟨(mem_summary ..).mpr left,?_,?_⟩
  · rw [← table_single]
    exact right
  · intro d mem good
    have hd := (mem_summary ..).mp mem
    rw [← table_single] at good
    exact (ih _ _ _ left hd).mpr ((a.ordered _ _ _ left hd).mpr (least d hd good))

private theorem step_agrees {a : Piece m} (ih : Agrees a) (b : Bool) :
    Agrees (m := m ++ [b]) (a.append (Piece.run b 1)) := by
  intro l r s hr hs
  have fx := first_best ih b l r hr
  have fy := first_best ih b l s hs
  have hx := (mem_summary ..).mp fx.1
  have hy := (mem_summary ..).mp fy.1
  rw [summary_snoc,step,read_tabulate_pairs,advance_compare fx fy]
  change _ ↔ earlier (Piece.mergedOrder (a.routes (Piece.run b 1)) a.order
    (orderByPair (fun _ => pairLE))) l r s = true
  simp only [Piece.mergedOrder,earlier_tab,Piece.via_eq]
  split
  · rfl
  · exact ih _ _ _ hx hy

/-- The append proof builds a reference piece only inside the theorem. -/
private theorem exists_reference (m : List Bool) : ∃ a : Piece m, Agrees a := by
  rw [← List.reverse_reverse m]
  generalize m.reverse = xs
  induction xs with
  | nil =>
    refine ⟨Piece.empty,?_⟩
    intro l r s hr hs
    have eq : r = s := by
      simp only [List.reverse_nil,table_nil,identity,entry,read_tabulate,decide_eq_true_eq] at hr hs
      exact hr.symm.trans hs
    subst s
    exact iff_of_true (Nat.le_refl _) ((Piece.empty.ordered _ _ _ hr hr).mpr (Lex.refl _ _))
  | cons b xs ih =>
    obtain ⟨a,good⟩ := ih
    rw [List.reverse_cons]
    exact ⟨_,step_agrees good b⟩

/-- The order in each priority row is exactly that of the least
    complete input words for any implementation of the piece. -/
theorem idx_le_iff_lex (a : Piece m) (l r s : Pair)
    (hr : entry (table m) l r = true) (hs : entry (table m) l s = true) :
    (readPair (summary m) l).idxOf r ≤ (readPair (summary m) l).idxOf s ↔
      Lex m.length (a.bits l r) (a.bits l s) := by
  obtain ⟨ref,good⟩ := exists_reference m
  rw [good l r s hr hs,ref.ordered l r s hr hs]
  constructor
  · intro le
    exact ((a.optimal _ _ hr _ (ref.sound _ _ hr)).trans le).trans
      (ref.optimal _ _ hs _ (a.sound _ _ hs))
  · intro le
    exact ((ref.optimal _ _ hr _ (a.sound _ _ hr)).trans le).trans
      (a.optimal _ _ hs _ (ref.sound _ _ hs))

theorem idx_le_iff_earlier (a : Piece m) (l r s : Pair)
    (hr : entry (table m) l r = true) (hs : entry (table m) l s = true) :
    (readPair (summary m) l).idxOf r ≤ (readPair (summary m) l).idxOf s ↔
      earlier a.order l r s = true :=
  (idx_le_iff_lex a l r s hr hs).trans (a.ordered l r s hr hs).symm

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority

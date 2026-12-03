import CVLab.QuotientRuns
import CVLab.ThresholdGroupQuota

namespace CVLab.ThresholdSeamClosure.GroupBudget.QuotaNormalize

open EndpointSignatures
open IndependentChainConditionalBudget (Port Layout)

variable {m : Nat} {widths : Fin m → Nat}

abbrev Row (widths : Fin m → Nat) := FixedEnds widths × Nat

def groups (rows : List (Row widths)) : List (Group widths) :=
  rows.map (fun r => r.1.group r.2)

def total (rows : List (Row widths)) : Nat := (rows.map Prod.snd).sum

def Fits (rows : List (Row widths)) : Prop :=
  ∀ r ∈ rows, 0 < r.2 ∧ r.2 ≤ r.1.capacity

def canonical (r : Row widths) : Row widths := (r.1,QuotientRuns.first (r.1.capacity-1) r.2)

def normalize (rows : List (Row widths)) : List (Row widths) := rows.map canonical

theorem normalize_names (rows : List (Row widths)) :
    (normalize rows).map Prod.fst = rows.map Prod.fst := by
  induction rows <;> simp_all [normalize,canonical]

theorem normalize_fits (rows : List (Row widths)) (fits : Fits rows) : Fits (normalize rows) := by
  intro r seen
  obtain ⟨prior,used,rfl⟩ := List.mem_map.mp seen
  exact ⟨QuotientRuns.first_pos _ _,Nat.le_trans (QuotientRuns.first_le _ _ (fits prior used).1)
    (fits prior used).2⟩

theorem normalize_total (rows : List (Row widths)) (fits : Fits rows) :
    total (normalize rows) ≤ total rows := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r rest ih =>
    change (canonical r).2 + total (normalize rest) ≤ r.2 + total rest
    exact Nat.add_le_add (QuotientRuns.first_le _ _ (fits r List.mem_cons_self).1)
      (ih (fun s used => fits s (List.mem_cons_of_mem _ used)))

theorem canonical_minimal (r : Row widths) (n : Nat) (positive : 0 < n)
    (same : (r.1.capacity-1)/n = (r.1.capacity-1)/r.2) : (canonical r).2 ≤ n :=
  QuotientRuns.first_minimal _ _ _ positive same

/-- Only quotient-run representatives are needed in any bounded allocation search. -/
theorem normalize_listed (rows : List (Row widths)) (fits : Fits rows) :
    ∀ r ∈ normalize rows, r.2 ∈ QuotientRuns.starts (r.1.capacity-1) 1 (r.1.capacity+1) := by
  intro r found
  obtain ⟨orig,listed,rfl⟩ := List.mem_map.mp found
  exact QuotientRuns.first_listed _ _ _ (fits orig listed).1 (Nat.lt_succ_of_le (fits orig listed).2)

def Safe (seams : List (Seam widths)) (gs : List (Group widths)) (outer : List (Port widths)) : Prop :=
  admitted seams gs ∧ gs.Pairwise Group.Separate ∧ separatedFrom gs outer

private theorem Safe.perm {seams : List (Seam widths)} {a b : List (Group widths)} {outer : List (Port widths)}
    (good : Safe seams a outer) (same : List.Perm a b) : Safe seams b outer :=
  ⟨fun g used => good.1 g ((same.mem_iff).mpr used),
    same.pairwise good.2.1 (fun h => h.symm),
    fun g used => good.2.2 g ((same.mem_iff).mpr used)⟩

private theorem score_perm (seams : List (Seam widths)) (layout : Layout widths)
    {a b : List (Group widths)} (outer : List (Port widths)) (good : Safe seams a outer) (same : List.Perm a b) :
    compressedWidth seams a outer = compressedWidth seams b outer := by
  have new := good.perm same
  rw [compressedWidth_exact seams layout a outer good.1 good.2.1 good.2.2,
    compressedWidth_exact seams layout b outer new.1 new.2.1 new.2.2]
  apply portSet_width seams layout
  intro p
  simp only [List.mem_append,List.mem_flatMap]
  constructor
  · rintro (⟨g,used,found⟩ | externalRead)
    · exact .inl ⟨g,same.mem_iff.mp used,found⟩
    · exact .inr externalRead
  · rintro (⟨g,used,found⟩ | externalRead)
    · exact .inl ⟨g,same.mem_iff.mpr used,found⟩
    · exact .inr externalRead

private theorem compatible_of_safe (s : FixedEnds widths) (seams : List (Seam widths))
    (i : Nat) (gs : List (Group widths)) (outer : List (Port widths)) (good : Safe seams (s.group i::gs) outer) :
    s.Compatible seams gs outer := by
  obtain ⟨apart,tail⟩ := List.pairwise_cons.mp good.2.1
  refine ⟨?_,List.pairwise_cons.mpr ⟨apart,tail⟩,?_⟩
  · intro g listed
    rcases List.mem_cons.mp listed with rfl | old
    · exact good.1 (s.group i) List.mem_cons_self
    · exact good.1 g (List.mem_cons_of_mem _ old)
  · intro g listed
    rcases List.mem_cons.mp listed with rfl | old
    · exact good.2.2 (s.group i) List.mem_cons_self
    · exact good.2.2 g (List.mem_cons_of_mem _ old)

private theorem normalize_with_tail (seams : List (Seam widths)) (layout : Layout widths) (rows : List (Row widths))
    (tail : List (Group widths)) (outer : List (Port widths))
    (good : Safe seams (groups rows ++ tail) outer) (fits : Fits rows) :
    Safe seams (groups (normalize rows) ++ tail) outer ∧
      compressedWidth seams (groups (normalize rows) ++ tail) outer =
        compressedWidth seams (groups rows ++ tail) outer := by
  induction rows generalizing tail with
  | nil => exact ⟨good,rfl⟩
  | cons r rest ih =>
    let s := r.1
    let prior := r.2
    let minimal := (canonical r).2
    let g := s.group minimal
    let others := groups rest ++ tail
    change Safe seams (s.group prior::others) outer at good
    have compatible := compatible_of_safe s seams prior others outer good
    have ⟨positive,available⟩ := fits r List.mem_cons_self
    have positiveMin := QuotientRuns.first_pos (s.capacity-1) prior
    have minLe := QuotientRuns.first_le (s.capacity-1) prior positive
    have same := QuotientRuns.first_exact (s.capacity-1) prior positive
    have preserves : gapSize (s.gaps minimal) s.capacity = gapSize (s.gaps prior) s.capacity := by
      rw [s.gaps_exact minimal positiveMin (Nat.le_trans minLe available),s.gaps_exact prior positive available]
      change gapSize (QuotientRuns.first (s.capacity-1) prior) s.capacity = gapSize prior s.capacity
      rw [gapSize_eq_div positiveMin s.capacity_pos,gapSize_eq_div positive s.capacity_pos]
      exact congrArg (fun n : Nat => n+1) same
    have sameBudget := s.cost_same_gap seams layout others outer compatible minimal prior preserves
    have fresh : Safe seams (g::others) outer := s.context seams others outer compatible minimal
    have previousOrder : List.Perm (g::others) (groups rest ++ g::tail) := by
      simpa only [List.append_assoc,List.singleton_append,others] using
        (List.perm_append_singleton g (groups rest)).symm.append_right tail
    have newWithTail := ih (g::tail) (fresh.perm previousOrder) (fun r used => fits r (List.mem_cons_of_mem _ used))
    have newOrder : List.Perm (groups (normalize rest) ++ g::tail) (g::(groups (normalize rest)++tail)) := by
      simpa only [List.append_assoc,List.singleton_append] using
        (List.perm_append_singleton g (groups (normalize rest))).append_right tail
    change Safe seams (g::(groups (normalize rest)++tail)) outer ∧
      compressedWidth seams (g::(groups (normalize rest)++tail)) outer =
        compressedWidth seams (s.group prior::others) outer
    refine ⟨newWithTail.1.perm newOrder,?_⟩
    calc
      _ = compressedWidth seams (groups (normalize rest) ++ g::tail) outer :=
        (score_perm seams layout outer newWithTail.1 newOrder).symm
      _ = compressedWidth seams (groups rest ++ g::tail) outer := newWithTail.2
      _ = compressedWidth seams (g::others) outer :=
        (score_perm seams layout outer fresh previousOrder).symm
      _ = _ := sameBudget

/-- Replace each quota by its least equivalent value without changing the joint budget. -/
theorem normalize_exact (seams : List (Seam widths)) (layout : Layout widths) (rows : List (Row widths))
    (outer : List (Port widths)) (good : Safe seams (groups rows) outer) (fits : Fits rows) :
    Safe seams (groups (normalize rows)) outer ∧
      compressedWidth seams (groups (normalize rows)) outer = compressedWidth seams (groups rows) outer := by
  simpa only [List.append_nil] using normalize_with_tail seams layout rows [] outer
    (by simpa only [List.append_nil] using good) fits

end CVLab.ThresholdSeamClosure.GroupBudget.QuotaNormalize

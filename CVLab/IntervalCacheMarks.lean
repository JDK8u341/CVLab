import CVLab.IntervalCacheLayout
import CVLab.IntervalMarkCounts

namespace CVLab.IntervalCacheLayout

variable {spans : List (Nat × Nat)} {slots : Nat}

/-- A selected mark represents at most one slot in each cache group. -/
structure Representatives (layout : IntervalCacheLayout spans slots) (mark : Nat → Bool) where
  mask : Vector Bool slots
  sound : ∀ i : Fin slots, mask.get i = true → mark i.val = true
  first : ∀ i j : Fin slots, i.val < j.val → mark i.val = true → mask.get j = true →
    layout.groups.get i ≠ layout.groups.get j
  covers : ∀ i : Fin slots, mark i.val = true →
    ∃ j : Fin slots, j.val ≤ i.val ∧ mask.get j = true ∧ layout.groups.get j = layout.groups.get i

def Representatives.selected {layout : IntervalCacheLayout spans slots} {mark : Nat → Bool}
    (picked : Representatives layout mark) (i : Nat) : Bool :=
  if inside : i < slots then picked.mask.get ⟨i,inside⟩ else false

theorem Representatives.original {layout : IntervalCacheLayout spans slots} {mark : Nat → Bool}
    (picked : Representatives layout mark) {i : Nat} (seen : picked.selected i = true) : mark i = true := by
  by_cases inside : i < slots
  · exact picked.sound ⟨i,inside⟩ (by simpa only [selected,inside,dif_pos] using seen)
  · simp [selected,inside] at seen

theorem Representatives.count_cached {layout : IntervalCacheLayout spans slots} {mark : Nat → Bool}
    (picked : Representatives layout mark) {a b s w : Nat} (listed : (a,b) ∈ spans)
    (loSpan : a ≤ s) (hiSpan : s+w ≤ b) (fits : s+w ≤ slots) :
    IntervalMarkCounts.count picked.selected s w ≤ 1 := by
  apply IntervalMarkCounts.count_le_one
  intro i j lo order hi hitI hitJ
  let left : Fin slots := ⟨i,by omega⟩
  let right : Fin slots := ⟨j,by omega⟩
  have rightValid : j < slots := by omega
  have distinct := picked.first left right order (picked.original hitI)
    (by simpa only [selected,rightValid,dif_pos,right] using hitJ)
  exact distinct (layout.keepTogether listed left right (Nat.le_trans loSpan lo) (Nat.le_of_lt order)
    (show j < b by omega))

private structure MarkScan (layout : IntervalCacheLayout spans slots) (mark : Nat → Bool) (filled : Nat) where
  mask : Vector Bool filled
  group : Option Nat
  sound : ∀ (i : Fin slots) (inside : i.val < filled), mask.get ⟨i.val,inside⟩ = true → mark i.val = true
  first : ∀ (i j : Fin slots) (second : j.val < filled),
    i.val < j.val → mark i.val = true → mask.get ⟨j.val,second⟩ = true →
    layout.groups.get i ≠ layout.groups.get j
  covered : ∀ (i : Fin slots), i.val < filled → mark i.val = true →
    ∃ (j : Fin slots) (older : j.val < filled),
      j.val ≤ i.val ∧ mask.get ⟨j.val,older⟩ = true ∧ layout.groups.get j = layout.groups.get i
  represented : ∀ v : Nat, group = some v →
    ∃ (j : Fin slots) (older : j.val < filled), mask.get ⟨j.val,older⟩ = true ∧ layout.groups.get j = v
  recent : ∀ i : Fin slots, i.val < filled → mark i.val = true →
    ∃ j : Fin slots, i.val ≤ j.val ∧ j.val < filled ∧ group = some (layout.groups.get j)

private def MarkScan.empty {layout : IntervalCacheLayout spans slots} {mark : Nat → Bool} : MarkScan layout mark 0 :=
  ⟨#v[],none,fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ impossible => by contradiction,fun _ h => (Nat.not_lt_zero _ h).elim⟩

private def MarkScan.push {layout : IntervalCacheLayout spans slots} {mark : Nat → Bool}
    (prior : MarkScan layout mark filled) (valid : filled < slots) : MarkScan layout mark (filled+1) :=
  let here : Fin slots := ⟨filled,valid⟩
  let group := some (layout.groups.get here)
  let active := mark filled
  let chosen := active && (prior.group != group)
  let mask := prior.mask.push chosen
  have oldPick (i : Nat) (older : i < filled) :
      mask.get ⟨i,by omega⟩ = prior.mask.get ⟨i,older⟩ := by
    change (prior.mask.push chosen)[i] = _
    rw [Vector.getElem_push_lt older]
    rfl
  have newPick : mask.get ⟨filled,by omega⟩ = chosen := by
    exact Vector.getElem_push_eq
  have now (marked : mark filled = true) :
      ∃ (j : Fin slots) (older : j.val < filled+1), mask.get ⟨j.val,older⟩ = true ∧
        layout.groups.get j = layout.groups.get here := by
    by_cases same : prior.group = group
    · obtain ⟨j,older,picked,equal⟩ := prior.represented _ same
      exact ⟨j,by omega,(oldPick j.val older).trans picked,equal⟩
    · refine ⟨here,by change filled < filled+1; omega,?_ ,rfl⟩
      have different : (prior.group != group) = true := bne_iff_ne.mpr same
      rw [newPick]
      simp only [chosen,active,marked,different,Bool.true_and]
  ⟨mask,if active then group else prior.group,
    fun i inside seen => by
      by_cases before : i.val < filled
      · rw [oldPick i.val before] at seen
        exact prior.sound i before seen
      · have same : i = here := Fin.ext (by change i.val = filled; omega)
        subst i
        rw [newPick] at seen
        exact (Bool.and_eq_true_iff.mp seen).1,
    fun i j second order leftHit rightHit => by
      have older : i.val < filled := by omega
      by_cases before : j.val < filled
      · rw [oldPick j.val before] at rightHit
        exact prior.first i j before order leftHit rightHit
      · have same : j = here := Fin.ext (by change j.val = filled; omega)
        subst j
        rw [newPick] at rightHit
        have different := (Bool.and_eq_true_iff.mp rightHit).2
        obtain ⟨latest,lo,hi,previous⟩ := prior.recent i older leftHit
        intro equal
        have firstAnchor := (layout.anchor i here (Nat.le_of_lt order)).mpr equal
        have lastGroup := (layout.anchor latest here (by change latest.val ≤ filled; omega)).mp (Nat.le_trans firstAnchor lo)
        exact (bne_iff_ne.mp different) (previous.trans (congrArg some lastGroup)),
    fun i inside seen => by
      by_cases older : i.val < filled
      · obtain ⟨j,before,lo,picked,same⟩ := prior.covered i older seen
        exact ⟨j,by omega,lo,(oldPick j.val before).trans picked,same⟩
      · have equal : i = here := Fin.ext (by change i.val = filled; omega)
        subst i
        obtain ⟨j,before,picked,same⟩ := now seen
        exact ⟨j,before,by change j.val ≤ filled; omega,picked,same⟩,
    fun v equality => by
      by_cases on : active = true
      · have same : layout.groups.get here = v := Option.some.inj (by simpa only [on,if_true] using equality)
        obtain ⟨j,before,picked,eq⟩ := now on
        exact ⟨j,before,picked,eq.trans same⟩
      · have same : prior.group = some v := by simpa only [on,if_false] using equality
        obtain ⟨j,before,picked,eq⟩ := prior.represented v same
        exact ⟨j,by omega,(oldPick j.val before).trans picked,eq⟩,
    fun i inside seen => by
      by_cases marked : mark filled = true
      · exact ⟨here,by change i.val ≤ filled; omega,by change filled < filled+1; omega,by simp [active,marked,group]⟩
      · have earlier : i.val < filled := by
          by_cases same : i.val = filled
          · exact (marked (same ▸ seen)).elim
          · omega
        obtain ⟨j,lo,hi,latest⟩ := prior.recent i earlier seen
        exact ⟨j,lo,by omega,by simpa only [active,marked,if_false] using latest⟩⟩

private def markSweep {layout : IntervalCacheLayout spans slots} {mark : Nat → Bool}
    (state : MarkScan layout mark filled) : (left : Nat) → filled+left = slots → MarkScan layout mark slots
  | 0, done => (by omega : filled = slots) ▸ state
  | left+1, fits => markSweep (state.push (by omega)) left (by omega)
termination_by left => left

/-- Keep the first marked slot in each group, in one left-to-right scan. -/
def representatives (layout : IntervalCacheLayout spans slots) (mark : Nat → Bool) : Representatives layout mark :=
  let final := markSweep (layout := layout) (mark := mark) MarkScan.empty slots (by omega)
  ⟨final.mask,fun i => final.sound i i.isLt,fun i j => final.first i j j.isLt,fun i seen => by
    obtain ⟨j,_,lo,hit,same⟩ := final.covered i i.isLt seen
    exact ⟨j,lo,hit,same⟩⟩

end CVLab.IntervalCacheLayout

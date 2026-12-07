import CVLab.IntervalCacheLayout
import CVLab.IntervalMarkCounts

namespace CVLab.IntervalCacheLayout

variable {spans : List (Nat × Nat)} {slots : Nat}

/-- A selected mark represents at most one slot in each cache group. -/
structure Representatives (layout : IntervalCacheLayout spans slots) (mark : Nat → Bool) where
  mask : Vector Bool slots
  sound : ∀ i : Fin slots, mask.get i = true → mark i.val = true
  distinct : ∀ i j : Fin slots, i.val < j.val → mask.get i = true → mask.get j = true →
    layout.groups.get i ≠ layout.groups.get j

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
  have leftValid : i < slots := by omega
  have rightValid : j < slots := by omega
  have distinct := picked.distinct left right order
    (by simpa only [selected,leftValid,dif_pos,left] using hitI)
    (by simpa only [selected,rightValid,dif_pos,right] using hitJ)
  exact distinct (layout.keepTogether listed left right (Nat.le_trans loSpan lo) (Nat.le_of_lt order)
    (show j < b by omega))

private structure MarkScan (layout : IntervalCacheLayout spans slots) (mark : Nat → Bool) (filled : Nat) where
  mask : Vector Bool filled
  group : Option Nat
  sound : ∀ (i : Fin slots) (inside : i.val < filled), mask.get ⟨i.val,inside⟩ = true → mark i.val = true
  distinct : ∀ (i j : Fin slots) (first : i.val < filled) (second : j.val < filled),
    i.val < j.val → mask.get ⟨i.val,first⟩ = true → mask.get ⟨j.val,second⟩ = true →
    layout.groups.get i ≠ layout.groups.get j
  recent : ∀ i : Fin slots, i.val < filled → mark i.val = true →
    ∃ j : Fin slots, i.val ≤ j.val ∧ j.val < filled ∧ group = some (layout.groups.get j)

private def MarkScan.empty {layout : IntervalCacheLayout spans slots} {mark : Nat → Bool} : MarkScan layout mark 0 :=
  ⟨#v[],none,fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim⟩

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
  ⟨mask,if active then group else prior.group,
    fun i inside seen => by
      by_cases before : i.val < filled
      · rw [oldPick i.val before] at seen
        exact prior.sound i before seen
      · have same : i = here := Fin.ext (by change i.val = filled; omega)
        subst i
        rw [newPick] at seen
        exact (Bool.and_eq_true_iff.mp seen).1,
    fun i j first second order leftHit rightHit => by
      have older : i.val < filled := by omega
      rw [oldPick i.val older] at leftHit
      by_cases before : j.val < filled
      · rw [oldPick j.val before] at rightHit
        exact prior.distinct i j older before order leftHit rightHit
      · have same : j = here := Fin.ext (by change j.val = filled; omega)
        subst j
        rw [newPick] at rightHit
        have different := (Bool.and_eq_true_iff.mp rightHit).2
        obtain ⟨latest,lo,hi,previous⟩ := prior.recent i older (prior.sound i older leftHit)
        intro equal
        have firstAnchor := (layout.anchor i here (Nat.le_of_lt order)).mpr equal
        have lastGroup := (layout.anchor latest here (by change latest.val ≤ filled; omega)).mp (Nat.le_trans firstAnchor lo)
        exact (bne_iff_ne.mp different) (previous.trans (congrArg some lastGroup)),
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
  ⟨final.mask,fun i => final.sound i i.isLt,fun i j => final.distinct i j i.isLt j.isLt⟩

end CVLab.IntervalCacheLayout

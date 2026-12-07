import Std

namespace CVLab

/-- Cached half-open spans determine contiguous groups of slots. A group
starts at a boundary crossed by none of the supplied spans. -/
structure IntervalCacheLayout (spans : List (Nat × Nat)) (slots : Nat) where
  groups : Vector Nat slots
  rightEnds : Vector Nat slots
  endsExact : ∀ (i : Fin slots) stop, rightEnds.get i ≤ stop ↔
    ∀ span ∈ spans, span.1 ≤ i.val → span.2 ≤ stop
  anchor : ∀ (i j : Fin slots), i.val ≤ j.val →
    (groups.get j ≤ i.val ↔ groups.get i = groups.get j)
  starts : ∀ i : Fin slots, groups.get i = i.val ↔ ∀ p ∈ spans, p.1 < i.val → p.2 ≤ i.val
  keepTogether : ∀ {s e}, (s,e) ∈ spans → ∀ i j : Fin slots,
    s ≤ i.val → i.val ≤ j.val → j.val < e → groups.get i = groups.get j

namespace IntervalCacheLayout

private def extend (ends : Vector Nat slots) (span : Nat × Nat) : Vector Nat slots :=
  if fits : span.1 < slots then ends.set span.1 (max (ends.get ⟨span.1,fits⟩) span.2) fits else ends

private theorem extend_le (ends : Vector Nat slots) (span : Nat × Nat) (i : Fin slots) (stop : Nat) :
    (extend ends span).get i ≤ stop ↔ ends.get i ≤ stop ∧ (span.1 = i.val → span.2 ≤ stop) := by
  unfold extend
  split
  · next fits =>
    change (ends.set span.1 (max (ends.get ⟨span.1,fits⟩) span.2) fits)[i.val] ≤ stop ↔ _
    rw [Vector.getElem_set]
    by_cases same : span.1 = i.val
    · have index : (⟨span.1,fits⟩ : Fin slots) = i := Fin.ext same
      have sameValue := congrArg ends.get index
      rw [sameValue]
      simp only [same,if_true,true_implies]
      omega
    · simp [same]
      rfl
  · next no =>
    have other : span.1 ≠ i.val := fun same => no (same ▸ i.isLt)
    simp [other]

private theorem fold_le (spans : List (Nat × Nat)) (ends : Vector Nat slots) (i : Fin slots) (stop : Nat) :
    (spans.foldl extend ends).get i ≤ stop ↔
      ends.get i ≤ stop ∧ ∀ span ∈ spans, span.1 = i.val → span.2 ≤ stop := by
  induction spans generalizing ends with
  | nil => simp
  | cons span rest ih =>
    rw [List.foldl_cons,ih,extend_le]
    simp only [List.forall_mem_cons,and_assoc]

private structure Scan (ends : Vector Nat slots) (filled : Nat) where
  values : Vector Nat filled
  rightEnds : Vector Nat filled
  reach : Nat
  last : Nat
  reachExact : ∀ stop, reach ≤ stop ↔ ∀ i : Fin slots, i.val < filled → ends.get i ≤ stop
  endsExact : ∀ (i : Fin filled) stop, rightEnds.get i ≤ stop ↔
    ∀ j : Fin slots, j.val ≤ i.val → ends.get j ≤ stop
  anchor : ∀ (i j : Fin filled), i.val ≤ j.val → (values.get j ≤ i.val ↔ values.get i = values.get j)
  lastIsAnchor : ∀ i : Fin filled, i.val+1 = filled → values.get i = last
  safe : ∀ j : Fin filled, ∀ i : Fin slots, i.val < values.get j → ends.get i ≤ values.get j
  starts : ∀ j : Fin filled, values.get j = j.val ↔ ∀ i : Fin slots, i.val < j.val → ends.get i ≤ j.val

private def Scan.empty : Scan ends 0 :=
  ⟨#v[],#v[],0,0,fun e => ⟨fun _ _ no => (Nat.not_lt_zero _ no).elim,fun _ => Nat.zero_le e⟩,
    fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun j => j.elim0,fun j => j.elim0⟩

private def Scan.push {ends : Vector Nat slots} (old : Scan ends filled) (valid : filled < slots) :
    Scan ends (filled+1) :=
  let id := if 0 < filled ∧ filled < old.reach then old.last else filled
  let next := old.values.push id
  have atOld (i : Fin (filled+1)) (before : i.val < filled) :
      next.get i = old.values.get ⟨i.val,before⟩ := by
    change (old.values.push id)[i.val] = _
    rw [Vector.getElem_push_lt before]
    rfl
  have atNew (i : Fin (filled+1)) (same : i.val = filled) : next.get i = id := by
    change (old.values.push id)[i.val] = id
    simp only [same,Vector.getElem_push_eq]
  let reach := max old.reach (ends.get ⟨filled,valid⟩)
  have reachExact (stop : Nat) : reach ≤ stop ↔ ∀ i : Fin slots, i.val < filled+1 → ends.get i ≤ stop := by
    rw [Nat.max_le,old.reachExact]
    constructor
    · rintro ⟨prior,latest⟩ i ready
      by_cases before : i.val < filled
      · exact prior i before
      · have same : i = ⟨filled,valid⟩ := Fin.ext (by change i.val = filled; omega)
        exact same.symm ▸ latest
    · intro every
      exact ⟨fun i before => every i (by omega),every ⟨filled,valid⟩ (by simp)⟩
  ⟨next,old.rightEnds.push reach,reach,id,reachExact,
    (fun j stop => by
      change (old.rightEnds.push reach)[j.val] ≤ stop ↔ _
      by_cases past : j.val < filled
      · rw [Vector.getElem_push_lt past]
        exact old.endsExact ⟨j.val,past⟩ stop
      · have same : j.val = filled := by have := j.isLt; omega
        simp only [same,Vector.getElem_push_eq,reachExact,Nat.lt_succ_iff]),
    fun i j ordered => by
      by_cases older : j.val < filled
      · rw [atOld j older,atOld i (by omega)]
        exact old.anchor ⟨i.val,by omega⟩ ⟨j.val,older⟩ ordered
      · have hj : j.val = filled := by have := j.isLt; omega
        by_cases earlier : i.val < filled
        · rw [atNew j hj,atOld i earlier]
          by_cases bridged : 0 < filled ∧ filled < old.reach
          · have previous := bridged.1
            let k : Fin filled := ⟨filled-1,by omega⟩
            have previousId := old.lastIsAnchor k (by dsimp [k]; omega)
            simpa only [id,bridged,if_true,previousId] using
              (old.anchor ⟨i.val,earlier⟩ k (by dsimp [k]; omega))
          · have small := (old.anchor ⟨i.val,earlier⟩ ⟨i.val,earlier⟩ (Nat.le_refl _)).mpr rfl
            simp only [id,bridged,if_false]
            constructor
            · omega
            · intro equal
              change old.values.get ⟨i.val,earlier⟩ ≤ i.val at small
              omega
        · have equal : i = j := Fin.ext (by have := i.isLt; omega)
          subst j
          rw [atNew i hj]
          have hId : id ≤ i.val := by
            unfold id
            split
            · next bridge =>
              have preceding := bridge.1
              let k : Fin filled := ⟨filled-1,by omega⟩
              have kSame := old.lastIsAnchor k (by dsimp [k]; omega)
              rw [← kSame]
              exact Nat.le_trans ((old.anchor k k (Nat.le_refl _)).mpr rfl) (by dsimp [k]; omega)
            · omega
          simp [hId],
    fun i pos => atNew i (by omega),
    (fun j i past => by
      by_cases older : j.val < filled
      · rw [atOld j older] at past ⊢
        exact old.safe ⟨j.val,older⟩ i past
      · have hj : j.val = filled := by have := j.isLt; omega
        rw [atNew j hj] at past ⊢
        by_cases bridged : 0 < filled ∧ filled < old.reach
        · have previous := bridged.1
          let k : Fin filled := ⟨filled-1,by omega⟩
          have previousId := old.lastIsAnchor k (by dsimp [k]; omega)
          simp only [id,bridged,true_and,if_true] at past ⊢
          exact previousId ▸ old.safe k i (previousId.symm ▸ past)
        · simp only [id,bridged,if_false] at past ⊢
          have positive : 0 < filled := by omega
          exact Nat.le_trans ((old.reachExact old.reach).mp (Nat.le_refl _) i past) (by
            have : ¬filled < old.reach := fun h => bridged ⟨positive,h⟩
            omega)),
    fun j => by
      by_cases older : j.val < filled
      · rw [atOld j older]
        exact old.starts ⟨j.val,older⟩
      · have hj : j.val = filled := by have := j.isLt; omega
        rw [atNew j hj,hj,← old.reachExact]
        by_cases bridged : 0 < filled ∧ filled < old.reach
        · let k : Fin filled := ⟨filled-1,by have := bridged.1; omega⟩
          have latest := old.lastIsAnchor k (by have := bridged.1; dsimp [k]; omega)
          have anchor := (old.anchor k k (Nat.le_refl _)).mpr rfl
          have small : old.last < filled := by rw [← latest]; exact Nat.lt_of_le_of_lt anchor k.isLt
          simp only [id,bridged,true_and,if_true]
          have := bridged.2
          omega
        · simp only [id,bridged,if_false,true_iff]
          by_cases zero : filled = 0
          · apply (old.reachExact _).mpr
            intro i impossible
            omega
          · have notWide : ¬filled < old.reach := fun wide => bridged ⟨by omega,wide⟩
            omega⟩

private def sweep {ends : Vector Nat slots} (state : Scan ends filled) :
    (left : Nat) → filled+left = slots → Scan ends slots
  | 0, done => (by omega : filled = slots) ▸ state
  | left+1, fits => sweep (state.push (by omega)) left (by omega)
termination_by left => left

/-- First aggregate the largest right boundary at each start, then sweep the
slots once, opening a group where the earlier spans have all ended. -/
def build (spans : List (Nat × Nat)) (slots : Nat) : IntervalCacheLayout spans slots :=
  let ends := spans.foldl extend (Vector.replicate slots 0)
  let final := sweep (ends := ends) Scan.empty slots (by omega)
  have endsBelow (boundary stop : Nat) (fits : boundary ≤ slots) :
      (∀ i : Fin slots, i.val < boundary → ends.get i ≤ stop) ↔
      ∀ span ∈ spans, span.1 < boundary → span.2 ≤ stop := by
    constructor
    · intro limits span listed before
      let j : Fin slots := ⟨span.1,by omega⟩
      exact ((fold_le spans (Vector.replicate slots 0) j _).mp (limits j before)).2 span listed rfl
    · intro limits j before
      apply (fold_le spans (Vector.replicate slots 0) j _).mpr
      refine ⟨?_,fun span listed same => limits span listed (same.symm ▸ before)⟩
      change (Vector.replicate slots 0)[j.val] ≤ stop
      simp only [Vector.getElem_replicate,Nat.zero_le]
  ⟨final.values,final.rightEnds,
    (fun i stop => by
      rw [final.endsExact]
      simpa only [Nat.lt_succ_iff] using endsBelow (i.val+1) stop i.isLt),
    final.anchor,
    (fun i => (final.starts i).trans (endsBelow i.val i.val (Nat.le_of_lt i.isLt))),
    fun {s e} present i j lo order hi => by
    apply (final.anchor i j order).mp
    by_cases keeps : final.values.get j ≤ i.val
    · exact keeps
    · let a : Fin slots := ⟨s,by have := j.isLt; omega⟩
      have covers := final.safe j a (by dsimp [a]; omega)
      have observed := ((fold_le spans (Vector.replicate slots 0) a _).mp covers).2 (s,e) present rfl
      have root := (final.anchor j j (Nat.le_refl _)).mpr rfl
      omega⟩

end IntervalCacheLayout
end CVLab

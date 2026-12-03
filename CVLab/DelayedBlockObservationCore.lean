import CVLab.DelayedBlockNamedObservations

namespace CVLab.DelayedBlocks.Dense.Named.HistoryCore

private def tally (m : Mask) : Nat :=
  m.blank.toNat + m.low.toNat + m.up.toNat + m.both.toNat

private theorem tally_drop (a b : Mask) (change : a.meet b ≠ a) : tally (a.meet b) < tally a := by
  rcases a with ⟨a0,a1,a2,a3⟩
  rcases b with ⟨b0,b1,b2,b3⟩
  decide +revert

private def mass : (n : Nat) → (Fin n → Mask) → Nat
  | 0,_ => 0
  | n+1,f => mass n (f ∘ Fin.castSucc) + tally (f (Fin.last n))

private theorem mass_set (f : Fin n → Mask) (i : Fin n) (v : Mask) :
    mass n (fun j => if j = i then v else f j) + tally (f i) = mass n f + tally v := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.lastCases with
    | last =>
      have first : ((fun j => if j = Fin.last n then v else f j) ∘ Fin.castSucc) = f ∘ Fin.castSucc := by
        funext j
        have neq : j.castSucc ≠ Fin.last n := fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h)
        simp [Function.comp_apply,neq]
      simp [mass,first,Nat.add_right_comm]
    | cast i =>
      have first : ((fun j => if j = i.castSucc then v else f j) ∘ Fin.castSucc) =
          fun j => if j = i then v else (f ∘ Fin.castSucc) j := by
        funext j
        simp only [Function.comp_apply,Fin.ext_iff]
        rfl
      have neq : Fin.last n ≠ i.castSucc := fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h.symm)
      simp only [mass,first,neq,if_false]
      have delta := ih (f ∘ Fin.castSucc) i
      dsimp only [Function.comp_apply] at delta
      dsimp only [Function.comp_apply]
      omega

private def budget : Option (Vector Mask n) → Nat
  | none => 0
  | some masks => 1 + mass n masks.get

private theorem push_drop (masks : Option (Vector Mask n)) (read : Effect n)
    (changed : pushMask masks read ≠ masks) : budget (pushMask masks read) < budget masks := by
  cases masks with
  | none => exact (changed rfl).elim
  | some base =>
    rcases read with ok|⟨i,mask⟩
    · cases ok
      · change 0 < 1 + mass n base.get
        omega
      · exact (changed rfl).elim
    · let v := (base.get i).meet mask
      have diff : v ≠ base.get i := by
        intro same
        apply changed
        change some (base.set i.val v _) = some base
        simp [same,Vector.get]
      have drop := tally_drop _ _ diff
      have entry : (base.set i.val v i.isLt).get = fun j => if j = i then v else base.get j := by
        funext j
        change (base.set i.val v i.isLt)[j.val] = _
        rw [Vector.getElem_set]
        by_cases same : j = i
        · subst j; simp
        · have neq : i.val ≠ j.val := fun eq => same (Fin.ext eq.symm)
          simp [same,neq,Vector.get]
      have eq := mass_set base.get i v
      change 1 + mass n (base.set i.val v i.isLt).get < 1 + mass n base.get
      rw [entry]
      change tally v < tally (base.get i) at drop
      omega

private def trim (next : σ → α → σ) [DecidableEq σ] (s : σ) : List α → List α
  | [] => []
  | a::rest =>
    let t := next s a
    if t = s then trim next s rest else a :: trim next t rest

private theorem trim_sublist (next : σ → α → σ) [DecidableEq σ] (s : σ) (xs : List α) :
    (trim next s xs).Sublist xs := by
  induction xs generalizing s with
  | nil => exact .slnil
  | cons x xs ih =>
    simp only [trim]; split
    · exact (ih s).cons x
    · exact (ih _).cons₂ x

private theorem trim_exact (next : σ → α → σ) [DecidableEq σ] (s : σ) (xs : List α) :
    (trim next s xs).foldl next s = xs.foldl next s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [trim,List.foldl_cons]
    split
    · rename_i h
      rw [h,ih]
    · exact ih _

private theorem trim_bound (next : σ → α → σ) [DecidableEq σ] (rank : σ → Nat)
    (drop : ∀ s x, next s x ≠ s → rank (next s x) < rank s) (s : σ) (xs : List α) :
    (trim next s xs).length + rank (xs.foldl next s) ≤ rank s := by
  induction xs generalizing s with
  | nil => simp [trim]
  | cons x xs ih =>
    simp only [trim,List.foldl_cons]
    split
    · rename_i h
      simpa [h] using ih s
    · rename_i h
      have := ih (next s x)
      have := drop s x h
      simp only [List.length_cons]
      omega

/-- Distinguish an unchanged mask table by inspecting just the resolved name. -/
private def change (s : Option (Vector Mask n)) : Effect n → Option (Option (Vector Mask n))
  | .inl true => none
  | .inl false => s.map fun _ => none
  | .inr (i,mask) => s.bind fun base =>
    let old := base.get i
    let v := old.meet mask
    if v = old then none else some (some (base.set i.val v i.isLt))

private theorem change_exact (s : Option (Vector Mask n)) (e : Effect n) :
    change s e = if pushMask s e = s then none else some (pushMask s e) := by
  cases s with
  | none => cases e <;> simp [change,pushMask]; split <;> rfl
  | some base =>
    rcases e with ok|⟨i,mask⟩
    · cases ok <;> simp [change,pushMask]
    · by_cases eq : (base.get i).meet mask = base.get i
      · have same : base.set i.val (base.get i) i.isLt = base := by simp [Vector.get]
        simp [change,pushMask,eq,same]
      · have diff : base.set i.val ((base.get i).meet mask) i.isLt ≠ base := by
          intro same
          apply eq
          simpa [Vector.get] using congrArg (fun a : Vector Mask n => a.get i) same
        simp [change,pushMask,eq,diff]

private def selectReads (problem : Problem n) (atlas : Atlas high) (s : Option (Vector Mask n)) :
    List Observation → List Observation
  | [] => []
  | obs::rest =>
    match change s (obs.effect atlas problem) with
    | none => selectReads problem atlas s rest
    | some none => [obs]
    | some (some base) => obs :: selectReads problem atlas (some base) rest

/-- Keeping the impossible empty-site read suffices for the rest of the input. -/
private theorem trim_none (problem : Problem n) (atlas : Atlas high) (xs : List Observation) :
    trim (problem.pushObservation atlas) none xs = [] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have ignored : problem.pushObservation atlas none x = none := rfl
    simp [trim,ignored,ih]

private theorem selectReads_eq (problem : Problem n) (atlas : Atlas high) (s : Option (Vector Mask n))
    (xs : List Observation) : selectReads problem atlas s xs = trim (problem.pushObservation atlas) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x rest ih =>
    simp only [selectReads,change_exact,trim]
    change (match (if problem.pushObservation atlas s x = s then none else some (problem.pushObservation atlas s x)) with
      | none => _
      | some none => _
      | some (some _) => _) = _
    by_cases same : problem.pushObservation atlas s x = s
    · simp [same,ih]
    · simp only [same,if_false]
      cases found : problem.pushObservation atlas s x with
      | none => simp [trim_none]
      | some base => exact congrArg (x :: ·) (ih (some base))

/-- Keep original observations precisely when the current table changes, in their original input order. -/
def compress (problem : Problem n) (atlas : Atlas high) (xs : List Observation) :=
  selectReads problem atlas (problem.observationMasks atlas []) xs

private theorem foldMask (problem : Problem n) (atlas : Atlas high) (prior rest : List Observation) :
    rest.foldl (problem.pushObservation atlas) (problem.observationMasks atlas prior) =
      problem.observationMasks atlas (prior ++ rest) := by
  induction rest generalizing prior with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons,← Problem.observationMasks_push,ih,List.append_assoc,List.singleton_append]

theorem core_exact (problem : Problem n) (atlas : Atlas high) (xs : List Observation) :
    problem.observationMasks atlas (compress problem atlas xs) = problem.observationMasks atlas xs := by
  unfold compress
  rw [selectReads_eq]
  simpa only [foldMask,List.nil_append] using trim_exact (problem.pushObservation atlas) (problem.observationMasks atlas []) xs

theorem core_sublist (problem : Problem n) (atlas : Atlas high) (xs : List Observation) :
    (compress problem atlas xs).Sublist xs := by
  unfold compress
  rw [selectReads_eq]
  exact trim_sublist _ _ _

theorem core_append (problem : Problem n) (atlas : Atlas high) (xs suffix : List Observation) :
    problem.observationMasks atlas (compress problem atlas xs ++ suffix) = problem.observationMasks atlas (xs ++ suffix) := by
  rw [← foldMask,← foldMask,core_exact]

theorem core_matches (p : Program problem high) (atlas : Atlas high) (xs suffix : List Observation) :
    p.Matches (compress problem atlas xs ++ suffix) ↔ p.Matches (xs ++ suffix) := by
  rw [p.matches_iff,p.matches_iff,← problem.observationMasks_exact,← problem.observationMasks_exact,
    core_append]

/-- Compare catalogs with different observation proofs in the same physical witness space. -/
def lookup {p : W → Prop} (catalog : NamedTreeCounts.Counted {w : W // p w}) (index : Nat) : Option W :=
  if ok : index < catalog.count then some (catalog.code.unrank ⟨index,ok⟩).val else none

theorem core_lookup {W : Type} {problem : Problem n} {high : Bool}
    (physical : W → Program problem high) (atlas : Atlas high) (xs suffix : List Observation)
    (certify : (masks : Vector Mask n) → NamedTreeCounts.Counted {w : W // AllAllowed masks (physical w).values.get})
    (index : Nat) :
    lookup (withObservations physical atlas (compress problem atlas xs ++ suffix) certify) index =
      lookup (withObservations physical atlas (xs ++ suffix) certify) index := by
  have same := core_append problem atlas xs suffix
  unfold withObservations
  split <;> split
  · rfl
  · next no _ yes => rw [no,yes] at same; contradiction
  · next _ yes no => rw [yes,no] at same; contradiction
  · next a ha b hb =>
      rw [ha,hb] at same
      have equal := Option.some.inj same
      subst b
      rfl

private theorem mass_full (n : Nat) : mass n (fun _ => Mask.all) = 4*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mass n (fun _ => Mask.all) + 4 = _
    omega

theorem core_bound (problem : Problem n) (atlas : Atlas high) (xs : List Observation) :
    (compress problem atlas xs).length ≤ 4*n + 1 := by
  have h := trim_bound (problem.pushObservation atlas) budget (fun s x => push_drop s (x.effect atlas problem))
    (problem.observationMasks atlas []) xs
  have start : budget (problem.observationMasks atlas []) = 1+4*n := by
    change 1 + mass n (Vector.replicate n Mask.all).get = _
    have vals : (Vector.replicate n Mask.all).get = fun _ => Mask.all := by funext i; simp [Vector.get]
    rw [vals,mass_full]
  unfold compress
  rw [selectReads_eq]
  omega

end CVLab.DelayedBlocks.Dense.Named.HistoryCore

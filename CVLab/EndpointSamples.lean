import Std

namespace CVLab.EndpointSamples

private def keep (x : Int) (best : Option Int) (cut : Int) : Option Int :=
  if cut ≤ x then
    match best with
    | none => some cut
    | some y => some (max y cut)
  else best

/-- Single pass over unsorted integer cuts with one optional accumulator. -/
def atOrBelow (cuts : List Int) (x : Int) : Option Int := cuts.foldl (keep x) none

private def Spec (cuts : List Int) (x : Int) : Option Int → Prop
  | none => ∀ c ∈ cuts, x < c
  | some y => y ∈ cuts ∧ y ≤ x ∧ ∀ c ∈ cuts, (c ≤ x ↔ c ≤ y)

private theorem keep_spec (seen : List Int) (x cut : Int) (best : Option Int) (ok : Spec seen x best) :
    Spec (seen ++ [cut]) x (keep x best cut) := by
  by_cases hit : cut ≤ x
  · cases best with
    | none =>
      have old : ∀ c ∈ seen, x < c := ok
      simp only [keep,hit,if_true,Spec,List.mem_append,List.mem_singleton]
      refine ⟨Or.inr trivial,trivial,?_⟩
      intro c mem
      rcases mem with prev | rfl
      · have := old c prev; omega
      · omega
    | some y =>
      obtain ⟨ymem,yle,yspec⟩ := ok
      simp only [keep,hit,if_true,Spec,List.mem_append,List.mem_singleton]
      refine ⟨?_,by omega,?_⟩
      · by_cases h : y ≤ cut
        · exact Or.inr (Int.max_eq_right h)
        · rw [Int.max_eq_left (show cut ≤ y by omega)]
          exact Or.inl ymem
      · intro c mem
        rcases mem with prev | rfl
        · have := yspec c prev; omega
        · omega
  · cases best with
    | none =>
      have old : ∀ c ∈ seen, x < c := ok
      simp only [keep,hit,if_false,Spec,List.mem_append,List.mem_singleton]
      intro c mem
      rcases mem with prev | rfl
      · exact old c prev
      · omega
    | some y =>
      obtain ⟨ymem,yle,yspec⟩ := ok
      simp only [keep,hit,if_false,Spec,List.mem_append,List.mem_singleton]
      refine ⟨Or.inl ymem,yle,?_⟩
      intro c mem
      rcases mem with prev | rfl
      · exact yspec c prev
      · omega

private theorem fold_spec (rest seen : List Int) (x : Int) (best : Option Int) (ok : Spec seen x best) :
    Spec (seen ++ rest) x (rest.foldl (keep x) best) := by
  induction rest generalizing seen best with
  | nil => simpa using ok
  | cons cut rest ih =>
    simpa [List.append_assoc] using ih (seen ++ [cut]) (keep x best cut) (keep_spec seen x cut best ok)

private theorem sample_spec (cuts : List Int) (x : Int) : Spec cuts x (atOrBelow cuts x) := by
  simpa [atOrBelow] using fold_spec cuts [] x none (by simp [Spec])

theorem some_spec {cuts : List Int} {x y : Int} (h : atOrBelow cuts x = some y) :
    y ∈ cuts ∧ y ≤ x ∧ ∀ c ∈ cuts, (c ≤ x ↔ c ≤ y) := by
  simpa [h,Spec] using sample_spec cuts x

theorem none_iff (cuts : List Int) (x : Int) :
    atOrBelow cuts x = none ↔ ∀ c ∈ cuts, x < c := by
  constructor
  · intro h
    simpa [h,Spec] using sample_spec cuts x
  · intro outside
    cases h : atOrBelow cuts x with
    | none => rfl
    | some y =>
      obtain ⟨mem,le,_⟩ := some_spec h
      have := outside y mem
      omega

/-- Closed integer intervals change truth only at lo and hi+1. -/
theorem interval_iff {cuts : List Int} {x y lo hi : Int} (h : atOrBelow cuts x = some y)
    (left : lo ∈ cuts) (right : hi+1 ∈ cuts) :
    (lo ≤ x ∧ x ≤ hi) ↔ (lo ≤ y ∧ y ≤ hi) := by
  obtain ⟨_,_,same⟩ := some_spec h
  have := same lo left
  have := same (hi+1) right
  omega

theorem interval_false {cuts : List Int} {x lo hi : Int} (h : atOrBelow cuts x = none) (left : lo ∈ cuts) :
    ¬ (lo ≤ x ∧ x ≤ hi) := by
  have := (none_iff cuts x).mp h lo left
  omega

end CVLab.EndpointSamples

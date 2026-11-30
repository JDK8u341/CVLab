import CVLab.CutObservationRank

namespace CVLab

private def nonemptyChoices {α : Type} : List α → List (List α)
  | [] => []
  | x :: rest => [x] :: (nonemptyChoices rest ++ (nonemptyChoices rest).map (x :: ·))

private theorem nonemptyChoices_size {α : Type} (choices : List α) :
    (nonemptyChoices choices).length + 1 = 2 ^ choices.length := by
  induction choices with
  | nil => rfl
  | cons x rest ih =>
    simp only [nonemptyChoices, List.length_cons, List.length_append, List.length_map, Nat.pow_succ]
    omega

private def parity (bits : List Bool) : Bool := bits.foldr Bool.xor false

private theorem parity_append (left right : List Bool) :
    parity (left ++ right) = Bool.xor (parity left) (parity right) := by
  induction left with
  | nil => simp [parity]
  | cons head tail ih =>
    change Bool.xor head (parity (tail ++ right)) = Bool.xor (Bool.xor head (parity tail)) (parity right)
    rw [ih]
    exact (Bool.xor_assoc _ _ _).symm

private theorem parity_mask (value : Bool) (bits : List Bool) :
    parity (bits.map (value && ·)) = (value && parity bits) := by
  have step : ∀ a b c : Bool, Bool.xor (a && b) (a && c) = (a && Bool.xor b c) := by decide
  induction bits with
  | nil => simp [parity]
  | cons bit rest ih =>
    change Bool.xor (value && bit) (parity (rest.map (value && ·))) = (value && Bool.xor bit (parity rest))
    rw [ih, step]

private theorem choiceExpansion {α : Type} (choices : List α) (test : α → Bool) :
    choices.any test = parity ((nonemptyChoices choices).map (·.all test)) := by
  have expand : ∀ a b : Bool, (a || b) = Bool.xor a (Bool.xor b (a && b)) := by decide
  induction choices with
  | nil => rfl
  | cons head tail ih =>
    simp only [nonemptyChoices, List.map_cons, List.map_append, List.map_map, Function.comp_apply, List.all_cons,
      List.all_nil, Bool.and_true, List.any_cons]
    have split : ((nonemptyChoices tail).map ((fun s => s.all test) ∘ (head :: ·))) =
        ((nonemptyChoices tail).map (·.all test)).map (test head && ·) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro s _
      simp only [Function.comp_apply, List.all_cons]
    rw [split]
    change (test head || tail.any test) = Bool.xor (test head)
      (parity ((nonemptyChoices tail).map (·.all test) ++
        ((nonemptyChoices tail).map (·.all test)).map (test head && ·)))
    rw [parity_append, parity_mask, ← ih, expand]

private theorem intersectionChoice {Code : Type} (selected : List Code) (left right : Code → Bool) :
    selected.all (fun code => left code && right code) = (selected.all left && selected.all right) := by
  have rearrange : ∀ a b c d : Bool, ((a && b) && (c && d)) = ((a && c) && (b && d)) := by decide
  induction selected with
  | nil => rfl
  | cons head tail ih => simp only [List.all_cons, ih, rearrange]

/-- The multilinear features indexed by nonempty choices of colors. -/
def cutBooleanFeatures {Code : Type} {width : Nat} (codes : List Code) (right : Fin width → Code → Bool) : List Nat :=
  (nonemptyChoices codes).map fun selected => packedEndpointBoundary width (fun i => selected.all (right i))

theorem cutBooleanFeatures_size {Code : Type} {width : Nat} (codes : List Code)
    (right : Fin width → Code → Bool) :
    (cutBooleanFeatures codes right).length + 1 = 2 ^ codes.length := by
  simpa only [cutBooleanFeatures, List.length_map] using nonemptyChoices_size codes

/-- A disjunctive rendezvous on a finite set of codes has a GF(2) linear readout in the nonempty conjunction features. -/
theorem cutBooleanFeatures_exact {Code : Type} {width : Nat} (codes : List Code)
    (left : Code → Bool) (right : Fin width → Code → Bool) :
    rowSpan width (cutBooleanFeatures codes right) (fun i => codes.any (fun c => left c && right i c)) := by
  have packed (selected : List Code) (i : Fin width) :
      rowObservation width (packedEndpointBoundary width (fun j => selected.all (right j))) i = selected.all (right i) := by
    apply Bool.eq_iff_iff.mpr
    rw [rowObservation, packedEndpointBoundary_member]
    constructor
    · rintro ⟨j,eq,yes⟩
      exact Fin.ext eq ▸ yes
    · intro yes
      exact ⟨i,rfl,yes⟩
  have fits (items : List (List Code)) (used : ∀ s ∈ items, s ∈ nonemptyChoices codes) :
      rowSpan width (cutBooleanFeatures codes right)
        (fun i => parity (items.map fun s => s.all left && s.all (right i))) := by
    induction items with
    | nil => exact .zero
    | cons head tail ih =>
      have rest := ih (fun s hs => used s (List.mem_cons_of_mem head hs))
      have leading : rowSpan width (cutBooleanFeatures codes right) (fun i => head.all left && head.all (right i)) := by
        cases chose : head.all left
        · simp only [chose, Bool.false_and]
          exact .zero
        · simp only [chose, Bool.true_and]
          refine .generator ⟨packedEndpointBoundary width (fun i => head.all (right i)), ?_, ?_⟩
          · exact List.mem_map.mpr ⟨head,used _ List.mem_cons_self,rfl⟩
          · funext i
            exact (packed head i).symm
      exact .add leading rest
  have exactRead (i : Fin width) :
      codes.any (fun c => left c && right i c) =
        parity ((nonemptyChoices codes).map fun s => s.all left && s.all (right i)) := by
    rw [choiceExpansion]
    simp only [intersectionChoice]
  rw [funext exactRead]
  exact fits _ (fun _ yes => yes)

end CVLab

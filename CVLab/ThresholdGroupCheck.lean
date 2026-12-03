import CVLab.ThresholdGroupFamily

namespace CVLab.ThresholdSeamClosure.GroupBudget

open EndpointSignatures
open IndependentChainConditionalBudget (Port Layout)

variable {m : Nat} {widths : Fin m → Nat}

private instance (a b : Group widths) : Decidable (a.Separate b) := by
  unfold Group.Separate
  infer_instance

private def separated : List (Group widths) → Bool
  | [] => true
  | a::rest => rest.all (fun b => decide (a.Separate b)) && separated rest

private theorem separated_exact (groups : List (Group widths)) :
    separated groups = true ↔ groups.Pairwise Group.Separate := by
  induction groups with
  | nil => simp [separated]
  | cons a rest ih => simp [separated,ih,List.pairwise_cons,List.all_eq_true]

private def outside (a : Group widths) (p : Port widths) : Bool :=
  decide (p.1 ≠ a.lane ∨ p.2.val < a.piece.lo ∨ a.piece.hi ≤ p.2.val+1)

private theorem outside_exact (a : Group widths) (p : Port widths) :
    outside a p = true ↔ (p.1 = a.lane → ¬ EndpointSignatures.Range.Internal a.piece p.2.val) := by
  unfold outside EndpointSignatures.Range.Internal
  simp only [decide_eq_true_eq]
  by_cases equal : p.1 = a.lane <;> simp [equal] <;> omega

private def recognized (seams : List (Seam widths)) (a : Group widths) : Bool :=
  (supported seams [] a.lane).any (fun r => decide (r = a.piece))

private theorem recognized_exact (seams : List (Seam widths)) (a : Group widths) :
    recognized seams a = true ↔ a.piece ∈ supported seams [] a.lane := by
  simp only [recognized,List.any_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨_,listed,rfl⟩ => listed,fun listed => ⟨a.piece,listed,rfl⟩⟩

/-- Admission checks interval support, pairwise separation, and the fixed outside reads. -/
def check (seams : List (Seam widths)) (groups : List (Group widths)) (outer : List (Port widths)) : Bool :=
  (groups.all (recognized seams)) &&
    separated groups && groups.all (fun a => outer.all (outside a))

theorem check_exact (seams : List (Seam widths)) (groups : List (Group widths)) (outer : List (Port widths)) :
    check seams groups outer = true ↔
      admitted seams groups ∧ groups.Pairwise Group.Separate ∧ separatedFrom groups outer := by
  simp only [check,Bool.and_eq_true,admitted,List.all_eq_true,recognized_exact,separated_exact,
    separatedFrom,OutsidePorts,outside_exact,and_assoc]

/-- Reject overlapping groups or an unrecognized piece before evaluating the compressed budget. -/
def checkedWidth (seams : List (Seam widths)) (groups : List (Group widths))
    (outer : List (Port widths)) : Option Nat :=
  if check seams groups outer then some (compressedWidth seams groups outer) else none

theorem checkedWidth_exact (seams : List (Seam widths)) (layout : Layout widths)
    (groups : List (Group widths)) (outer : List (Port widths)) :
    match checkedWidth seams groups outer with
    | none => ¬ (admitted seams groups ∧ groups.Pairwise Group.Separate ∧ separatedFrom groups outer)
    | some b => (admitted seams groups ∧ groups.Pairwise Group.Separate ∧ separatedFrom groups outer) ∧
        b = width seams (groups.flatMap Group.markers ++ outer) := by
  unfold checkedWidth
  by_cases admitted : check seams groups outer = true
  · rw [if_pos admitted]
    have fits := (check_exact ..).mp admitted
    exact ⟨fits,compressedWidth_exact seams layout groups outer fits.1 fits.2.1 fits.2.2⟩
  · rw [if_neg admitted]
    exact fun fits => admitted ((check_exact ..).mpr fits)

theorem checkedWidth_physical (seams : List (Seam widths)) (layout : Layout widths)
    (groups : List (Group widths)) (outer : List (Port widths)) (source : List (Fin layout.size))
    (addresses : source.map layout.port = groups.flatMap Group.markers ++ outer)
    {b : Nat} (accepted : checkedWidth seams groups outer = some b)
    (rule : Rule) (dynamics : rule = life ∨ rule = highLife) (clock budget : Nat) :
    PhysicalSecondBatchBudget seams layout rule clock source budget ↔ b ≤ budget := by
  have spec := checkedWidth_exact seams layout groups outer
  rw [accepted] at spec
  rw [width_physical seams layout source rule dynamics clock budget,addresses,← spec.2]

end CVLab.ThresholdSeamClosure.GroupBudget

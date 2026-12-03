import CVLab.HighLifeNamedPatch
import CVLab.ThresholdMarkerInterface

namespace CVLab.ThresholdSeamClosure.MarkerInterface

open HighLifeRowBlocks HighLifeRowBlocks.Clause
open IndependentGliderQueries (Thresholds)

variable {m n h k : Nat} {widths : Fin m → Nat}

/-- The finite pack only needs a round trip on referenced marker names. -/
structure Encoding (m n : Nat) where
  encode : Name m → Fin n
  decode : Fin n → Name m

def Encoding.Covers (codec : Encoding m n) (cs : List (Clause (Name m))) (expose : Fin k → Name m) : Prop :=
  (∀ name, Uses cs name → codec.decode (codec.encode name) = name) ∧
    ∀ i, codec.decode (codec.encode (expose i)) = expose i

theorem Encoding.models (codec : Encoding m n) (cs : List (Clause (Name m))) (expose : Fin k → Name m)
    (covers : codec.Covers cs expose) (values : Fin k → Bool) :
    (∃ full : Fin n → Bool, (cs.map (rename codec.encode)).all (eval full) = true ∧
      ∀ i, full ((codec.encode ∘ expose) i) = values i) ↔
    ∃ full : Name m → Bool, cs.all (eval full) = true ∧ ∀ i, full (expose i) = values i := by
  simp only [renamed_models]
  constructor
  · rintro ⟨full,fits,reads⟩
    exact ⟨full ∘ codec.encode,fits,reads⟩
  · rintro ⟨full,fits,reads⟩
    refine ⟨full ∘ codec.decode,?_,fun i => (congrArg full (covers.2 i)).trans (reads i)⟩
    apply List.all_eq_true.mpr
    intro c used
    have holds := List.all_eq_true.mp fits c used
    cases c with
    | reject => exact holds
    | pin name value =>
      simpa only [eval,Function.comp_apply,covers.1 name ⟨_,used,rfl⟩] using holds
    | arrow src dst =>
      simpa only [eval,Function.comp_apply,covers.1 src ⟨_,used,Or.inl rfl⟩,covers.1 dst ⟨_,used,Or.inr rfl⟩] using holds

private theorem perm_models {left right : List (Clause (Fin n))} (perm : left.Perm right) (f : Fin n → Bool) :
    left.all (eval f) = true ↔ right.all (eval f) = true := by
  simp only [List.all_eq_true]
  exact ⟨fun valid c used => valid c (perm.mem_iff.mpr used),fun valid c used => valid c (perm.mem_iff.mp used)⟩

theorem check_compiled_physical (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (seams : List (Seam widths)) (pins : List (Observation widths × Bool)) (expose : Fin k → Observation widths)
    (codec : Encoding m n) (covers : codec.Covers
      (clauses seams (pins.map (fun (p,v) => (p.name,v))) (Observation.name ∘ expose)) (Observation.name ∘ expose))
    {program : NamedNetwork n k} (ready : Prepared program) (rep : program.Represents n
      (codec.encode ∘ Observation.name ∘ expose) model)
    (same : model.Perm ((clauses seams (pins.map (fun (p,v) => (p.name,v))) (Observation.name ∘ expose)).map (rename codec.encode)))
    (values : Fin k → Bool) : ready.view.summary.check values = true ↔
      ∃ thresholds : Thresholds widths,
        (∀ e ∈ seams, e.fits (fun i => (thresholds i).val)) ∧
        (∀ p ∈ pins, p.1.read rule thresholds = p.2) ∧ ∀ i, (expose i).read rule thresholds = values i := by
  rw [ready.exactView,NamedNetwork.witness_summary,Summary.check_exact,NamedNetwork.compile_exact rep,
    ← compilePhysical_exact rule supported seams pins expose]
  simp only [compilePhysical,Summary.check_exact,compile,summarizeLocal_exact]
  simp only [perm_models same]
  exact codec.models _ _ covers values

theorem check_patch_physical (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (seams : List (Seam widths)) (pins : List (Observation widths × Bool)) (expose : Fin k → Observation widths)
    (codec : Encoding m n) (covers : codec.Covers
      (clauses seams (pins.map (fun (p,v) => (p.name,v))) (Observation.name ∘ expose)) (Observation.name ∘ expose))
    {path : WitnessPath n h k} {hole : Fin h → Fin n} {new : NamedNetwork n h}
    (patch : NamedPatch n hole old edited path (codec.encode ∘ Observation.name ∘ expose) original changed)
    (replacement : Prepared new) (rep : new.Represents n hole edited)
    (same : changed.Perm ((clauses seams (pins.map (fun (p,v) => (p.name,v))) (Observation.name ∘ expose)).map (rename codec.encode)))
    (values : Fin k → Bool) : (path.apply replacement).view.summary.check values = true ↔
      ∃ thresholds : Thresholds widths,
        (∀ e ∈ seams, e.fits (fun i => (thresholds i).val)) ∧
        (∀ p ∈ pins, p.1.read rule thresholds = p.2) ∧ ∀ i, (expose i).read rule thresholds = values i :=
  check_compiled_physical rule supported seams pins expose codec covers (path.apply replacement) (patch.after rep) same values

end CVLab.ThresholdSeamClosure.MarkerInterface

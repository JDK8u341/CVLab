import CVLab.InteractionExamples

namespace CVLab

section CutContexts

variable {Left Right Port Code : Type}
variable (left : Left → Port → Prop) (right : Right → Port → Prop)

/-- Each context independently constrains the same hidden port. -/
def SharedPort (l : Left) (r : Right) : Prop := ∃ port, left l port ∧ right r port

def SharedCode (encode : Port → Code) (l : Left) (r : Right) : Prop :=
  ∃ a b, left l a ∧ right r b ∧ encode a = encode b

/-- A pair is incompatible when identifying it allows a rejected exact join. -/
def CutConflict (a b : Port) : Prop :=
  ∃ l r, left l a ∧ right r b ∧ ¬ SharedPort left right l r

def ExactCutCode (encode : Port → Code) : Prop :=
  ∀ l r, SharedCode left right encode l r ↔ SharedPort left right l r

/-- For one cut with exact local contexts, admissible codes are exactly colorings
of the (symmetrized) graph of incompatible port histories. -/
theorem exactCutCode_iff_conflicts (encode : Port → Code) :
    ExactCutCode left right encode ↔ ∀ a b, CutConflict left right a b → encode a ≠ encode b := by
  constructor
  · rintro exact a b ⟨l,r,fitsL,fitsR,absent⟩ collide
    exact absent ((exact l r).mp ⟨a,b,fitsL,fitsR,collide⟩)
  · intro separates l r
    constructor
    · rintro ⟨a,b,fitsL,fitsR,collide⟩
      apply Classical.byContradiction
      intro absent
      exact separates a b ⟨l,r,fitsL,fitsR,absent⟩ collide
    · rintro ⟨port,fitsL,fitsR⟩
      exact ⟨port,port,fitsL,fitsR,rfl⟩

/-- A family whose members conflict pairwise gives a lower bound on the number of codes. -/
theorem exactCutCode_clique_lower {count classes : Nat} (encode : Port → Fin classes) (ports : Fin count → Port)
    (exact : ExactCutCode left right encode)
    (conflicts : ∀ a b : Fin count, a ≠ b →
      CutConflict left right (ports a) (ports b) ∨ CutConflict left right (ports b) (ports a)) :
    count ≤ classes := by
  let codes := (List.finRange count).map (encode ∘ ports)
  have different : codes.Nodup := by
    apply List.pairwise_map.mpr
    refine (finRange_distinct count).imp (fun distinct agree => ?_)
    have separates := (exactCutCode_iff_conflicts left right encode).mp exact
    rcases conflicts _ _ distinct with separated | separated
    · exact separates _ _ separated agree
    · exact separates _ _ separated agree.symm
  have bound := nodup_length_of_subset codes (List.finRange classes) different
    (fun code _ => mem_finRange code)
  simpa only [codes, List.length_map, List.length_finRange] using bound

end CutContexts

end CVLab

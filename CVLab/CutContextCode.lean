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

def PortSeenFromBoth (port : Port) : Prop := (∃ l, left l port) ∧ (∃ r, right r port)

/-- Every exact join already passes through a port that occurs on both sides. -/
theorem sharedPort_trim (l : Left) (r : Right) :
    SharedPort left right l r ↔
      SharedPort (fun l (port : {p // PortSeenFromBoth left right p}) => left l port.val)
        (fun r port => right r port.val) l r := by
  constructor
  · rintro ⟨port, fitsL, fitsR⟩
    exact ⟨⟨port, ⟨l,fitsL⟩, ⟨r,fitsR⟩⟩, fitsL, fitsR⟩
  · rintro ⟨port, fitsL, fitsR⟩
    exact ⟨port.val, fitsL, fitsR⟩

/-- Two extra codes extend an exact coloring of the ports seen from both sides
to an exact coloring of the original interface. -/
theorem exactCutCode_extend
    (encode : {p // PortSeenFromBoth left right p} → Code)
    (valid : ExactCutCode (fun l port => left l port.val) (fun r port => right r port.val) encode) :
    ∃ extended : Port → Code ⊕ Bool,
      (∀ port : {p // PortSeenFromBoth left right p}, extended port.val = .inl (encode port)) ∧
      ExactCutCode left right extended := by
  classical
  let extended (port : Port) : Code ⊕ Bool :=
    if seen : PortSeenFromBoth left right port then .inl (encode ⟨port,seen⟩)
    else .inr (decide (∃ l, left l port))
  refine ⟨extended, fun port => by simp [extended, port.property], ?_⟩
  intro l r
  constructor
  · rintro ⟨a,b,fitsL,fitsR,matching⟩
    by_cases aSeen : PortSeenFromBoth left right a <;> by_cases bSeen : PortSeenFromBoth left right b
    · have same : encode ⟨a,aSeen⟩ = encode ⟨b,bSeen⟩ := by simpa [extended, aSeen, bSeen] using matching
      exact (sharedPort_trim left right l r).mpr ((valid l r).mp ⟨⟨a,aSeen⟩, ⟨b,bSeen⟩, fitsL, fitsR, same⟩)
    · simp [extended, aSeen, bSeen] at matching
    · simp [extended, aSeen, bSeen] at matching
    · have leftOnly : ∃ context, left context a := ⟨l,fitsL⟩
      have notLeft : ¬ ∃ context, left context b := fun yes => bSeen ⟨yes, r, fitsR⟩
      simp [extended, aSeen, bSeen, leftOnly, notLeft] at matching
  · rintro ⟨port,fitsL,fitsR⟩
    exact ⟨port,port,fitsL,fitsR,rfl⟩

end CutContexts

end CVLab

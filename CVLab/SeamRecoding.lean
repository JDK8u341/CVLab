import CVLab.CutContextCode

namespace CVLab

/-- Network feasibility before gluing. The two ends of seam `i` carry separate histories of type `Port i`.
The local constraints may correlate the ends even when removing one seam leaves a connected network. -/
structure SeamGrammar (Index : Type) (Port : Index → Type) (Label : Type) where
  feasible : Label → (∀ i, Port i) → (∀ i, Port i) → Prop

namespace SeamGrammar

variable {Index Label : Type} {Port Code : Index → Type}
variable (grammar : SeamGrammar Index Port Label) (encode : ∀ i, Port i → Code i)

def joins (selected : List Index) (i : Index) (a b : Port i) : Prop :=
  a = b ∨ i ∈ selected ∧ encode i a = encode i b

def accepts (selected : List Index) (label : Label) : Prop :=
  ∃ a b, grammar.feasible label a b ∧ ∀ i, joins encode selected i (a i) (b i)

theorem accepts_mono {small large : List Index} (subset : ∀ i ∈ small, i ∈ large) {label : Label} :
    grammar.accepts encode small label → grammar.accepts encode large label := by
  rintro ⟨a,b,feasible,glues⟩
  exact ⟨a,b,feasible,fun i => (glues i).imp id (fun ⟨used,matched⟩ => ⟨subset i used,matched⟩)⟩

/-- All constraints except for the gluing at one seam, conditioned on its two ends. -/
def cutContext (selected : List Index) (i : Index) (label : Label) (p q : Port i) : Prop :=
  ∃ a b, a i = p ∧ b i = q ∧ grammar.feasible label a b ∧
    ∀ j, j ≠ i → joins encode selected j (a j) (b j)

theorem accepts_via_context (selected : List Index) (i : Index) (label : Label) :
    grammar.accepts encode selected label ↔
      ∃ p q, grammar.cutContext encode selected i label p q ∧ joins encode selected i p q := by
  constructor
  · rintro ⟨a,b,feasible,glues⟩
    exact ⟨a i,b i,⟨a,b,rfl,rfl,feasible,fun j _ => glues j⟩,glues i⟩
  · rintro ⟨_,_,⟨a,b,rfl,rfl,feasible,other⟩,atCut⟩
    refine ⟨a,b,feasible,fun j => ?_⟩
    by_cases same : j = i
    · exact same.symm ▸ atCut
    · exact other j same

theorem accepts_via_context_add (selected : List Index) (i : Index) (label : Label) :
    grammar.accepts encode (i :: selected) label ↔
      ∃ p q, grammar.cutContext encode selected i label p q ∧ encode i p = encode i q := by
  rw [grammar.accepts_via_context encode (i :: selected) i label]
  have unaffected (p q : Port i) :
      grammar.cutContext encode (i :: selected) i label p q ↔ grammar.cutContext encode selected i label p q := by
    constructor <;> rintro ⟨a,b,first,second,feasible,glues⟩ <;>
      refine ⟨a,b,first,second,feasible,fun j different => ?_⟩ <;>
      simpa only [joins, List.mem_cons, different, false_or] using glues j different
  simp only [unaffected, joins, List.mem_cons_self, true_and]
  constructor
  · rintro ⟨p,q,valid,rfl | equal⟩
    · exact ⟨p,p,valid,rfl⟩
    · exact ⟨p,q,valid,equal⟩
  · rintro ⟨p,q,valid,equal⟩
    exact ⟨p,q,valid,Or.inr equal⟩

def CutExact (selected : List Index) (i : Index) : Prop :=
  ∀ label, (∃ p q, grammar.cutContext encode selected i label p q ∧ encode i p = encode i q) ↔
    ∃ p q, grammar.cutContext encode selected i label p q ∧ joins encode selected i p q

theorem cutExact_iff (selected : List Index) (i : Index) :
    grammar.CutExact encode selected i ↔
      ∀ label, grammar.accepts encode (i :: selected) label ↔ grammar.accepts encode selected label := by
  unfold CutExact
  simp only [← grammar.accepts_via_context_add encode, ← grammar.accepts_via_context encode]

/-- On a fresh seam, the correlated context relation gives the compatibility test for gluing. -/
theorem freshCutExact_iff (selected : List Index) (i : Index) (fresh : i ∉ selected) :
    grammar.CutExact encode selected i ↔
      ∀ label, (∃ p q, grammar.cutContext encode selected i label p q ∧ encode i p = encode i q) ↔
        ∃ p, grammar.cutContext encode selected i label p p := by
  unfold CutExact
  have exact (label : Label) :
      (∃ p q, grammar.cutContext encode selected i label p q ∧ joins encode selected i p q) ↔
        ∃ p, grammar.cutContext encode selected i label p p := by
    simp only [joins, fresh, false_and, or_false]
    exact ⟨fun ⟨p,_,yes,rfl⟩ => ⟨p,yes⟩, fun ⟨p,yes⟩ => ⟨p,p,yes,rfl⟩⟩
  simp only [exact]

/-- An incompatible pair is witnessed by a query with no equal-ended completion. -/
def CorrelatedCutConflict (selected : List Index) (i : Index) (a b : Port i) : Prop :=
  ∃ label, grammar.cutContext encode selected i label a b ∧
    ¬ ∃ p, grammar.cutContext encode selected i label p p

theorem freshCutExact_iff_separates (selected : List Index) (i : Index) (fresh : i ∉ selected) :
    grammar.CutExact encode selected i ↔
      ∀ a b, grammar.CorrelatedCutConflict encode selected i a b → encode i a ≠ encode i b := by
  rw [grammar.freshCutExact_iff encode selected i fresh]
  constructor
  · rintro exact a b ⟨label,possible,absent⟩ equal
    exact absent ((exact label).mp ⟨a,b,possible,equal⟩)
  · intro separates label
    constructor
    · rintro ⟨a,b,possible,equal⟩
      apply Classical.byContradiction
      intro absent
      exact separates a b ⟨label,possible,absent⟩ equal
    · rintro ⟨p,possible⟩
      exact ⟨p,p,possible,rfl⟩

/-- A separating cut with independent contexts recovers the single-cut coloring problem. -/
theorem freshCutExact_iff_independent {Left Right : Type}
    (grammar : SeamGrammar Index Port (Left × Right)) (selected : List Index) (i : Index)
    (fresh : i ∉ selected) (left : Left → Port i → Prop) (right : Right → Port i → Prop)
    (factor : ∀ l r p q, grammar.cutContext encode selected i (l,r) p q ↔ left l p ∧ right r q) :
    grammar.CutExact encode selected i ↔ ExactCutCode left right (encode i) := by
  rw [grammar.freshCutExact_iff encode selected i fresh]
  constructor
  · intro exact l r
    simpa only [factor, SharedCode, SharedPort, and_assoc] using exact (l,r)
  · rintro exact ⟨l,r⟩
    simpa only [factor, SharedCode, SharedPort, and_assoc] using exact l r

def StagesExact (before : List Index) : List Index → Prop
  | [] => True
  | i :: rest => grammar.CutExact encode before i ∧ StagesExact (i :: before) rest

/-- Every prefix adds possible derivations, so exactness of the whole schedule is equivalent
to checking each new seam in the contexts with all previous choices in effect. -/
theorem stagesExact_iff (before order : List Index) :
    grammar.StagesExact encode before order ↔
      ∀ label, grammar.accepts encode (order.reverse ++ before) label ↔ grammar.accepts encode before label := by
  induction order generalizing before with
  | nil => simp [StagesExact]
  | cons i rest ih =>
    simp only [StagesExact, grammar.cutExact_iff encode, ih, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    constructor
    · rintro ⟨first,tail⟩ label
      exact (tail label).trans (first label)
    · intro all
      have first (label : Label) : grammar.accepts encode (i :: before) label ↔ grammar.accepts encode before label :=
        ⟨fun valid => (all label).mp (grammar.accepts_mono encode (fun _ found => List.mem_append_right _ found) valid),
         grammar.accepts_mono encode (fun _ found => List.mem_cons_of_mem _ found)⟩
      exact ⟨first, fun label => (all label).trans (first label).symm⟩

/-- A certificate for all selected seams covers every subset of those seams. -/
theorem accepts_partial_of_complete {selected all : List Index}
    (subset : ∀ i ∈ selected, i ∈ all)
    (complete : ∀ label, grammar.accepts encode all label ↔ grammar.accepts encode [] label) (label : Label) :
    grammar.accepts encode selected label ↔ grammar.accepts encode [] label :=
  ⟨fun valid => (complete label).mp (grammar.accepts_mono encode subset valid),
    grammar.accepts_mono encode (fun _ impossible => False.elim (List.not_mem_nil impossible))⟩

end SeamGrammar

end CVLab

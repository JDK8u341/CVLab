import CVLab.DelayedBlockNamedGraph

namespace CVLab.DelayedBlocks.Dense.Named.LifeFibres

abbrev Pick (n : Nat) := Fin n → Glyph

def Binary (ports : Fin n → Bool) (pick : Pick n) : Prop :=
  ∀ i, ports i = true → pick i = Glyph.blank ∨ pick i = both

def erase (ports : Fin n → Bool) (pick : Pick n) : Pick n :=
  fun i => if ports i then Glyph.blank else pick i

private theorem blankSides (rel : Glyph → Glyph → Bool)
    (left : ∀ g, rel Glyph.blank g = true) (right : ∀ g, rel g Glyph.blank = true)
    (pa pb : Bool) (a b : Glyph) (valid : rel a b = true) :
    rel (if pa then Glyph.blank else a) (if pb then Glyph.blank else b) = true := by
  cases pa <;> cases pb <;> first | exact valid | exact left _ | exact right _

theorem erase_valid (graph : Graph n) (ports : Fin n → Bool) (pick : Pick n)
    (room : ∀ i, ports i = true → (graph.domains.get i).allows Glyph.blank = true)
    (valid : graph.Solution false pick) : graph.Solution false (erase ports pick) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases h : ports i = true
    · simpa [erase,h] using room i h
    · simpa [erase,h] using valid.1 i
  · intro e listed
    apply blankSides _ _ _ _ _ _ _ (valid.2.1 e listed)
    all_goals intro a; rcases a with ⟨x,y⟩; cases x <;> cases y <;> decide
  · intro e listed
    apply blankSides _ _ _ _ _ _ _ (valid.2.2 e listed)
    all_goals intro a; rcases a with ⟨x,y⟩; cases x <;> cases y <;> decide

def union (ports : Fin n → Bool) (a b : Pick n) : Pick n :=
  fun i => if ports i && (b i).below && (b i).above then b i else a i

private theorem union_binary (ports : Fin n → Bool) (a b : Pick n)
    (left : Binary ports a) (right : Binary ports b) :
    Binary ports (union ports a b) := by
  intro i visible
  unfold union
  split
  · exact right i visible
  · exact left i visible

private theorem union_pair {rel : Glyph → Glyph → Bool}
    (free : ∀ a b, (a = Glyph.blank ∨ a = both) → (b = Glyph.blank ∨ b = both) → rel a b = true)
    (ports : Fin n → Bool) (a b : Pick n) (x y : Fin n)
    (left : Binary ports a) (right : Binary ports b)
    (hidden : ∀ i, ports i = false → a i = b i)
    (aOk : rel (a x) (a y) = true) (bOk : rel (b x) (b y) = true) :
    rel (union ports a b x) (union ports a b y) = true := by
  cases hx : ports x <;> cases hy : ports y
  · simpa [union,hx,hy] using aOk
  · simp only [union,hx,hy,Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte]
    split
    · rw [hidden x hx]
      exact bOk
    · exact aOk
  · simp only [union,hx,hy,Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte]
    split
    · rw [hidden y hy]
      exact bOk
    · exact aOk
  · exact free _ _ (union_binary ports a b left right x hx) (union_binary ports a b left right y hy)

/-- Each fixed assignment of the auxiliary names is closed under taking
    the union of two admissible selections of blank-or-full ports. -/
theorem union_valid (graph : Graph n) (ports : Fin n → Bool) (a b : Pick n)
    (left : Binary ports a) (right : Binary ports b)
    (hidden : ∀ i, ports i = false → a i = b i)
    (validA : graph.Solution false a) (validB : graph.Solution false b) :
    graph.Solution false (union ports a b) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold union
    split
    · exact validB.1 i
    · exact validA.1 i
  · intro e listed
    apply union_pair _ ports a b e.1 e.2 left right hidden (validA.2.1 e listed) (validB.2.1 e listed)
    rintro x y (rfl | rfl) (rfl | rfl) <;> decide
  · intro e listed
    apply union_pair _ ports a b e.1 e.2 left right hidden (validA.2.2 e listed) (validB.2.2 e listed)
    rintro x y (rfl | rfl) (rfl | rfl) <;> decide

def bits (ports : Fin n → Bool) (pick : Pick n) : Fin n → Bool :=
  fun i => ports i && (pick i).below && (pick i).above

theorem union_bits (ports : Fin n → Bool) (a b : Pick n) (i : Fin n) :
    bits ports (union ports a b) i = (bits ports a i || bits ports b i) := by
  have same : union ports a b i = if bits ports b i then b i else a i := rfl
  change (ports i && (union ports a b i).below && (union ports a b i).above) = _
  rw [same]
  cases h : bits ports b i
  · simp [h,bits]
  · have on : (ports i && (b i).below && (b i).above) = true := h
    simp [h,on]

def Projected (graph : Graph n) (ports : Fin n → Bool) (selected : Fin n → Bool) : Prop :=
  ∃ pick, graph.Solution false pick ∧ Binary ports pick ∧ bits ports pick = selected

def Maximal (graph : Graph n) (ports : Fin n → Bool) (selected : Fin n → Bool) : Prop :=
  Projected graph ports selected ∧
    ∀ other, Projected graph ports other → (∀ i, selected i = true → other i = true) → other = selected

/-- Distinct maximal visible selections have distinct all-off completions. -/
theorem erase_distinguishes_maximal (graph : Graph n) (ports : Fin n → Bool)
    (a b : Pick n) (left : Binary ports a) (right : Binary ports b)
    (validA : graph.Solution false a) (validB : graph.Solution false b)
    (maxA : Maximal graph ports (bits ports a)) (maxB : Maximal graph ports (bits ports b))
    (same : erase ports a = erase ports b) : bits ports a = bits ports b := by
  have hidden (i : Fin n) (hidden : ports i = false) : a i = b i := by
    simpa [erase,hidden] using congrFun same i
  have validUnion := union_valid graph ports a b left right hidden validA validB
  have projects : Projected graph ports (bits ports (union ports a b)) :=
    ⟨_,validUnion,union_binary ports a b left right,rfl⟩
  have one := maxA.2 _ projects (fun i on => by simp [union_bits,on])
  have two := maxB.2 _ projects (fun i on => by simp [union_bits,on])
  exact one.symm.trans two


def EmptyCompletion (graph : Graph n) (ports : Fin n → Bool) :=
  { pick : Pick n // graph.Solution false pick ∧ ∀ i, ports i = true → pick i = Glyph.blank }

/-- The number of all-off completions bounds the number of maximal
    selections, for every Life named graph with these exposed glyphs. -/
theorem maximal_into_empty (graph : Graph n) (ports : Fin n → Bool)
    (room : ∀ i, ports i = true → (graph.domains.get i).allows Glyph.blank = true) :
    ∃ embedding : {selected // Maximal graph ports selected} → EmptyCompletion graph ports,
      ∀ a b, embedding a = embedding b → a = b := by
  classical
  let witness (selected : {s // Maximal graph ports s}) : Pick n := Classical.choose selected.property.1
  have verified (selected : {s // Maximal graph ports s}) :=
    Classical.choose_spec selected.property.1
  let embedding (selection : {s // Maximal graph ports s}) : EmptyCompletion graph ports :=
    ⟨erase ports (witness selection),erase_valid graph ports _ room (verified selection).1,
      fun i on => by simp [erase,on]⟩
  refine ⟨embedding,fun a b same => ?_⟩
  have max (selected : {s // Maximal graph ports s}) : Maximal graph ports (bits ports (witness selected)) := by
    rw [(verified selected).2.2]
    exact selected.property
  have equalBits := erase_distinguishes_maximal graph ports (witness a) (witness b)
    (verified a).2.1 (verified b).2.1 (verified a).1 (verified b).1 (max a) (max b) (congrArg Subtype.val same)
  apply Subtype.ext
  rw [(verified a).2.2,(verified b).2.2] at equalBits
  exact equalBits

end CVLab.DelayedBlocks.Dense.Named.LifeFibres

import CVLab.SignedAttainability

namespace CVLab

universe u

structure SignedStencil (Name : Type u) where
  center : SignedPort Name
  neighbors : List (SignedPort Name)

namespace SignedStencil

variable {Name : Type u}

def eval (rule : Rule) (bits : Name → Bool) (stencil : SignedStencil Name) : Bool :=
  rule (stencil.center.eval bits) (stencil.neighbors.countP (SignedPort.eval bits))

private def terms (stencil : SignedStencil Name) : List (SignedPort Name × Nat) :=
  (stencil.center,1) :: stencil.neighbors.map fun port => (port,2)

private theorem tally_neighbors (bits : Name → Bool) (neighbors : List (SignedPort Name)) :
    SignedPort.tally bits (neighbors.map fun port => (port,2)) =
      2 * neighbors.countP (SignedPort.eval bits) := by
  induction neighbors with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons,List.countP_cons,SignedPort.tally,List.sum_cons] at ih ⊢
    rw [ih]
    cases hit : head.eval bits <;> simp [hit] <;> omega

private theorem tally_terms (bits : Name → Bool) (stencil : SignedStencil Name) :
    SignedPort.tally bits stencil.terms =
      2 * stencil.neighbors.countP (SignedPort.eval bits) + bit (stencil.center.eval bits) := by
  have weights := tally_neighbors bits stencil.neighbors
  simp only [terms,SignedPort.tally,List.map_cons,List.sum_cons]
  change (if stencil.center.eval bits then 1 else 0) +
    SignedPort.tally bits (stencil.neighbors.map fun port => (port,2)) = _
  rw [weights]
  cases live : stencil.center.eval bits <;> simp [live,bit,Nat.add_comm]

private theorem tally_decode {count other : Nat} {center chosen : Bool}
    (same : 2 * count + bit center = 2 * other + bit chosen) : count = other ∧ center = chosen := by
  cases center <;> cases chosen <;> simp [bit] at same ⊢ <;> omega

variable [DecidableEq Name]

def names (stencil : SignedStencil Name) : List Name :=
  (SignedPort.weights stencil.terms).2.map SignedWeight.key

/-- The same weighted bit set encodes the center and neighbor count.
    Index 2*n+c uses the low bit for the center. -/
def possible (rule : Rule) (stencil : SignedStencil Name) (mask : Nat) (value : Bool) : Bool :=
  (List.range (stencil.neighbors.length+1)).any fun count =>
    [false,true].any fun center =>
      mask.testBit (2*count+bit center) && (rule center count == value)

def reachable (stencil : SignedStencil Name) (pins : Name → Option Bool) : Nat :=
  SignedPort.reachableWeight pins (SignedPort.weights stencil.terms)

theorem reachable_iff (rule : Rule) (stencil : SignedStencil Name) (pins : Name → Option Bool) (value : Bool) :
    stencil.possible rule (stencil.reachable pins) value = true ↔
      ∃ bits, SignedWeight.Admits pins bits ∧ stencil.eval rule bits = value := by
  simp only [possible,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨count,_,center,_,attainable,answer⟩
    obtain ⟨bits,pinned,tally⟩ := (SignedPort.reachableWeight_iff pins _ _).mp attainable
    rw [tally_terms] at tally
    obtain ⟨n,c⟩ := tally_decode tally
    refine ⟨bits,pinned,?_⟩
    simpa only [eval,n,c] using answer
  · rintro ⟨bits,pinned,answer⟩
    refine ⟨stencil.neighbors.countP (SignedPort.eval bits),?_,stencil.center.eval bits,by cases stencil.center.eval bits <;> simp,
      (SignedPort.reachableWeight_iff pins _ _).mpr ⟨bits,pinned,tally_terms bits stencil⟩,answer⟩
    exact Nat.lt_succ_of_le List.countP_le_length

@[nospecialize] def forced (rule : Rule) (stencil : SignedStencil Name) (pins : Name → Option Bool) : Option Bool :=
  let mask := stencil.reachable pins
  if stencil.possible rule mask false then
    if stencil.possible rule mask true then none else some false
  else some true

theorem forced_iff (rule : Rule) (stencil : SignedStencil Name) (pins : Name → Option Bool) (value : Bool) :
    stencil.forced rule pins = some value ↔
      ∀ bits, SignedWeight.Admits pins bits → stencil.eval rule bits = value := by
  have default : SignedWeight.Admits pins (fun name => (pins name).getD false) := by
    intro name v known
    simp [known]
  have existsSome : stencil.possible rule (stencil.reachable pins) false = true ∨
      stencil.possible rule (stencil.reachable pins) true = true := by
    let bits := fun name => (pins name).getD false
    cases result : stencil.eval rule bits
    · exact Or.inl ((reachable_iff rule stencil pins false).mpr ⟨bits,default,result⟩)
    · exact Or.inr ((reachable_iff rule stencil pins true).mpr ⟨bits,default,result⟩)
  have character :
      (∀ bits, SignedWeight.Admits pins bits → stencil.eval rule bits = value) ↔
        ¬ stencil.possible rule (stencil.reachable pins) (!value) = true := by
    constructor
    · intro all opposite
      obtain ⟨bits,pinned,result⟩ := (reachable_iff rule stencil pins (!value)).mp opposite
      have conflict := (all bits pinned).symm.trans result
      cases value <;> contradiction
    · intro absent bits pinned
      cases result : stencil.eval rule bits <;> cases value <;> try rfl
      all_goals
        exact False.elim (absent ((reachable_iff rule stencil pins _).mpr ⟨bits,pinned,result⟩))
  rw [character]
  cases value <;>
    cases low : stencil.possible rule (stencil.reachable pins) false <;>
    cases high : stencil.possible rule (stencil.reachable pins) true <;>
    simp_all [forced]

private def pinOne (name : Name) (value : Bool) (key : Name) : Option Bool :=
  if key = name then some value else none

private theorem admits_pinOne (name : Name) (value : Bool) (bits : Name → Bool) :
    SignedWeight.Admits (pinOne name value) bits ↔ bits name = value := by
  constructor
  · intro admits
    exact admits name value (by simp [pinOne])
  · intro reads key b linked
    by_cases same : key = name
    · subst key
      simpa [pinOne] using reads.trans (by simpa [pinOne] using linked)
    · simp [pinOne,same] at linked

private def readLiteral (rule : Rule) (stencil : SignedStencil Name) (name : Name) : Option (SignedPort Name) :=
  match stencil.forced rule (pinOne name false), stencil.forced rule (pinOne name true) with
  | some low, some high => if low = high then none else some (.lit name low)
  | _, _ => none

private theorem readLiteral_sound (rule : Rule) (stencil : SignedStencil Name) (name : Name)
    {answer : SignedPort Name} (reported : stencil.readLiteral rule name = some answer) :
    ∀ bits, stencil.eval rule bits = answer.eval bits := by
  unfold readLiteral at reported
  split at reported <;> try contradiction
  rename_i low high lowKnown highKnown
  split at reported <;> try contradiction
  rename_i distinct
  injection reported with same
  subst answer
  intro bits
  have left := (forced_iff rule stencil (pinOne name false) low).mp lowKnown
  have right := (forced_iff rule stencil (pinOne name true) high).mp highKnown
  cases input : bits name
  · simpa [SignedPort.eval,input] using left bits ((admits_pinOne ..).mpr input)
  · rw [SignedPort.eval,input,Bool.true_xor]
    exact (right bits ((admits_pinOne ..).mpr input)).trans (by cases low <;> cases high <;> simp_all)

private theorem readLiteral_complete (rule : Rule) (stencil : SignedStencil Name) (name : Name) (flip : Bool)
    (reads : ∀ bits, stencil.eval rule bits = (SignedPort.lit name flip).eval bits) :
    stencil.readLiteral rule name = some (.lit name flip) := by
  have known b : stencil.forced rule (pinOne name b) = some (Bool.xor b flip) := by
    apply (forced_iff ..).mpr
    intro bits pins
    rw [reads,SignedPort.eval,(admits_pinOne ..).mp pins]
  rw [readLiteral,known false,known true]
  cases flip <;> rfl

/-- Recognize all constant and single signed-variable outputs. Each trial
    works with attainable counts, without traversing the assignment space. -/
@[nospecialize] def simplify (rule : Rule) (stencil : SignedStencil Name) : Option (SignedPort Name) :=
  match stencil.forced rule (fun _ => none) with
  | some value => some (.const value)
  | none => stencil.names.findSome? (stencil.readLiteral rule)

theorem simplify_sound (rule : Rule) (stencil : SignedStencil Name) {answer : SignedPort Name}
    (reported : stencil.simplify rule = some answer) :
    ∀ bits, stencil.eval rule bits = answer.eval bits := by
  unfold simplify at reported
  split at reported
  · rename_i value known
    injection reported with same
    subst answer
    intro bits
    exact (forced_iff ..).mp known bits (by simp [SignedWeight.Admits])
  · obtain ⟨name,_,found⟩ := List.exists_of_findSome?_eq_some reported
    exact readLiteral_sound rule stencil name found

theorem simplify_complete (rule : Rule) (stencil : SignedStencil Name) (answer : SignedPort Name)
    (reads : ∀ bits, stencil.eval rule bits = answer.eval bits) :
    stencil.simplify rule = some answer := by
  cases answer with
  | const v =>
    have known : stencil.forced rule (fun _ => none) = some v :=
      (forced_iff ..).mpr (fun bits _ => reads bits)
    simp [simplify,known]
  | lit name flip =>
    have occurs : name ∈ stencil.names := by
      apply Classical.byContradiction
      intro hidden
      let first : Name → Bool := fun _ => false
      let second : Name → Bool := fun key => decide (key = name)
      have same (port : SignedPort Name) (found : port = stencil.center ∨ port ∈ stencil.neighbors) :
          port.eval first = port.eval second := by
        cases port with
        | const _ => rfl
        | lit key negated =>
          have other : key ≠ name := by
            intro equal
            subst key
            apply hidden
            rcases found with center | neighbor
            · exact SignedPort.mem_weights stencil.terms
                (show (SignedPort.lit name negated,1) ∈ stencil.terms by simp [terms,center.symm]) rfl
            · exact SignedPort.mem_weights stencil.terms
                (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,neighbor,rfl⟩)) rfl
          simp [SignedPort.eval,first,second,other]
      have count : stencil.neighbors.countP (SignedPort.eval first) =
          stencil.neighbors.countP (SignedPort.eval second) := by
        simp only [List.countP_eq_length_filter]
        exact congrArg List.length (List.filter_congr (fun p h => same p (Or.inr h)))
      have identical : stencil.eval rule first = stencil.eval rule second :=
        by rw [eval,same _ (Or.inl rfl),count]; rfl
      have conflict := (reads first).symm.trans (identical.trans (reads second))
      cases flip <;> simp [SignedPort.eval,first,second] at conflict
    have found := readLiteral_complete rule stencil name flip reads
    unfold simplify
    split
    · rename_i value known
      have both : ∀ bits, (SignedPort.const value).eval bits = (SignedPort.lit name flip).eval bits :=
        fun bits => ((forced_iff ..).mp known bits (by simp [SignedWeight.Admits])).symm.trans (reads bits)
      have conflict := SignedPort.eval_injective both
      contradiction
    · rename_i absent
      cases output : stencil.names.findSome? (stencil.readLiteral rule) with
      | none =>
        have missing := List.findSome?_eq_none_iff.mp output name occurs
        rw [found] at missing
        contradiction
      | some result =>
        have classified := simplify_sound rule stencil
          (show stencil.simplify rule = some result by simp only [simplify,absent,output])
        exact congrArg some (SignedPort.eval_injective (fun bits => (classified bits).symm.trans (reads bits)))

end SignedStencil

end CVLab

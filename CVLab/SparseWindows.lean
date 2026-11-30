import CVLab.WireLasso

namespace CVLab

open BoundaryMachine

variable {Symbol Visible Whole Projected : Type}

/-- Observers at a nonempty prefix: joint history, joint history without the first symbol, and the projection. -/
structure SparseWindowNode (Whole Projected : Type) where
  joint : Whole
  suffix : Whole
  projected : Projected
  deriving DecidableEq

variable (joint : BoundaryMachine Whole Symbol Bool) (projected : BoundaryMachine Projected Visible Bool)
variable (view : Symbol → Visible)

def sparseWindowStep (node : SparseWindowNode Whole Projected) (letter : Symbol) : SparseWindowNode Whole Projected :=
  ⟨joint.advance letter node.joint, joint.advance letter node.suffix,
    projected.advance (view letter) node.projected⟩

def sparseWindowAt (jointStart : Whole) (projectionStart : Projected) (word : List Symbol) :
    SparseWindowNode Whole Projected :=
  ⟨joint.run jointStart word, joint.run jointStart word.tail, projected.run projectionStart (word.map view)⟩

private theorem sparseWindowAt_append (jointStart : Whole) (projectionStart : Projected)
    (word : List Symbol) (nonempty : word ≠ []) (letter : Symbol) :
    sparseWindowAt joint projected view jointStart projectionStart (word ++ [letter]) =
      sparseWindowStep joint projected view (sparseWindowAt joint projected view jointStart projectionStart word) letter := by
  cases word with
  | nil => contradiction
  | cons first rest =>
    have tail : ((first :: rest) ++ [letter]).tail = (first :: rest).tail ++ [letter] := rfl
    simp only [sparseWindowAt, sparseWindowStep, List.map_append, List.map_cons, List.map_nil, joint.run_append,
      projected.run_append, tail, run]

variable [DecidableEq Whole] [DecidableEq Projected]

def retainSparseWindow (catalogue : Array (SparseWindowNode Whole Projected))
    (locate : SparseWindowNode Whole Projected → Option Nat) (state : SparseWindowNode Whole Projected) : Bool :=
  decide (state.joint = state.suffix) ||
    match (locate state).bind (fun i => catalogue[i]?) with
    | some stored => decide (stored = state)
    | none => false

private theorem retainSparseWindow_reasons (catalogue : Array (SparseWindowNode Whole Projected))
    (locate : SparseWindowNode Whole Projected → Option Nat) (state : SparseWindowNode Whole Projected)
    (kept : retainSparseWindow catalogue locate state = true) :
    state.joint = state.suffix ∨ state ∈ catalogue.toList := by
  simp only [retainSparseWindow, Bool.or_eq_true] at kept
  rcases kept with sync | equal
  · exact .inl (of_decide_eq_true sync)
  · right
    cases found : locate state with
    | none => simp [found] at equal
    | some i =>
      rw [found] at equal
      change (match catalogue[i]? with | some stored => decide (stored = state) | none => false) = true at equal
      cases value : catalogue[i]? with
      | none => simp [value] at equal
      | some stored =>
        have eq : stored = state := by simpa only [value, decide_eq_true_eq] using equal
        exact Array.mem_toList.mpr (eq ▸ Array.mem_of_getElem? value)

variable (letters : Whole → List Symbol)

@[nospecialize] def checkSparseWindowRows (catalogue : Array (SparseWindowNode Whole Projected))
    (locate : SparseWindowNode Whole Projected → Option Nat) : Bool :=
  catalogue.toList.all fun node =>
    (letters node.suffix).all fun letter =>
      let next := sparseWindowStep joint projected view node letter
      if joint.emit next.joint then retainSparseWindow catalogue locate next
      else !(joint.emit next.suffix && projected.emit next.projected)

@[nospecialize] def checkSparseWindowRootsOn (catalogue : Array (SparseWindowNode Whole Projected))
    (locate : SparseWindowNode Whole Projected → Option Nat) (bound : Nat)
    (wholeStart : Whole) (projectionStart : Projected) (firstLetters : List Symbol) : Bool :=
  let rec extend (fuel : Nat) (node : SparseWindowNode Whole Projected) : Bool :=
    match fuel with
    | 0 => retainSparseWindow catalogue locate node
    | steps + 1 => (letters node.joint).all fun symbol =>
      let next := sparseWindowStep joint projected view node symbol
      !joint.emit next.joint || extend steps next
  firstLetters.all fun first =>
    let firstNode := sparseWindowAt joint projected view wholeStart projectionStart [first]
    !joint.emit firstNode.joint || extend (bound - 1) firstNode

def checkSparseWindowRoots (catalogue : Array (SparseWindowNode Whole Projected))
    (locate : SparseWindowNode Whole Projected → Option Nat) (bound : Nat)
    (wholeStart : Whole) (projectionStart : Projected) : Bool :=
  checkSparseWindowRootsOn joint projected view letters catalogue locate bound wholeStart projectionStart (letters wholeStart)

theorem checkSparseWindowRoots_cover (catalogue : Array (SparseWindowNode Whole Projected))
    (locate : SparseWindowNode Whole Projected → Option Nat) (bound : Nat) (wholeStart : Whole) (projectionStart : Projected)
    (blocks : List (List Symbol))
    (cover : ∀ first ∈ letters wholeStart, ∃ block ∈ blocks, first ∈ block)
    (checked : ∀ block ∈ blocks,
      checkSparseWindowRootsOn joint projected view letters catalogue locate bound wholeStart projectionStart block = true) :
    checkSparseWindowRoots joint projected view letters catalogue locate bound wholeStart projectionStart = true := by
  apply List.all_eq_true.mpr
  intro first member
  obtain ⟨block, listed, found⟩ := cover first member
  exact List.all_eq_true.mp (checked block listed) first found

private theorem extends_kept (covers : ∀ state symbol, joint.emit (joint.advance symbol state) = true → symbol ∈ letters state)
    (catalogue : Array (SparseWindowNode Whole Projected)) (locate : SparseWindowNode Whole Projected → Option Nat)
    (wholeStart : Whole) (projectionStart : Projected) (word more : List Symbol) (nonempty : word ≠ [])
    (every : ∀ part : List Symbol, part <+: more → joint.emit (joint.run wholeStart (word ++ part)) = true)
    (checked : checkSparseWindowRootsOn.extend joint projected view letters catalogue locate more.length
      (sparseWindowAt joint projected view wholeStart projectionStart word) = true) :
    retainSparseWindow catalogue locate (sparseWindowAt joint projected view wholeStart projectionStart (word ++ more)) = true := by
  induction more generalizing word with
  | nil => simpa using checked
  | cons first rest ih =>
    let node := sparseWindowAt joint projected view wholeStart projectionStart word
    let next := sparseWindowStep joint projected view node first
    have step : sparseWindowAt joint projected view wholeStart projectionStart (word ++ [first]) = next :=
      sparseWindowAt_append joint projected view wholeStart projectionStart word nonempty first
    have safe : joint.emit next.joint = true := by
      rw [← step]
      exact every [first] ⟨rest, rfl⟩
    have allowed : first ∈ letters node.joint := covers _ _ safe
    have row := List.all_eq_true.mp checked first allowed
    have remaining : checkSparseWindowRootsOn.extend joint projected view letters catalogue locate rest.length next = true := by
      simpa [next, node, safe] using row
    have newPrefixes (part : List Symbol) (isPrefix : part <+: rest) :
        joint.emit (joint.run wholeStart ((word ++ [first]) ++ part)) = true := by
      obtain ⟨trailing, rfl⟩ := isPrefix
      have legal := every (first :: part) ⟨trailing, rfl⟩
      simpa only [List.append_assoc, List.singleton_append] using legal
    have keep := ih (word ++ [first]) (by simp) newPrefixes (by rwa [step])
    simpa only [List.append_assoc, List.singleton_append] using keep

private theorem sparse_checked_root (covers : ∀ state symbol, joint.emit (joint.advance symbol state) = true → symbol ∈ letters state)
    (catalogue : Array (SparseWindowNode Whole Projected)) (locate : SparseWindowNode Whole Projected → Option Nat)
    (wholeStart : Whole) (projectionStart : Projected) (bound : Nat)
    (checked : checkSparseWindowRoots joint projected view letters catalogue locate bound wholeStart projectionStart = true)
    (word : List Symbol) (size : word.length = bound) (positive : 0 < bound)
    (legal : ∀ part : List Symbol, part <+: word → joint.emit (joint.run wholeStart part) = true) :
    retainSparseWindow catalogue locate (sparseWindowAt joint projected view wholeStart projectionStart word) = true := by
  cases word with
  | nil => simp at size; omega
  | cons first rest =>
    let node := sparseWindowAt joint projected view wholeStart projectionStart [first]
    have live : joint.emit node.joint = true := legal [first] ⟨rest, rfl⟩
    have root := List.all_eq_true.mp checked first (covers _ _ live)
    have fuel : bound - 1 = rest.length := by simp only [List.length_cons] at size; omega
    have extension : checkSparseWindowRootsOn.extend joint projected view letters catalogue locate rest.length node = true := by
      change (!joint.emit node.joint ||
        checkSparseWindowRootsOn.extend joint projected view letters catalogue locate (bound - 1) node) = true at root
      simpa [fuel, live] using root
    exact extends_kept joint projected view letters covers catalogue locate wholeStart projectionStart [first] rest (by simp)
      (fun p inside => legal ([first] ++ p) (by obtain ⟨tail, rfl⟩ := inside; exact ⟨tail, rfl⟩)) extension

private theorem sparse_step_controls (covers : ∀ state symbol, joint.emit (joint.advance symbol state) = true → symbol ∈ letters state)
    (catalogue : Array (SparseWindowNode Whole Projected)) (locate : SparseWindowNode Whole Projected → Option Nat)
    (checked : checkSparseWindowRows joint projected view letters catalogue locate = true)
    (node : SparseWindowNode Whole Projected) (kept : retainSparseWindow catalogue locate node = true) (symbol : Symbol) :
    let next := sparseWindowStep joint projected view node symbol
    joint.emit next.suffix = true →
      (joint.emit next.joint = true → retainSparseWindow catalogue locate next = true) ∧
      (projected.emit next.projected = true → joint.emit next.joint = true) := by
  let next := sparseWindowStep joint projected view node symbol
  change joint.emit next.suffix = true →
    (joint.emit next.joint = true → retainSparseWindow catalogue locate next = true) ∧
    (projected.emit next.projected = true → joint.emit next.joint = true)
  intro suffix
  rcases retainSparseWindow_reasons catalogue locate node kept with synced | listed
  · have remains : next.joint = next.suffix := congrArg (joint.advance symbol) synced
    exact ⟨fun _ => by simp [retainSparseWindow, remains], fun _ => remains ▸ suffix⟩
  · have checkedRow := List.all_eq_true.mp checked node listed
    have row := List.all_eq_true.mp checkedRow symbol (covers _ _ suffix)
    change (if joint.emit next.joint then retainSparseWindow catalogue locate next
      else !(joint.emit next.suffix && projected.emit next.projected)) = true at row
    constructor
    · intro live
      simpa [live] using row
    · intro observed
      by_cases live : joint.emit next.joint = true
      · exact live
      · simp [live, suffix, observed] at row

private theorem minimal_factor_exists (language : List Symbol → Prop) (word : List Symbol) (illegal : ¬ language word) :
    ∃ factor, factor <:+: word ∧ MinimallyForbidden language factor := by
  have descend : ∀ length (w : List Symbol), w.length = length → ¬ language w →
      ∃ factor, factor <:+: w ∧ MinimallyForbidden language factor := by
    intro length
    induction length using Nat.strongRecOn with
    | ind length shorter =>
      intro w len rejected
      classical
      by_cases within : ∃ x, x <:+: w ∧ x.length < length ∧ ¬ language x
      · obtain ⟨x, contained, small, bad⟩ := within
        obtain ⟨factor, inside, minimal⟩ := shorter x.length small x rfl bad
        exact ⟨factor, inside.trans contained, minimal⟩
      · refine ⟨w, List.infix_rfl, rejected, fun factor inside short => ?_⟩
        exact Classical.byContradiction fun bad => within ⟨factor, inside, len ▸ short, bad⟩
  exact descend word.length word rfl illegal

/-- A checked sparse catalogue yields arbitrary-length completeness. Equal joint and suffix states need no rows. -/
theorem sparseWindow_complete (wholeStart : Whole) (projectionStart : Projected)
    (language : List Symbol → Prop)
    (closed : ∀ a w, a <:+: w → language w → language a)
    (jointExact : ∀ word, joint.emit (joint.run wholeStart word) = true ↔ language word)
    (projectionExact : ∀ word, projected.emit (projected.run projectionStart word) = true ↔ ProjectsTo language view word)
    (covers : ∀ state symbol, joint.emit (joint.advance symbol state) = true → symbol ∈ letters state)
    (catalogue : Array (SparseWindowNode Whole Projected)) (locate : SparseWindowNode Whole Projected → Option Nat)
    (bound : Nat) (positive : 0 < bound)
    (roots : checkSparseWindowRoots joint projected view letters catalogue locate bound wholeStart projectionStart = true)
    (rows : checkSparseWindowRows joint projected view letters catalogue locate = true) :
    WindowComplete language [view] bound := by
  let atWord := sparseWindowAt joint projected view wholeStart projectionStart
  have monitored : ∀ word, bound ≤ word.length → language word →
      retainSparseWindow catalogue locate (atWord word) = true := by
    intro word
    induction word using append_induction with
    | base => intro size; simp at size; omega
    | step word symbol ih =>
      intro size legal
      by_cases equal : (word ++ [symbol]).length = bound
      · apply sparse_checked_root joint projected view letters covers catalogue locate wholeStart projectionStart
          bound roots _ equal positive
        intro part contained
        exact (jointExact part).mpr (closed part (word ++ [symbol]) contained.isInfix legal)
      · have sizeBefore : bound ≤ word.length := by simp only [List.length_append, List.length_singleton] at size equal; omega
        have nonempty : word ≠ [] := by intro empty; simp [empty] at sizeBefore; omega
        have keeps := ih sizeBefore (closed word _ (List.prefix_append word [symbol]).isInfix legal)
        have update : atWord (word ++ [symbol]) = sparseWindowStep joint projected view (atWord word) symbol :=
          sparseWindowAt_append joint projected view wholeStart projectionStart word nonempty symbol
        have before : joint.emit (atWord (word ++ [symbol])).joint = true := (jointExact _).mpr legal
        have after : joint.emit (atWord (word ++ [symbol])).suffix = true :=
          (jointExact _).mpr (closed _ _ (List.tail_suffix _).isInfix legal)
        rw [update] at before after ⊢
        exact (sparse_step_controls joint projected view letters covers catalogue locate rows (atWord word) keeps symbol after).1 before
  intro word
  constructor
  · intro legal
    exact ⟨fun factor contained _ => closed factor word contained legal, fun kept _ => ⟨word, legal, rfl⟩⟩
  · rintro ⟨windows, keeps⟩
    apply Classical.byContradiction
    intro rejected
    obtain ⟨factor, inside, illegal, proper⟩ := minimal_factor_exists language word rejected
    have longer : bound < factor.length := by
      apply Nat.lt_of_not_ge
      exact fun short => illegal (windows factor inside short)
    have visible : ProjectsTo language view (factor.map view) := by
      obtain ⟨witness, lawful, labels⟩ := keeps view (by simp)
      obtain ⟨left, right, equal⟩ := inside.map view
      rw [← labels, List.append_assoc] at equal
      obtain ⟨front, remaining, split, _, m⟩ := List.append_eq_map_iff.mp equal
      obtain ⟨localWord, tail, rfl, reports, _⟩ := List.map_eq_append_iff.mp m
      exact ⟨localWord, closed _ _ ⟨front, tail, by simpa only [List.append_assoc] using split.symm⟩ lawful, reports⟩
    rcases List.eq_nil_or_concat factor with rfl | ⟨head, last, rfl⟩
    · simp at longer
    · simp only [List.concat_eq_append] at longer illegal proper visible
      have headSize : bound ≤ head.length := by simp only [List.length_append, List.length_singleton] at longer; omega
      have nonempty : head ≠ [] := by intro empty; simp [empty] at headSize; omega
      have acceptHead : language head := proper head (List.prefix_append head [last]).isInfix (by simp)
      have acceptsTail : language (head ++ [last]).tail :=
        proper _ (List.tail_suffix _).isInfix (by cases head <;> simp)
      have tracked := monitored head headSize acceptHead
      have update : atWord (head ++ [last]) = sparseWindowStep joint projected view (atWord head) last :=
        sparseWindowAt_append joint projected view wholeStart projectionStart head nonempty last
      have suffix : joint.emit (atWord (head ++ [last])).suffix = true := (jointExact _).mpr acceptsTail
      have acceptedView : projected.emit (atWord (head ++ [last])).projected = true := (projectionExact _).mpr visible
      rw [update] at suffix acceptedView
      have final := (sparse_step_controls joint projected view letters covers catalogue locate rows
        (atWord head) tracked last suffix).2 acceptedView
      rw [← update] at final
      exact illegal ((jointExact _).mp final)

end CVLab

import CVLab.SignedSeamGraph

namespace CVLab

structure SignedEdge (size : Nat) where
  first : Fin size
  second : Fin size
  parity : Bool

abbrev SignedLabels (size : Nat) := Vector (Fin size × Bool) size

namespace SignedLabels

variable {size : Nat}

def root (labels : SignedLabels size) (port : Fin size) : Fin size := labels[port.val].1
def phase (labels : SignedLabels size) (port : Fin size) : Bool := labels[port.val].2

def interface (labels : SignedLabels size) : SignedInterface (Fin size) (Fin size) :=
  fun port => .lit (labels.root port) (labels.phase port)

def initial (size : Nat) : SignedLabels size := Vector.ofFn (fun port => (port,false))

def relabel (labels : SignedLabels size) (old new : Fin size) (flip : Bool) : SignedLabels size :=
  Vector.ofFn fun port =>
    if labels.root port = old then (new,Bool.xor (labels.phase port) flip)
    else (labels.root port,labels.phase port)

private def replacement (old new : Fin size) (flip : Bool) : SignedInterface (Fin size) (Fin size) :=
  fun root => if root = old then .lit new flip else .lit root false

private theorem relabel_interface (labels : SignedLabels size) (old new : Fin size) (flip : Bool) :
    (labels.relabel old new flip).interface = SignedInterface.substitute (replacement old new flip) labels.interface := by
  funext port
  by_cases changeRoot : labels.root port = old
  all_goals
    simp only [interface,relabel,root,phase,Vector.getElem_ofFn,SignedInterface.substitute,replacement,
      SignedPort.subst] at changeRoot ⊢
    simp [changeRoot,SignedPort.negateIf,Bool.xor_comm]

def addEdge (labels : SignedLabels size) (edge : SignedEdge size) : Option (SignedLabels size) :=
  let left := labels.root edge.first
  let right := labels.root edge.second
  let across := Bool.xor (labels.phase edge.first) (labels.phase edge.second)
  if left = right then
    if across = edge.parity then some labels else none
  else some (labels.relabel right left (Bool.xor across edge.parity))

private theorem edge_value (labels : SignedLabels size) (roots : Fin size → Bool) (bits : Fin size → Bool)
    (reads : labels.interface.reads roots bits) (edge : SignedEdge size) :
    Bool.xor (bits edge.first) (bits edge.second) = edge.parity ↔
      roots (labels.root edge.second) =
        Bool.xor (roots (labels.root edge.first)) (Bool.xor
          (Bool.xor (labels.phase edge.first) (labels.phase edge.second)) edge.parity) := by
  rw [reads edge.first,reads edge.second]
  simp only [interface,SignedPort.eval]
  have identity : ∀ a b x y p : Bool, Bool.xor (Bool.xor a x) (Bool.xor b y) = p ↔
      b = Bool.xor a (Bool.xor (Bool.xor x y) p) := by decide
  exact identity _ _ _ _ _

private theorem linked_pair (labels : SignedLabels size) (roots bits : Fin size → Bool)
    (reads : labels.interface.reads roots bits) (first second : Fin size)
    (shared : labels.root first = labels.root second) :
    Bool.xor (bits first) (bits second) = Bool.xor (labels.phase first) (labels.phase second) := by
  rw [reads first,reads second]
  simp only [interface,SignedPort.eval,shared]
  have cancel : ∀ x y z : Bool, Bool.xor (Bool.xor x y) (Bool.xor x z) = Bool.xor y z := by decide
  exact cancel _ _ _

/-- An update either detects a contradictory parity or eliminates one
    independent name, retaining every solution of the enlarged graph. -/
theorem addEdge_iff (labels : SignedLabels size) (edge : SignedEdge size) (bits : Fin size → Bool) :
    (∃ next, labels.addEdge edge = some next ∧ next.interface.realizable bits) ↔
      labels.interface.realizable bits ∧ Bool.xor (bits edge.first) (bits edge.second) = edge.parity := by
  let left := labels.root edge.first
  let right := labels.root edge.second
  let phases := Bool.xor (labels.phase edge.first) (labels.phase edge.second)
  let newPhase := Bool.xor phases edge.parity
  by_cases joined : left = right
  · have one (realizes : labels.interface.realizable bits) :
        Bool.xor (bits edge.first) (bits edge.second) = phases := by
      obtain ⟨names,reads⟩ := realizes
      exact linked_pair labels names bits reads _ _ joined
    by_cases satisfied : phases = edge.parity
    · have update : labels.addEdge edge = some labels := by
        simp only [addEdge]
        exact by rw [if_pos joined,if_pos satisfied]
      rw [update]
      constructor
      · rintro ⟨next,same,realizes⟩
        cases same
        exact ⟨realizes,(one realizes).trans satisfied⟩
      · rintro ⟨realizes,_⟩
        exact ⟨labels,rfl,realizes⟩
    · have update : labels.addEdge edge = none := by
        simp only [addEdge]
        exact by rw [if_pos joined,if_neg satisfied]
      rw [update]
      constructor
      · rintro ⟨_,impossible,_⟩
        contradiction
      · rintro ⟨realizes,agrees⟩
        exact False.elim (satisfied ((one realizes).symm.trans agrees))
  · have before : labels.addEdge edge = some (labels.relabel right left newPhase) := by
      unfold addEdge
      rw [if_neg joined]
    rw [before]
    constructor
    · rintro ⟨next,known,realizes⟩
      cases known
      obtain ⟨newRoots,description⟩ := realizes
      rw [relabel_interface] at description
      obtain ⟨oldRoots,tie,reads⟩ := (SignedInterface.substitute_reads_iff _ _ newRoots _).mp description
      refine ⟨⟨oldRoots,reads⟩,(edge_value labels oldRoots bits reads edge).mpr ?_⟩
      change oldRoots right = Bool.xor (oldRoots left) newPhase
      rw [tie right,tie left]
      simp [replacement,joined,SignedPort.eval]
    · rintro ⟨⟨oldRoots,reads⟩,satisfies⟩
      refine ⟨_,rfl,oldRoots,?_⟩
      rw [relabel_interface]
      apply (SignedInterface.substitute_reads_iff _ _ oldRoots _).mpr
      refine ⟨oldRoots,?_,reads⟩
      intro key
      by_cases merged : key = right
      · subst key
        have fixed := (edge_value labels oldRoots bits reads edge).mp satisfies
        change oldRoots right = (if right = right then SignedPort.lit left newPhase else .lit right false).eval oldRoots
        rw [if_pos rfl]
        exact fixed
      · simp [replacement,merged,SignedPort.eval]

private def applyEdges (labels : SignedLabels size) (edges : List (SignedEdge size)) :
    Option (SignedLabels size) :=
  edges.foldl (fun table edge => table.bind fun next => next.addEdge edge) (some labels)

private theorem applyEdges_none (edges : List (SignedEdge size)) :
    edges.foldl (fun table edge => table.bind fun (next : SignedLabels size) => next.addEdge edge) none = none := by
  induction edges with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem applyEdges_iff (labels : SignedLabels size) (edges : List (SignedEdge size))
    (bits : Fin size → Bool) :
    (∃ next, labels.applyEdges edges = some next ∧ next.interface.realizable bits) ↔
      labels.interface.realizable bits ∧
        ∀ edge ∈ edges, Bool.xor (bits edge.first) (bits edge.second) = edge.parity := by
  induction edges generalizing labels with
  | nil => simp [applyEdges]
  | cons head rest ih =>
    cases result : labels.addEdge head with
    | none =>
      have impossible : ¬ (labels.interface.realizable bits ∧
          Bool.xor (bits head.first) (bits head.second) = head.parity) := by
        intro both
        obtain ⟨_,found,_⟩ := (addEdge_iff labels head bits).mpr both
        rw [result] at found
        contradiction
      have no : labels.applyEdges (head :: rest) = none := by
        change rest.foldl _ (labels.addEdge head) = none
        rw [result,applyEdges_none]
      rw [no]
      constructor
      · rintro ⟨_,empty,_⟩
        contradiction
      · rintro ⟨realizable,all⟩
        exact False.elim (impossible ⟨realizable,all head List.mem_cons_self⟩)
    | some next =>
      have answers : labels.applyEdges (head :: rest) = next.applyEdges rest := by
        change rest.foldl _ (labels.addEdge head) = rest.foldl _ (some next)
        rw [result]
      have headIff : next.interface.realizable bits ↔ labels.interface.realizable bits ∧
          Bool.xor (bits head.first) (bits head.second) = head.parity := by
        simpa [result] using addEdge_iff labels head bits
      rw [answers,ih,headIff]
      simp [List.forall_mem_cons,and_assoc]

/-- The finite solver scans the edge list. Only a merge scans the labels. -/
def solve (size : Nat) (edges : List (SignedEdge size)) : Option (SignedLabels size) :=
  (initial size).applyEdges edges

theorem solve_iff (size : Nat) (edges : List (SignedEdge size)) (bits : Fin size → Bool) :
    (∃ labels, solve size edges = some labels ∧ labels.interface.realizable bits) ↔
      ∀ edge ∈ edges, Bool.xor (bits edge.first) (bits edge.second) = edge.parity := by
  unfold solve
  rw [applyEdges_iff]
  have initialRealizes : (initial size).interface.realizable bits := by
    refine ⟨bits,?_⟩
    intro port
    simp [interface,initial,root,phase,SignedPort.eval,Bool.xor_false]
  simp [initialRealizes]

/-- An accepted graph can be projected by reading only its visible labels. -/
theorem solve_project_iff {Visible : Type} (size : Nat) (edges : List (SignedEdge size))
    (expose : Visible → Fin size) (values : Visible → Bool) :
    (∃ labels, solve size edges = some labels ∧
      SignedInterface.realizable (labels.interface ∘ expose) values) ↔
    ∃ bits : Fin size → Bool, (∀ edge ∈ edges, Bool.xor (bits edge.first) (bits edge.second) = edge.parity) ∧
      ∀ port, bits (expose port) = values port := by
  constructor
  · rintro ⟨labels,compiled,projects⟩
    obtain ⟨bits,holds,observes⟩ := (SignedInterface.projection_iff _ _ _).mp projects
    exact ⟨bits,(solve_iff size edges bits).mp ⟨labels,compiled,holds⟩,observes⟩
  · rintro ⟨bits,solution,agrees⟩
    obtain ⟨labels,compiled,holds⟩ := (solve_iff size edges bits).mpr solution
    exact ⟨labels,compiled,(SignedInterface.projection_iff _ _ _).mpr ⟨bits,holds,agrees⟩⟩

private theorem finRange_mem (item : Fin size) : item ∈ List.finRange size :=
  List.mem_ofFn.mpr ⟨item,rfl⟩

private theorem finRange_nodup (size : Nat) : (List.finRange size).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro first second a b ordered same
  rw [List.getElem_finRange,List.getElem_finRange] at same
  have equal := congrArg Fin.val same
  change first = second at equal
  omega

def names (labels : SignedLabels size) (ports : List (Fin size)) : List (Fin size) :=
  (List.finRange size).filter (fun name => ports.any (fun port => labels.root port == name))

theorem names_iff (labels : SignedLabels size) (ports : List (Fin size)) (name : Fin size) :
    name ∈ labels.names ports ↔ ∃ port ∈ ports, labels.root port = name := by
  simp [names,finRange_mem,List.any_eq_true]

private theorem relabel_root (labels : SignedLabels size) (old new : Fin size) (flip : Bool) (port : Fin size) :
    (labels.relabel old new flip).root port = if labels.root port = old then new else labels.root port := by
  simp only [relabel,root,Vector.getElem_ofFn]
  split <;> rfl

theorem relabel_removes_name (labels : SignedLabels size) (old new : Fin size) (flip : Bool)
    (different : old ≠ new) (oldUsed : old ∈ labels.names (List.finRange size))
    (newUsed : new ∈ labels.names (List.finRange size)) :
    ((labels.relabel old new flip).names (List.finRange size)).length + 1 =
      (labels.names (List.finRange size)).length := by
  let ports := List.finRange size
  have distinct : (labels.names ports).Nodup := List.filter_sublist.nodup (finRange_nodup size)
  have structural : (labels.relabel old new flip).names ports = (labels.names ports).erase old := by
    rw [List.Nodup.erase_eq_filter distinct]
    unfold names
    rw [List.filter_filter]
    apply List.filter_congr
    intro name _
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne]
    constructor
    · rintro ⟨port,listed,found⟩
      rw [relabel_root] at found
      by_cases replaced : labels.root port = old
      · rw [if_pos replaced] at found
        exact ⟨found ▸ Ne.symm different,(names_iff ..).mp (found ▸ newUsed)⟩
      · rw [if_neg replaced] at found
        exact ⟨found ▸ replaced,⟨port,listed,found⟩⟩
    · rintro ⟨kept,port,listed,found⟩
      exact ⟨port,listed,by rw [relabel_root,found,if_neg kept]⟩
  rw [structural,List.length_erase_of_mem oldUsed]
  have nonempty := List.length_pos_of_mem oldUsed
  omega

/-- The public projection keeps exactly the independent names appearing
    at visible ports. Each assignment of these names gives a unique
    output, and each feasible output has a unique such assignment. -/
def decodeVisible (labels : SignedLabels size) (ports : List (Fin size))
    (bits : {name : Fin size // name ∈ labels.names ports} → Bool) :
    {port : Fin size // port ∈ ports} → Bool :=
  fun port => Bool.xor (bits ⟨labels.root port.val,(names_iff ..).mpr ⟨port.val,port.property,rfl⟩⟩)
    (labels.phase port.val)

theorem visible_free_names (labels : SignedLabels size) (ports : List (Fin size))
    (values : {port : Fin size // port ∈ ports} → Bool) :
    SignedInterface.realizable (fun port => labels.interface port.val) values ↔
      ∃ bits, labels.decodeVisible ports bits = values := by
  constructor
  · rintro ⟨bits,reads⟩
    exact ⟨fun name => bits name.val,funext (fun port => (reads port).symm)⟩
  · rintro ⟨bits,same⟩
    let extension (name : Fin size) : Bool :=
      if present : name ∈ labels.names ports then bits ⟨name,present⟩ else false
    refine ⟨extension,?_⟩
    intro port
    have agrees := (congrFun same port).symm
    simpa only [decodeVisible,interface,SignedPort.eval,extension,
      dif_pos ((names_iff ..).mpr ⟨port.val,port.property,rfl⟩)] using agrees

theorem visible_free_names_unique (labels : SignedLabels size) (ports : List (Fin size))
    {left right : {name : Fin size // name ∈ labels.names ports} → Bool}
    (same : labels.decodeVisible ports left = labels.decodeVisible ports right) : left = right := by
  funext name
  obtain ⟨port,present,root⟩ := (names_iff ..).mp name.property
  have atPort := congrFun same ⟨port,present⟩
  have matched : (⟨labels.root port,(names_iff ..).mpr ⟨port,present,rfl⟩⟩ :
      {name : Fin size // name ∈ labels.names ports}) = name := Subtype.ext root
  change Bool.xor (left _) _ = Bool.xor (right _) _ at atPort
  rw [matched] at atPort
  exact Bool.xor_left_inj.mp atPort

end SignedLabels

end CVLab

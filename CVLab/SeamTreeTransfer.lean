import CVLab.SeamCountTransfer

namespace CVLab.ContiguousSeam.CountTransfer

mutual
  /-- Internal junctions bind a common two-bit endpoint for every incident
      segment. Subtrees supply independent local column witnesses. -/
  inductive Junction where
    | node (accepted : Pair → Bool) (children : Branches)

  inductive Branches where
    | empty
    | add (segment : List CountSpec) (child : Junction) (siblings : Branches)
end

def pass (t : Transfer) (m : Message) : Message :=
  tabulateMessage fun root => searchPair fun child => read t root child && readMessage m child

def intersect (a b : Message) : Message :=
  tabulateMessage fun root => readMessage a root && readMessage b root

mutual
  def Junction.compile : Junction → Message
    | .node accepted branches => intersect (tabulateMessage accepted) branches.compile

  def Branches.compile : Branches → Message
    | .empty => tabulateMessage (fun _ => true)
    | .add segment child siblings => intersect (pass (scan segment) child.compile) siblings.compile
end

def SegmentFits (segment : List CountSpec) (start finish : Pair) : Prop :=
  ∃ port : Port segment.length,
    edgeBits port.getLsbD 0 = start ∧ edgeBits port.getLsbD segment.length = finish ∧
    ∀ i : Fin segment.length, segment[i] (signature port i) = true

mutual
  def Junction.Realizes : Junction → Pair → Prop
    | .node accepted branches, root => accepted root = true ∧ branches.Realizes root

  def Branches.Realizes : Branches → Pair → Prop
    | .empty, _ => True
    | .add segment child siblings, root =>
      (∃ finish, SegmentFits segment root finish ∧ child.Realizes finish) ∧ siblings.Realizes root
end

mutual
  /-- Each compiled entry has an independent witness on every segment,
      with all incidences agreeing at the named endpoint. -/
  theorem Junction.compile_exact (tree : Junction) (root : Pair) :
      readMessage tree.compile root = true ↔ tree.Realizes root := by
    cases tree with
    | node accepted branches =>
      simp only [Junction.compile,Junction.Realizes,intersect,read_tabulate_message,Bool.and_eq_true_iff,
        Branches.compile_exact branches root]

  theorem Branches.compile_exact (branches : Branches) (root : Pair) :
      readMessage branches.compile root = true ↔ branches.Realizes root := by
    cases branches with
    | empty =>
      simp only [Branches.compile,Branches.Realizes,read_tabulate_message]
    | add segment child siblings =>
      simp only [Branches.compile,Branches.Realizes,intersect,pass,read_tabulate_message,
        Bool.and_eq_true_iff,searchPair_exact,scan_signatures,SegmentFits,
        Junction.compile_exact child,Branches.compile_exact siblings root]
end

def Junction.feasible (tree : Junction) : Bool :=
  let message := tree.compile
  searchPair (readMessage message)

theorem Junction.feasible_exact (tree : Junction) :
    tree.feasible = true ↔ ∃ root, tree.Realizes root := by
  simp only [Junction.feasible,searchPair_exact,Junction.compile_exact]

/-- A segment replacement can change its length and internal reads
    while retaining both endpoint types. -/
theorem branch_replace (segment replacement : List CountSpec) (same : scan segment = scan replacement)
    (child : Junction) (siblings : Branches) :
    (Branches.add segment child siblings).compile = (Branches.add replacement child siblings).compile := by
  simp only [Branches.compile,same]

/-- Serial composition can be flattened before any branch is attached. -/
theorem pass_pass (left right : Transfer) (child : Message) :
    pass left (pass right child) = pass (join left right) child := by
  unfold pass
  congr 1
  funext root
  apply Bool.eq_iff_iff.mpr
  simp only [searchPair_exact,Bool.and_eq_true_iff,read_tabulate_message,read_join]
  constructor
  · rintro ⟨middle,start,finish,last,accepted⟩
    exact ⟨finish,⟨middle,start,last⟩,accepted⟩
  · rintro ⟨finish,⟨middle,start,last⟩,accepted⟩
    exact ⟨middle,start,finish,last,accepted⟩

end CVLab.ContiguousSeam.CountTransfer

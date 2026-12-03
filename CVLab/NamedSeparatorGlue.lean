import CVLab.NamedTreeRestrictions

namespace CVLab.NamedSeparatorGlue

open NamedTreeCounts (Code Counted)

structure Edge (d : Nat) (V : Type) where
  source : V
  target : V
  weight : Fin d → Fin d → Nat

def Edge.map (f : V → W) (edge : Edge d V) : Edge d W :=
  ⟨f edge.source,f edge.target,edge.weight⟩

abbrev Piece (d k r m : Nat) := Fin m → Edge d (Fin k ⊕ Fin r)

def edgeWeight (edge : Edge d V) (pick : V → Fin d) : Nat :=
  edge.weight (pick edge.source) (pick edge.target)

structure Witness (P : Piece d k r m) (boundary : Fin k → Fin d) where
  states : Fin r → Fin d
  tickets : Fin m → Nat
  valid : ∀ i, tickets i < edgeWeight (P i) (Sum.elim boundary states)

theorem Witness.extensional {P : Piece d k r m} {boundary : Fin k → Fin d}
    (a b : Witness P boundary) (states : a.states = b.states) (tickets : a.tickets = b.tickets) : a = b := by
  cases a
  cases b
  cases states
  cases tickets
  rfl

def intoLeft (r' : Nat) : Fin k ⊕ Fin r → Fin k ⊕ Fin (r+r') :=
  Sum.map id (Fin.castAdd r')

def intoRight (r : Nat) : Fin k ⊕ Fin r' → Fin k ⊕ Fin (r+r') :=
  Sum.map id (Fin.natAdd r)

def combine (A : Piece d k r m) (B : Piece d k r' m') : Piece d k (r+r') (m+m') :=
  Fin.addCases (fun i => (A i).map (intoLeft r')) (fun j => (B j).map (intoRight r))

private theorem left_eval (edge : Edge d (Fin k ⊕ Fin r)) (boundary : Fin k → Fin d)
    (inside : Fin (r+r') → Fin d) :
    edgeWeight (edge.map (intoLeft r')) (Sum.elim boundary inside) =
      edgeWeight edge (Sum.elim boundary (fun i => inside (i.castAdd r'))) := by
  have same (v : Fin k ⊕ Fin r) :
      Sum.elim boundary inside (intoLeft r' v) = Sum.elim boundary (fun i => inside (i.castAdd r')) v := by
    cases v <;> rfl
  simp only [edgeWeight,Edge.map,same]

private theorem right_eval (edge : Edge d (Fin k ⊕ Fin r')) (boundary : Fin k → Fin d)
    (inside : Fin (r+r') → Fin d) :
    edgeWeight (edge.map (intoRight r)) (Sum.elim boundary inside) =
      edgeWeight edge (Sum.elim boundary (fun i => inside (i.natAdd r))) := by
  have same (v : Fin k ⊕ Fin r') :
      Sum.elim boundary inside (intoRight r v) = Sum.elim boundary (fun i => inside (i.natAdd r)) v := by
    cases v <;> rfl
  simp only [edgeWeight,Edge.map,same]

def split (A : Piece d k r m) (B : Piece d k r' m') {boundary : Fin k → Fin d}
    (w : Witness (combine A B) boundary) : Witness A boundary × Witness B boundary :=
  (⟨fun i => w.states (i.castAdd r'),fun i => w.tickets (i.castAdd m'),fun i => by
    have accepted := w.valid (i.castAdd m')
    rw [combine,Fin.addCases_left,left_eval] at accepted
    exact accepted⟩,
   ⟨fun j => w.states (j.natAdd r),fun j => w.tickets (j.natAdd m),fun j => by
    have accepted := w.valid (j.natAdd m)
    rw [combine,Fin.addCases_right,right_eval] at accepted
    exact accepted⟩)

def glue (A : Piece d k r m) (B : Piece d k r' m') {boundary : Fin k → Fin d}
    (w : Witness A boundary × Witness B boundary) : Witness (combine A B) boundary where
  states := Fin.addCases w.1.states w.2.states
  tickets := Fin.addCases w.1.tickets w.2.tickets
  valid := fun i => by
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left,combine,left_eval]
      exact w.1.valid i
    | right i =>
      simp only [Fin.addCases_right,combine,right_eval]
      exact w.2.valid i

theorem split_glue (A : Piece d k r m) (B : Piece d k r' m') {boundary : Fin k → Fin d}
    (w : Witness A boundary × Witness B boundary) : split A B (glue A B w) = w := by
  apply Prod.ext
  · apply Witness.extensional <;> funext i <;> simp [split,glue]
  · apply Witness.extensional <;> funext i <;> simp [split,glue]

theorem glue_split (A : Piece d k r m) (B : Piece d k r' m') {boundary : Fin k → Fin d}
    (w : Witness (combine A B) boundary) : glue A B (split A B w) = w := by
  apply Witness.extensional <;> funext i <;> cases i using Fin.addCases <;> simp [glue,split]

/-- Combining codes requires the same entire separator assignment. Private names and edge tickets
    remain independent, including separate tickets at coincident endpoints. -/
def combinedCode {A : Piece d k r m} {B : Piece d k r' m'} {boundary : Fin k → Fin d}
    (a : Code (Witness A boundary) p) (b : Code (Witness B boundary) q) :
    Code (Witness (combine A B) boundary) (p*q) :=
  (a.product b).transport (glue A B) (split A B) (split_glue A B) (glue_split A B)

def boundaryCode (d : Nat) : (k : Nat) → Code (Fin k → Fin d) (d^k)
  | 0 => Code.single.transport (fun _ i => i.elim0) (fun _ => ())
      (fun _ => rfl) (fun a => funext fun i => i.elim0)
  | k+1 =>
    ((boundaryCode d k).product (Code.identity d)).transport
      (fun pair => Fin.lastCases pair.2 pair.1) (fun a => (fun i => a i.castSucc,a (Fin.last k)))
      (fun pair => by
        apply Prod.ext
        · funext i
          simp
        · simp)
      (fun a => by
        funext i
        cases i using Fin.lastCases <;> simp)

structure Catalog (P : Piece d k r m) where
  row : Vector Nat (d^k)
  code : (i : Fin (d^k)) → Code (Witness P ((boundaryCode d k).unrank i)) (row.get i)

private theorem atTable (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i :=
  Vector.getElem_ofFn i.isLt

def Catalog.combine {A : Piece d k r m} {B : Piece d k r' m'}
    (left : Catalog A) (right : Catalog B) : Catalog (combine A B) :=
  let row := Vector.ofFn fun i => left.row.get i * right.row.get i
  ⟨row,fun i => (atTable _ i).symm ▸ combinedCode (left.code i) (right.code i)⟩

private theorem cast_witness_heq {P : Piece d k r m} {a b : Fin k → Fin d}
    (e : a = b) (w : Witness P a) : HEq (e ▸ w : Witness P b) w := by cases e; rfl

def Catalog.close {P : Piece d k r m} (catalog : Catalog P) :
    Counted ((boundary : Fin k → Fin d) × Witness P boundary) :=
  let checked := boundaryCode d k
  let summed := Code.choice catalog.code
  ⟨WeightedChoiceCode.total (d^k) catalog.row.get,
    summed.transport
      (fun ⟨i,w⟩ => ⟨checked.unrank i,w⟩)
      (fun ⟨b,w⟩ => ⟨checked.rank b,(checked.left_inv b).symm ▸ w⟩)
      (fun ⟨i,w⟩ => Sigma.ext (checked.right_inv i) (cast_witness_heq _ w))
      (fun ⟨b,w⟩ => Sigma.ext (checked.left_inv b) (cast_witness_heq _ w))⟩

private def Catalog.atBoundary {P : Piece d k r m} (catalog : Catalog P) (b : Fin k → Fin d) :
    Counted (Witness P b) :=
  let key := (boundaryCode d k).rank b
  let rankCode := catalog.code key
  let agreement := (boundaryCode d k).left_inv b
  ⟨catalog.row.get key,agreement ▸ rankCode⟩

private def retainName : Fin (k+1) ⊕ Fin r → Fin k ⊕ Fin (r+1) :=
  Sum.elim (Fin.lastCases (.inr 0) Sum.inl) (fun j => .inr j.succ)

def retain (P : Piece d (k+1) r m) : Piece d k (r+1) m :=
  fun i => (P i).map retainName

private theorem retained_eval (edge : Edge d (Fin (k+1) ⊕ Fin r))
    (boundary : Fin k → Fin d) (inside : Fin (r+1) → Fin d) :
    edgeWeight (edge.map retainName)
      (Sum.elim boundary inside) =
    edgeWeight edge (Sum.elim (Fin.lastCases (inside 0) boundary) (fun j => inside j.succ)) := by
  have same (v : Fin (k+1) ⊕ Fin r) :
      Sum.elim boundary inside (retainName v) =
      Sum.elim (Fin.lastCases (inside 0) boundary) (fun j => inside j.succ) v := by
    cases v with
    | inr j => rfl
    | inl j => cases j using Fin.lastCases <;> simp [retainName]
  simp only [edgeWeight,Edge.map,same]

def retainedWitness (P : Piece d (k+1) r m) (boundary : Fin k → Fin d) :=
  (released : Fin d) × Witness P (Fin.lastCases released boundary)

def hide (P : Piece d (k+1) r m) {boundary : Fin k → Fin d} (w : retainedWitness P boundary) :
    Witness (retain P) boundary where
  states := Fin.cases w.1 w.2.states
  tickets := w.2.tickets
  valid := fun i => by
    simpa only [retain,retained_eval,Fin.cases_zero,Fin.cases_succ] using w.2.valid i

def expose (P : Piece d (k+1) r m) {boundary : Fin k → Fin d} (w : Witness (retain P) boundary) :
    retainedWitness P boundary :=
  ⟨w.states 0,⟨fun j => w.states j.succ,w.tickets,
    fun i => by simpa only [retain,retained_eval] using w.valid i⟩⟩

theorem expose_hide (P : Piece d (k+1) r m) {boundary : Fin k → Fin d}
    (w : retainedWitness P boundary) : expose P (hide P w) = w := by
  rcases w with ⟨state,w⟩
  apply Sigma.ext rfl
  apply heq_of_eq
  apply Witness.extensional
  · funext i
    simp [expose,hide]
  · rfl

theorem hide_expose (P : Piece d (k+1) r m) {boundary : Fin k → Fin d}
    (w : Witness (retain P) boundary) : hide P (expose P w) = w := by
  apply Witness.extensional
  · funext i
    cases i using Fin.cases <;> simp [hide,expose]
  · rfl

private def hideEntry {P : Piece d (k+1) r m} (c : Catalog P) (boundary : Fin k → Fin d) :
    Counted (Witness (retain P) boundary) :=
  let cases (j : Fin d) : Counted (Witness P (Fin.lastCases j boundary)) := c.atBoundary (Fin.lastCases j boundary)
  let combined := Code.choice (fun j => (cases j).code)
  ⟨WeightedChoiceCode.total d (fun j => (cases j).count),
    combined.transport (hide P (boundary := boundary)) (expose P) (expose_hide P) (hide_expose P)⟩

/-- Quantify one former boundary name while keeping its value in the decoded witness. -/
def Catalog.hide {P : Piece d (k+1) r m} (c : Catalog P) : Catalog (retain P) :=
  let entry := fun i => hideEntry c ((boundaryCode d k).unrank i)
  let row := Vector.ofFn (fun i => (entry i).count)
  ⟨row,fun i => (atTable _ i).symm ▸ (entry i).code⟩

def edge (s t : Fin k) (weight : Fin d → Fin d → Nat) : Piece d k 0 1 :=
  fun _ => ⟨.inl s,.inl t,weight⟩

private def edgeEntry (s t : Fin k) (weight : Fin d → Fin d → Nat) (boundary : Fin k → Fin d) :
    Code (Witness (edge s t weight) boundary) (weight (boundary s) (boundary t)) :=
  (Code.identity _).transport
    (fun i => ⟨Fin.elim0,fun _ => i.val,fun _ => i.isLt⟩)
    (fun w => ⟨w.tickets 0,w.valid 0⟩)
    (fun _ => rfl)
    (fun w => by
      apply Witness.extensional
      · funext z
        exact z.elim0
      · funext i
        have zero : i = 0 := Fin.ext (by have h := i.isLt; change i.val = 0; omega)
        rw [zero])

def Catalog.edge (s t : Fin k) (weight : Fin d → Fin d → Nat) : Catalog (edge s t weight) :=
  let row := Vector.ofFn fun i =>
    let b := (boundaryCode d k).unrank i
    weight (b s) (b t)
  ⟨row,fun i => (atTable _ i).symm ▸ edgeEntry s t weight ((boundaryCode d k).unrank i)⟩

/-- Re-index exposed names only. A noninjective map explicitly identifies
    boundary references while preserving every private name and edge ticket. -/
def reindex (P : Piece d k r m) (names : Fin k → Fin l) : Piece d l r m :=
  fun i => (P i).map (Sum.map names id)

theorem reindex_eval (edge : Edge d (Fin k ⊕ Fin r)) (names : Fin k → Fin l)
    (outer : Fin l → Fin d) (inside : Fin r → Fin d) :
    edgeWeight (edge.map (Sum.map names id)) (Sum.elim outer inside) =
      edgeWeight edge (Sum.elim (outer ∘ names) inside) := by
  have same (v : Fin k ⊕ Fin r) :
    (Sum.elim outer inside) (Sum.map names id v) = Sum.elim (outer ∘ names) inside v := by cases v <;> rfl
  simp only [edgeWeight,Edge.map,same]

def mapWitness {P : Piece d k r m} {outer : Fin l → Fin d} (names : Fin k → Fin l)
    (w : Witness P (outer ∘ names)) : Witness (reindex P names) outer :=
  ⟨w.states,w.tickets,fun i => by simpa only [reindex,reindex_eval] using w.valid i⟩

def unmapWitness {P : Piece d k r m} {outer : Fin l → Fin d} (names : Fin k → Fin l)
    (w : Witness (reindex P names) outer) : Witness P (outer ∘ names) :=
  ⟨w.states,w.tickets,fun i => by simpa only [reindex,reindex_eval] using w.valid i⟩

theorem reindex_composition (P : Piece d k r m) (left : Fin k → Fin l) (right : Fin l → Fin h) :
    reindex (reindex P left) right = reindex P (right ∘ left) := by
  funext i
  have same (v : Fin k ⊕ Fin r) :
      Sum.map right id (Sum.map left id v) = Sum.map (right ∘ left) id v := by cases v <;> rfl
  simp only [reindex,Edge.map,same]

def Catalog.reindex {P : Piece d k r m} (c : Catalog P) (names : Fin k → Fin l) :
    Catalog (reindex P names) :=
  let entry (i : Fin (d^l)) := c.atBoundary ((boundaryCode d l).unrank i ∘ names)
  let row := Vector.ofFn fun i => (entry i).count
  ⟨row,fun i => (atTable _ i).symm ▸
    (entry i).code.transport (mapWitness names) (unmapWitness names) (fun _ => rfl) (fun _ => rfl)⟩

def introduce (P : Piece d k r m) : Piece d (k+1) r m := reindex P Fin.castSucc

theorem introduced_eval (edge : Edge d (Fin k ⊕ Fin r))
    (boundary : Fin (k+1) → Fin d) (inside : Fin r → Fin d) :
    edgeWeight (edge.map (Sum.map Fin.castSucc id)) (Sum.elim boundary inside) =
      edgeWeight edge (Sum.elim (fun i => boundary i.castSucc) inside) :=
  reindex_eval edge Fin.castSucc boundary inside

/-- Introduce a fresh boundary name without adding an edge or constraining that name. -/
def Catalog.introduce {P : Piece d k r m} (c : Catalog P) : Catalog (introduce P) :=
  c.reindex Fin.castSucc

def empty (d k : Nat) : Piece d k 0 0 := Fin.elim0

def Catalog.empty (d k : Nat) : Catalog (empty d k) :=
  ⟨Vector.replicate (d^k) 1,fun i =>
    have one : (Vector.replicate (d^k) 1).get i = 1 := Vector.getElem_replicate i.isLt
    one.symm ▸ Code.single.transport (fun _ => ⟨Fin.elim0,Fin.elim0,fun j => j.elim0⟩)
      (fun _ => ()) (fun _ => rfl) (fun w =>
        Witness.extensional _ w (funext fun j => j.elim0) (funext fun j => j.elim0))⟩

/-- Left and right slots share precisely their declared boundary names.
    Each edge occurrence contributes one independently identifiable ticket. -/
inductive Expression : Nat → Nat → Nat → Type
  | empty : Expression k 0 0
  | edge (source target : Fin k) : Expression k 0 1
  | combine : Expression k r m → Expression k s l → Expression k (r+s) (m+l)
  | introduce : Expression k r m → Expression (k+1) r m
  | reindex : Expression k r m → (Fin k → Fin l) → Expression l r m
  | hide : Expression (k+1) r m → Expression k (r+1) m

def Expression.piece (weight : Fin d → Fin d → Nat) : Expression k r m → Piece d k r m
  | .empty => NamedSeparatorGlue.empty d k
  | .edge s t => NamedSeparatorGlue.edge s t weight
  | .combine a b => NamedSeparatorGlue.combine (a.piece weight) (b.piece weight)
  | .introduce a => NamedSeparatorGlue.introduce (a.piece weight)
  | .reindex a names => NamedSeparatorGlue.reindex (a.piece weight) names
  | .hide a => retain (a.piece weight)

theorem Expression.piece_weight (weight : Fin d → Fin d → Nat) (e : Expression k r m)
    (i : Fin m) : (e.piece weight i).weight = weight := by
  induction e with
  | empty => exact i.elim0
  | edge => rfl
  | combine a b ha hb =>
    cases i using Fin.addCases with
    | left i => simpa only [piece,NamedSeparatorGlue.combine,Fin.addCases_left,Edge.map] using ha i
    | right i => simpa only [piece,NamedSeparatorGlue.combine,Fin.addCases_right,Edge.map] using hb i
  | introduce a h => exact h i
  | reindex a names h => exact h i
  | hide a h => exact h i

theorem Expression.piece_ports (a : Fin d → Fin d → Nat) (b : Fin d' → Fin d' → Nat) (e : Expression k r m)
    (i : Fin m) :
    ((e.piece a i).source,(e.piece a i).target) = ((e.piece b i).source,(e.piece b i).target) := by
  induction e with
  | empty => exact i.elim0
  | edge => rfl
  | combine left right hl hr =>
    cases i using Fin.addCases with
    | left j =>
      simpa only [piece,NamedSeparatorGlue.combine,Fin.addCases_left,Edge.map] using
        congrArg (fun port => (intoLeft _ port.1,intoLeft _ port.2)) (hl j)
    | right j =>
      simpa only [piece,NamedSeparatorGlue.combine,Fin.addCases_right,Edge.map] using
        congrArg (fun port => (intoRight _ port.1,intoRight _ port.2)) (hr j)
  | introduce e h =>
    exact congrArg (fun port => (Sum.map Fin.castSucc id port.1,Sum.map Fin.castSucc id port.2)) (h i)
  | reindex e names h =>
    exact congrArg (fun port => (Sum.map names id port.1,Sum.map names id port.2)) (h i)
  | hide e h =>
    exact congrArg (fun port => (retainName port.1,retainName port.2)) (h i)

def Expression.compile (weight : Fin d → Fin d → Nat) :
    (e : Expression k r m) → Catalog (e.piece weight)
  | .empty => Catalog.empty d k
  | .edge s t => Catalog.edge s t weight
  | .combine a b => (a.compile weight).combine (b.compile weight)
  | .introduce a => (a.compile weight).introduce
  | .reindex a names => (a.compile weight).reindex names
  | .hide a => (a.compile weight).hide

def Catalog.countAt {P : Piece d k r m} (c : Catalog P) (b : Fin k → Fin d) : Nat :=
  c.row.get ((boundaryCode d k).rank b)

theorem Catalog.close_count {P : Piece d k r m} (c : Catalog P) :
    c.close.count = WeightedChoiceCode.total (d^k) (fun i => c.countAt ((boundaryCode d k).unrank i)) := by
  change WeightedChoiceCode.total (d^k) c.row.get = _
  simp only [countAt,Code.right_inv]

@[simp] theorem Catalog.countAt_empty (b : Fin k → Fin d) : (Catalog.empty d k).countAt b = 1 :=
  Vector.getElem_replicate ((boundaryCode d k).rank b).isLt

@[simp] theorem Catalog.countAt_edge (s t : Fin k) (weight : Fin d → Fin d → Nat) (b : Fin k → Fin d) :
    (Catalog.edge s t weight).countAt b = weight (b s) (b t) := by
  unfold countAt Catalog.edge
  rw [atTable]
  simp only [Code.left_inv]

@[simp] theorem Catalog.countAt_combine {A : Piece d k r m} {B : Piece d k r' m'}
    (a : Catalog A) (b : Catalog B) (states : Fin k → Fin d) :
    (a.combine b).countAt states = a.countAt states * b.countAt states :=
  atTable _ _

@[simp] theorem Catalog.countAt_hide {P : Piece d (k+1) r m} (c : Catalog P) (b : Fin k → Fin d) :
    c.hide.countAt b = WeightedChoiceCode.total d (fun j => c.countAt (Fin.lastCases j b)) := by
  unfold countAt Catalog.hide
  rw [atTable]
  simp only [hideEntry,Catalog.atBoundary,Code.left_inv]

@[simp] theorem Catalog.countAt_reindex {P : Piece d k r m} (c : Catalog P) (names : Fin k → Fin l)
    (boundary : Fin l → Fin d) :
    (c.reindex names).countAt boundary = c.countAt (boundary ∘ names) := by
  unfold countAt Catalog.reindex
  rw [atTable]
  simp only [Catalog.atBoundary,Code.left_inv]

@[simp] theorem Catalog.countAt_introduce {P : Piece d k r m} (c : Catalog P) (b : Fin (k+1) → Fin d) :
    c.introduce.countAt b = c.countAt (fun i => b i.castSucc) :=
  c.countAt_reindex Fin.castSucc b

/-- A context may enclose a slot by any number of shared-boundary joins and projections. -/
inductive Context (k r m : Nat) : Nat → Nat → Nat → Type
  | hole : Context k r m k r m
  | left : Context k r m p a b → Expression p c e → Context k r m p (a+c) (b+e)
  | right : Expression p a b → Context k r m p c e → Context k r m p (a+c) (b+e)
  | introduce : Context k r m p a b → Context k r m (p+1) a b
  | reindex : Context k r m p a b → (Fin p → Fin q) → Context k r m q a b
  | hide : Context k r m (p+1) a b → Context k r m p (a+1) b

def Context.fill (replacement : Expression k r m) : Context k r m p a b → Expression p a b
  | .hole => replacement
  | .left c sibling => .combine (c.fill replacement) sibling
  | .right sibling c => .combine sibling (c.fill replacement)
  | .introduce c => .introduce (c.fill replacement)
  | .reindex c names => .reindex (c.fill replacement) names
  | .hide c => .hide (c.fill replacement)

theorem Context.fill_counts (ctx : Context k r m p a b) (weight : Fin d → Fin d → Nat)
    (original replacement : Expression k r m)
    (same : ∀ states, (original.compile weight).countAt states = (replacement.compile weight).countAt states)
    (boundary : Fin p → Fin d) :
    ((ctx.fill original).compile weight).countAt boundary =
      ((ctx.fill replacement).compile weight).countAt boundary := by
  induction ctx with
  | hole => exact same boundary
  | left c other prior => simp only [fill,Expression.compile,Catalog.countAt_combine,prior]
  | right other c prior => simp only [fill,Expression.compile,Catalog.countAt_combine,prior]
  | introduce c prior => simp only [fill,Expression.compile,Catalog.countAt_introduce,prior]
  | reindex c names prior => simp only [fill,Expression.compile,Catalog.countAt_reindex,prior]
  | hide c prior => simp only [fill,Expression.compile,Catalog.countAt_hide,prior]

end CVLab.NamedSeparatorGlue

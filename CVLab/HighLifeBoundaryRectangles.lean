import CVLab.HighLifeBoundaryInsert
import CVLab.FiniteReachabilitySeparated

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

variable {k m : Nat}

open FiniteReachability (Border View SupportAppend supportVector_eq)

/-- A closed boundary with total entry readers. Its implementation can be dense or symbolic. -/
structure ClosedView (k : Nat) where
  conflict : Bool
  positive : Fin k → Bool
  negative : Fin k → Bool
  reaches : Fin k → Fin k → Bool
  refl : ∀ i, reaches i i = true
  trans : ∀ {i j l}, reaches i j = true → reaches j l = true → reaches i l = true
  propagateOn : ∀ {i j}, positive i = true → reaches i j = true → positive j = true
  propagateOff : ∀ {i j}, negative j = true → reaches i j = true → negative i = true

def ClosedView.ofSummary (s : Summary k) (closed : s.Closed) : ClosedView k :=
  ⟨s.conflict,s.positive.get,s.negative.get,s.reaches,closed.refl,closed.trans,closed.propagateOn,closed.propagateOff⟩

def ClosedView.Accepts (s : ClosedView k) (v : Fin k → Bool) : Prop :=
  s.conflict = false ∧ (∀ i, s.positive i = true → v i = true) ∧
    (∀ i, s.negative i = true → v i = false) ∧
    ∀ i j, s.reaches i j = true → v i = true → v j = true

/-- Materialize only when a caller needs the dense boundary interface. -/
def ClosedView.materialize (s : ClosedView k) : Summary k :=
  ⟨s.conflict,Vector.ofFn s.positive,Vector.ofFn s.negative,Vector.ofFn fun i => Vector.ofFn (s.reaches i)⟩

@[simp] theorem ClosedView.materialize_reaches (s : ClosedView k) (i j : Fin k) :
    s.materialize.reaches i j = s.reaches i j := by
  change ((Vector.ofFn fun a => Vector.ofFn (s.reaches a)).get i).get j = _
  simp [Vector.get]

@[simp] theorem ClosedView.materialize_positive (s : ClosedView k) (i : Fin k) :
    s.materialize.positive.get i = s.positive i := by simp [materialize,Vector.get]

@[simp] theorem ClosedView.materialize_negative (s : ClosedView k) (i : Fin k) :
    s.materialize.negative.get i = s.negative i := by simp [materialize,Vector.get]

theorem ClosedView.materialize_closed (s : ClosedView k) : s.materialize.Closed := by
  refine ⟨fun i => by simpa using s.refl i,?_,?_,?_⟩
  · intro i j l a b
    rw [materialize_reaches] at a b ⊢
    exact s.trans a b
  · intro i j on edge
    rw [materialize_positive] at on ⊢
    rw [materialize_reaches] at edge
    exact s.propagateOn on edge
  · intro i j off edge
    rw [materialize_negative] at off ⊢
    rw [materialize_reaches] at edge
    exact s.propagateOff off edge

theorem ClosedView.materialize_accepts (s : ClosedView k) (v : Fin k → Bool) :
    s.materialize.Accepts v ↔ s.Accepts v := by
  have conflict : s.materialize.conflict = s.conflict := rfl
  change (s.materialize.conflict = false ∧
    (∀ i, s.materialize.positive.get i = true → v i = true) ∧
    (∀ i, s.materialize.negative.get i = true → v i = false) ∧
    (∀ i j, s.materialize.reaches i j = true → v i = true → v j = true)) ↔ s.Accepts v
  simp only [ClosedView.Accepts,conflict,materialize_positive,materialize_negative,materialize_reaches]

abbrev Edge (k : Nat) := Fin k × Fin k

private def transitions (base : ClosedView k) (edges : Vector (Edge k) m) : List (Clause (Fin m)) :=
  (List.finRange m).flatMap fun i =>
    (List.finRange m).filterMap fun j =>
      if base.reaches (edges.get i).2 (edges.get j).1 then some (.arrow i j) else none

private theorem transitions_exact (base : ClosedView k) (edges : Vector (Edge k) m) (i j : Fin m) :
    .arrow i j ∈ transitions base edges ↔ base.reaches (edges.get i).2 (edges.get j).1 = true := by
  unfold transitions
  constructor
  · intro listed
    obtain ⟨src,_,atSrc⟩ := List.mem_flatMap.mp listed
    obtain ⟨dst,_,found⟩ := List.mem_filterMap.mp atSrc
    split at found
    · obtain ⟨rfl,rfl⟩ := Clause.arrow.inj (Option.some.inj found)
      assumption
    · contradiction
  · intro linked
    exact List.mem_flatMap.mpr ⟨i,mem_finRange i,List.mem_filterMap.mpr ⟨j,mem_finRange j,if_pos linked⟩⟩

/-- The cached matrix is indexed by inserted arrows, whose identities remain stable even for duplicates. -/
structure Index (k m : Nat) where
  base : ClosedView k
  edges : Vector (Edge k) m
  private links : View m
  private exactLinks : ∀ i j, links.read i j = true ↔ Between (transitions base edges) i j

/-- Read a path between inserted arrow occurrences. -/
def Index.link (p : Index k m) (i j : Fin m) : Bool := p.links.read i j

/-- Share the certified auxiliary reader for use as a deferred checkpoint. -/
def Index.linkView (p : Index k m) : View m := p.links

@[simp] theorem Index.linkView_read (p : Index k m) : p.linkView.read = p.link := rfl

/-- Read just the old paths from the targets of the inserted arrows to their sources. -/
def compile (base : ClosedView k) (edges : List (Edge k)) : Index k edges.length :=
  let ports : Vector (Edge k) edges.length := ⟨edges.toArray,by simp⟩
  ⟨base,ports,.dense (summarize (transitions base ports) id).paths,
    fun i j => summarize_reaches (transitions base ports) id i j⟩

private theorem Index.linkRefl (p : Index k m) (i : Fin m) : p.links.read i i = true :=
  (p.exactLinks i i).mpr .refl

private theorem Index.linkTrans (p : Index k m) {i j l : Fin m}
    (left : p.links.read i j = true) (right : p.links.read j l = true) : p.links.read i l = true :=
  (p.exactLinks i l).mpr (((p.exactLinks i j).mp left).trans ((p.exactLinks j l).mp right))

private theorem Index.step (p : Index k m) (i j : Fin m)
    (bridge : p.base.reaches (p.edges.get i).2 (p.edges.get j).1 = true) : p.links.read i j = true := by
  apply (p.exactLinks i j).mpr
  exact .step .refl ((transitions_exact p.base p.edges i j).mpr bridge)

theorem Index.link_refl (p : Index k m) (i : Fin m) : p.link i i = true := p.linkRefl i

theorem Index.link_trans (p : Index k m) {i j z : Fin m}
    (first : p.link i j = true) (last : p.link j z = true) : p.link i z = true :=
  p.linkTrans first last

theorem Index.link_step (p : Index k m) (i j : Fin m)
    (path : p.base.reaches (p.edges.get i).2 (p.edges.get j).1 = true) : p.link i j = true :=
  p.step i j path

/-- The occurrence closure is the least reflexive, transitive extension of its direct steps. -/
theorem Index.link_least (p : Index k m) (read : Fin m → Fin m → Bool)
    (refl : ∀ i, read i i = true)
    (trans : ∀ {i j z}, read i j = true → read j z = true → read i z = true)
    (covers : ∀ i j, p.base.reaches (p.edges.get i).2 (p.edges.get j).1 = true → read i j = true)
    {i j : Fin m} (path : p.link i j = true) : read i j = true := by
  have walk := (p.exactLinks i j).mp path
  clear path
  induction walk with
  | refl => exact refl _
  | step before arc ih => exact trans ih (covers _ _ ((transitions_exact p.base p.edges _ _).mp arc))

/-- Endpoint alignment and the absence of both crossing base paths certify a contiguous split. -/
theorem Index.link_separated {n : Nat} (p : Index k (n+m)) (left : Index k n) (right : Index k m)
    (leftBase : left.base = p.base) (rightBase : right.base = p.base)
    (leftEdges : ∀ i, p.edges.get (i.castAdd m) = left.edges.get i)
    (rightEdges : ∀ j, p.edges.get (j.natAdd n) = right.edges.get j)
    (toRight : ∀ i j, p.base.reaches (left.edges.get i).2 (right.edges.get j).1 = false)
    (toLeft : ∀ i j, p.base.reaches (right.edges.get i).2 (left.edges.get j).1 = false) :
    p.link = FiniteReachability.readSeparated left.link right.link := by
  let combined := FiniteReachability.readSeparated left.link right.link
  have carryLeft {a b : Fin n} (path : Between (transitions left.base left.edges) a b) :
      Between (transitions p.base p.edges) (a.castAdd m) (b.castAdd m) := by
    induction path with
    | refl => exact .refl
    | @step a b before arc ih =>
      apply ih.step
      apply (transitions_exact p.base p.edges _ _).mpr
      simpa only [leftEdges,← leftBase] using (transitions_exact left.base left.edges a b).mp arc
  have carryRight {a b : Fin m} (path : Between (transitions right.base right.edges) a b) :
      Between (transitions p.base p.edges) (a.natAdd n) (b.natAdd n) := by
    induction path with
    | refl => exact .refl
    | @step a b before arc ih =>
      apply ih.step
      apply (transitions_exact p.base p.edges _ _).mpr
      simpa only [rightEdges,← rightBase] using (transitions_exact right.base right.edges a b).mp arc
  have direct {i j : Fin (n+m)} (arc : .arrow i j ∈ transitions p.base p.edges) :
      combined i j = true := by
    have path := (transitions_exact p.base p.edges i j).mp arc
    unfold combined
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · rw [FiniteReachability.readSeparated_left]
      apply left.step
      simpa only [leftEdges,← leftBase] using path
    · rw [leftEdges,rightEdges,toRight] at path
      contradiction
    · rw [rightEdges,leftEdges,toLeft] at path
      contradiction
    · rw [FiniteReachability.readSeparated_right]
      apply right.step
      simpa only [rightEdges,← rightBase] using path
  funext i j
  apply Bool.eq_iff_iff.mpr
  change p.links.read i j = true ↔ combined i j = true
  rw [p.exactLinks]
  constructor
  · intro path
    induction path with
    | refl => exact FiniteReachability.readSeparated_refl left.link right.link left.linkRefl right.linkRefl _
    | step before arc ih =>
      exact FiniteReachability.readSeparated_trans left.link right.link left.linkTrans right.linkTrans ih (direct arc)
  · unfold combined
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
    · intro path
      exact carryLeft ((left.exactLinks _ _).mp path)
    · intro path
      exact carryRight ((right.exactLinks _ _).mp path)

/-- Each possible crossing base path would already give a crossing in the compiled closure. -/
theorem Index.link_separated_iff {n : Nat} (p : Index k (n+m)) (left : Index k n) (right : Index k m)
    (leftBase : left.base = p.base) (rightBase : right.base = p.base)
    (leftEdges : ∀ i, p.edges.get (i.castAdd m) = left.edges.get i)
    (rightEdges : ∀ j, p.edges.get (j.natAdd n) = right.edges.get j) :
    p.link = FiniteReachability.readSeparated left.link right.link ↔
      (∀ i j, p.base.reaches (left.edges.get i).2 (right.edges.get j).1 = false) ∧
      (∀ i j, p.base.reaches (right.edges.get i).2 (left.edges.get j).1 = false) := by
  refine ⟨?_,fun ⟨toRight,toLeft⟩ => p.link_separated left right leftBase rightBase leftEdges rightEdges toRight toLeft⟩
  intro equal
  constructor
  · intro i j
    apply Bool.eq_false_iff.mpr
    intro present
    have path : p.link (i.castAdd m) (j.natAdd n) = true :=
      p.step _ _ (by simpa only [leftEdges,rightEdges] using present)
    rw [equal,FiniteReachability.readSeparated_left_right] at path
    contradiction
  · intro i j
    apply Bool.eq_false_iff.mpr
    intro present
    have path : p.link (i.natAdd n) (j.castAdd m) = true :=
      p.step _ _ (by simpa only [rightEdges,leftEdges] using present)
    rw [equal,FiniteReachability.readSeparated_right_left] at path
    contradiction

private theorem edge_push_old (edges : Vector (Edge k) m) (edge : Edge k) (i : Fin m) :
    (edges.push edge).get i.castSucc = edges.get i := Vector.getElem_push_lt i.isLt

private theorem edge_push_last (edges : Vector (Edge k) m) (edge : Edge k) :
    (edges.push edge).get (Fin.last m) = edge := Vector.getElem_push_eq

private theorem vector_get_ofFn {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by simp [Vector.get]

def Index.incoming (p : Index k m) (edge : Edge k) (i : Fin m) : Bool :=
  p.base.reaches (p.edges.get i).2 edge.1

def Index.outgoing (p : Index k m) (edge : Edge k) (i : Fin m) : Bool :=
  p.base.reaches edge.2 (p.edges.get i).1

private theorem Index.appendMatrix_exact (p : Index k m) (edge : Edge k) (i j : Fin (m+1)) :
    (p.links.materialize.append (Vector.ofFn (p.incoming edge)) (Vector.ofFn (p.outgoing edge))).read i j = true ↔
      Between (transitions p.base (p.edges.push edge)) i j := by
  let paths := p.links.materialize
  have read {a b : Fin m} : paths.read a b = p.links.read a b := p.links.materialize_read a b
  have refl (a : Fin m) : paths.read a a = true := read.trans (p.linkRefl a)
  have trans {a b c : Fin m} (ab : paths.read a b = true) (bc : paths.read b c = true) :
      paths.read a c = true := read.trans (p.linkTrans (read.symm.trans ab) (read.symm.trans bc))
  let updated := paths.append (Vector.ofFn (p.incoming edge)) (Vector.ofFn (p.outgoing edge))
  let clauses := transitions p.base (p.edges.push edge)
  change updated.read i j = true ↔ Between clauses i j
  have carry {a b : Fin m} (path : Between (transitions p.base p.edges) a b) :
      Between clauses a.castSucc b.castSucc := by
    induction path with
    | refl => exact .refl
    | @step c d before arc ih =>
      apply ih.step
      apply (transitions_exact p.base (p.edges.push edge) _ _).mpr
      simpa only [edge_push_old] using (transitions_exact p.base p.edges c d).mp arc
  have enters (a : Fin m) (bit : (Vector.ofFn (p.incoming edge)).get a = true) :
      Between clauses a.castSucc (Fin.last m) := by
    apply Between.step .refl
    apply (transitions_exact p.base _ _ _).mpr
    simpa only [edge_push_old,edge_push_last,incoming,vector_get_ofFn] using bit
  have leaves (a : Fin m) (bit : (Vector.ofFn (p.outgoing edge)).get a = true) :
      Between clauses (Fin.last m) a.castSucc := by
    apply Between.step .refl
    apply (transitions_exact p.base _ _ _).mpr
    simpa only [edge_push_old,edge_push_last,outgoing,vector_get_ofFn] using bit
  have inPath (a : Fin m) (valid : updated.read a.castSucc (Fin.last m) = true) :
      Between clauses a.castSucc (Fin.last m) := by
    obtain ⟨b,ab,on⟩ := (paths.append_in _ _ a).mp valid
    exact (carry ((p.exactLinks a b).mp (read.symm.trans ab))).trans (enters b on)
  have outPath (b : Fin m) (valid : updated.read (Fin.last m) b.castSucc = true) :
      Between clauses (Fin.last m) b.castSucc := by
    obtain ⟨a,on,ab⟩ := (paths.append_out _ _ b).mp valid
    exact (leaves a on).trans (carry ((p.exactLinks a b).mp (read.symm.trans ab)))
  have direct (a b : Fin (m+1)) (arc : .arrow a b ∈ clauses) : updated.read a b = true := by
    have bit := (transitions_exact p.base (p.edges.push edge) a b).mp arc
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact paths.append_last _ _
      | cast b =>
        apply (paths.append_out _ _ b).mpr
        exact ⟨b,by simpa only [edge_push_old,edge_push_last,outgoing,vector_get_ofFn] using bit,refl b⟩
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        apply (paths.append_in _ _ a).mpr
        exact ⟨a,refl a,by simpa only [edge_push_old,edge_push_last,incoming,vector_get_ofFn] using bit⟩
      | cast b =>
        apply (paths.append_old _ _ a b).mpr
        exact .inl (read.trans (p.step a b (by simpa only [edge_push_old] using bit)))
  constructor
  · intro hit
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact .refl
      | cast b => exact outPath b hit
    | cast a =>
      induction j using Fin.lastCases with
      | last => exact inPath a hit
      | cast b =>
        rcases (paths.append_old _ _ a b).mp hit with old | ⟨before,after⟩
        · exact carry ((p.exactLinks a b).mp (read.symm.trans old))
        · exact (inPath a before).trans (outPath b after)
  · intro path
    induction path with
    | refl => exact paths.append_refl _ _ refl _
    | @step a b prior arc ih =>
      exact paths.append_trans _ _ trans ih (direct a b arc)

private def encodeBorder (skip : Bool) (read : Fin m → Bool) : Border m :=
  if skip then .zero else .bits (Vector.ofFn read)

private theorem encodeBorder_exact (skip : Bool) (read : Fin m → Bool)
    (sound : skip = true → ∀ i, read i = false) :
    (encodeBorder skip read).toVector = Vector.ofFn read := by
  cases test : skip
  · rfl
  · apply Vector.ext
    intro i hi
    simp [encodeBorder,Border.toVector,test,sound test ⟨i,hi⟩]

private theorem border_exact (border : Border m) (read : Fin m → Bool)
    (sound : ∀ i, border.get i = read i) : border.toVector = Vector.ofFn read := by
  apply Vector.ext
  intro i hi
  change border.toVector.get ⟨i,hi⟩ = (Vector.ofFn read).get ⟨i,hi⟩
  rw [Border.get_toVector, vector_get_ofFn, sound]

/-- Append using any certified sampling of the two direct borders. -/
def Index.pushWithBorders (p : Index k m) (edge : Edge k) (enter leave : Border m)
    (inSound : ∀ i, enter.get i = p.incoming edge i)
    (outSound : ∀ i, leave.get i = p.outgoing edge i) : Index k (m+1) :=
  ⟨p.base,p.edges.push edge,
    p.links.pushBorders enter leave,
    fun i j => by
      rw [View.pushBorders_read,border_exact _ _ inSound,border_exact _ _ outSound]
      exact p.appendMatrix_exact edge i j⟩

@[simp] theorem Index.pushWithBorders_old (p : Index k m) (edge : Edge k) (enter leave : Border m)
    (inSound : ∀ i, enter.get i = p.incoming edge i) (outSound : ∀ i, leave.get i = p.outgoing edge i)
    (i : Fin m) : (p.pushWithBorders edge enter leave inSound outSound).edges.get i.castSucc = p.edges.get i :=
  edge_push_old _ _ _

@[simp] theorem Index.pushWithBorders_last (p : Index k m) (edge : Edge k) (enter leave : Border m)
    (inSound : ∀ i, enter.get i = p.incoming edge i) (outSound : ∀ i, leave.get i = p.outgoing edge i) :
    (p.pushWithBorders edge enter leave inSound outSound).edges.get (Fin.last m) = edge :=
  edge_push_last _ _

private theorem encodeBorder_get (skip : Bool) (read : Fin m → Bool)
    (sound : skip = true → ∀ i, read i = false) (i : Fin m) :
    (encodeBorder skip read).get i = read i := by
  rw [← Border.get_toVector,encodeBorder_exact _ _ sound,vector_get_ofFn]

/-- A proved absent direction skips its base reads completely. -/
def Index.pushWithEmpty (p : Index k m) (edge : Edge k) (skipIn skipOut : Bool)
    (inSound : skipIn = true → ∀ i, p.incoming edge i = false)
    (outSound : skipOut = true → ∀ i, p.outgoing edge i = false) : Index k (m+1) :=
  p.pushWithBorders edge (encodeBorder skipIn (p.incoming edge)) (encodeBorder skipOut (p.outgoing edge))
    (encodeBorder_get _ _ inSound) (encodeBorder_get _ _ outSound)

/-- Add an occurrence and retain the previous closure with up to two new vectors. -/
def Index.pushView (p : Index k m) (edge : Edge k) : Index k (m+1) :=
  p.pushWithEmpty edge false false (by simp) (by simp)

@[simp] theorem Index.pushWithEmpty_old (p : Index k m) (edge : Edge k) (skipIn skipOut : Bool)
    (inSound : skipIn = true → ∀ i, p.incoming edge i = false)
    (outSound : skipOut = true → ∀ i, p.outgoing edge i = false) (i : Fin m) :
    (p.pushWithEmpty edge skipIn skipOut inSound outSound).edges.get i.castSucc = p.edges.get i :=
  edge_push_old _ _ _

@[simp] theorem Index.pushWithEmpty_last (p : Index k m) (edge : Edge k) (skipIn skipOut : Bool)
    (inSound : skipIn = true → ∀ i, p.incoming edge i = false)
    (outSound : skipOut = true → ∀ i, p.outgoing edge i = false) :
    (p.pushWithEmpty edge skipIn skipOut inSound outSound).edges.get (Fin.last m) = edge :=
  edge_push_last _ _

/-- Materialize the auxiliary matrix for later random reads. -/
def Index.checkpoint (p : Index k m) : Index k m :=
  ⟨p.base,p.edges,.dense p.links.materialize,fun i j => by
    change p.links.materialize.read i j = true ↔ _
    rw [View.materialize_read]
    exact p.exactLinks i j⟩

/-- Append a new occurrence and output the dense auxiliary checkpoint. -/
def Index.push (p : Index k m) (edge : Edge k) : Index k (m+1) :=
  (p.pushView edge).checkpoint

@[simp] theorem Index.checkpoint_link (p : Index k m) (i j : Fin m) :
    p.checkpoint.link i j = p.link i j := p.links.materialize_read i j

def Index.linkProbe (p : Index k m) (i j : Fin m) : Bool × Nat := p.links.probe i j

def Index.linkDepth (p : Index k m) : Nat := p.links.depth

def Index.linkBits (p : Index k m) : Nat := p.links.bits

@[simp] theorem Index.checkpoint_depth (p : Index k m) : p.checkpoint.linkDepth = 0 := rfl

@[simp] theorem Index.checkpoint_bits (p : Index k m) : p.checkpoint.linkBits = m*m := rfl

theorem Index.linkProbe_spec (p : Index k m) (i j : Fin m) :
    (p.linkProbe i j).1 = p.link i j ∧ (p.linkProbe i j).2 ≤ p.linkDepth+1 := p.links.probe_spec i j

theorem Index.pushView_depth_le (p : Index k m) (edge : Edge k) :
    (p.pushView edge).linkDepth ≤ p.linkDepth+1 := p.links.pushBorders_depth_le _ _

theorem Index.pushWithEmpty_bits_le (p : Index k m) (edge : Edge k) (skipIn skipOut : Bool)
    (inSound : skipIn = true → ∀ i, p.incoming edge i = false)
    (outSound : skipOut = true → ∀ i, p.outgoing edge i = false) :
    (p.pushWithEmpty edge skipIn skipOut inSound outSound).linkBits ≤
      p.linkBits + (if skipIn then 0 else m) + (if skipOut then 0 else m) := by
  have h := p.links.pushBorders_bits_le (encodeBorder skipIn (p.incoming edge)) (encodeBorder skipOut (p.outgoing edge))
  cases skipIn <;> cases skipOut <;> exact h

theorem Index.pushWithBorders_bits_le (p : Index k m) (edge : Edge k) (enter leave : Border m)
    (inSound : ∀ i, enter.get i = p.incoming edge i) (outSound : ∀ i, leave.get i = p.outgoing edge i) :
    (p.pushWithBorders edge enter leave inSound outSound).linkBits ≤ p.linkBits+enter.slots+leave.slots :=
  p.links.pushBorders_bits_le enter leave

theorem Index.pushWithBorders_zero_bits (p : Index k m) (edge : Edge k) (enter leave : Border m)
    (inSound : ∀ i, enter.get i = p.incoming edge i) (outSound : ∀ i, leave.get i = p.outgoing edge i)
    (noIn : enter = .zero) (noOut : leave = .zero) :
    (p.pushWithBorders edge enter leave inSound outSound).linkBits = p.linkBits := by
  subst enter
  subst leave
  exact p.links.pushBorders_zero_bits

theorem Index.pushView_bits_le (p : Index k m) (edge : Edge k) :
    (p.pushView edge).linkBits ≤ p.linkBits+2*m := by
  simpa [pushView,Nat.two_mul,Nat.add_assoc] using p.pushWithEmpty_bits_le edge false false (by simp) (by simp)

theorem Index.pushWithEmpty_zero_bits (p : Index k m) (edge : Edge k) (skipIn skipOut : Bool)
    (inSound : skipIn = true → ∀ i, p.incoming edge i = false)
    (outSound : skipOut = true → ∀ i, p.outgoing edge i = false)
    (inEmpty : skipIn = true) (outEmpty : skipOut = true) :
    (p.pushWithEmpty edge skipIn skipOut inSound outSound).linkBits = p.linkBits := by
  subst skipIn
  subst skipOut
  exact p.pushWithBorders_zero_bits edge _ _ _ _ rfl rfl

@[simp] theorem Index.pushView_old (p : Index k m) (edge : Edge k) (i : Fin m) :
    (p.pushView edge).edges.get i.castSucc = p.edges.get i := edge_push_old _ _ _

@[simp] theorem Index.pushView_last (p : Index k m) (edge : Edge k) :
    (p.pushView edge).edges.get (Fin.last m) = edge := edge_push_last _ _

/-- Certified direct hit lists for an append whose closed borders are read on demand. -/
structure Index.DeferredAppend (p : Index k m) (edge : Edge k) where
  enter : List (Fin m)
  leave : List (Fin m)
  enter_exact : ∀ i, i ∈ enter ↔ p.incoming edge i = true
  leave_exact : ∀ i, i ∈ leave ↔ p.outgoing edge i = true

def Index.DeferredAppend.closure {p : Index k m} {edge : Edge k}
    (edit : p.DeferredAppend edge) : SupportAppend m :=
  ⟨p.links,edit.enter,edit.leave⟩

def Index.DeferredAppend.link {p : Index k m} {edge : Edge k}
    (edit : p.DeferredAppend edge) (i j : Fin (m+1)) : Bool :=
  edit.closure.read i j

def Index.DeferredAppend.edgeAt {p : Index k m} {edge : Edge k}
    (_edit : p.DeferredAppend edge) (i : Fin (m+1)) : Edge k :=
  if old : i.val < m then p.edges.get ⟨i.val,old⟩ else edge

theorem Index.DeferredAppend.edgeAt_exact {p : Index k m} {edge : Edge k}
    (edit : p.DeferredAppend edge) (i : Fin (m+1)) : edit.edgeAt i = (p.pushView edge).edges.get i := by
  induction i using Fin.lastCases with
  | last => simp [edgeAt]
  | cast i => simp [edgeAt,i.isLt]

private theorem vector_of_support (support : List (Fin m)) (read : Fin m → Bool)
    (exact : ∀ i, i ∈ support ↔ read i = true) :
    (Vector.ofFn fun i => support.contains i) = Vector.ofFn read := by
  apply Vector.ext
  intro i bound
  change (Vector.ofFn fun i => support.contains i).get ⟨i,bound⟩ = (Vector.ofFn read).get ⟨i,bound⟩
  rw [vector_get_ofFn,vector_get_ofFn]
  exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans (exact _))

theorem Index.DeferredAppend.link_exact {p : Index k m} {edge : Edge k}
    (edit : p.DeferredAppend edge) (i j : Fin (m+1)) :
    edit.link i j = (p.pushView edge).link i j := by
  rw [link,SupportAppend.read_eq_append]
  change (p.links.materialize.append (Vector.ofFn fun i => edit.enter.contains i)
    (Vector.ofFn fun i => edit.leave.contains i)).read i j = _
  rw [vector_of_support edit.enter _ edit.enter_exact,vector_of_support edit.leave _ edit.leave_exact,
    ← p.links.push_read]
  rfl

/-- Commit deferred probes to the eager representation while preserving the endpoints. -/
def Index.DeferredAppend.commit {p : Index k m} {edge : Edge k}
    (edit : p.DeferredAppend edge) : Index k (m+1) :=
  ⟨p.base,p.edges.push edge,edit.closure.toView,fun i j => by
    rw [SupportAppend.toView_read]
    change edit.link i j = true ↔ _
    rw [edit.link_exact]
    exact (p.pushView edge).exactLinks i j⟩

theorem Index.DeferredAppend.commit_exact {p : Index k m} {edge : Edge k}
    (edit : p.DeferredAppend edge) : edit.commit = p.pushView edge := by
  unfold commit
  change ⟨p.base,p.edges.push edge,edit.closure.toView,_⟩ = p.pushView edge
  have same : edit.closure.toView = (p.pushView edge).links := by
    unfold closure SupportAppend.toView
    dsimp only
    rw [supportVector_eq,supportVector_eq,vector_of_support edit.enter _ edit.enter_exact,
      vector_of_support edit.leave _ edit.leave_exact]
    rfl
  simp only [same]
  rfl

@[simp] theorem Index.push_old (p : Index k m) (edge : Edge k) (i : Fin m) :
    (p.push edge).edges.get i.castSucc = p.edges.get i := edge_push_old _ _ _

@[simp] theorem Index.push_last (p : Index k m) (edge : Edge k) :
    (p.push edge).edges.get (Fin.last m) = edge := edge_push_last _ _

private theorem Index.checkpoint_eq {p q : Index k m} (base : p.base = q.base) (edges : p.edges = q.edges) :
    p.checkpoint = q.checkpoint := by
  have links : p.links.materialize = q.links.materialize := by
    apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    change p.links.materialize.read ⟨i,hi⟩ ⟨j,hj⟩ = q.links.materialize.read ⟨i,hi⟩ ⟨j,hj⟩
    apply Bool.eq_iff_iff.mpr
    rw [View.materialize_read,View.materialize_read,p.exactLinks,q.exactLinks,base,edges]
  cases p
  cases q
  cases base
  cases edges
  unfold Index.checkpoint
  congr 1
  exact congrArg View.dense links

theorem Index.pushWithEmpty_checkpoint (p : Index k m) (edge : Edge k) (skipIn skipOut : Bool)
    (inSound : skipIn = true → ∀ i, p.incoming edge i = false)
    (outSound : skipOut = true → ∀ i, p.outgoing edge i = false) :
    (p.pushWithEmpty edge skipIn skipOut inSound outSound).checkpoint = p.push edge :=
  Index.checkpoint_eq rfl rfl

theorem Index.pushWithBorders_checkpoint (p : Index k m) (edge : Edge k) (enter leave : Border m)
    (inSound : ∀ i, enter.get i = p.incoming edge i) (outSound : ∀ i, leave.get i = p.outgoing edge i) :
    (p.pushWithBorders edge enter leave inSound outSound).checkpoint = p.push edge :=
  Index.checkpoint_eq rfl rfl

/-- Full index equality with a fresh compilation, including endpoint identities. -/
theorem compile_push (base : ClosedView k) (edges : List (Edge k)) (edge : Edge k) :
    HEq ((compile base edges).push edge) (compile base (edges ++ [edge])) := by
  let p := (compile base edges).pushView edge
  let q := compile base (edges ++ [edge])
  have ordinals : (edges ++ [edge]).length = edges.length+1 := by simp
  have ext {a b : Nat} (p : Index k a) (q : Index k b) (size : a = b)
      (base : p.base = q.base) (data : p.edges.toArray = q.edges.toArray) : HEq p.checkpoint q.checkpoint := by
    cases size
    exact heq_of_eq (Index.checkpoint_eq base (Vector.toArray_inj.mp data))
  change HEq p.checkpoint q.checkpoint
  apply ext p q ordinals.symm rfl
  simp [p,q,Index.pushView,Index.pushWithEmpty,Index.pushWithBorders,compile]

theorem Index.push_link_all (p : Index k m) (edge : Edge k)
    (enter : ∀ i, p.base.reaches (p.edges.get i).2 edge.1 = true)
    (leave : ∀ i, p.base.reaches edge.2 (p.edges.get i).1 = true) (i j : Fin m) :
    (p.push edge).link i.castSucc j.castSucc = true := by
  rw [push,checkpoint_link]
  change (p.links.push (Vector.ofFn (p.incoming edge)) (Vector.ofFn (p.outgoing edge))).read
    i.castSucc j.castSucc = true
  rw [View.push_read]
  exact p.links.materialize.append_all_old _ _ (fun a => (View.materialize_read _ _ _).trans (p.linkRefl a))
    (by simpa only [Index.incoming,vector_get_ofFn] using enter)
    (by simpa only [Index.outgoing,vector_get_ofFn] using leave) i j

/-- Use a checkpoint only when retaining the new view would exceed the depth budget. -/
def Index.pushBounded (p : Index k m) (edge : Edge k) (limit : Nat) : Index k (m+1) :=
  let next := p.pushView edge
  if next.linkDepth ≤ limit then next else next.checkpoint

theorem Index.pushBounded_depth (p : Index k m) (edge : Edge k) (limit : Nat) :
    (p.pushBounded edge limit).linkDepth ≤ limit := by
  unfold pushBounded
  dsimp only
  split
  · assumption
  · simp

theorem Index.pushBounded_probe_le (p : Index k m) (edge : Edge k) (limit : Nat) (i j : Fin (m+1)) :
    ((p.pushBounded edge limit).linkProbe i j).2 ≤ limit+1 :=
  Nat.le_trans ((p.pushBounded edge limit).linkProbe_spec i j).2
    (Nat.succ_le_succ (p.pushBounded_depth edge limit))

/-- Apply the same incremental update throughout an ordered stream of arrows. -/
def Index.pushAll (p : Index k m) (edges : List (Edge k)) : Sigma (Index k) :=
  edges.foldl (fun state edge => ⟨state.1+1,state.2.push edge⟩) ⟨m,p⟩

theorem compile_pushAll (base : ClosedView k) (prior added : List (Edge k)) :
    (compile base prior).pushAll added = ⟨(prior ++ added).length,compile base (prior ++ added)⟩ := by
  induction added generalizing prior with
  | nil =>
    exact congrArg (fun edges => (⟨edges.length,compile base edges⟩ : Sigma (Index k)))
      (List.append_nil prior).symm
  | cons edge tail ih =>
    have prefixEq :
        (⟨prior.length+1,(compile base prior).push edge⟩ : Sigma (Index k)) =
          ⟨(prior ++ [edge]).length,compile base (prior ++ [edge])⟩ :=
      Sigma.ext (by simp) (compile_push base prior edge)
    unfold Index.pushAll
    rw [List.foldl_cons,prefixEq]
    exact (ih (prior ++ [edge])).trans
      (congrArg (fun edges => (⟨edges.length,compile base edges⟩ : Sigma (Index k)))
        (List.append_assoc prior [edge] tail))

def Index.pushViews (p : Index k m) (edges : List (Edge k)) : Sigma (Index k) :=
  edges.foldl (fun state edge => ⟨state.1+1,state.2.pushView edge⟩) ⟨m,p⟩

theorem Index.pushViews_checkpoint (p : Index k m) (edges : List (Edge k)) :
    let q := p.pushViews edges
    (⟨q.1,q.2.checkpoint⟩ : Sigma (Index k)) = p.checkpoint.pushAll edges := by
  induction edges generalizing m with
  | nil => rfl
  | cons edge rest ih =>
    have step : (p.pushView edge).checkpoint = p.checkpoint.push edge :=
      Index.checkpoint_eq rfl rfl
    simp only [pushViews,List.foldl_cons,pushAll]
    exact (ih (p.pushView edge)).trans
      (congrArg (fun q : Index k (m+1) => q.pushAll rest) step)

theorem compile_pushViews (base : ClosedView k) (prior added : List (Edge k)) :
    let q := (compile base prior).pushViews added
    (⟨q.1,q.2.checkpoint⟩ : Sigma (Index k)) =
      ⟨(prior ++ added).length,compile base (prior ++ added)⟩ :=
  ((compile base prior).pushViews_checkpoint added).trans (compile_pushAll base prior added)

private def Index.through (p : Index k m) (left right : Vector Bool m) : Bool :=
  let exits := p.links.act true left
  (List.finRange m).any fun j => exits.get j && right.get j

@[simp] private theorem Index.checkpoint_through (p : Index k m) (left right : Vector Bool m) :
    p.checkpoint.through left right = p.through left right := by
  simp only [through,checkpoint,View.act_materialize]

private theorem Index.through_true (p : Index k m) (left right : Fin m → Bool) :
    p.through (Vector.ofFn left) (Vector.ofFn right) = true ↔
      ∃ i j, left i = true ∧ p.links.read i j = true ∧ right j = true := by
  have getOfFn (f : Fin m → Bool) (i : Fin m) : (Vector.ofFn f).get i = f i := by simp [Vector.get]
  simp only [through,View.act_reverse,List.any_eq_true,mem_finRange,true_and,Bool.and_eq_true_iff,getOfFn]
  constructor
  · rintro ⟨j,⟨i,path,start⟩,endAt⟩
    exact ⟨i,j,start,path,endAt⟩
  · rintro ⟨i,j,a,b,c⟩
    exact ⟨j,⟨i,b,a⟩,c⟩

def Index.reaches (p : Index k m) (x y : Fin k) : Bool :=
  p.base.reaches x y || p.through (Vector.ofFn fun i => p.base.reaches x (p.edges.get i).1)
    (Vector.ofFn fun j => p.base.reaches (p.edges.get j).2 y)

theorem Index.reaches_true (p : Index k m) (x y : Fin k) : p.reaches x y = true ↔
    p.base.reaches x y = true ∨ ∃ i j, p.base.reaches x (p.edges.get i).1 = true ∧
      p.links.read i j = true ∧ p.base.reaches (p.edges.get j).2 y = true := by
  rw [reaches,Bool.or_eq_true_iff,p.through_true]

/-- Skip bridge propagation when the source cannot reach any bridge entrance. -/
def Index.guardedReach (p : Index k m) (x y : Fin k) : Bool :=
  if p.base.reaches x y then true
  else
    let entries := Vector.ofFn fun i => p.base.reaches x (p.edges.get i).1
    if (List.finRange m).any entries.get then
      let exits := p.links.act true entries
      (List.finRange m).any fun j => exits.get j && p.base.reaches (p.edges.get j).2 y
    else false

theorem Index.guardedReach_noEntrance (p : Index k m) (x y : Fin k)
    (absent : ∀ i, p.base.reaches x (p.edges.get i).1 = false) :
    p.guardedReach x y = p.base.reaches x y := by
  simp [guardedReach,vector_get_ofFn,absent,List.any_eq_true]

structure PreparedRow (k m : Nat) where
  private index : Index k m
  private source : Fin k
  private exits : Vector Bool m

private def Index.prepareFrom (p : Index k m) (x : Fin k) (entries : Vector Bool m) : PreparedRow k m :=
  ⟨p,x,p.links.act true entries⟩

/-- Cache the reachable inserted exits when several queries share a source. -/
def Index.prepareRow (p : Index k m) (x : Fin k) : PreparedRow k m :=
  p.prepareFrom x (Vector.ofFn fun i => p.base.reaches x (p.edges.get i).1)

def PreparedRow.read (row : PreparedRow k m) (y : Fin k) : Bool :=
  row.index.base.reaches row.source y || (List.finRange m).any fun j =>
    row.exits.get j && row.index.base.reaches (row.index.edges.get j).2 y

theorem Index.prepareRow_exact (p : Index k m) (x y : Fin k) :
    (p.prepareRow x).read y = p.reaches x y := by
  have getOfFn (f : Fin m → Bool) (i : Fin m) : (Vector.ofFn f).get i = f i := by simp [Vector.get]
  have same : (p.prepareRow x).read y = true ↔ p.reaches x y = true := by
    rw [p.reaches_true]
    simp only [PreparedRow.read,prepareRow,prepareFrom,View.act_reverse,Bool.or_eq_true_iff,List.any_eq_true,mem_finRange,true_and,
      Bool.and_eq_true_iff,getOfFn]
    apply or_congr Iff.rfl
    exact ⟨fun ⟨j,⟨i,link,start⟩,finish⟩ => ⟨i,j,start,link,finish⟩,
      fun ⟨i,j,start,link,finish⟩ => ⟨j,⟨i,link,start⟩,finish⟩⟩
  cases a : (p.prepareRow x).read y <;> cases b : p.reaches x y <;> simp_all

theorem Index.guardedReach_exact (p : Index k m) (x y : Fin k) :
    p.guardedReach x y = p.reaches x y := by
  by_cases direct : p.base.reaches x y = true
  · have reached := (p.reaches_true x y).mpr (.inl direct)
    simp [guardedReach,direct,reached]
  by_cases entry : ∃ i, p.base.reaches x (p.edges.get i).1 = true
  · have gate : (List.finRange m).any
        (Vector.ofFn fun i => p.base.reaches x (p.edges.get i).1).get = true := by
      obtain ⟨i,start⟩ := entry
      exact List.any_eq_true.mpr ⟨i,mem_finRange i,(vector_get_ofFn _ _).trans start⟩
    have off := Bool.eq_false_iff.mpr direct
    rw [← p.prepareRow_exact x y]
    simp [guardedReach,PreparedRow.read,prepareRow,prepareFrom,off,gate]
  · have absent (i : Fin m) : p.base.reaches x (p.edges.get i).1 = false :=
      Bool.eq_false_iff.mpr (fun on => entry ⟨i,on⟩)
    rw [p.guardedReach_noEntrance x y absent,Bool.eq_false_iff.mpr direct]
    symm
    apply Bool.eq_false_iff.mpr
    intro reached
    rcases (p.reaches_true x y).mp reached with old | ⟨i,_,start,_,_⟩
    · exact direct old
    · exact entry ⟨i,start⟩

/-- Exact Boolean results for a fixed reader on ordered keys. -/
structure SourceMemo {α : Type u} [Ord α] (read : α → Bool) where
  private table : Std.TreeMap α Bool
  private sound : ∀ i b, table[i]? = some b → b = read i

@[inline] def SourceMemo.empty {α : Type u} [Ord α] [Std.TransOrd α] (read : α → Bool) : SourceMemo read :=
  ⟨∅,by simp⟩

@[inline] def SourceMemo.size {α : Type u} [Ord α] {read : α → Bool} (memo : SourceMemo read) : Nat :=
  memo.table.size

/-- Transport a table to an equal reader while sharing its stored keys and values. -/
@[inline] def SourceMemo.rebind {α : Type u} [Ord α] {read next : α → Bool} (memo : SourceMemo read)
    (same : read = next) : SourceMemo next :=
  ⟨memo.table,fun i b found => (memo.sound i b found).trans (congrFun same i)⟩

@[simp] theorem SourceMemo.rebind_size {α : Type u} [Ord α] {read next : α → Bool} (memo : SourceMemo read)
    (same : read = next) : (memo.rebind same).size = memo.size := rfl

@[inline] def SourceMemo.contains {α : Type u} [Ord α] {read : α → Bool} (memo : SourceMemo read) (i : α) : Bool := memo.table.contains i

/-- Look up a certified bit without evaluating the associated reader on a miss. -/
@[inline] def SourceMemo.lookup {α : Type u} [Ord α] {read : α → Bool} (memo : SourceMemo read) (i : α) :
    Option {b : Bool // b = read i} :=
  match found : memo.table[i]? with
  | some b => some ⟨b,memo.sound i b found⟩
  | none => none

/-- Enumerate just the stored keys with the requested answer. -/
@[nospecialize] def SourceMemo.keysWith {α : Type u} [Ord α] {read : α → Bool} (memo : SourceMemo read) (answer : Bool) :
    List α :=
  (memo.table.toList.filter (fun entry => entry.2 == answer)).map Prod.fst

theorem SourceMemo.keysWith_nodup {α : Type u} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    {read : α → Bool} (memo : SourceMemo read) (answer : Bool) : (memo.keysWith answer).Nodup := by
  simp only [keysWith,List.Nodup,List.pairwise_map]
  exact (Std.TreeMap.distinct_keys_toList.filter _).imp
    (fun notSame eq => notSame (Std.compare_eq_iff_eq.mpr eq))

theorem SourceMemo.mem_keysWith {α : Type u} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    {read : α → Bool} (memo : SourceMemo read) (answer : Bool) (key : α) :
    key ∈ memo.keysWith answer ↔ (memo.lookup key).map Subtype.val = some answer := by
  have erase : (memo.lookup key).map Subtype.val = memo.table[key]? := by
    unfold lookup
    split <;> rename_i hit <;> exact hit.symm
  rw [erase]
  simp only [keysWith,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨name,bit⟩,⟨found,same⟩,rfl⟩
    change bit = answer at same
    exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (same ▸ found)
  · intro found
    exact ⟨(key,answer),⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,rfl⟩,rfl⟩

theorem SourceMemo.lookup_none {α : Type u} [Ord α] [Std.TransOrd α] {read : α → Bool} (memo : SourceMemo read) (i : α) :
    memo.lookup i = none ↔ memo.contains i = false := by
  unfold lookup
  split <;> rename_i found <;> simp [contains,Std.TreeMap.contains_eq_isSome_getElem?,found]

/-- Store a computed value, whose proof may come from an incremental evaluation. -/
@[inline] def SourceMemo.record {α : Type u} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] {read : α → Bool} (memo : SourceMemo read) (i : α)
    (b : Bool) (exact : b = read i) : SourceMemo read :=
  ⟨memo.table.insert i b,fun j c found => by
    rw [Std.TreeMap.getElem?_insert] at found
    split at found
    · rename_i same
      have eq := Std.compare_eq_iff_eq.mp same
      exact (Option.some.inj found).symm.trans (exact.trans (congrArg read eq))
    · exact memo.sound _ _ found⟩

theorem SourceMemo.record_size {α : Type u} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    {read : α → Bool} (memo : SourceMemo read) (i : α)
    (b : Bool) (exact : b = read i) (missing : memo.lookup i = none) :
    (memo.record i b exact).size = memo.size+1 := by
  have absent := (memo.lookup_none i).mp missing
  change memo.table.contains i = false at absent
  simp [record,size,Std.TreeMap.size_insert,absent]

theorem SourceMemo.lookup_record {α : Type u} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    {read : α → Bool} (memo : SourceMemo read) (i : α) (b : Bool) (exact : b = read i) :
    (memo.record i b exact).lookup i = some ⟨b,exact⟩ := by
  unfold lookup
  split
  · rename_i found
    simpa [record] using found.symm
  · rename_i impossible
    simp [record] at impossible

theorem SourceMemo.record_preserves {α : Type u} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    {read : α → Bool} (memo : SourceMemo read) (i j : α) (b : Bool) (exact : b = read i)
    (saved : (memo.lookup j).isSome = true) :
    ((memo.record i b exact).lookup j).isSome = true := by
  have present : memo.table.contains j = true := by
    cases atKey : memo.contains j with
    | true => exact atKey
    | false =>
      have missing := (memo.lookup_none j).mpr atKey
      simp [missing] at saved
  cases hit : (memo.record i b exact).lookup j with
  | some => rfl
  | none =>
    have absent := ((memo.record i b exact).lookup_none j).mp hit
    simp [contains,record,Std.TreeMap.contains_insert,present] at absent

theorem SourceMemo.size_le {α : Type u} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    {read : α → Bool} (memo : SourceMemo read) (keys : List α) (covers : ∀ j, j ∈ keys) :
    memo.size ≤ keys.length := by
  classical
  have unique : memo.table.keys.Nodup := (Std.TreeMap.distinct_keys (t := memo.table)).imp
    (fun different equal => different (Std.compare_eq_iff_eq.mpr equal))
  simpa [size] using nodup_length_of_subset memo.table.keys keys unique (fun j _ => covers j)

private structure SourceMemo.Request {α : Type u} [Ord α]
    {read : α → Bool} (memo : SourceMemo read) (i : α) where
  value : Bool
  exact : value = read i
  next : SourceMemo read
  reads : Nat
  growth : next.size = memo.size + reads
  keys : ∀ j, next.contains j = true ↔ memo.contains j = true ∨ j = i

@[inline] private def SourceMemo.request {α : Type u} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    {read : α → Bool} (memo : SourceMemo read) (i : α) : memo.Request i :=
  match cached : memo.table[i]? with
  | some b => ⟨b,memo.sound i b cached,memo,0,by simp,fun j => by
      have present : memo.contains i = true := by simp [contains,Std.TreeMap.contains_eq_isSome_getElem?,cached]
      exact ⟨Or.inl,fun hit => hit.elim id (fun same => same.symm ▸ present)⟩⟩
  | none =>
    let b := read i
    let next := memo.record i b rfl
    ⟨b,rfl,next,1,by
      apply memo.record_size
      exact (memo.lookup_none i).mpr (by simp [contains,Std.TreeMap.contains_eq_isSome_getElem?,cached]),
      fun j => by
        simp only [next,record,contains,Std.TreeMap.contains_insert,Bool.or_eq_true_iff,
          beq_iff_eq,Std.compare_eq_iff_eq]
        exact ⟨fun h => h.elim (fun same => .inr same.symm) Or.inl,
          fun h => h.elim Or.inr (fun same => .inl same.symm)⟩⟩

private theorem SourceMemo.request_zero {α : Type u} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    {read : α → Bool} (memo : SourceMemo read) (i : α) :
    (memo.request i).reads = 0 ↔ memo.contains i = true := by
  unfold request
  split <;> rename_i cached <;> simp [contains,Std.TreeMap.contains_eq_isSome_getElem?,cached]

structure SourceMemo.Batch {α : Type u} [Ord α]
    {read : α → Bool} (memo : SourceMemo read) (keys : List (α)) where
  values : List Bool
  exact : values = keys.map read
  next : SourceMemo read
  reads : Nat
  growth : next.size = memo.size + reads
  membership : ∀ j, next.contains j = true ↔ memo.contains j = true ∨ j ∈ keys
  bounded : reads ≤ keys.length

@[nospecialize] def SourceMemo.batch {α : Type u} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    {read : α → Bool} (memo : SourceMemo read) :
    (keys : List (α)) → memo.Batch keys
  | [] => ⟨[],rfl,memo,0,by simp,fun _ => by simp,by simp⟩
  | i::keys =>
    let first := memo.request i
    let rest := first.next.batch keys
    ⟨first.value :: rest.values,by rw [first.exact,rest.exact,List.map_cons],
      rest.next,first.reads+rest.reads,by rw [rest.growth,first.growth,Nat.add_assoc],
      fun j => by rw [rest.membership,first.keys,List.mem_cons,or_assoc],
      by
        have step : first.reads ≤ 1 := by
          unfold first request
          split
          · exact Nat.zero_le _
          · exact Nat.le_refl _
        have tail := rest.bounded
        simp only [List.length_cons]
        omega⟩

/-- Each requested key absent from the starting cache costs one read, regardless of multiplicity. -/
def SourceMemo.FreshReads {α : Type u} [Ord α]
    {read : α → Bool} (memo : SourceMemo read)
    (keys : List (α)) (reads : Nat) : Prop :=
  ∃ misses : List (α), misses.Nodup ∧ misses.length = reads ∧
    ∀ j, j ∈ misses ↔ j ∈ keys ∧ memo.contains j = false

theorem SourceMemo.batch_freshReads {α : Type u} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    {read : α → Bool} (memo : SourceMemo read) (keys : List (α)) :
    memo.FreshReads keys (memo.batch keys).reads := by
  induction keys generalizing memo with
  | nil => exact ⟨[],by simp,by simp [batch],by simp⟩
  | cons i keys ih =>
    let first := memo.request i
    obtain ⟨misses,unique,count,member⟩ := ih first.next
    simp only [batch]
    change memo.FreshReads (i :: keys) (first.reads+(first.next.batch keys).reads)
    have missing (j : α) : first.next.contains j = false ↔ memo.contains j = false ∧ j ≠ i := by
      simp only [Bool.eq_false_iff,Ne,first.keys,not_or]
    by_cases cached : memo.contains i = true
    · have zero := (memo.request_zero i).mpr cached
      change first.reads = 0 at zero
      refine ⟨misses,unique,by rwa [zero,Nat.zero_add],?_⟩
      intro j
      rw [member,missing,List.mem_cons]
      by_cases same : j = i
      · subst j
        simp [cached]
      · simp [same]
    · have one : first.reads = 1 := by
        unfold first request
        split
        · rename_i found
          exact (cached (by simp [contains,Std.TreeMap.contains_eq_isSome_getElem?,found])).elim
        · rfl
      refine ⟨i :: misses,List.nodup_cons.mpr ⟨?_,unique⟩,?_,?_⟩
      · simp [member,missing]
      · rw [List.length_cons,count,one,Nat.add_comm]
      · intro j
        rw [List.mem_cons,member,missing,List.mem_cons]
        by_cases same : j = i
        · subst j
          simp [Bool.eq_false_iff.mpr cached]
        · simp [same]

/-- Splitting a requested list into batches preserves the total number of cold keys. -/
theorem SourceMemo.batch_append_reads {α : Type u} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    {read : α → Bool} (memo : SourceMemo read) (left right : List α) :
    (memo.batch (left ++ right)).reads =
      (memo.batch left).reads + ((memo.batch left).next.batch right).reads := by
  induction left generalizing memo with
  | nil =>
    rw [List.nil_append]
    rw [batch.eq_1]
    simp
  | cons i left ih =>
    rw [List.cons_append,batch.eq_2,batch.eq_2]
    simp only
    rw [ih,Nat.add_assoc]

private theorem SourceMemo.batch_zero {α : Type u} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    {read : α → Bool} (memo : SourceMemo read) (keys : List (α)) :
    (memo.batch keys).reads = 0 ↔ ∀ j ∈ keys, memo.contains j = true := by
  induction keys generalizing memo with
  | nil => simp [batch]
  | cons i keys ih =>
    let first := memo.request i
    simp only [batch]
    change first.reads + (first.next.batch keys).reads = 0 ↔ _
    have both : first.reads + (first.next.batch keys).reads = 0 ↔
        first.reads = 0 ∧ (first.next.batch keys).reads = 0 := by omega
    rw [both,SourceMemo.request_zero,ih]
    constructor
    · rintro ⟨hit,rest⟩ j used
      rcases List.mem_cons.mp used with rfl | inTail
      · exact hit
      · exact ((first.keys j).mp (rest j inTail)).elim id (fun eq => eq.symm ▸ hit)
    · intro cached
      exact ⟨cached i (.head _),fun j used => (first.keys j).mpr (.inl (cached j (.tail i used)))⟩

structure Index.RowPreparation (p : Index k m) (x : Fin k) (memo : SourceMemo (p.base.reaches x)) where
  row : PreparedRow k m
  next : SourceMemo (p.base.reaches x)
  reads : Nat
  exact : ∀ y, row.read y = p.reaches x y
  growth : next.size = memo.size + reads
  membership : ∀ j, next.contains j = true ↔ memo.contains j = true ∨ ∃ i, (p.edges.get i).1 = j
  bounded : reads ≤ m
  noReads : reads = 0 ↔ ∀ i, memo.contains (p.edges.get i).1 = true

/-- Reuse the stable base prefixes, then recompute exits for the current auxiliary closure. -/
def Index.prepareRowMemo (p : Index k m) (x : Fin k) (memo : SourceMemo (p.base.reaches x)) :
    p.RowPreparation x memo :=
  let keys := List.ofFn fun i => (p.edges.get i).1
  let fetched := memo.batch keys
  let entries : Vector Bool m := ⟨fetched.values.toArray,by simp [fetched.exact,keys]⟩
  ⟨p.prepareFrom x entries,fetched.next,fetched.reads,fun y => by
      have same : entries = Vector.ofFn (fun i => p.base.reaches x (p.edges.get i).1) := by
        apply Vector.ext
        intro i hi
        simp [entries,fetched.exact,keys]
      rw [same]
      exact p.prepareRow_exact x y,
    fetched.growth,fun j => by
      rw [fetched.membership]
      simp [keys,List.mem_ofFn],
    by simpa [keys] using fetched.bounded,
    by
      rw [memo.batch_zero]
      simp only [keys,List.mem_ofFn]
      constructor
      · intro all i
        exact all (p.edges.get i).1 ⟨i,rfl⟩
      · rintro all j ⟨i,h⟩
        rw [← h]
        exact all i⟩

theorem Index.contains (p : Index k m) {x y : Fin k} (existing : p.base.reaches x y = true) :
    p.reaches x y = true := (p.reaches_true x y).mpr (.inl existing)

theorem Index.inserted (p : Index k m) (i : Fin m) : p.reaches (p.edges.get i).1 (p.edges.get i).2 = true :=
  (p.reaches_true _ _).mpr (.inr ⟨i,i,p.base.refl _,p.linkRefl i,p.base.refl _⟩)

theorem Index.refl (p : Index k m) (i : Fin k) : p.reaches i i = true := p.contains (p.base.refl i)

theorem Index.trans (p : Index k m) {x y z : Fin k} (xy : p.reaches x y = true) (yz : p.reaches y z = true) :
    p.reaches x z = true := by
  apply (p.reaches_true x z).mpr
  rcases (p.reaches_true x y).mp xy with before | ⟨i,j,entry,joined,ending⟩ <;>
    rcases (p.reaches_true y z).mp yz with after | ⟨l,r,start,more,leave⟩
  · exact .inl (p.base.trans before after)
  · exact .inr ⟨l,r,p.base.trans before start,more,leave⟩
  · exact .inr ⟨i,j,entry,joined,p.base.trans ending after⟩
  · exact .inr ⟨i,r,entry,p.linkTrans (p.linkTrans joined (p.step j l (p.base.trans ending start))) more,leave⟩

/-- Any transitive relation that contains the base and the requested arrows contains the indexed relation. -/
theorem Index.least (p : Index k m) (read : Fin k → Fin k → Bool)
    (transitive : ∀ {x y z}, read x y = true → read y z = true → read x z = true)
    (extendsBase : ∀ {x y}, p.base.reaches x y = true → read x y = true)
    (extendsEdges : ∀ i, read (p.edges.get i).1 (p.edges.get i).2 = true)
    {x y : Fin k} (connected : p.reaches x y = true) : read x y = true := by
  have follow {i j : Fin m} (path : Between (transitions p.base p.edges) i j) :
      read (p.edges.get i).1 (p.edges.get j).2 = true := by
    induction path with
    | refl => exact extendsEdges i
    | @step prior dst earlier edge ih =>
      exact transitive (transitive ih (extendsBase ((transitions_exact p.base p.edges prior dst).mp edge)))
        (extendsEdges dst)
  rcases (p.reaches_true x y).mp connected with existing | ⟨i,j,entry,joined,out⟩
  · exact extendsBase existing
  · have walk := (p.exactLinks i j).mp joined
    exact transitive (transitive (extendsBase entry) (follow walk)) (extendsBase out)

private theorem Index.preserves (p : Index k m) (v : Fin k → Bool)
    (base : ∀ i j, p.base.reaches i j = true → v i = true → v j = true)
    (edges : ∀ i, v (p.edges.get i).1 = true → v (p.edges.get i).2 = true)
    {x y : Fin k} (connected : p.reaches x y = true) (on : v x = true) : v y = true := by
  let read := fun a b => !v a || v b
  have rule (a b : Fin k) : read a b = true ↔ (v a = true → v b = true) := by
    cases va : v a <;> cases vb : v b <;> simp [read,va,vb]
  have step := p.least read (fun {a b c} ab bc => (rule a c).mpr fun atA =>
    (rule b c).mp bc ((rule a b).mp ab atA))
    (fun {a b} edge => (rule a b).mpr (base a b edge)) (fun i => (rule _ _).mpr (edges i)) connected
  exact (rule x y).mp step on

/-- An old row changes exactly when an inserted arrow exits its old reachable set. -/
def Index.pathRowChanged (p : Index k m) (x : Fin k) : Bool :=
  (List.finRange m).any fun i =>
    p.base.reaches x (p.edges.get i).1 && !p.base.reaches x (p.edges.get i).2

theorem Index.pathRowChanged_exact (p : Index k m) (x : Fin k) :
    p.pathRowChanged x = true ↔ ∃ y, p.base.reaches x y ≠ p.reaches x y := by
  simp only [pathRowChanged,List.any_eq_true,mem_finRange,true_and,Bool.and_eq_true_iff,Bool.not_eq_true']
  constructor
  · rintro ⟨i,src,dst⟩
    refine ⟨(p.edges.get i).2,?_⟩
    rw [dst,p.trans (p.contains src) (p.inserted i)]
    decide
  · rintro ⟨y,changed⟩
    apply Classical.byContradiction
    intro none
    have same (z : Fin k) (reaches : p.reaches x z = true) : p.base.reaches x z = true := by
      refine p.preserves (p.base.reaches x) (fun _ _ step prior => p.base.trans prior step) ?_
        reaches (p.base.refl x)
      intro i src
      cases dst : p.base.reaches x (p.edges.get i).2
      · exact (none ⟨i,src,dst⟩).elim
      · rfl
    apply changed
    cases old : p.base.reaches x y <;> cases new : p.reaches x y
    · rfl
    · exact False.elim (Bool.noConfusion (old.symm.trans (same y new)))
    · exact False.elim (Bool.noConfusion (new.symm.trans (p.contains old)))
    · rfl

def Index.positive (p : Index k m) (y : Fin k) : Bool :=
  p.base.positive y || p.through (Vector.ofFn fun i => p.base.positive (p.edges.get i).1)
    (Vector.ofFn fun j => p.base.reaches (p.edges.get j).2 y)

def Index.negative (p : Index k m) (x : Fin k) : Bool :=
  p.base.negative x || p.through (Vector.ofFn fun i => p.base.reaches x (p.edges.get i).1)
    (Vector.ofFn fun j => p.base.negative (p.edges.get j).2)

theorem Index.positive_true (p : Index k m) (y : Fin k) :
    p.positive y = true ↔ ∃ x, p.base.positive x = true ∧ p.reaches x y = true := by
  rw [positive,Bool.or_eq_true_iff,p.through_true]
  constructor
  · rintro (before | ⟨i,j,start,walk,reach⟩)
    · exact ⟨y,before,p.refl y⟩
    · exact ⟨(p.edges.get i).1,start,(p.reaches_true _ _).mpr (.inr ⟨i,j,p.base.refl _,walk,reach⟩)⟩
  · rintro ⟨x,on,reach⟩
    rcases (p.reaches_true x y).mp reach with existing | ⟨i,j,entry,joined,out⟩
    · exact .inl (p.base.propagateOn on existing)
    · exact .inr ⟨i,j,p.base.propagateOn on entry,joined,out⟩

theorem Index.negative_true (p : Index k m) (x : Fin k) :
    p.negative x = true ↔ ∃ y, p.base.negative y = true ∧ p.reaches x y = true := by
  rw [negative,Bool.or_eq_true_iff,p.through_true]
  constructor
  · rintro (before | ⟨i,j,start,walk,off⟩)
    · exact ⟨x,before,p.refl x⟩
    · exact ⟨(p.edges.get j).2,off,(p.reaches_true _ _).mpr (.inr ⟨i,j,start,walk,p.base.refl _⟩)⟩
  · rintro ⟨y,off,reach⟩
    rcases (p.reaches_true x y).mp reach with existing | ⟨i,j,entry,joined,out⟩
    · exact .inl (p.base.propagateOff off existing)
    · exact .inr ⟨i,j,entry,joined,p.base.propagateOff off out⟩

/-- The compact view reads the same closure and propagated pins without materializing them. -/
def Index.view (p : Index k m) : ClosedView k :=
  ⟨p.base.conflict,p.positive,p.negative,p.reaches,p.refl,p.trans,
    fun {i j} on edge => (p.positive_true j).mpr (by
      obtain ⟨x,start,reach⟩ := (p.positive_true i).mp on
      exact ⟨x,start,p.trans reach edge⟩),
    fun {i j} off edge => (p.negative_true i).mpr (by
      obtain ⟨y,ending,reach⟩ := (p.negative_true j).mp off
      exact ⟨y,ending,p.trans edge reach⟩)⟩

theorem Index.checkpoint_view (p : Index k m) : p.checkpoint.view = p.view := by
  unfold view
  congr 1
  · funext i
    simp only [positive,checkpoint_through]
    rfl
  · funext i
    simp only [negative,checkpoint_through]
    rfl
  · funext i j
    simp only [reaches,checkpoint_through]
    rfl

theorem Index.pushView_exact (p : Index k m) (edge : Edge k) :
    (p.pushView edge).view = (p.push edge).view := ((p.pushView edge).checkpoint_view).symm

theorem Index.pushWithEmpty_view (p : Index k m) (edge : Edge k) (skipIn skipOut : Bool)
    (inSound : skipIn = true → ∀ i, p.incoming edge i = false)
    (outSound : skipOut = true → ∀ i, p.outgoing edge i = false) :
    (p.pushWithEmpty edge skipIn skipOut inSound outSound).view = (p.pushView edge).view := by
  rw [← (p.pushWithEmpty edge skipIn skipOut inSound outSound).checkpoint_view,
    p.pushWithEmpty_checkpoint edge skipIn skipOut inSound outSound,p.pushView_exact]

theorem Index.pushWithBorders_view (p : Index k m) (edge : Edge k) (enter leave : Border m)
    (inSound : ∀ i, enter.get i = p.incoming edge i) (outSound : ∀ i, leave.get i = p.outgoing edge i) :
    (p.pushWithBorders edge enter leave inSound outSound).view = (p.pushView edge).view := by
  rw [← (p.pushWithBorders edge enter leave inSound outSound).checkpoint_view,
    p.pushWithBorders_checkpoint edge enter leave inSound outSound,p.pushView_exact]

theorem Index.pushBounded_exact (p : Index k m) (edge : Edge k) (limit : Nat) :
    (p.pushBounded edge limit).view = (p.pushView edge).view := by
  unfold pushBounded
  dsimp only
  split
  · rfl
  · exact (p.pushView edge).checkpoint_view

/-- Test one port against the exact change mask without allocating that mask. -/
def Index.portChanged (p : Index k m) (i : Fin k) : Bool :=
  p.pathRowChanged i || !(p.base.positive i == p.positive i) || !(p.base.negative i == p.negative i)

theorem Index.portUnchanged (p : Index k m) (i : Fin k) :
    p.portChanged i = false ↔
      (p.base.positive i = p.positive i ∧ p.base.negative i = p.negative i) ∧
        ∀ j, p.base.reaches i j = p.reaches i j := by
  have rows : p.pathRowChanged i = false ↔ ∀ j, p.base.reaches i j = p.reaches i j := by
    simp [Bool.eq_false_iff,p.pathRowChanged_exact]
  simp [portChanged,Bool.or_eq_false_iff,rows,and_comm, and_left_comm, and_assoc]

theorem Index.accepts (p : Index k m) (v : Fin k → Bool) : p.view.Accepts v ↔
    p.base.Accepts v ∧ ∀ i, v (p.edges.get i).1 = true → v (p.edges.get i).2 = true := by
  constructor
  · intro fit
    refine ⟨⟨fit.1,?_,?_,?_⟩,?_⟩
    · exact fun i on => fit.2.1 i ((p.positive_true i).mpr ⟨i,on,p.refl i⟩)
    · exact fun i off => fit.2.2.1 i ((p.negative_true i).mpr ⟨i,off,p.refl i⟩)
    · exact fun i j reach => fit.2.2.2 i j (p.contains reach)
    · exact fun i => fit.2.2.2 _ _ (p.inserted i)
  · rintro ⟨fit,links⟩
    have truth (x y : Fin k) (reaches : p.reaches x y = true) (on : v x = true) : v y = true := by
      exact p.preserves v fit.2.2.2 links reaches on
    refine ⟨fit.1,?_,?_,truth⟩
    · intro i on
      obtain ⟨x,fixed,edge⟩ := (p.positive_true i).mp on
      exact truth x i edge (fit.2.1 x fixed)
    · intro i off
      obtain ⟨y,fixed,edge⟩ := (p.negative_true i).mp off
      apply Bool.eq_false_iff.mpr
      intro high
      exact Bool.noConfusion ((fit.2.2.1 y fixed).symm.trans (truth i y edge high))

/-- New incompatibilities only need to be checked between inserted endpoints. -/
def Index.noNewConflict (p : Index k m) : Bool :=
  !p.through (Vector.ofFn fun i => p.base.positive (p.edges.get i).1)
    (Vector.ofFn fun j => p.base.negative (p.edges.get j).2)

private theorem Index.noNewConflict_exact (p : Index k m) :
    p.noNewConflict = true ↔ ¬ ∃ i j, p.base.positive (p.edges.get i).1 = true ∧
      p.links.read i j = true ∧ p.base.negative (p.edges.get j).2 = true := by
  rw [noNewConflict,Bool.not_eq_true',Bool.eq_false_iff,Ne,p.through_true]

theorem Index.feasible (p : Index k m) :
    (∃ v, p.view.Accepts v) ↔ (∃ v, p.base.Accepts v) ∧ p.noNewConflict = true := by
  constructor
  · rintro ⟨v,fit⟩
    refine ⟨⟨v,((p.accepts v).mp fit).1⟩,(p.noNewConflict_exact).mpr ?_⟩
    rintro ⟨i,j,on,link,off⟩
    have path := (p.reaches_true (p.edges.get i).1 (p.edges.get j).2).mpr
      (.inr ⟨i,j,p.base.refl _,link,p.base.refl _⟩)
    have atSource := fit.2.1 _ ((p.positive_true _).mpr ⟨_,on,p.refl _⟩)
    have atTarget := fit.2.2.1 _ ((p.negative_true _).mpr ⟨_,off,p.refl _⟩)
    exact Bool.noConfusion (atTarget.symm.trans (fit.2.2.2 _ _ path atSource))
  · rintro ⟨⟨v,fit⟩,ok⟩
    refine ⟨p.positive,fit.1,fun _ on => on,?_,fun _ _ path on => p.view.propagateOn on path⟩
    intro i off
    apply Bool.eq_false_iff.mpr
    intro on
    obtain ⟨a,first,start⟩ := (p.positive_true i).mp on
    obtain ⟨b,last,finish⟩ := (p.negative_true i).mp off
    rcases (p.reaches_true a b).mp (p.trans start finish) with old | ⟨l,r,entry,joined,exit⟩
    · exact Bool.noConfusion ((fit.2.2.1 _ last).symm.trans (fit.2.2.2 _ _ old (fit.2.1 _ first)))
    · exact (p.noNewConflict_exact.mp ok) ⟨l,r,p.base.propagateOn first entry,joined,
        p.base.propagateOff last exit⟩

theorem Index.consistent_exact (p : Index k m) (prior : Bool)
    (known : prior = true ↔ ∃ v, p.base.Accepts v) :
    (prior && p.noNewConflict) = p.view.materialize.consistent := by
  have same : (prior && p.noNewConflict) = true ↔ p.view.materialize.consistent = true := by
    rw [Bool.and_eq_true_iff,known,← p.feasible,p.view.materialize_closed.consistent_exact]
    exact exists_congr (fun v => (p.view.materialize_accepts v).symm)
  cases a : (prior && p.noNewConflict) <;> cases b : p.view.materialize.consistent <;> simp_all

/-- The caller supplies a checked feasibility bit for the already compiled base.
    If construction succeeds, the returned least assignment reads one port at a time. -/
def Index.choose (p : Index k m) (baseFeasible : Bool) : Option (Fin k → Bool) :=
  if baseFeasible && p.noNewConflict then some p.positive else none

theorem Index.choose_exact (p : Index k m) (baseFeasible : Bool)
    (known : baseFeasible = true ↔ ∃ v, p.base.Accepts v) :
    match p.choose baseFeasible with
    | none => ¬ ∃ v, p.view.Accepts v
    | some answer => p.view.Accepts answer ∧ ∀ v, p.view.Accepts v → ∀ i, answer i = true → v i = true := by
  by_cases successful : (baseFeasible && p.noNewConflict) = true
  · simp only [choose,if_pos successful]
    have fits := p.feasible.mpr ⟨known.mp (Bool.and_eq_true_iff.mp successful).1,
      (Bool.and_eq_true_iff.mp successful).2⟩
    obtain ⟨v,fit⟩ := fits
    refine ⟨⟨fit.1,fun _ on => on,?_,fun _ _ path on => p.view.propagateOn on path⟩,fun v accepted i on =>
      accepted.2.1 i on⟩
    intro i off
    apply Bool.eq_false_iff.mpr
    intro on
    exact Bool.noConfusion ((fit.2.2.1 i off).symm.trans (fit.2.1 i on))
  · simp only [choose,if_neg successful]
    intro fit
    obtain ⟨prior,ok⟩ := p.feasible.mp fit
    exact successful (Bool.and_eq_true_iff.mpr ⟨known.mpr prior,ok⟩)

def arrowClauses (edges : List (Edge k)) : List (Clause (Fin k)) :=
  edges.map fun (src,dst) => .arrow src dst

@[simp] theorem compile_edge (base : ClosedView k) (edges : List (Edge k)) (i : Fin edges.length) :
    (compile base edges).edges.get i = edges.get i := by
  simp [compile,Vector.get,List.get_eq_getElem]

theorem compile_single_reaches (base : ClosedView k) (src dst x y : Fin k) :
    (compile base [(src,dst)]).reaches x y = true ↔
      base.reaches x y = true ∨ (base.reaches x src = true ∧ base.reaches dst y = true) := by
  let p := compile base [(src,dst)]
  have first : Fin [(src,dst)].length := (0 : Fin 1)
  have only (i : Fin [(src,dst)].length) : [(src,dst)].get i = (src,dst) := by
    simp
  rw [p.reaches_true]
  change (_ ∨ ∃ i j, base.reaches x (p.edges.get i).1 = true ∧
    p.links.read i j = true ∧ base.reaches (p.edges.get j).2 y = true) ↔ _
  constructor
  · rintro (old | ⟨i,j,start,_,finish⟩)
    · exact .inl old
    · rw [compile_edge] at start finish
      rw [only i] at start
      rw [only j] at finish
      exact .inr ⟨start,finish⟩
  · rintro (old | ⟨start,finish⟩)
    · exact .inl old
    · refine .inr ⟨first,first,?_,p.linkRefl first,?_⟩
      · simpa only [p,compile_edge,only] using start
      · simpa only [p,compile_edge,only] using finish

open BoundaryInsertion

private theorem batch_arrow (s : Summary k) (closed : s.Closed) (edges : List (Edge k))
    (edge : Edge k) (mem : edge ∈ edges) :
    (insertBatch s closed (arrowClauses edges)).next.reaches edge.1 edge.2 = true := by
  induction edges generalizing s with
  | nil => simp at mem
  | cons head tail ih =>
    obtain ⟨a,b⟩ := head
    simp only [arrowClauses,List.map_cons,insertBatch]
    let updated := insertBatch (BoundaryInsertion.arrow s a b) (arrow_closed s closed a b) (arrowClauses tail)
    change updated.next.reaches edge.1 edge.2 = true
    rcases List.mem_cons.mp mem with rfl | inTail
    · exact updated.monotone.path a b
        ((arrow_reaches s closed a b a b).mpr (.inr ⟨closed.refl a,closed.refl b⟩))
    · exact ih _ _ inTail

private theorem batch_least (s : Summary k) (closed : s.Closed) (t : Summary k) (target : t.Closed)
    (edges : List (Edge k)) (prior : Monotone s t)
    (all : ∀ edge ∈ edges, t.reaches edge.1 edge.2 = true) :
    Monotone (insertBatch s closed (arrowClauses edges)).next t := by
  induction edges generalizing s with
  | nil => simpa [arrowClauses,insertBatch] using prior
  | cons head tail ih =>
    obtain ⟨a,b⟩ := head
    simp only [arrowClauses,List.map_cons,insertBatch]
    change Monotone (insertBatch (BoundaryInsertion.arrow s a b) (arrow_closed s closed a b) (arrowClauses tail)).next t
    have ab : t.reaches a b = true := all (a,b) (.head tail)
    apply ih _ _ ?_ (fun edge mem => all edge (.tail (a,b) mem))
    constructor
    · intro j on
      rcases (arrow_pos s a b j).mp on with old | ⟨start,finish⟩
      · exact prior.positive j old
      · exact target.propagateOn (prior.positive a start) (target.trans ab (prior.path b j finish))
    · intro i off
      rcases (arrow_neg s a b i).mp off with old | ⟨start,finish⟩
      · exact prior.negative i old
      · exact target.propagateOff (prior.negative b finish) (target.trans (prior.path i a start) ab)
    · intro i j reach
      rcases (arrow_reaches s closed a b i j).mp reach with old | ⟨start,finish⟩
      · exact prior.path i j old
      · exact target.trans (target.trans (prior.path i a start) ab) (prior.path b j finish)

private theorem batch_conflict (s : Summary k) (closed : s.Closed) (edges : List (Edge k)) :
    (insertBatch s closed (arrowClauses edges)).next.conflict = s.conflict := by
  induction edges generalizing s with
  | nil => simp [arrowClauses,insertBatch]
  | cons head tail ih =>
    obtain ⟨a,b⟩ := head
    simp only [arrowClauses,List.map_cons,insertBatch]
    exact ih (BoundaryInsertion.arrow s a b) (arrow_closed s closed a b)

private theorem batch_congr {s t : Summary k} (same : s = t) (sc : s.Closed) (tc : t.Closed)
    (edges : List (Clause (Fin k))) : (insertBatch s sc edges).next = (insertBatch t tc edges).next := by
  cases same
  rfl

private theorem batch_append (s : Summary k) (closed : s.Closed) (left right : List (Clause (Fin k))) :
    let first := insertBatch s closed left
    (insertBatch first.next first.closed right).next = (insertBatch s closed (left ++ right)).next := by
  dsimp only
  induction left generalizing s with
  | nil =>
    have first : (insertBatch s closed []).next = s := by simp only [insertBatch]
    simpa only [List.nil_append] using batch_congr first (insertBatch s closed []).closed closed right
  | cons head tail ih =>
    let front := insert s closed head
    let first := insertBatch front.next front.closed tail
    have same : (insertBatch s closed (head :: tail)).next = first.next := by simp only [insertBatch,first,front]
    apply (batch_congr same (insertBatch s closed (head :: tail)).closed first.closed right).trans
    apply (ih front.next front.closed).trans
    simp only [List.cons_append,insertBatch,front]

private theorem summary_exact {s t : Summary k} (conflict : s.conflict = t.conflict)
    (forward : Monotone s t) (backward : Monotone t s) : s = t := by
  have bit (a b : Bool) (ab : a = true → b = true) (ba : b = true → a = true) : a = b := by
    cases a <;> cases b <;> simp_all
  have on : s.positive = t.positive := Vector.ext (fun i hi =>
    bit _ _ (forward.positive ⟨i,hi⟩) (backward.positive ⟨i,hi⟩))
  have off : s.negative = t.negative := Vector.ext (fun i hi =>
    bit _ _ (forward.negative ⟨i,hi⟩) (backward.negative ⟨i,hi⟩))
  have paths : s.paths = t.paths := Vector.ext (fun i hi => Vector.ext (fun j hj =>
    bit _ _ (forward.path ⟨i,hi⟩ ⟨j,hj⟩) (backward.path ⟨i,hi⟩ ⟨j,hj⟩)))
  cases s
  cases t
  cases conflict
  cases on
  cases off
  cases paths
  rfl

/-- All bits agree with dense insertion, including pins and paths when no assignment is accepted. -/
theorem compile_materialize (base : ClosedView k) (edges : List (Edge k)) :
    (compile base edges).view.materialize =
      (insertBatch base.materialize base.materialize_closed (arrowClauses edges)).next := by
  let p := compile base edges
  let s := base.materialize
  let closed := base.materialize_closed
  let dense := insertBatch s closed (arrowClauses edges)
  change p.view.materialize = dense.next
  have route {i j : Fin k} (joined : p.reaches i j = true) : dense.next.reaches i j = true := by
    apply p.least dense.next.reaches dense.closed.trans (fun {a b} edge => dense.monotone.path a b
      ((base.materialize_reaches a b).trans edge)) ?_ joined
    intro l
    change dense.next.reaches ((compile _ edges).edges.get l).1 ((compile _ edges).edges.get l).2 = true
    rw [compile_edge]
    exact batch_arrow s closed edges _ (List.get_mem edges l)
  apply summary_exact (s := p.view.materialize) (t := dense.next) (batch_conflict s closed edges).symm
  · constructor
    · intro j on
      rw [ClosedView.materialize_positive] at on
      obtain ⟨i,start,reach⟩ := (p.positive_true j).mp on
      exact dense.closed.propagateOn (dense.monotone.positive i ((base.materialize_positive i).trans start))
        (route reach)
    · intro i off
      rw [ClosedView.materialize_negative] at off
      obtain ⟨j,finish,reach⟩ := (p.negative_true i).mp off
      exact dense.closed.propagateOff (dense.monotone.negative j ((base.materialize_negative j).trans finish))
        (route reach)
    · intro i j linked
      rw [ClosedView.materialize_reaches] at linked
      exact route linked
  · apply batch_least s closed _ p.view.materialize_closed edges
    · constructor
      · intro i on
        rw [ClosedView.materialize_positive]
        exact (p.positive_true i).mpr ⟨i,(base.materialize_positive i).symm.trans on,p.refl i⟩
      · intro i off
        rw [ClosedView.materialize_negative]
        exact (p.negative_true i).mpr ⟨i,(base.materialize_negative i).symm.trans off,p.refl i⟩
      · intro i j reach
        rw [ClosedView.materialize_reaches]
        exact p.contains ((base.materialize_reaches i j).symm.trans reach)
    · intro edge mem
      rw [ClosedView.materialize_reaches]
      obtain ⟨i,hi⟩ := List.get_of_mem mem
      have link := p.inserted i
      change (compile _ edges).reaches _ _ = true at link
      rw [compile_edge,hi] at link
      exact link

theorem materialize_ofSummary (s : Summary k) (closed : s.Closed) :
    (ClosedView.ofSummary s closed).materialize = s := by
  apply summary_exact (s := (ClosedView.ofSummary s closed).materialize) (t := s) rfl
  · constructor
    · intro i on
      rwa [ClosedView.materialize_positive] at on
    · intro i off
      rwa [ClosedView.materialize_negative] at off
    · intro i j reach
      rwa [ClosedView.materialize_reaches] at reach
  · constructor
    · intro i on
      simpa only [ClosedView.materialize_positive] using on
    · intro i off
      simpa only [ClosedView.materialize_negative] using off
    · intro i j reach
      simpa only [ClosedView.materialize_reaches] using reach

theorem compile_dense (s : Summary k) (closed : s.Closed) (edges : List (Edge k)) :
    (compile (ClosedView.ofSummary s closed) edges).view.materialize =
      (insertBatch s closed (arrowClauses edges)).next := by
  exact (compile_materialize _ _).trans (batch_congr (materialize_ofSummary s closed) _ _ _)

theorem compile_consistent (s : Summary k) (closed : s.Closed) (edges : List (Edge k)) :
    (s.consistent && (compile (ClosedView.ofSummary s closed) edges).noNewConflict) =
      (insertBatch s closed (arrowClauses edges)).next.consistent := by
  let p := compile (ClosedView.ofSummary s closed) edges
  exact (p.consistent_exact s.consistent closed.consistent_exact).trans
    (congrArg Summary.consistent (compile_dense s closed edges))

theorem compile_portChanged (s : Summary k) (closed : s.Closed) (edges : List (Edge k)) (i : Fin k) :
    (compile (ClosedView.ofSummary s closed) edges).portChanged i =
      (insertBatch s closed (arrowClauses edges)).changes.changed.get i := by
  let p := compile (ClosedView.ofSummary s closed) edges
  let dense := insertBatch s closed (arrowClauses edges)
  change p.portChanged i = dense.changes.changed.get i
  have same := compile_dense s closed edges
  have on : dense.next.positive.get i = p.positive i := by
    rw [← same,ClosedView.materialize_positive]
    rfl
  have off : dense.next.negative.get i = p.negative i := by
    rw [← same,ClosedView.materialize_negative]
    rfl
  have paths (j : Fin k) : dense.next.reaches i j = p.reaches i j := by
    rw [← same,ClosedView.materialize_reaches]
    rfl
  have unchanged : p.portChanged i = false ↔ dense.changes.changed.get i = false := by
    rw [p.portUnchanged,dense.exactMask,WitnessWindow.BoundaryChanges.detect_unmarked,on,off]
    simp only [paths, p, ClosedView.ofSummary, compile]
  cases a : p.portChanged i <;> cases b : dense.changes.changed.get i <;> simp_all

/-- Flatten nested insertion batches without changing any boundary answer. -/
theorem compile_append (base : ClosedView k) (left right : List (Edge k)) :
    (compile (compile base left).view right).view.materialize = (compile base (left ++ right)).view.materialize := by
  rw [compile_materialize (compile base left).view, compile_materialize base (left ++ right)]
  let first := insertBatch base.materialize base.materialize_closed (arrowClauses left)
  apply (batch_congr (compile_materialize base left) _ first.closed (arrowClauses right)).trans
  exact (batch_append base.materialize base.materialize_closed (arrowClauses left) (arrowClauses right)).trans
    (congrArg (fun clauses => (insertBatch base.materialize base.materialize_closed clauses).next)
      (by simp only [arrowClauses,List.map_append]))

theorem compile_push_view (base : ClosedView k) (edges : List (Edge k)) (edge : Edge k) :
    ((compile base edges).push edge).view = (compile base (edges ++ [edge])).view := by
  have same {a b : Nat} (size : a = b) (p : Index k a) (q : Index k b) (eq : HEq p q) :
      p.view = q.view := by
    cases size
    exact congrArg Index.view (eq_of_heq eq)
  exact same (by simp) _ _ (compile_push base edges edge)

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

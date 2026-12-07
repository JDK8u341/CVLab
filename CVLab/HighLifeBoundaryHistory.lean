import CVLab.HighLifeBoundaryClassDirectory

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

variable {k w m : Nat}
variable {base : ClosedView k} {classify : Fin k → Nat}

/-- The old ordinals of a prefix are the initial ordinals of the complete inventory. -/
private def agreesWithPrefix (full : ClassDirectory base classify w)
    (saved : Sigma (ClassDirectory base classify)) : Prop :=
  ∀ (i : Fin saved.1) (valid : i.val < w), saved.2.index.edges.get i = full.index.edges.get ⟨i.val,valid⟩

/-- Proper prefixes are indexed by their widths. The current directory is stored separately. -/
structure ClassDirectory.History (base : ClosedView k) (classify : Fin k → Nat) (w : Nat) where
  current : ClassDirectory base classify w
  private snapshots : Vector (Sigma (ClassDirectory base classify)) w
  private width : ∀ i : Fin w, (snapshots.get i).1 = i.val
  private aligned : ∀ i : Fin w, agreesWithPrefix current (snapshots.get i)

def ClassDirectory.History.empty (base : ClosedView k) (classify : Fin k → Nat) : History base classify 0 :=
  ⟨ClassDirectory.empty base classify,#v[],(fun i => i.elim0),(fun i => i.elim0)⟩

private theorem vector_push_old {α : Type} (snapshots : Vector α w) (next : α) (i : Fin w) :
    (snapshots.push next).get i.castSucc = snapshots.get i := Vector.getElem_push_lt i.isLt

private theorem vector_push_last {α : Type} (snapshots : Vector α w) (next : α) :
    (snapshots.push next).get (Fin.last w) = next := Vector.getElem_push_eq

/-- Append once, retaining the old directory by reference as a prefix snapshot. -/
def ClassDirectory.History.push (p : History base classify w)
    (stays : base.PreservesClasses classify) (edge : Edge k) : History base classify (w+1) where
  current := p.current.push stays edge
  snapshots := p.snapshots.push ⟨w,p.current⟩
  width := by
    intro i
    induction i using Fin.lastCases with
    | last => rw [vector_push_last]; rfl
    | cast i => rw [vector_push_old]; exact p.width i
  aligned := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [vector_push_last]
      intro j valid
      exact (p.current.push_old stays edge j).symm
    | cast i =>
      rw [vector_push_old]
      intro j bound
      have oldBound : j.val < w := Nat.lt_of_lt_of_le j.isLt (by rw [p.width i]; exact Nat.le_of_lt i.isLt)
      exact (p.aligned i j oldBound).trans (p.current.push_old stays edge ⟨j.val,oldBound⟩).symm

@[simp] theorem ClassDirectory.History.push_current (p : History base classify w)
    (stays : base.PreservesClasses classify) (edge : Edge k) :
    (p.push stays edge).current = p.current.push stays edge := rfl

private def prefixSnapshot (p : ClassDirectory.History base classify w) (cut : Fin (w+1)) :
    {snapshot : Sigma (ClassDirectory base classify) // snapshot.1 = cut.val ∧ agreesWithPrefix p.current snapshot} :=
  if h : cut.val < w then
    ⟨p.snapshots.get ⟨cut.val,h⟩,p.width ⟨cut.val,h⟩,p.aligned ⟨cut.val,h⟩⟩
  else
    ⟨⟨w,p.current⟩,by change w = cut.val; have bounded := cut.isLt; omega,fun _ _ => rfl⟩

/-- Restore any previously retained prefix with one indexed snapshot lookup. -/
def ClassDirectory.History.atPrefix (p : History base classify w) (cut : Fin (w+1)) :
    ClassDirectory base classify cut.val :=
  let snapshot := prefixSnapshot p cut
  cast (congrArg (ClassDirectory base classify) snapshot.property.1) snapshot.val.2

private theorem cast_directory_edge {a b : Nat} (width : a = b) (dir : ClassDirectory base classify a)
    (i : Fin b) :
    (cast (congrArg (ClassDirectory base classify) width) dir).index.edges.get i =
      dir.index.edges.get (i.cast width.symm) := by
  cases width
  rfl

theorem ClassDirectory.History.prefix_edge (p : History base classify w) (cut : Fin (w+1)) (i : Fin cut.val) :
    (p.atPrefix cut).index.edges.get i = p.current.index.edges.get
      ⟨i.val,by have limit := cut.isLt; have slot := i.isLt; omega⟩ := by
  unfold atPrefix
  rw [cast_directory_edge (prefixSnapshot p cut).property.1]
  exact (prefixSnapshot p cut).property.2 (i.cast (prefixSnapshot p cut).property.1.symm) _

private theorem cast_saved_directory (saved : Sigma (ClassDirectory base classify)) (width : saved.1 = w)
    (p : ClassDirectory base classify w) (same : saved = ⟨w,p⟩) :
    cast (congrArg (ClassDirectory base classify) width) saved.2 = p := by
  cases same
  rfl

theorem ClassDirectory.History.prefix_push_last (p : History base classify w)
    (stays : base.PreservesClasses classify) (edge : Edge k) :
    (p.push stays edge).atPrefix (Fin.last w).castSucc = p.current := by
  let cut : Fin (w+2) := (Fin.last w).castSucc
  let saved := prefixSnapshot (p.push stays edge) cut
  change cast (congrArg (ClassDirectory base classify) saved.property.1) saved.val.2 = _
  apply cast_saved_directory saved.val saved.property.1 p.current
  have valid : cut.val < w+1 := Nat.lt_succ_self _
  unfold saved prefixSnapshot
  rw [dif_pos valid]
  exact vector_push_last p.snapshots _

theorem ClassDirectory.History.prefix_push_earlier (p : History base classify w)
    (stays : base.PreservesClasses classify) (edge : Edge k) (cut : Fin (w+1)) :
    (p.push stays edge).atPrefix cut.castSucc = p.atPrefix cut := by
  let before := prefixSnapshot p cut
  let after := prefixSnapshot (p.push stays edge) cut.castSucc
  have same : after.val = before.val := by
    have nextValid : cut.castSucc.val < w+1 := cut.isLt
    unfold after before prefixSnapshot
    rw [dif_pos nextValid]
    by_cases valid : cut.val < w
    · rw [dif_pos valid]
      exact vector_push_old p.snapshots _ ⟨cut.val,valid⟩
    · rw [dif_neg valid]
      change (p.snapshots.push ⟨w,p.current⟩).get ⟨cut.val,nextValid⟩ = ⟨w,p.current⟩
      have atEnd : (⟨cut.val,nextValid⟩ : Fin (w+1)) = Fin.last w := by
        apply Fin.ext
        have bounded := cut.isLt
        simpa using (show cut.val = w by omega)
      rw [atEnd,vector_push_last]
  have sameCast (x y : Sigma (ClassDirectory base classify)) (hx : x.1 = cut.val) (hy : y.1 = cut.val)
      (equal : x = y) :
      cast (congrArg (ClassDirectory base classify) hx) x.2 =
        cast (congrArg (ClassDirectory base classify) hy) y.2 := by
    cases equal
    rfl
  exact sameCast after.val before.val after.property.1 before.property.1 same

/-- Replayed local directories preserve the given order and report the price of base reads. -/
structure ClassDirectory.Replay (classify : Fin k → Nat) (edges : Fin m → Edge k) (initial : BridgeMemo base) where
  directory : ClassDirectory base classify m
  next : BridgeMemo base
  reads : Nat
  scheduled : Nat
  exact : ∀ i, directory.index.edges.get i = edges i
  growth : next.size = initial.size+reads
  bounded : reads ≤ scheduled

private def replayFrom (edges : Fin m → Edge k) (stays : base.PreservesClasses classify)
    (initial : BridgeMemo base) :
    (remaining count : Nat) → (width : count+remaining = m) →
    (prior : ClassDirectory base classify count) →
    (agrees : ∀ (i : Fin count), prior.index.edges.get i = edges ⟨i.val,by have h := i.isLt; omega⟩) →
    (memo : BridgeMemo base) → (reads scheduled : Nat) → memo.size = initial.size+reads → reads ≤ scheduled →
    ClassDirectory.Replay classify edges initial
  | 0, count, width, prior, agrees, memo, reads, scheduled, growth, bounded => by
    have equal : count = m := by simpa using width
    refine ⟨cast (congrArg (ClassDirectory base classify) equal) prior,memo,reads,scheduled,?_,growth,bounded⟩
    intro i
    rw [cast_directory_edge equal]
    exact agrees (i.cast equal.symm)
  | remaining+1, count, width, prior, agrees, memo, reads, scheduled, growth, bounded =>
    let edge := edges ⟨count,by omega⟩
    let update := prior.pushCached stays edge memo
    replayFrom edges stays initial remaining (count+1) (by omega) update.directory (by
      intro i
      rw [update.exact]
      induction i using Fin.lastCases with
      | last => exact prior.push_last stays edge
      | cast i => exact (prior.push_old stays edge i).trans (agrees i))
      update.next (reads+update.reads) (scheduled+update.scheduled)
      (by rw [update.growth,growth,Nat.add_assoc]) (Nat.add_le_add bounded update.bounded)

/-- Resume an ordered replay from a certified initial portion of the same edge reader. -/
def ClassDirectory.replayAfter {count : Nat} (edges : Fin m → Edge k)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base)
    (prior : ClassDirectory base classify count) (within : count ≤ m)
    (agrees : ∀ i : Fin count, prior.index.edges.get i = edges (i.castLE within)) :
    ClassDirectory.Replay classify edges memo :=
  replayFrom edges stays memo (m-count) count (Nat.add_sub_of_le within) prior
    agrees memo 0 0 (by simp) (Nat.le_refl _)

theorem ClassDirectory.replayAfter_complete {count : Nat} (edges : Fin m → Edge k)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) (prior : ClassDirectory base classify count)
    (within : count ≤ m)
    (agrees : ∀ i : Fin count, prior.index.edges.get i = edges (i.castLE within)) (equal : count = m) :
    let replay := ClassDirectory.replayAfter edges stays memo prior within agrees
    replay.directory = cast (congrArg (ClassDirectory base classify) equal) prior ∧
      replay.next = memo ∧ replay.reads = 0 ∧ replay.scheduled = 0 := by
  subst count
  simp [replayAfter,replayFrom]

/-- With one missing edge, the resumed replay performs exactly that cached append. -/
theorem ClassDirectory.replayAfter_one {count : Nat} (edges : Fin (count+1) → Edge k)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) (prior : ClassDirectory base classify count)
    (agrees : ∀ i : Fin count, prior.index.edges.get i = edges i.castSucc) :
    let replay := ClassDirectory.replayAfter edges stays memo prior (Nat.le_succ _) agrees
    let update := prior.pushCached stays (edges (Fin.last count)) memo
    replay.directory = update.directory ∧ replay.next = update.next ∧
      replay.reads = update.reads ∧ replay.scheduled = update.scheduled := by
  have one : count+1-count = 1 := by omega
  simp [replayAfter,replayFrom,one]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Rebuild a local interval in increasing ordinal order, threading a physical-pair cache. -/
def ClassDirectory.replay (edges : Fin m → Edge k) (stays : base.PreservesClasses classify)
    (memo : BridgeMemo base) : ClassDirectory.Replay classify edges memo :=
  replayAfter edges stays memo (ClassDirectory.empty base classify) (Nat.zero_le _) (fun i => i.elim0)

def ClassDirectory.History.suffixEdges (whole : ClassDirectory base classify w) (cut : Fin (w+1)) :
    Fin (w-cut.val) → Edge k :=
  fun i => whole.index.edges.get ⟨cut.val+i.val,by have bounded := i.isLt; omega⟩

/-- A cut carries the original prefix and a replay of exactly the remaining input edges. -/
structure ClassDirectory.History.Cut (whole : ClassDirectory base classify w) (cut : Fin (w+1))
    (initial : BridgeMemo base) where
  left : ClassDirectory base classify cut.val
  suffix : ClassDirectory.Replay classify (ClassDirectory.History.suffixEdges whole cut) initial
  leftEdges : ∀ (i : Fin cut.val) (valid : i.val < w),
    left.index.edges.get i = whole.index.edges.get ⟨i.val,valid⟩

/-- Pick any cut, restore the saved prefix, and replay only the suffix. -/
def ClassDirectory.History.cutAt (p : History base classify w) (cut : Fin (w+1))
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) : Cut p.current cut memo :=
  ⟨p.atPrefix cut,ClassDirectory.replay (ClassDirectory.History.suffixEdges p.current cut) stays memo,fun i _ => p.prefix_edge cut i⟩

structure ClassDirectory.History.Cut.Connected {whole : ClassDirectory base classify w}
    {cut : Fin (w+1)} {initial : BridgeMemo base} (parts : Cut whole cut initial) where
  scan : parts.left.ProductScan parts.suffix.directory parts.suffix.next
  read : Fin w → Fin w → Bool
  linkBits : Nat
  exact : read = whole.index.link

/-- Reconnect the two slices, reusing the cache warmed during the suffix replay.
Queries still use the original global occurrence numbers. -/
def ClassDirectory.History.Cut.connect {whole : ClassDirectory base classify w} {cut : Fin (w+1)}
    {initial : BridgeMemo base} (parts : Cut whole cut initial)
    (stays : base.PreservesClasses classify) : parts.Connected :=
  let scan := parts.left.scanProducts parts.suffix.directory stays parts.suffix.next
  let product := scan.bridges.compile parts.left.index.linkBoundary parts.suffix.directory.index.linkBoundary
  have width : cut.val+(w-cut.val) = w := by have bounded := cut.isLt; omega
  let full : Index k (cut.val+(w-cut.val)) := cast (congrArg (Index k) width.symm) whole.index
  have sameBase : full.base = base :=
    (Index.cast_base width.symm whole.index).trans whole.index_base
  have left (i : Fin cut.val) : full.edges.get (i.castAdd (w-cut.val)) = parts.left.index.edges.get i :=
    (Index.cast_edge width.symm whole.index _).trans (parts.leftEdges i _).symm
  have right (i : Fin (w-cut.val)) :
      full.edges.get (i.natAdd cut.val) = parts.suffix.directory.index.edges.get i :=
    (Index.cast_edge width.symm whole.index _).trans (parts.suffix.exact i).symm
  have paths : product.reaches = full.link := scan.link_exact full sameBase left right
  ⟨scan,(fun i j => product.reaches (i.cast width.symm) (j.cast width.symm)),product.linkBits,by
    funext i j
    rw [paths]
    have cancel (a : Fin w) : (a.cast width.symm).cast width = a := Fin.ext rfl
    simpa only [cancel] using Index.cast_link width.symm whole.index (i.cast width.symm) (j.cast width.symm)⟩

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

import CVLab.HighLifeBoundaryRectangles

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

open CVLab.FiniteReachability

variable {n : Nat}

/-- A finite sequence of sparse appends over a certified or symbolic checkpoint. -/
inductive DeferredClosure : Nat → Type where
  | start {n : Nat} (view : View n) : DeferredClosure n
  | append {n : Nat} (old : DeferredClosure n) (enter leave : List (Fin n)) : DeferredClosure (n+1)

def DeferredClosure.read : {n : Nat} → DeferredClosure n → Fin n → Fin n → Bool
  | _, .start view => view.read
  | _, .append old enter leave => readAppended old.read enter leave

/-- Interpret each support as a seed and build the ordinary eager view. -/
def DeferredClosure.toView : {n : Nat} → DeferredClosure n → View n
  | _, .start view => view
  | _, .append old enter leave => (⟨old.toView,enter,leave⟩ : SupportAppend _).toView

theorem DeferredClosure.toView_read (p : DeferredClosure n) : p.toView.read = p.read := by
  induction p with
  | start => rfl
  | append old enter leave ih =>
    funext i j
    change ((⟨old.toView,enter,leave⟩ : SupportAppend _).toView).read i j =
      readAppended old.read enter leave i j
    rw [SupportAppend.toView_read]
    unfold SupportAppend.read
    rw [ih]

/-- Use certified boundary hits on an equivalent deferred prefix without committing it. -/
def Index.DeferredAppend.schedule {k : Nat} {p : Index k n} {edge : Edge k}
    (edit : p.DeferredAppend edge) (priorPlan : DeferredClosure n) : DeferredClosure (n+1) :=
  priorPlan.append edit.enter edit.leave

theorem Index.DeferredAppend.schedule_read {k : Nat} {p : Index k n} {edge : Edge k}
    (edit : p.DeferredAppend edge) (priorPlan : DeferredClosure n) (agree : priorPlan.read = p.link) (i j : Fin (n+1)) :
    (edit.schedule priorPlan).read i j = (p.pushView edge).link i j := by
  change readAppended priorPlan.read edit.enter edit.leave i j = _
  rw [agree]
  exact edit.link_exact i j

/-- Each layer keeps independent caches for its incoming and outgoing support functions. -/
inductive DeferredClosure.Session : {n : Nat} → DeferredClosure n → Type where
  | start {n : Nat} (view : View n) : Session (.start view)
  | append {n : Nat} {old : DeferredClosure n} {enter leave : List (Fin n)}
      (prior : Session old) (incoming : SourceMemo (supportBit old.read false enter))
      (outgoing : SourceMemo (supportBit old.read true leave)) : Session (.append old enter leave)

def DeferredClosure.Session.empty : {n : Nat} → (p : DeferredClosure n) → p.Session
  | _, .start view => .start view
  | _, .append old _ _ => .append (empty old) (SourceMemo.empty _) (SourceMemo.empty _)

/-- Preserve the old session when adding a new layer. The parent session can also serve a sibling. -/
def DeferredClosure.Session.extend {p : DeferredClosure n} (session : p.Session)
    (enter leave : List (Fin n)) : (p.append enter leave).Session :=
  .append session (SourceMemo.empty _) (SourceMemo.empty _)

def DeferredClosure.Session.entries : {n : Nat} → {p : DeferredClosure n} → p.Session → Nat
  | _, _, .start _ => 0
  | _, _, .append prior incoming outgoing => prior.entries+incoming.size+outgoing.size

@[simp] theorem DeferredClosure.Session.empty_entries (p : DeferredClosure n) : (Session.empty p).entries = 0 := by
  induction p with
  | start => rfl
  | append old enter leave ih => simpa [empty,entries,SourceMemo.empty,SourceMemo.size] using ih

@[simp] theorem DeferredClosure.Session.extend_entries {p : DeferredClosure n} (session : p.Session)
    (enter leave : List (Fin n)) : (session.extend enter leave).entries = session.entries := by
  simp [extend,entries,SourceMemo.empty,SourceMemo.size]

structure DeferredClosure.Work where
  rootPairs : Nat
  rootVisits : Nat
  hits : Nat
  misses : Nat
  deriving Repr

def DeferredClosure.Work.zero : DeferredClosure.Work := ⟨0,0,0,0⟩

private def DeferredClosure.Work.plus (a b : DeferredClosure.Work) : DeferredClosure.Work :=
  ⟨a.rootPairs+b.rootPairs,a.rootVisits+b.rootVisits,a.hits+b.hits,a.misses+b.misses⟩

structure DeferredClosure.Result {p : DeferredClosure n} (state : p.Session) (expected : Bool) where
  value : Bool
  next : p.Session
  work : Work
  exact : value = expected
  growth : next.entries = state.entries+work.misses

private abbrev Fetch (p : DeferredClosure n) :=
  (state : p.Session) → (i j : Fin n) → DeferredClosure.Result state (p.read i j)

private def scanSupport {p : DeferredClosure n} (fetch : Fetch p) (reverse : Bool) (i : Fin n) :
    (support : List (Fin n)) → (state : p.Session) →
      DeferredClosure.Result state (supportBit p.read reverse support i)
  | [], state => ⟨false,state,.zero,rfl,by simp [DeferredClosure.Work.zero]⟩
  | j :: support, state =>
    let first : DeferredClosure.Result state (if reverse then p.read j i else p.read i j) :=
      if dir : reverse then
        let result := fetch state j i
        ⟨result.value,result.next,result.work,by simp [result.exact,dir],result.growth⟩
      else
        let result := fetch state i j
        ⟨result.value,result.next,result.work,by simp [result.exact,dir],result.growth⟩
    if hit : first.value then
      ⟨true,first.next,first.work,by rw [supportBit_cons,← first.exact,hit]; rfl,first.growth⟩
    else
      let rest := scanSupport fetch reverse i support first.next
      ⟨rest.value,rest.next,first.work.plus rest.work,
        by
          have noPath := first.exact.symm.trans (Bool.eq_false_iff.mpr hit)
          simpa only [supportBit_cons,noPath,Bool.false_or] using rest.exact,
        by rw [rest.growth,first.growth]; simp [DeferredClosure.Work.plus,Nat.add_assoc]⟩

private structure FilledSupport {p : DeferredClosure n} (state : p.Session) (reverse : Bool)
    (support : List (Fin n)) (memo : SourceMemo (supportBit p.read reverse support)) (i : Fin n) where
  value : Bool
  next : p.Session
  saved : SourceMemo (supportBit p.read reverse support)
  work : DeferredClosure.Work
  exact : value = supportBit p.read reverse support i
  growth : next.entries + saved.size = state.entries + memo.size + work.misses

private def fetchSupport {p : DeferredClosure n} (fetch : Fetch p) (state : p.Session) (reverse : Bool) :
    (support : List (Fin n)) → (memo : SourceMemo (supportBit p.read reverse support)) → (i : Fin n) →
      FilledSupport state reverse support memo i
  | [], memo, _ => ⟨false,state,memo,.zero,rfl,by simp [DeferredClosure.Work.zero]⟩
  | j :: support, memo, i =>
    match found : memo.lookup i with
    | some bit => ⟨bit.val,state,memo,⟨0,0,1,0⟩,bit.property,by simp⟩
    | none =>
      let result := scanSupport fetch reverse i (j :: support) state
      ⟨result.value,result.next,memo.record i result.value result.exact,
        result.work.plus ⟨0,0,0,1⟩,result.exact,by
          rw [result.growth,memo.record_size _ _ _ found]
          simp [DeferredClosure.Work.plus]
          omega⟩

private def fetchInto {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : Fetch old)
    (prior : old.Session) (incoming : SourceMemo (supportBit old.read false enter))
    (outgoing : SourceMemo (supportBit old.read true leave)) (i : Fin n) :
    DeferredClosure.Result (.append prior incoming outgoing) (supportBit old.read false enter i) :=
  let result := fetchSupport fetch prior false enter incoming i
  ⟨result.value,.append result.next result.saved outgoing,result.work,result.exact,by
    simp only [DeferredClosure.Session.entries]
    have size := result.growth
    omega⟩

private def fetchOut {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : Fetch old)
    (prior : old.Session) (incoming : SourceMemo (supportBit old.read false enter))
    (outgoing : SourceMemo (supportBit old.read true leave)) (j : Fin n) :
    DeferredClosure.Result (.append prior incoming outgoing) (supportBit old.read true leave j) :=
  let result := fetchSupport fetch prior true leave outgoing j
  ⟨result.value,.append result.next incoming result.saved,result.work,result.exact,by
    simp only [DeferredClosure.Session.entries]
    have size := result.growth
    omega⟩

private def retainOld {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : Fetch old)
    (state : (old.append enter leave).Session) (i j : Fin n) :
    DeferredClosure.Result state (old.read i j) :=
  match state with
  | .append prior incoming outgoing =>
    let result := fetch prior i j
    ⟨result.value,.append result.next incoming outgoing,result.work,result.exact,by
      simp only [DeferredClosure.Session.entries]
      have size := result.growth
      omega⟩

private def appendOut {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : Fetch old)
    (state : (old.append enter leave).Session) (j : Fin n) :
    DeferredClosure.Result state (supportBit old.read true leave j) :=
  match state with
  | .append prior incoming outgoing => fetchOut fetch prior incoming outgoing j

private def appendOld {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : Fetch old)
    (prior : old.Session) (incoming : SourceMemo (supportBit old.read false enter))
    (outgoing : SourceMemo (supportBit old.read true leave)) (i j : Fin n) :
    DeferredClosure.Result (.append prior incoming outgoing) (readAppended old.read enter leave i.castSucc j.castSucc) :=
  let first := fetchInto fetch prior incoming outgoing i
  if incomingHit : first.value then
    let second := appendOut fetch first.next j
    if outgoingHit : second.value then
      ⟨true,second.next,first.work.plus second.work,by
        simp [readAppended_old,← first.exact,← second.exact,incomingHit,outgoingHit],by
        rw [second.growth,first.growth]; simp [DeferredClosure.Work.plus,Nat.add_assoc]⟩
    else
      let back := retainOld fetch second.next i j
      ⟨back.value,back.next,first.work.plus (second.work.plus back.work),by
        simpa [readAppended_old,← second.exact,outgoingHit] using back.exact,by
        rw [back.growth,second.growth,first.growth]; simp [DeferredClosure.Work.plus,Nat.add_assoc]⟩
  else
    let back := retainOld fetch first.next i j
    ⟨back.value,back.next,first.work.plus back.work,by
      simpa [readAppended_old,← first.exact,incomingHit] using back.exact,by
      rw [back.growth,first.growth]; simp [DeferredClosure.Work.plus,Nat.add_assoc]⟩

private def DeferredClosure.Result.retag {p : DeferredClosure n} {state : p.Session} {a b : Bool}
    (result : DeferredClosure.Result state a) (same : a = b) : DeferredClosure.Result state b :=
  ⟨result.value,result.next,result.work,result.exact.trans same,result.growth⟩

private def queryAppend {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : Fetch old)
    (prior : old.Session) (incoming : SourceMemo (supportBit old.read false enter))
    (outgoing : SourceMemo (supportBit old.read true leave)) (i j : Fin (n+1)) :
    DeferredClosure.Result (.append prior incoming outgoing) (readAppended old.read enter leave i j) :=
  let answer := readAppended old.read enter leave
  have reindex (a b : Fin (n+1)) (src : a = i) (dst : b = j) : answer a b = answer i j :=
    (congrArg (fun x => answer x b) src).trans (congrArg (answer i) dst)
  if hi : i.val < n then
    let a : Fin n := ⟨i.val,hi⟩
    have src : a.castSucc = i := Fin.ext rfl
    if hj : j.val < n then
      let b : Fin n := ⟨j.val,hj⟩
      (appendOld fetch prior incoming outgoing a b).retag (reindex _ _ src (Fin.ext rfl))
    else
      have dst : Fin.last n = j := Fin.ext (by have bound := j.isLt; simp; omega)
      (fetchInto fetch prior incoming outgoing a).retag
        ((readAppended_into _ _ _ a).symm.trans (reindex _ _ src dst))
  else
    have src : Fin.last n = i := Fin.ext (by have bound := i.isLt; simp; omega)
    if hj : j.val < n then
      let b : Fin n := ⟨j.val,hj⟩
      (fetchOut fetch prior incoming outgoing b).retag
        ((readAppended_out _ _ _ b).symm.trans (reindex _ _ src (Fin.ext rfl)))
    else
      have dst : Fin.last n = j := Fin.ext (by have bound := j.isLt; simp; omega)
      ⟨true,.append prior incoming outgoing,.zero,(readAppended_last _ _ _).symm.trans (reindex _ _ src dst),
        by simp [DeferredClosure.Work.zero]⟩

/-- Evaluate an entry, threading only the caches reached by the query. -/
def DeferredClosure.Session.query : {n : Nat} → {p : DeferredClosure n} → Fetch p
  | _, .start view, state, i, j =>
    let result := view.probe i j
    ⟨result.1,state,⟨1,result.2,0,0⟩,(view.probe_spec i j).1,by simp⟩
  | _, .append old _ _, .append prior incoming outgoing, i, j =>
    queryAppend (fun state a b => query (p := old) state a b) prior incoming outgoing i j

theorem DeferredClosure.Session.query_eager {p : DeferredClosure n} (state : p.Session) (i j : Fin n) :
    (state.query i j).value = p.toView.read i j := by
  rw [p.toView_read]
  exact (state.query i j).exact

structure DeferredClosure.BatchResult {p : DeferredClosure n} (state : p.Session) (pairs : List (Fin n × Fin n)) where
  values : List Bool
  next : p.Session
  work : Work
  exact : values = pairs.map (fun (i,j) => p.read i j)
  growth : next.entries = state.entries+work.misses

/-- Evaluate a list of point pairs in order through one persistent session. -/
def DeferredClosure.Session.queryMany {p : DeferredClosure n} (state : p.Session) :
    (pairs : List (Fin n × Fin n)) → p.BatchResult state pairs
  | [] => ⟨[],state,.zero,rfl,by simp [Work.zero]⟩
  | (i,j) :: pairs =>
    let first := state.query i j
    let rest := first.next.queryMany pairs
    ⟨first.value :: rest.values,rest.next,first.work.plus rest.work,
      by rw [first.exact,rest.exact,List.map_cons],
      by rw [rest.growth,first.growth]; simp [Work.plus,Nat.add_assoc]⟩

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

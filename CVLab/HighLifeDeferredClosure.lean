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

private abbrev PairMemo (p : DeferredClosure n) :=
  SourceMemo (fun key : Fin n × Fin n => p.read key.1 key.2)

/-- Support values belong to the current layer. Ordered-pair values belong to its parent. -/
inductive DeferredClosure.Session : {n : Nat} → DeferredClosure n → Type where
  | start {n : Nat} (view : View n) : Session (.start view)
  | append {n : Nat} {old : DeferredClosure n} {enter leave : List (Fin n)}
      (prior : Session old) (incoming : SourceMemo (supportBit old.read false enter))
      (outgoing : SourceMemo (supportBit old.read true leave)) (pairs : PairMemo old) : Session (.append old enter leave)

def DeferredClosure.Session.empty : {n : Nat} → (p : DeferredClosure n) → p.Session
  | _, .start view => .start view
  | _, .append old _ _ => .append (empty old) (SourceMemo.empty _) (SourceMemo.empty _) (SourceMemo.empty _)

/-- Preserve the old session when adding a new layer. The parent session can also serve a sibling. -/
def DeferredClosure.Session.extend {p : DeferredClosure n} (session : p.Session)
    (enter leave : List (Fin n)) : (p.append enter leave).Session :=
  .append session (SourceMemo.empty _) (SourceMemo.empty _) (SourceMemo.empty _)

def DeferredClosure.Session.entries : {n : Nat} → {p : DeferredClosure n} → p.Session → Nat
  | _, _, .start _ => 0
  | _, _, .append prior incoming outgoing pairs => prior.entries+incoming.size+outgoing.size+pairs.size

@[simp] theorem DeferredClosure.Session.empty_entries (p : DeferredClosure n) : (Session.empty p).entries = 0 := by
  induction p with
  | start => rfl
  | append old enter leave ih => simpa [empty,entries,SourceMemo.empty,SourceMemo.size] using ih

@[simp] theorem DeferredClosure.Session.extend_entries {p : DeferredClosure n} (session : p.Session)
    (enter leave : List (Fin n)) : (session.extend enter leave).entries = session.entries := by
  simp [extend,entries,SourceMemo.empty,SourceMemo.size]

/-- Sum the maximum number of keys in all three tables at each layer. -/
def DeferredClosure.capacity : {n : Nat} → DeferredClosure n → Nat
  | _, .start _ => 0
  | _, .append (n := width) old _ _ => old.capacity+width+width+width*width

private theorem pairMemo_size (p : DeferredClosure n) (memo : PairMemo p) : memo.size ≤ n*n := by
  let keys := (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i,j)
  have covers (key : Fin n × Fin n) : key ∈ keys :=
    List.mem_flatMap.mpr ⟨key.1,mem_finRange _,List.mem_map.mpr ⟨key.2,mem_finRange _,Prod.eta _⟩⟩
  have length : keys.length = n*n := by
    simp [keys,List.length_flatMap,Function.comp_def,List.map_const']
  rw [← length]
  exact memo.size_le keys covers

theorem DeferredClosure.Session.entries_le_capacity {p : DeferredClosure n} (session : p.Session) :
    session.entries ≤ p.capacity := by
  induction session with
  | start => exact Nat.le_refl _
  | @append width old enter leave prior incoming outgoing pairs ih =>
    have i := incoming.size_le (List.finRange width) mem_finRange
    have o := outgoing.size_le (List.finRange width) mem_finRange
    simp only [entries,capacity]
    rw [List.length_finRange] at i o
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ih i) o) (pairMemo_size old pairs)

structure DeferredClosure.Work where
  rootPairs : Nat
  rootVisits : Nat
  /-- Hits in the incoming and outgoing support tables. -/
  hits : Nat
  /-- Insertions into all cache tables, including the new ordered-pair tables. -/
  misses : Nat
  pairHits : Nat
  pairMisses : Nat
  deriving Repr

def DeferredClosure.Work.zero : DeferredClosure.Work := ⟨0,0,0,0,0,0⟩

private def DeferredClosure.Work.plus (a b : DeferredClosure.Work) : DeferredClosure.Work :=
  ⟨a.rootPairs+b.rootPairs,a.rootVisits+b.rootVisits,a.hits+b.hits,a.misses+b.misses,
    a.pairHits+b.pairHits,a.pairMisses+b.pairMisses⟩

structure DeferredClosure.Result {p : DeferredClosure n} (state : p.Session) (expected : Bool) where
  value : Bool
  next : p.Session
  work : Work
  exact : value = expected
  growth : next.entries = state.entries+work.misses

private abbrev Fetch (p : DeferredClosure n) :=
  (state : p.Session) → (i j : Fin n) → DeferredClosure.Result state (p.read i j)

/-- The parent evaluator and its optional table travel together through both propagation and fallback. -/
private structure Prior (p : DeferredClosure n) where
  session : p.Session
  pairs : PairMemo p

private def Prior.entries {p : DeferredClosure n} (prior : Prior p) : Nat :=
  prior.session.entries+prior.pairs.size

private structure Prior.Result {p : DeferredClosure n} (state : Prior p) (expected : Bool) where
  value : Bool
  next : Prior p
  work : DeferredClosure.Work
  exact : value = expected
  growth : next.entries = state.entries+work.misses

private abbrev FetchPrior (p : DeferredClosure n) :=
  (state : Prior p) → (i j : Fin n) → Prior.Result state (p.read i j)

private def queryPrior {p : DeferredClosure n} (useMemo : Bool) (fetch : Fetch p) : FetchPrior p :=
  fun state i j =>
    if useMemo then
      match found : state.pairs.lookup (i,j) with
      | some bit => ⟨bit.val,state,⟨0,0,0,0,1,0⟩,bit.property,by simp⟩
      | none =>
        let result := fetch state.session i j
        let pairs := state.pairs.record (i,j) result.value result.exact
        ⟨result.value,⟨result.next,pairs⟩,result.work.plus ⟨0,0,0,1,0,1⟩,result.exact,by
          simp only [Prior.entries,DeferredClosure.Work.plus,pairs]
          rw [state.pairs.record_size _ _ _ found,result.growth]
          omega⟩
    else
      let result := fetch state.session i j
      ⟨result.value,⟨result.next,state.pairs⟩,result.work,result.exact,by
        simp only [Prior.entries]
        rw [result.growth]
        omega⟩

private theorem queryPrior_hit {p : DeferredClosure n} (fetch : Fetch p) (state : Prior p) (i j : Fin n)
    (cached : (state.pairs.lookup (i,j)).isSome = true) :
    (queryPrior true fetch state i j).work = ⟨0,0,0,0,1,0⟩ := by
  unfold queryPrior
  simp only [if_true]
  split
  · rfl
  · rename_i found
    simp [found] at cached

private theorem queryPrior_replay {p : DeferredClosure n} (fetch : Fetch p) (state : Prior p) (i j : Fin n) :
    (queryPrior true fetch (queryPrior true fetch state i j).next i j).work = ⟨0,0,0,0,1,0⟩ := by
  apply queryPrior_hit
  unfold queryPrior
  simp only [if_true]
  split
  · rename_i found
    simp [found]
  · rw [SourceMemo.lookup_record]
    rfl

private def scanSupport {p : DeferredClosure n} (fetch : FetchPrior p) (reverse : Bool) (i : Fin n) :
    (support : List (Fin n)) → (state : Prior p) →
      Prior.Result state (supportBit p.read reverse support i)
  | [], state => ⟨false,state,.zero,rfl,by simp [DeferredClosure.Work.zero]⟩
  | j :: support, state =>
    let first : Prior.Result state (if reverse then p.read j i else p.read i j) :=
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

private structure FilledSupport {p : DeferredClosure n} (state : Prior p) (reverse : Bool)
    (support : List (Fin n)) (memo : SourceMemo (supportBit p.read reverse support)) (i : Fin n) where
  value : Bool
  next : Prior p
  saved : SourceMemo (supportBit p.read reverse support)
  work : DeferredClosure.Work
  exact : value = supportBit p.read reverse support i
  growth : next.entries + saved.size = state.entries + memo.size + work.misses

private def fetchSupport {p : DeferredClosure n} (fetch : FetchPrior p) (state : Prior p) (reverse : Bool) :
    (support : List (Fin n)) → (memo : SourceMemo (supportBit p.read reverse support)) → (i : Fin n) →
      FilledSupport state reverse support memo i
  | [], memo, _ => ⟨false,state,memo,.zero,rfl,by simp [DeferredClosure.Work.zero]⟩
  | j :: support, memo, i =>
    match found : memo.lookup i with
    | some bit => ⟨bit.val,state,memo,⟨0,0,1,0,0,0⟩,bit.property,by simp⟩
    | none =>
      let result := scanSupport fetch reverse i (j :: support) state
      ⟨result.value,result.next,memo.record i result.value result.exact,
        result.work.plus ⟨0,0,0,1,0,0⟩,result.exact,by
          rw [result.growth,memo.record_size _ _ _ found]
          simp [DeferredClosure.Work.plus]
          omega⟩

private def fetchInto {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : FetchPrior old)
    (prior : Prior old) (incoming : SourceMemo (supportBit old.read false enter))
    (outgoing : SourceMemo (supportBit old.read true leave)) (i : Fin n) :
    DeferredClosure.Result (.append prior.session incoming outgoing prior.pairs) (supportBit old.read false enter i) :=
  let result := fetchSupport fetch prior false enter incoming i
  ⟨result.value,.append result.next.session result.saved outgoing result.next.pairs,result.work,result.exact,by
    simp only [DeferredClosure.Session.entries]
    have size := result.growth
    simp only [Prior.entries] at size
    omega⟩

private def fetchOut {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : FetchPrior old)
    (prior : Prior old) (incoming : SourceMemo (supportBit old.read false enter))
    (outgoing : SourceMemo (supportBit old.read true leave)) (j : Fin n) :
    DeferredClosure.Result (.append prior.session incoming outgoing prior.pairs) (supportBit old.read true leave j) :=
  let result := fetchSupport fetch prior true leave outgoing j
  ⟨result.value,.append result.next.session incoming result.saved result.next.pairs,result.work,result.exact,by
    simp only [DeferredClosure.Session.entries]
    have size := result.growth
    simp only [Prior.entries] at size
    omega⟩

private def retainOld {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : FetchPrior old)
    (state : (old.append enter leave).Session) (i j : Fin n) :
    DeferredClosure.Result state (old.read i j) :=
  match state with
  | .append parent incoming outgoing pairs =>
    let result := fetch ⟨parent,pairs⟩ i j
    ⟨result.value,.append result.next.session incoming outgoing result.next.pairs,result.work,result.exact,by
      simp only [DeferredClosure.Session.entries]
      have size := result.growth
      simp only [Prior.entries] at size
      omega⟩

private def appendOut {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : FetchPrior old)
    (state : (old.append enter leave).Session) (j : Fin n) :
    DeferredClosure.Result state (supportBit old.read true leave j) :=
  match state with
  | .append parent incoming outgoing pairs => fetchOut fetch ⟨parent,pairs⟩ incoming outgoing j

private def appendOld {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : FetchPrior old)
    (prior : Prior old) (incoming : SourceMemo (supportBit old.read false enter))
    (outgoing : SourceMemo (supportBit old.read true leave)) (i j : Fin n) :
    DeferredClosure.Result (.append prior.session incoming outgoing prior.pairs) (readAppended old.read enter leave i.castSucc j.castSucc) :=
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

private def queryAppend {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : FetchPrior old)
    (prior : Prior old) (incoming : SourceMemo (supportBit old.read false enter))
    (outgoing : SourceMemo (supportBit old.read true leave)) (i j : Fin (n+1)) :
    DeferredClosure.Result (.append prior.session incoming outgoing prior.pairs) (readAppended old.read enter leave i j) :=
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
      ⟨true,.append prior.session incoming outgoing prior.pairs,.zero,(readAppended_last _ _ _).symm.trans (reindex _ _ src dst),
        by simp [DeferredClosure.Work.zero]⟩

/-- Evaluate an entry, threading only the caches reached by the query. -/
private def DeferredClosure.Session.run (useMemo : Bool) : {n : Nat} → {p : DeferredClosure n} → Fetch p
  | _, .start view, state, i, j =>
    let result := view.probe i j
    ⟨result.1,state,⟨1,result.2,0,0,0,0⟩,(view.probe_spec i j).1,by simp⟩
  | _, .append old _ _, .append prior incoming outgoing pairs, i, j =>
    queryAppend (queryPrior useMemo (fun state a b => run useMemo (p := old) state a b))
      ⟨prior,pairs⟩ incoming outgoing i j

def DeferredClosure.Session.query {p : DeferredClosure n} : Fetch p := Session.run false

/-- Also memoize the ordered parent pairs requested by support scans and fallback. -/
def DeferredClosure.Session.queryMemo {p : DeferredClosure n} : Fetch p := Session.run true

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
private def DeferredClosure.Session.runMany (useMemo : Bool) {p : DeferredClosure n} (state : p.Session) :
    (pairs : List (Fin n × Fin n)) → p.BatchResult state pairs
  | [] => ⟨[],state,.zero,rfl,by simp [Work.zero]⟩
  | (i,j) :: pairs =>
    let first := Session.run useMemo state i j
    let rest := first.next.runMany useMemo pairs
    ⟨first.value :: rest.values,rest.next,first.work.plus rest.work,
      by rw [first.exact,rest.exact,List.map_cons],
      by rw [rest.growth,first.growth]; simp [Work.plus,Nat.add_assoc]⟩

def DeferredClosure.Session.queryMany {p : DeferredClosure n} (state : p.Session)
    (pairs : List (Fin n × Fin n)) : p.BatchResult state pairs :=
  state.runMany false pairs

def DeferredClosure.Session.queryManyMemo {p : DeferredClosure n} (state : p.Session)
    (pairs : List (Fin n × Fin n)) : p.BatchResult state pairs :=
  state.runMany true pairs

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

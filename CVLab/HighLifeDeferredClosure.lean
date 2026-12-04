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

variable {limit : Option Nat}

private def pairReader (p : DeferredClosure n) (key : Fin n × Fin n) : Bool :=
  p.read key.1 key.2

/-- A table of ordered parent pairs, with an optional bound on its current size. -/
private structure PairMemo (p : DeferredClosure n) (limit : Option Nat) where
  table : SourceMemo (pairReader p)
  bounded : ∀ cap, limit = some cap → table.size ≤ cap

private def PairMemo.empty (p : DeferredClosure n) (limit : Option Nat) : PairMemo p limit :=
  ⟨SourceMemo.empty _,by simp [SourceMemo.empty,SourceMemo.size]⟩

private def PairMemo.size {p : DeferredClosure n} (memo : PairMemo p limit) : Nat := memo.table.size

@[simp] private theorem PairMemo.empty_size (p : DeferredClosure n) (limit : Option Nat) :
    (PairMemo.empty p limit).size = 0 := by simp [empty,size,SourceMemo.empty,SourceMemo.size]

private def PairMemo.lookup {p : DeferredClosure n} (memo : PairMemo p limit) (i j : Fin n) :
    Option {b : Bool // b = p.read i j} :=
  memo.table.lookup (i,j)

private structure PairMemo.Update {p : DeferredClosure n} (memo : PairMemo p limit) (i j : Fin n) where
  next : PairMemo p limit
  added : Nat
  evicted : Nat
  growth : next.size+evicted = memo.size+added
  saved : limit ≠ some 0 → (next.lookup i j).isSome = true

private def PairMemo.insert {p : DeferredClosure n} (memo : PairMemo p limit) (i j : Fin n)
    (b : Bool) (exact : b = p.read i j) (missing : memo.lookup i j = none)
    (space : ∀ cap, limit = some cap → memo.size < cap) : memo.Update i j :=
  let inserted := memo.table.record (i,j) b exact
  have size : inserted.size = memo.size+1 := memo.table.record_size _ _ _ missing
  ⟨⟨inserted,fun cap eq => by rw [size]; exact Nat.succ_le_of_lt (space cap eq)⟩,
    1,0,by simpa [PairMemo.size] using size,fun _ => by
      change (inserted.lookup (i,j)).isSome = true
      rw [memo.table.lookup_record]
      rfl⟩

/-- At capacity start a new epoch with the entering pair. Capacity zero performs no writes. -/
private def PairMemo.store {p : DeferredClosure n} (memo : PairMemo p limit) (i j : Fin n)
    (b : Bool) (exact : b = p.read i j) (missing : memo.lookup i j = none) : memo.Update i j :=
  match limit with
  | none => memo.insert i j b exact missing (by simp)
  | some 0 => ⟨memo,0,0,by simp,fun bad => (bad rfl).elim⟩
  | some (cap+1) =>
    if space : memo.size < cap+1 then
      memo.insert i j b exact missing (by simpa using space)
    else
      let fresh := SourceMemo.empty (pairReader p)
      let restarted := fresh.record (i,j) b exact
      have one : restarted.size = 1 := by
        have absent : fresh.lookup (i,j) = none := (fresh.lookup_none _).mpr (by
          simp [fresh,SourceMemo.empty,SourceMemo.contains])
        simpa [fresh,SourceMemo.size,SourceMemo.empty] using fresh.record_size _ _ exact absent
      ⟨⟨restarted,by
          intro bound eq
          cases eq
          rw [one]
          exact Nat.succ_le_succ (Nat.zero_le _)⟩,
        1,memo.size,by change restarted.size+memo.size = memo.size+1; rw [one,Nat.add_comm],
        fun _ => by change (restarted.lookup (i,j)).isSome = true; rw [fresh.lookup_record]; rfl⟩

/-- Support values belong to the current layer. Ordered-pair values belong to its parent. -/
inductive DeferredClosure.Session (limit : Option Nat) : {n : Nat} → DeferredClosure n → Type where
  | start {n : Nat} (view : View n) : Session limit (.start view)
  | append {n : Nat} {old : DeferredClosure n} {enter leave : List (Fin n)}
      (prior : Session limit old) (incoming : SourceMemo (supportBit old.read false enter))
      (outgoing : SourceMemo (supportBit old.read true leave)) (pairs : PairMemo old limit) :
      Session limit (.append old enter leave)

def DeferredClosure.Session.withPairLimit (limit : Option Nat) : {n : Nat} → (p : DeferredClosure n) → p.Session limit
  | _, .start view => .start view
  | _, .append old _ _ => .append (withPairLimit limit old) (SourceMemo.empty _) (SourceMemo.empty _) (PairMemo.empty _ limit)

def DeferredClosure.Session.empty (p : DeferredClosure n) : p.Session none :=
  withPairLimit none p

/-- Preserve the old session when adding a new layer. The parent session can also serve a sibling. -/
def DeferredClosure.Session.extend {p : DeferredClosure n} (session : p.Session limit)
    (enter leave : List (Fin n)) : (p.append enter leave).Session limit :=
  .append session (SourceMemo.empty _) (SourceMemo.empty _) (PairMemo.empty _ limit)

def DeferredClosure.Session.entries : {n : Nat} → {p : DeferredClosure n} → p.Session limit → Nat
  | _, _, .start _ => 0
  | _, _, .append prior incoming outgoing pairs => prior.entries+incoming.size+outgoing.size+pairs.size

def DeferredClosure.layers : {n : Nat} → DeferredClosure n → Nat
  | _, .start _ => 0
  | _, .append old _ _ => old.layers+1

def DeferredClosure.Session.pairEntries : {n : Nat} → {p : DeferredClosure n} → p.Session limit → Nat
  | _, _, .start _ => 0
  | _, _, .append prior _ _ pairs => prior.pairEntries+pairs.size

theorem DeferredClosure.Session.pairEntries_le {p : DeferredClosure n} {cap : Nat}
    (session : p.Session (some cap)) : session.pairEntries ≤ p.layers*cap := by
  induction session with
  | start => simp [pairEntries,layers]
  | append prior _ _ pairs ih =>
    simp only [pairEntries,layers,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add ih (pairs.bounded cap rfl)

@[simp] theorem DeferredClosure.Session.withPairLimit_entries (p : DeferredClosure n) : (Session.withPairLimit limit p).entries = 0 := by
  induction p with
  | start => rfl
  | append old enter leave ih => simpa [withPairLimit,entries,SourceMemo.empty,SourceMemo.size] using ih

@[simp] theorem DeferredClosure.Session.empty_entries (p : DeferredClosure n) : (Session.empty p).entries = 0 :=
  Session.withPairLimit_entries p

@[simp] theorem DeferredClosure.Session.extend_entries {p : DeferredClosure n} (session : p.Session limit)
    (enter leave : List (Fin n)) : (session.extend enter leave).entries = session.entries := by
  simp [extend,entries,SourceMemo.empty,SourceMemo.size]

/-- Sum the maximum number of keys in all three tables at each layer. -/
def DeferredClosure.capacityWith (limit : Option Nat) : {n : Nat} → DeferredClosure n → Nat
  | _, .start _ => 0
  | _, .append (n := width) old _ _ =>
    old.capacityWith limit+width+width+(limit.map (min (width*width))).getD (width*width)

def DeferredClosure.capacity (p : DeferredClosure n) : Nat := p.capacityWith none

private theorem pairMemo_size (p : DeferredClosure n) (memo : PairMemo p limit) : memo.size ≤ n*n := by
  let keys := (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i,j)
  have covers (key : Fin n × Fin n) : key ∈ keys :=
    List.mem_flatMap.mpr ⟨key.1,mem_finRange _,List.mem_map.mpr ⟨key.2,mem_finRange _,Prod.eta _⟩⟩
  have length : keys.length = n*n := by
    simp [keys,List.length_flatMap,Function.comp_def,List.map_const']
  rw [← length]
  exact memo.table.size_le keys covers

theorem DeferredClosure.Session.entries_le_capacityWith {p : DeferredClosure n} (session : p.Session limit) :
    session.entries ≤ p.capacityWith limit := by
  induction session with
  | start => exact Nat.le_refl _
  | @append width old enter leave prior incoming outgoing pairs ih =>
    have i := incoming.size_le (List.finRange width) mem_finRange
    have o := outgoing.size_le (List.finRange width) mem_finRange
    simp only [entries,capacityWith]
    rw [List.length_finRange] at i o
    apply Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ih i) o)
    have finite := pairMemo_size old pairs
    cases limit with
    | none => exact finite
    | some cap => exact Nat.le_min.mpr ⟨finite,pairs.bounded cap rfl⟩

theorem DeferredClosure.Session.entries_le_capacity {p : DeferredClosure n} (session : p.Session none) :
    session.entries ≤ p.capacity := session.entries_le_capacityWith

structure DeferredClosure.Work where
  rootPairs : Nat
  rootVisits : Nat
  /-- Hits in the incoming and outgoing support tables. -/
  hits : Nat
  /-- Insertions into all cache tables, including the new ordered-pair tables. -/
  misses : Nat
  pairHits : Nat
  pairMisses : Nat
  evicted : Nat
  deriving Repr

def DeferredClosure.Work.zero : DeferredClosure.Work := ⟨0,0,0,0,0,0,0⟩

private def DeferredClosure.Work.plus (a b : DeferredClosure.Work) : DeferredClosure.Work :=
  ⟨a.rootPairs+b.rootPairs,a.rootVisits+b.rootVisits,a.hits+b.hits,a.misses+b.misses,
    a.pairHits+b.pairHits,a.pairMisses+b.pairMisses,a.evicted+b.evicted⟩

structure DeferredClosure.Result {p : DeferredClosure n} (state : p.Session limit) (expected : Bool) where
  value : Bool
  next : p.Session limit
  work : Work
  exact : value = expected
  growth : next.entries+work.evicted = state.entries+work.misses

private abbrev Fetch (p : DeferredClosure n) (limit : Option Nat) :=
  (state : p.Session limit) → (i j : Fin n) → DeferredClosure.Result state (p.read i j)

/-- The parent evaluator and its optional table travel together through both propagation and fallback. -/
private structure Prior (p : DeferredClosure n) (limit : Option Nat) where
  session : p.Session limit
  pairs : PairMemo p limit

private def Prior.entries {p : DeferredClosure n} (prior : Prior p limit) : Nat :=
  prior.session.entries+prior.pairs.size

private structure Prior.Result {p : DeferredClosure n} (state : Prior p limit) (expected : Bool) where
  value : Bool
  next : Prior p limit
  work : DeferredClosure.Work
  exact : value = expected
  growth : next.entries+work.evicted = state.entries+work.misses

private abbrev FetchPrior (p : DeferredClosure n) (limit : Option Nat) :=
  (state : Prior p limit) → (i j : Fin n) → Prior.Result state (p.read i j)

private def queryPrior {p : DeferredClosure n} (useMemo : Bool) (fetch : Fetch p limit) : FetchPrior p limit :=
  fun state i j =>
    if useMemo then
      match found : state.pairs.lookup i j with
      | some bit => ⟨bit.val,state,⟨0,0,0,0,1,0,0⟩,bit.property,by simp⟩
      | none =>
        let result := fetch state.session i j
        let update := state.pairs.store i j result.value result.exact found
        ⟨result.value,⟨result.next,update.next⟩,
          result.work.plus ⟨0,0,0,update.added,0,1,update.evicted⟩,result.exact,by
          simp only [Prior.entries,DeferredClosure.Work.plus]
          have prior := result.growth
          have updated := update.growth
          omega⟩
    else
      let result := fetch state.session i j
      ⟨result.value,⟨result.next,state.pairs⟩,result.work,result.exact,by
        simp only [Prior.entries]
        have size := result.growth
        omega⟩

private theorem queryPrior_hit {p : DeferredClosure n} (fetch : Fetch p limit) (state : Prior p limit) (i j : Fin n)
    (cached : (state.pairs.lookup i j).isSome = true) :
    (queryPrior true fetch state i j).work = ⟨0,0,0,0,1,0,0⟩ := by
  unfold queryPrior
  simp only [if_true]
  split
  · rfl
  · rename_i found
    simp [found] at cached

private theorem queryPrior_replay {p : DeferredClosure n} (fetch : Fetch p limit) (state : Prior p limit) (i j : Fin n)
    (enabled : limit ≠ some 0) :
    (queryPrior true fetch (queryPrior true fetch state i j).next i j).work = ⟨0,0,0,0,1,0,0⟩ := by
  apply queryPrior_hit
  unfold queryPrior
  simp only [if_true]
  split
  · rename_i found
    simp [found]
  · rename_i found
    exact (state.pairs.store i j _ _ found).saved enabled

private def scanSupport {p : DeferredClosure n} (fetch : FetchPrior p limit) (reverse : Bool) (i : Fin n) :
    (support : List (Fin n)) → (state : Prior p limit) →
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
        by simp only [DeferredClosure.Work.plus]; have h₁ := rest.growth; have h₂ := first.growth; omega⟩

private structure FilledSupport {p : DeferredClosure n} (state : Prior p limit) (reverse : Bool)
    (support : List (Fin n)) (memo : SourceMemo (supportBit p.read reverse support)) (i : Fin n) where
  value : Bool
  next : Prior p limit
  saved : SourceMemo (supportBit p.read reverse support)
  work : DeferredClosure.Work
  exact : value = supportBit p.read reverse support i
  growth : next.entries + saved.size + work.evicted = state.entries + memo.size + work.misses

private def fetchSupport {p : DeferredClosure n} (fetch : FetchPrior p limit) (state : Prior p limit) (reverse : Bool) :
    (support : List (Fin n)) → (memo : SourceMemo (supportBit p.read reverse support)) → (i : Fin n) →
      FilledSupport state reverse support memo i
  | [], memo, _ => ⟨false,state,memo,.zero,rfl,by simp [DeferredClosure.Work.zero]⟩
  | j :: support, memo, i =>
    match found : memo.lookup i with
    | some bit => ⟨bit.val,state,memo,⟨0,0,1,0,0,0,0⟩,bit.property,by simp⟩
    | none =>
      let result := scanSupport fetch reverse i (j :: support) state
      ⟨result.value,result.next,memo.record i result.value result.exact,
        result.work.plus ⟨0,0,0,1,0,0,0⟩,result.exact,by
          rw [memo.record_size _ _ _ found]
          simp only [DeferredClosure.Work.plus]
          have size := result.growth
          omega⟩

private def fetchInto {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : FetchPrior old limit)
    (prior : Prior old limit) (incoming : SourceMemo (supportBit old.read false enter))
    (outgoing : SourceMemo (supportBit old.read true leave)) (i : Fin n) :
    DeferredClosure.Result (.append prior.session incoming outgoing prior.pairs) (supportBit old.read false enter i) :=
  let result := fetchSupport fetch prior false enter incoming i
  ⟨result.value,.append result.next.session result.saved outgoing result.next.pairs,result.work,result.exact,by
    simp only [DeferredClosure.Session.entries]
    have size := result.growth
    simp only [Prior.entries] at size
    omega⟩

private def fetchOut {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : FetchPrior old limit)
    (prior : Prior old limit) (incoming : SourceMemo (supportBit old.read false enter))
    (outgoing : SourceMemo (supportBit old.read true leave)) (j : Fin n) :
    DeferredClosure.Result (.append prior.session incoming outgoing prior.pairs) (supportBit old.read true leave j) :=
  let result := fetchSupport fetch prior true leave outgoing j
  ⟨result.value,.append result.next.session incoming result.saved result.next.pairs,result.work,result.exact,by
    simp only [DeferredClosure.Session.entries]
    have size := result.growth
    simp only [Prior.entries] at size
    omega⟩

private def retainOld {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : FetchPrior old limit)
    (state : (old.append enter leave).Session limit) (i j : Fin n) :
    DeferredClosure.Result state (old.read i j) :=
  match state with
  | .append parent incoming outgoing pairs =>
    let result := fetch ⟨parent,pairs⟩ i j
    ⟨result.value,.append result.next.session incoming outgoing result.next.pairs,result.work,result.exact,by
      simp only [DeferredClosure.Session.entries]
      have size := result.growth
      simp only [Prior.entries] at size
      omega⟩

private def appendOut {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : FetchPrior old limit)
    (state : (old.append enter leave).Session limit) (j : Fin n) :
    DeferredClosure.Result state (supportBit old.read true leave j) :=
  match state with
  | .append parent incoming outgoing pairs => fetchOut fetch ⟨parent,pairs⟩ incoming outgoing j

private def appendOld {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : FetchPrior old limit)
    (prior : Prior old limit) (incoming : SourceMemo (supportBit old.read false enter))
    (outgoing : SourceMemo (supportBit old.read true leave)) (i j : Fin n) :
    DeferredClosure.Result (.append prior.session incoming outgoing prior.pairs) (readAppended old.read enter leave i.castSucc j.castSucc) :=
  let first := fetchInto fetch prior incoming outgoing i
  if incomingHit : first.value then
    let second := appendOut fetch first.next j
    if outgoingHit : second.value then
      ⟨true,second.next,first.work.plus second.work,by
        simp [readAppended_old,← first.exact,← second.exact,incomingHit,outgoingHit],by
        simp only [DeferredClosure.Work.plus]; have h₁ := second.growth; have h₂ := first.growth; omega⟩
    else
      let back := retainOld fetch second.next i j
      ⟨back.value,back.next,first.work.plus (second.work.plus back.work),by
        simpa [readAppended_old,← second.exact,outgoingHit] using back.exact,by
        simp only [DeferredClosure.Work.plus]; have h₁ := back.growth; have h₂ := second.growth; have h₃ := first.growth; omega⟩
  else
    let back := retainOld fetch first.next i j
    ⟨back.value,back.next,first.work.plus back.work,by
      simpa [readAppended_old,← first.exact,incomingHit] using back.exact,by
      simp only [DeferredClosure.Work.plus]; have h₁ := back.growth; have h₂ := first.growth; omega⟩

private def DeferredClosure.Result.retag {p : DeferredClosure n} {state : p.Session limit} {a b : Bool}
    (result : DeferredClosure.Result state a) (same : a = b) : DeferredClosure.Result state b :=
  ⟨result.value,result.next,result.work,result.exact.trans same,result.growth⟩

private def queryAppend {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : FetchPrior old limit)
    (prior : Prior old limit) (incoming : SourceMemo (supportBit old.read false enter))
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
private def DeferredClosure.Session.run (useMemo : Bool) : {n : Nat} → {p : DeferredClosure n} → Fetch p limit
  | _, .start view, state, i, j =>
    let result := view.probe i j
    ⟨result.1,state,⟨1,result.2,0,0,0,0,0⟩,(view.probe_spec i j).1,by simp⟩
  | _, .append old _ _, .append prior incoming outgoing pairs, i, j =>
    queryAppend (queryPrior useMemo (fun state a b => run useMemo (p := old) state a b))
      ⟨prior,pairs⟩ incoming outgoing i j

def DeferredClosure.Session.query {p : DeferredClosure n} : Fetch p limit := Session.run false

/-- Also memoize the ordered parent pairs requested by support scans and fallback. -/
def DeferredClosure.Session.queryMemo {p : DeferredClosure n} : Fetch p limit := Session.run true

theorem DeferredClosure.Session.query_eager {p : DeferredClosure n} (state : p.Session limit) (i j : Fin n) :
    (state.query i j).value = p.toView.read i j := by
  rw [p.toView_read]
  exact (state.query i j).exact

theorem DeferredClosure.Session.queryMemo_eager {p : DeferredClosure n}
    (state : p.Session limit) (i j : Fin n) : (state.queryMemo i j).value = p.toView.read i j := by
  rw [p.toView_read]
  exact (state.queryMemo i j).exact

structure DeferredClosure.BatchResult {p : DeferredClosure n} (state : p.Session limit) (pairs : List (Fin n × Fin n)) where
  values : List Bool
  next : p.Session limit
  work : Work
  exact : values = pairs.map (fun (i,j) => p.read i j)
  growth : next.entries+work.evicted = state.entries+work.misses

/-- Evaluate a list of point pairs in order through one persistent session. -/
private def DeferredClosure.Session.runMany (useMemo : Bool) {p : DeferredClosure n} (state : p.Session limit) :
    (pairs : List (Fin n × Fin n)) → p.BatchResult state pairs
  | [] => ⟨[],state,.zero,rfl,by simp [Work.zero]⟩
  | (i,j) :: pairs =>
    let first := Session.run useMemo state i j
    let rest := first.next.runMany useMemo pairs
    ⟨first.value :: rest.values,rest.next,first.work.plus rest.work,
      by rw [first.exact,rest.exact,List.map_cons],
      by simp only [Work.plus]; have h₁ := rest.growth; have h₂ := first.growth; omega⟩

def DeferredClosure.Session.queryMany {p : DeferredClosure n} (state : p.Session limit)
    (pairs : List (Fin n × Fin n)) : p.BatchResult state pairs :=
  state.runMany false pairs

def DeferredClosure.Session.queryManyMemo {p : DeferredClosure n} (state : p.Session limit)
    (pairs : List (Fin n × Fin n)) : p.BatchResult state pairs :=
  state.runMany true pairs

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

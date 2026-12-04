import CVLab.HighLifeBoundaryRectangles
import CVLab.FiniteReachabilityOneWay

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

open CVLab.FiniteReachability

variable {n m : Nat}

/-- A finite sequence of sparse appends and isolated intervals over a checkpoint. -/
inductive DeferredClosure : Nat → Type where
  | start {n : Nat} (view : View n) : DeferredClosure n
  | append {n : Nat} (old : DeferredClosure n) (enter leave : List (Fin n)) : DeferredClosure (n+1)
  | isolated {n : Nat} (old : DeferredClosure n) (extra : Nat) : DeferredClosure (n+extra+1)
  | oneWay {n m : Nat} (left : DeferredClosure n) (right : DeferredClosure m)
      (bridges : List (Fin n × Fin m)) : DeferredClosure (n+m)

def DeferredClosure.separated (left : DeferredClosure n) (right : DeferredClosure m) : DeferredClosure (n+m) :=
  .oneWay left right []

def DeferredClosure.read : {n : Nat} → DeferredClosure n → Fin n → Fin n → Bool
  | _, .start view => view.read
  | _, .append old enter leave => readAppended old.read enter leave
  | _, .isolated old _ => readIsolated old.read
  | _, .oneWay left right bridges => readOneWay left.read right.read bridges

/-- Interpret each support as a seed and build the ordinary eager view. -/
def DeferredClosure.toView : {n : Nat} → DeferredClosure n → View n
  | _, .start view => view
  | _, .append old enter leave => (⟨old.toView,enter,leave⟩ : SupportAppend _).toView
  | _, .isolated old extra => old.toView.isolated extra
  | _, .oneWay left right bridges =>
    let l := left.toView
    let r := right.toView
    .dense (Vector.ofFn fun i => Vector.ofFn fun j => readOneWay l.read r.read bridges i j)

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
  | isolated old extra ih =>
    funext i j
    change readIsolated old.toView.read i j = readIsolated old.read i j
    rw [ih]
  | oneWay left right bridges leftExact rightExact =>
    funext i j
    simp [toView,read,View.read,Matrix.read,Vector.get,leftExact,rightExact]

/-- Grow the last isolated run, preserving the original prefix and its ordinals. -/
def DeferredClosure.addIsolated : {n : Nat} → DeferredClosure n → DeferredClosure (n+1)
  | _, .isolated old extra => .isolated old (extra+1)
  | _, old => .isolated old 0

theorem DeferredClosure.addIsolated_read (p : DeferredClosure n) (i j : Fin (n+1)) :
    p.addIsolated.read i j = readAppended p.read [] [] i j := by
  rw [readAppended_empty]
  cases p with
  | start => rfl
  | append => rfl
  | oneWay => rfl
  | isolated old extra =>
    exact (readIsolated_join (by omega) old.read i j).symm

/-- A sparse append preserves a compact suffix when both supports are empty. -/
def DeferredClosure.push (p : DeferredClosure n) (enter leave : List (Fin n)) : DeferredClosure (n+1) :=
  match enter,leave with
  | [],[] => p.addIsolated
  | _,_ => p.append enter leave

theorem DeferredClosure.push_read (p : DeferredClosure n) (enter leave : List (Fin n)) (i j : Fin (n+1)) :
    (p.push enter leave).read i j = readAppended p.read enter leave i j := by
  cases enter <;> cases leave <;> simp [push,read,addIsolated_read]

/-- Route a right-local append to its own block. A crossing support uses the whole boundary. -/
def DeferredClosure.pushSeparated (left : DeferredClosure n) (right : DeferredClosure m)
    (enter leave : List (Fin (n+m))) : DeferredClosure (n+m+1) :=
  match rightSupport? (n := n) (m := m) enter,rightSupport? (n := n) (m := m) leave with
  | some into,some out => .separated (n := n) (m := m+1) left (right.push into out)
  | _,_ => (left.separated right).push enter leave

theorem DeferredClosure.pushSeparated_read (left : DeferredClosure n) (right : DeferredClosure m)
    (enter leave : List (Fin (n+m))) (i j : Fin (n+m+1)) :
    (left.pushSeparated right enter leave).read i j = readAppended (left.separated right).read enter leave i j := by
  unfold pushSeparated
  split
  · rename_i into out hin hout
    have intoExact := (rightSupport?_some enter into).mp hin
    have outExact := (rightSupport?_some leave out).mp hout
    rw [← intoExact,← outExact]
    simp only [separated,read,readOneWay_empty]
    change readSeparated left.read (right.push into out).read i j =
      readAppended (readSeparated left.read right.read) _ _ i j
    rw [show (right.push into out).read = readAppended right.read into out from funext fun a => funext fun b =>
      right.push_read into out a b]
    exact (readAppended_separated left.read right.read into out i j).symm
  · exact (left.separated right).push_read enter leave i j

/-- Record a forward bridge as a sparse edge into the fresh right ordinal.
    Other support shapes retain the ordinary full append. -/
def DeferredClosure.pushOneWay (left : DeferredClosure n) (right : DeferredClosure m)
    (bridges : List (Fin n × Fin m)) (enter leave : List (Fin (n+m))) : DeferredClosure (n+m+1) :=
  match leftSupport? (n := n) (m := m) enter,rightSupport? (n := n) (m := m) leave with
  | some into,some out => .oneWay (n := n) (m := m+1) left (right.push [] out) (bridgeAppend bridges into)
  | _,_ => (left.oneWay right bridges).push enter leave

theorem DeferredClosure.pushOneWay_read (left : DeferredClosure n) (right : DeferredClosure m)
    (bridges : List (Fin n × Fin m)) (enter leave : List (Fin (n+m))) (i j : Fin (n+m+1)) :
    (left.pushOneWay right bridges enter leave).read i j =
      readAppended (left.oneWay right bridges).read enter leave i j := by
  unfold pushOneWay
  split
  · rename_i into out hin hout
    have intoExact := (leftSupport?_some enter into).mp hin
    have outExact := (rightSupport?_some leave out).mp hout
    rw [← intoExact,← outExact]
    simp only [read]
    rw [show (right.push [] out).read = readAppended right.read [] out from funext fun a => funext fun b =>
      right.push_read [] out a b]
    exact (readAppended_oneWay left.read right.read bridges into out i j).symm
  · exact (left.oneWay right bridges).push_read enter leave i j

/-- Compress empty-support appends throughout an existing expression in a single pass. -/
def DeferredClosure.compact : {n : Nat} → DeferredClosure n → DeferredClosure n
  | _, .start view => .start view
  | _, .append old enter leave => old.compact.push enter leave
  | _, .isolated old extra => old.compact.isolated extra
  | _, .oneWay left right bridges => left.compact.oneWay right.compact bridges

theorem DeferredClosure.compact_read (p : DeferredClosure n) : p.compact.read = p.read := by
  induction p with
  | start => rfl
  | append old enter leave ih =>
    funext i j
    rw [compact,push_read,ih]
    rfl
  | isolated old extra ih =>
    funext i j
    change readIsolated old.compact.read i j = readIsolated old.read i j
    rw [ih]
  | oneWay left right bridges leftExact rightExact =>
    funext i j
    simp [compact,read,leftExact,rightExact]

/-- Use certified boundary hits on an equivalent deferred prefix without committing it. -/
def Index.DeferredAppend.schedule {k : Nat} {p : Index k n} {edge : Edge k}
    (edit : p.DeferredAppend edge) (priorPlan : DeferredClosure n) : DeferredClosure (n+1) :=
  priorPlan.push edit.enter edit.leave

theorem Index.DeferredAppend.schedule_read {k : Nat} {p : Index k n} {edge : Edge k}
    (edit : p.DeferredAppend edge) (priorPlan : DeferredClosure n) (agree : priorPlan.read = p.link) (i j : Fin (n+1)) :
    (edit.schedule priorPlan).read i j = (p.pushView edge).link i j := by
  rw [schedule,DeferredClosure.push_read]
  rw [agree]
  exact edit.link_exact i j

/-- Compile certified boundary supports into a known contiguous partition. -/
def Index.DeferredAppend.scheduleSeparated {k : Nat} {p : Index k (n+m)} {edge : Edge k}
    (edit : p.DeferredAppend edge) (left : DeferredClosure n) (right : DeferredClosure m) :
    DeferredClosure (n+m+1) :=
  left.pushSeparated right edit.enter edit.leave

theorem Index.DeferredAppend.scheduleSeparated_read {k : Nat} {p : Index k (n+m)} {edge : Edge k}
    (edit : p.DeferredAppend edge) (left : DeferredClosure n) (right : DeferredClosure m)
    (agree : (left.separated right).read = p.link) (i j : Fin (n+m+1)) :
    (edit.scheduleSeparated left right).read i j = (p.pushView edge).link i j := by
  rw [scheduleSeparated,DeferredClosure.pushSeparated_read,agree]
  exact edit.link_exact i j

/-- Use one-way routing on certified boundary supports. -/
def Index.DeferredAppend.scheduleOneWay {k : Nat} {p : Index k (n+m)} {edge : Edge k}
    (edit : p.DeferredAppend edge) (left : DeferredClosure n) (right : DeferredClosure m)
    (bridges : List (Fin n × Fin m)) : DeferredClosure (n+m+1) :=
  left.pushOneWay right bridges edit.enter edit.leave

theorem Index.DeferredAppend.scheduleOneWay_read {k : Nat} {p : Index k (n+m)} {edge : Edge k}
    (edit : p.DeferredAppend edge) (left : DeferredClosure n) (right : DeferredClosure m)
    (bridges : List (Fin n × Fin m)) (agree : (left.oneWay right bridges).read = p.link)
    (i j : Fin (n+m+1)) : (edit.scheduleOneWay left right bridges).read i j = (p.pushView edge).link i j := by
  rw [scheduleOneWay,DeferredClosure.pushOneWay_read,agree]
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

private def PairMemo.rebind {p q : DeferredClosure n} (memo : PairMemo p limit)
    (same : p.read = q.read) : PairMemo q limit :=
  ⟨memo.table.rebind (congrArg (fun read (key : Fin n × Fin n) => read key.1 key.2) same),memo.bounded⟩

@[simp] private theorem PairMemo.rebind_size {p q : DeferredClosure n} (memo : PairMemo p limit)
    (same : p.read = q.read) : (memo.rebind same).size = memo.size := rfl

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
  | isolated {n : Nat} {old : DeferredClosure n} {extra : Nat} (prior : Session limit old) :
      Session limit (.isolated old extra)
  | oneWay {n m : Nat} {left : DeferredClosure n} {right : DeferredClosure m} {bridges : List (Fin n × Fin m)}
      (l : Session limit left) (r : Session limit right) : Session limit (.oneWay left right bridges)

def DeferredClosure.Session.separated {left : DeferredClosure n} {right : DeferredClosure m}
    (l : left.Session limit) (r : right.Session limit) : (left.separated right).Session limit :=
  .oneWay l r

def DeferredClosure.Session.withPairLimit (limit : Option Nat) : {n : Nat} → (p : DeferredClosure n) → p.Session limit
  | _, .start view => .start view
  | _, .append old _ _ => .append (withPairLimit limit old) (SourceMemo.empty _) (SourceMemo.empty _) (PairMemo.empty _ limit)
  | _, .isolated old _ => .isolated (withPairLimit limit old)
  | _, .oneWay left right _ => .oneWay (withPairLimit limit left) (withPairLimit limit right)

def DeferredClosure.Session.empty (p : DeferredClosure n) : p.Session none :=
  withPairLimit none p

/-- Extend an isolated suffix while keeping the exact same cached prefix. -/
def DeferredClosure.Session.addIsolated :
    {n : Nat} → {p : DeferredClosure n} → p.Session limit → p.addIsolated.Session limit
  | _, _, .start view => .isolated (.start view)
  | _, _, .append prior incoming outgoing pairs => .isolated (.append prior incoming outgoing pairs)
  | _, _, .isolated prior => .isolated prior
  | _, _, .oneWay l r => .isolated (.oneWay l r)

/-- Preserve existing caches when adding a sparse layer or growing an isolated suffix. -/
def DeferredClosure.Session.extend {p : DeferredClosure n} (session : p.Session limit) :
    (enter leave : List (Fin n)) → (p.push enter leave).Session limit
  | [], [] => session.addIsolated
  | _ :: _, _ => .append session (SourceMemo.empty _) (SourceMemo.empty _) (PairMemo.empty _ limit)
  | [], _ :: _ => .append session (SourceMemo.empty _) (SourceMemo.empty _) (PairMemo.empty _ limit)

/-- Retain both sessions, changing only the right child when the supports permit it. -/
def DeferredClosure.Session.extendSeparated {left : DeferredClosure n} {right : DeferredClosure m}
    (l : left.Session limit) (r : right.Session limit) (enter leave : List (Fin (n+m))) :
    (left.pushSeparated right enter leave).Session limit :=
  match hin : rightSupport? (n := n) (m := m) enter,hout : rightSupport? (n := n) (m := m) leave with
  | some into,some out => by
    simpa only [pushSeparated,hin,hout] using Session.separated l (r.extend into out)
  | none,_ => by
    simpa only [pushSeparated,hin] using (Session.separated l r).extend enter leave
  | some _,none => by
    simpa only [pushSeparated,hin,hout] using (Session.separated l r).extend enter leave

/-- Share the left session when recording a forward bridge on the right. -/
def DeferredClosure.Session.extendOneWay {left : DeferredClosure n} {right : DeferredClosure m}
    (l : left.Session limit) (r : right.Session limit) (bridges : List (Fin n × Fin m))
    (enter leave : List (Fin (n+m))) : (left.pushOneWay right bridges enter leave).Session limit :=
  match hin : leftSupport? (n := n) (m := m) enter,hout : rightSupport? (n := n) (m := m) leave with
  | some into,some out => by
    simpa only [pushOneWay,hin,hout] using
      Session.oneWay (bridges := bridgeAppend bridges into) l (r.extend [] out)
  | none,_ => by
    simpa only [pushOneWay,hin] using (Session.oneWay (bridges := bridges) l r).extend enter leave
  | some _,none => by
    simpa only [pushOneWay,hin,hout] using (Session.oneWay (bridges := bridges) l r).extend enter leave

def DeferredClosure.Session.entries : {n : Nat} → {p : DeferredClosure n} → p.Session limit → Nat
  | _, _, .start _ => 0
  | _, _, .append prior incoming outgoing pairs => prior.entries+incoming.size+outgoing.size+pairs.size
  | _, _, .isolated prior => prior.entries
  | _, _, .oneWay l r => l.entries+r.entries

def DeferredClosure.layers : {n : Nat} → DeferredClosure n → Nat
  | _, .start _ => 0
  | _, .append old _ _ => old.layers+1
  | _, .isolated old _ => old.layers+1
  | _, .oneWay left right _ => left.layers+right.layers+1

def DeferredClosure.Session.pairEntries : {n : Nat} → {p : DeferredClosure n} → p.Session limit → Nat
  | _, _, .start _ => 0
  | _, _, .append prior _ _ pairs => prior.pairEntries+pairs.size
  | _, _, .isolated prior => prior.pairEntries
  | _, _, .oneWay l r => l.pairEntries+r.pairEntries

theorem DeferredClosure.Session.pairEntries_le {p : DeferredClosure n} {cap : Nat}
    (session : p.Session (some cap)) : session.pairEntries ≤ p.layers*cap := by
  induction session with
  | start => simp [pairEntries,layers]
  | append prior _ _ pairs ih =>
    simp only [pairEntries,layers,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add ih (pairs.bounded cap rfl)
  | isolated prior ih =>
    simp only [pairEntries,layers,Nat.add_mul,Nat.one_mul]
    exact Nat.le_trans ih (Nat.le_add_right _ _)
  | oneWay l r il ir =>
    simp only [layers,pairEntries,Nat.add_mul,Nat.one_mul]
    exact Nat.le_trans (Nat.add_le_add il ir) (Nat.le_add_right _ _)

@[simp] theorem DeferredClosure.Session.withPairLimit_entries (p : DeferredClosure n) : (Session.withPairLimit limit p).entries = 0 := by
  induction p with
  | start => rfl
  | append old enter leave ih => simpa [withPairLimit,entries,SourceMemo.empty,SourceMemo.size] using ih
  | isolated old extra ih => exact ih
  | oneWay left right bridges il ir => simp [withPairLimit,entries,il,ir]

@[simp] theorem DeferredClosure.Session.empty_entries (p : DeferredClosure n) : (Session.empty p).entries = 0 :=
  Session.withPairLimit_entries p

@[simp] theorem DeferredClosure.Session.addIsolated_entries {p : DeferredClosure n} (session : p.Session limit) :
    session.addIsolated.entries = session.entries := by
  cases session <;> rfl

@[simp] theorem DeferredClosure.Session.extend_entries {p : DeferredClosure n} (session : p.Session limit)
    (enter leave : List (Fin n)) : (session.extend enter leave).entries = session.entries := by
  cases enter <;> cases leave <;> simp [extend,entries,SourceMemo.empty,SourceMemo.size]

private def rebindAppend {old : DeferredClosure n} {enter leave : List (Fin n)}
    (prefixSession : old.compact.Session limit) (incoming : SourceMemo (supportBit old.read false enter))
    (outgoing : SourceMemo (supportBit old.read true leave)) (pairs : PairMemo old limit) :
    (old.compact.append enter leave).Session limit :=
  .append prefixSession
    (incoming.rebind (congrArg (fun read => supportBit read false enter) old.compact_read.symm))
    (outgoing.rebind (congrArg (fun read => supportBit read true leave) old.compact_read.symm))
    (pairs.rebind old.compact_read.symm)

/-- Compact a live session, sharing the tables of every retained layer. -/
def DeferredClosure.Session.compact :
    {n : Nat} → {p : DeferredClosure n} → p.Session limit → p.compact.Session limit
  | _, _, .start view => .start view
  | _, _, .append (enter := []) (leave := []) prior _ _ _ => prior.compact.addIsolated
  | _, _, .append (enter := _ :: _) prior incoming outgoing pairs =>
    rebindAppend prior.compact incoming outgoing pairs
  | _, _, .append (enter := []) (leave := _ :: _) prior incoming outgoing pairs =>
    rebindAppend prior.compact incoming outgoing pairs
  | _, _, .isolated prior => .isolated prior.compact
  | _, _, .oneWay l r => .oneWay l.compact r.compact

theorem DeferredClosure.Session.compact_entries_le {p : DeferredClosure n} (session : p.Session limit) :
    session.compact.entries ≤ session.entries := by
  induction session with
  | start => exact Nat.le_refl _
  | isolated prior ih => exact ih
  | oneWay l r il ir => exact Nat.add_le_add il ir
  | @append width old enter leave prior incoming outgoing pairs ih =>
    cases enter <;> cases leave <;> simp [compact,rebindAppend,entries]
    · omega
    · exact ih
    · exact ih
    · exact ih

/-- Sum the maximum number of keys in all three tables at each layer. -/
def DeferredClosure.capacityWith (limit : Option Nat) : {n : Nat} → DeferredClosure n → Nat
  | _, .start _ => 0
  | _, .append (n := width) old _ _ =>
    old.capacityWith limit+width+width+(limit.map (min (width*width))).getD (width*width)
  | _, .isolated old _ => old.capacityWith limit
  | _, .oneWay left right _ => left.capacityWith limit+right.capacityWith limit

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
  | isolated prior ih => exact ih
  | oneWay l r il ir => exact Nat.add_le_add il ir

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
  layerVisits : Nat
  deriving Repr

def DeferredClosure.Work.zero : DeferredClosure.Work := ⟨0,0,0,0,0,0,0,0⟩

private def DeferredClosure.Work.plus (a b : DeferredClosure.Work) : DeferredClosure.Work :=
  ⟨a.rootPairs+b.rootPairs,a.rootVisits+b.rootVisits,a.hits+b.hits,a.misses+b.misses,
    a.pairHits+b.pairHits,a.pairMisses+b.pairMisses,a.evicted+b.evicted,a.layerVisits+b.layerVisits⟩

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
      | some bit => ⟨bit.val,state,⟨0,0,0,0,1,0,0,0⟩,bit.property,by simp⟩
      | none =>
        let result := fetch state.session i j
        let update := state.pairs.store i j result.value result.exact found
        ⟨result.value,⟨result.next,update.next⟩,
          result.work.plus ⟨0,0,0,update.added,0,1,update.evicted,0⟩,result.exact,by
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
    (queryPrior true fetch state i j).work = ⟨0,0,0,0,1,0,0,0⟩ := by
  unfold queryPrior
  simp only [if_true]
  split
  · rfl
  · rename_i found
    simp [found] at cached

private theorem queryPrior_replay {p : DeferredClosure n} (fetch : Fetch p limit) (state : Prior p limit) (i j : Fin n)
    (enabled : limit ≠ some 0) :
    (queryPrior true fetch (queryPrior true fetch state i j).next i j).work = ⟨0,0,0,0,1,0,0,0⟩ := by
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
    | some bit => ⟨bit.val,state,memo,⟨0,0,1,0,0,0,0,0⟩,bit.property,by simp⟩
    | none =>
      let result := scanSupport fetch reverse i (j :: support) state
      ⟨result.value,result.next,memo.record i result.value result.exact,
        result.work.plus ⟨0,0,0,1,0,0,0,0⟩,result.exact,by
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

private def appendOld {old : DeferredClosure n} {enter leave : List (Fin n)} (fetch : FetchPrior old limit)
    (prior : Prior old limit) (incoming : SourceMemo (supportBit old.read false enter))
    (outgoing : SourceMemo (supportBit old.read true leave)) (i j : Fin n) :
    DeferredClosure.Result (.append prior.session incoming outgoing prior.pairs) (readAppended old.read enter leave i.castSucc j.castSucc) :=
  let first := fetchSupport fetch prior false enter incoming i
  if incomingHit : first.value then
    let second := fetchSupport fetch first.next true leave outgoing j
    if outgoingHit : second.value then
      ⟨true,.append second.next.session first.saved second.saved second.next.pairs,first.work.plus second.work,by
        simp [readAppended_old,← first.exact,← second.exact,incomingHit,outgoingHit],by
        have incomingGrowth := first.growth
        have outgoingGrowth := second.growth
        simp only [Prior.entries,DeferredClosure.Session.entries,DeferredClosure.Work.plus] at *
        omega⟩
    else
      let back := fetch second.next i j
      ⟨back.value,.append back.next.session first.saved second.saved back.next.pairs,
        first.work.plus (second.work.plus back.work),by
          simpa [readAppended_old,← second.exact,outgoingHit] using back.exact,by
          have incomingGrowth := first.growth
          have outgoingGrowth := second.growth
          have oldGrowth := back.growth
          simp only [Prior.entries,DeferredClosure.Session.entries,DeferredClosure.Work.plus] at *
          omega⟩
  else
    let back := fetch first.next i j
    ⟨back.value,.append back.next.session first.saved outgoing back.next.pairs,first.work.plus back.work,by
      simpa [readAppended_old,← first.exact,incomingHit] using back.exact,by
      have incomingGrowth := first.growth
      have oldGrowth := back.growth
      simp only [Prior.entries,DeferredClosure.Session.entries,DeferredClosure.Work.plus] at *
      omega⟩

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

private def queryIsolated {p : DeferredClosure n} (fetch : Fetch p limit) (extra : Nat)
    (state : p.Session limit) (i j : Fin (n+extra+1)) :
    DeferredClosure.Result (.isolated (extra := extra) state) (readIsolated p.read i j) :=
  if hi : i.val < n then
    if hj : j.val < n then
      let result := fetch state ⟨i.val,hi⟩ ⟨j.val,hj⟩
      ⟨result.value,.isolated result.next,result.work,
        by rw [readIsolated_eq,dif_pos hi,dif_pos hj]; exact result.exact,result.growth⟩
    else
      ⟨false,.isolated state,.zero,by rw [readIsolated_eq,dif_pos hi,dif_neg hj],by simp [DeferredClosure.Work.zero]⟩
  else
    ⟨i == j,.isolated state,.zero,by rw [readIsolated_eq,dif_neg hi],by simp [DeferredClosure.Work.zero]⟩

private def DeferredClosure.Result.visitLayer {p : DeferredClosure n} {state : p.Session limit} {bit : Bool}
    (result : DeferredClosure.Result state bit) : DeferredClosure.Result state bit :=
  { result with work := { result.work with layerVisits := result.work.layerVisits+1 } }

private structure EntranceRead {left : DeferredClosure n} (state : left.Session limit) (i a : Fin n) where
  result : DeferredClosure.Result state (left.read i a)
  memo : SourceMemo (left.read i)
  saved : (memo.lookup a).isSome = true

/-- Share entrance reads only within a scan for the same source and the same left relation. -/
private def fetchEntrance {left : DeferredClosure n} (fetch : Fetch left limit)
    (state : left.Session limit) (i a : Fin n) (memo : SourceMemo (left.read i)) :
    EntranceRead state i a :=
  match found : memo.lookup a with
  | some cached =>
    ⟨⟨cached.val,state,.zero,cached.property,by simp [DeferredClosure.Work.zero]⟩,memo,by simp [found]⟩
  | none =>
    let result := fetch state i a
    ⟨result,memo.record a result.value result.exact,by simp [SourceMemo.lookup_record]⟩

private theorem fetchEntrance_saved {left : DeferredClosure n} (fetch : Fetch left limit)
    (state : left.Session limit) (i a : Fin n) (memo : SourceMemo (left.read i))
    (cached : (memo.lookup a).isSome = true) :
    (fetchEntrance fetch state i a memo).result.work = .zero ∧
      (fetchEntrance fetch state i a memo).result.next = state := by
  unfold fetchEntrance
  split
  · exact ⟨rfl,rfl⟩
  · rename_i missing
    simp [missing] at cached

private theorem fetchEntrance_preserves {left : DeferredClosure n} (fetch : Fetch left limit)
    (state : left.Session limit) (i a : Fin n) (memo : SourceMemo (left.read i)) (key : Fin n)
    (saved : (memo.lookup key).isSome = true) :
    ((fetchEntrance fetch state i a memo).memo.lookup key).isSome = true := by
  unfold fetchEntrance
  split
  · exact saved
  · exact memo.record_preserves a key _ (fetch state i a).exact saved

private structure BridgeRead {left : DeferredClosure n} {right : DeferredClosure m}
    (l : left.Session limit) (r : right.Session limit) (i : Fin n)
    (memo : SourceMemo (left.read i)) (expected : Bool) where
  value : Bool
  leftNext : left.Session limit
  rightNext : right.Session limit
  work : DeferredClosure.Work
  entrances : SourceMemo (left.read i)
  preserves : ∀ key, (memo.lookup key).isSome = true → (entrances.lookup key).isSome = true
  exact : value = expected
  growth : leftNext.entries+rightNext.entries+work.evicted = l.entries+r.entries+work.misses

private def queryBridge {left : DeferredClosure n} {right : DeferredClosure m}
    (fetchLeft : Fetch left limit) (fetchRight : Fetch right limit)
    (l : left.Session limit) (r : right.Session limit) (i a : Fin n) (b j : Fin m)
    (memo : SourceMemo (left.read i)) : BridgeRead l r i memo (left.read i a && right.read b j) :=
  let entrance := fetchEntrance fetchLeft l i a memo
  let first := entrance.result
  if hit : first.value then
    let last := fetchRight r b j
    ⟨last.value,first.next,last.next,first.work.plus last.work,entrance.memo,
      fetchEntrance_preserves fetchLeft l i a memo,by simpa [← first.exact,hit] using last.exact,by
        simp only [DeferredClosure.Work.plus]
        have leftSize := first.growth
        have rightSize := last.growth
        omega⟩
  else
    ⟨false,first.next,r,first.work,entrance.memo,fetchEntrance_preserves fetchLeft l i a memo,
      by simp [← first.exact,hit],by
      have size := first.growth
      omega⟩

private theorem queryBridge_saves_entrance {left : DeferredClosure n} {right : DeferredClosure m}
    (fetchLeft : Fetch left limit) (fetchRight : Fetch right limit)
    (l : left.Session limit) (r : right.Session limit) (i a : Fin n) (b j : Fin m)
    (memo : SourceMemo (left.read i)) :
    ((queryBridge fetchLeft fetchRight l r i a b j memo).entrances.lookup a).isSome = true := by
  unfold queryBridge
  dsimp only
  split <;> exact (fetchEntrance fetchLeft l i a memo).saved

private theorem queryBridge_skip_right {left : DeferredClosure n} {right : DeferredClosure m}
    (fetchLeft : Fetch left limit) (fetchRight : Fetch right limit)
    (l : left.Session limit) (r : right.Session limit) (i a : Fin n) (b j : Fin m)
    (memo : SourceMemo (left.read i)) (miss : left.read i a = false) :
    let found := queryBridge fetchLeft fetchRight l r i a b j memo
    found.rightNext = r ∧ found.work = (fetchEntrance fetchLeft l i a memo).result.work := by
  have absent := (fetchEntrance fetchLeft l i a memo).result.exact.trans miss
  simp [queryBridge,absent]

private def scanBridges {left : DeferredClosure n} {right : DeferredClosure m}
    (fetchLeft : Fetch left limit) (fetchRight : Fetch right limit) (i : Fin n) (j : Fin m) :
    (bridges : List (Fin n × Fin m)) → (l : left.Session limit) → (r : right.Session limit) →
      (memo : SourceMemo (left.read i)) → BridgeRead l r i memo (bridgeBit left.read right.read bridges i j)
  | [], l, r, memo => ⟨false,l,r,.zero,memo,fun _ saved => saved,rfl,by simp [DeferredClosure.Work.zero]⟩
  | (a,b) :: rest, l, r, memo =>
    let first := queryBridge fetchLeft fetchRight l r i a b j memo
    if hit : first.value then
      ⟨true,first.leftNext,first.rightNext,first.work,first.entrances,first.preserves,
        by simp [← first.exact,hit],first.growth⟩
    else
      let tail := scanBridges fetchLeft fetchRight i j rest first.leftNext first.rightNext first.entrances
      ⟨tail.value,tail.leftNext,tail.rightNext,first.work.plus tail.work,tail.entrances,
        fun key saved => tail.preserves key (first.preserves key saved),
        by simpa [← first.exact,hit] using tail.exact,by
          simp only [DeferredClosure.Work.plus]
          have headSize := first.growth
          have tailSize := tail.growth
          omega⟩

private theorem scanBridges_saves_head {left : DeferredClosure n} {right : DeferredClosure m}
    (fetchLeft : Fetch left limit) (fetchRight : Fetch right limit)
    (l : left.Session limit) (r : right.Session limit) (i a : Fin n) (b j : Fin m)
    (rest : List (Fin n × Fin m)) (memo : SourceMemo (left.read i)) :
    ((scanBridges fetchLeft fetchRight i j ((a,b) :: rest) l r memo).entrances.lookup a).isSome = true := by
  have saved := queryBridge_saves_entrance fetchLeft fetchRight l r i a b j memo
  rw [scanBridges]
  dsimp only
  split
  · exact saved
  · exact (scanBridges fetchLeft fetchRight i j rest _ _ _).preserves a saved

private def queryOneWay {left : DeferredClosure n} {right : DeferredClosure m}
    (fetchLeft : Fetch left limit) (fetchRight : Fetch right limit) (bridges : List (Fin n × Fin m))
    (l : left.Session limit) (r : right.Session limit) (i j : Fin (n+m)) :
    DeferredClosure.Result (DeferredClosure.Session.oneWay (bridges := bridges) l r)
      (readOneWay left.read right.read bridges i j) :=
  match hi : splitOrdinal i,hj : splitOrdinal j with
  | .inl a,.inl b =>
    let result := fetchLeft l a b
    ⟨result.value,.oneWay result.next r,result.work,by
      simpa [readOneWay,hi,hj] using result.exact,by
      simp only [DeferredClosure.Session.entries]
      have growth := result.growth
      omega⟩
  | .inr a,.inr b =>
    let result := fetchRight r a b
    ⟨result.value,.oneWay l result.next,result.work,by
      simpa [readOneWay,hi,hj] using result.exact,by
      simp only [DeferredClosure.Session.entries]
      have growth := result.growth
      omega⟩
  | .inl a,.inr b =>
    let result := scanBridges fetchLeft fetchRight a b bridges l r (.empty (left.read a))
    ⟨result.value,.oneWay result.leftNext result.rightNext,result.work,
      by simpa [readOneWay,hi,hj] using result.exact,result.growth⟩
  | .inr _,.inl _ => ⟨false,.oneWay l r,.zero,by simp [readOneWay,hi,hj],by simp [DeferredClosure.Work.zero]⟩

/-- Evaluate an entry, threading only the caches reached by the query. -/
private def DeferredClosure.Session.run (useMemo : Bool) : {n : Nat} → {p : DeferredClosure n} → Fetch p limit
  | _, _, .start view, i, j =>
    let result := view.probe i j
    ⟨result.1,.start view,⟨1,result.2,0,0,0,0,0,0⟩,(view.probe_spec i j).1,by simp⟩
  | _, _, .append (old := old) prior incoming outgoing pairs, i, j =>
    (queryAppend (queryPrior useMemo (fun state a b => run useMemo (p := old) state a b))
      ⟨prior,pairs⟩ incoming outgoing i j).visitLayer
  | _, _, .isolated (old := old) (extra := extra) prior, i, j =>
    (queryIsolated (fun state a b => run useMemo (p := old) state a b) extra prior i j).visitLayer
  | _, _, .oneWay (left := left) (right := right) (bridges := bridges) l r, i, j =>
    (queryOneWay (fun state a b => run useMemo (p := left) state a b)
      (fun state a b => run useMemo (p := right) state a b) bridges l r i j).visitLayer

def DeferredClosure.Session.query {p : DeferredClosure n} : Fetch p limit := Session.run false

/-- Also memoize the ordered parent pairs requested by support scans and fallback. -/
def DeferredClosure.Session.queryMemo {p : DeferredClosure n} : Fetch p limit := Session.run true

theorem DeferredClosure.Session.queryMemo_isolated_prefix {p : DeferredClosure n} (state : p.Session limit)
    (extra : Nat) (i j : Fin (n+extra+1)) (hi : i.val < n) (hj : j.val < n) :
    ((Session.isolated (extra := extra) state).queryMemo i j).work.layerVisits =
      (state.queryMemo ⟨i.val,hi⟩ ⟨j.val,hj⟩).work.layerVisits+1 := by
  simp [queryMemo,run,queryIsolated,Result.visitLayer,hi,hj]

theorem DeferredClosure.Session.queryMemo_isolated_tail {p : DeferredClosure n} (state : p.Session limit)
    (extra : Nat) (i j : Fin (n+extra+1)) (tail : n ≤ i.val ∨ n ≤ j.val) :
    ((Session.isolated (extra := extra) state).queryMemo i j).work = {Work.zero with layerVisits := 1} := by
  rcases tail with hi | hj
  · simp [queryMemo,run,queryIsolated,Result.visitLayer,Nat.not_lt.mpr hi,Work.zero]
  · by_cases hi : i.val < n <;>
      simp [queryMemo,run,queryIsolated,Result.visitLayer,hi,Nat.not_lt.mpr hj,Work.zero]

theorem DeferredClosure.Session.queryMemo_oneWay_left {left : DeferredClosure n} {right : DeferredClosure m}
    (l : left.Session limit) (r : right.Session limit) (bridges : List (Fin n × Fin m)) (i j : Fin n) :
    ((Session.oneWay (bridges := bridges) l r).queryMemo (i.castAdd m) (j.castAdd m)).work =
      { (l.queryMemo i j).work with layerVisits := (l.queryMemo i j).work.layerVisits+1 } := by
  have hi := splitOrdinal_left (m := m) i
  have hj := splitOrdinal_left (m := m) j
  simp only [queryMemo,run,queryOneWay,Result.visitLayer]
  split
  · rename_i a b atA atB
    have aEq : a = i := Sum.inl.inj (atA.symm.trans hi)
    have bEq : b = j := Sum.inl.inj (atB.symm.trans hj)
    subst a
    subst b
    rfl
  · simp_all
  · simp_all
  · simp_all

theorem DeferredClosure.Session.queryMemo_oneWay_right {left : DeferredClosure n} {right : DeferredClosure m}
    (l : left.Session limit) (r : right.Session limit) (bridges : List (Fin n × Fin m)) (i j : Fin m) :
    ((Session.oneWay (bridges := bridges) l r).queryMemo (i.natAdd n) (j.natAdd n)).work =
      { (r.queryMemo i j).work with layerVisits := (r.queryMemo i j).work.layerVisits+1 } := by
  have hi := splitOrdinal_right (n := n) i
  have hj := splitOrdinal_right (n := n) j
  simp only [queryMemo,run,queryOneWay,Result.visitLayer]
  split
  · simp_all
  · rename_i a b atA atB
    have aEq : a = i := Sum.inr.inj (atA.symm.trans hi)
    have bEq : b = j := Sum.inr.inj (atB.symm.trans hj)
    subst a
    subst b
    rfl
  · simp_all
  · simp_all

theorem DeferredClosure.Session.queryMemo_oneWay_reverse {left : DeferredClosure n} {right : DeferredClosure m}
    (l : left.Session limit) (r : right.Session limit) (bridges : List (Fin n × Fin m)) (i : Fin m) (j : Fin n) :
    ((Session.oneWay (bridges := bridges) l r).queryMemo (i.natAdd n) (j.castAdd m)).work =
      {Work.zero with layerVisits := 1} := by
  have hi := splitOrdinal_right (n := n) i
  have hj := splitOrdinal_left (m := m) j
  simp only [queryMemo,run,queryOneWay,Result.visitLayer]
  split <;> simp_all [Work.zero]

theorem DeferredClosure.Session.queryMemo_separated_left {left : DeferredClosure n} {right : DeferredClosure m}
    (l : left.Session limit) (r : right.Session limit) (i j : Fin n) :
    ((Session.separated l r).queryMemo (i.castAdd m) (j.castAdd m)).work =
      { (l.queryMemo i j).work with layerVisits := (l.queryMemo i j).work.layerVisits+1 } :=
  queryMemo_oneWay_left l r [] i j

theorem DeferredClosure.Session.queryMemo_separated_cross {left : DeferredClosure n} {right : DeferredClosure m}
    (l : left.Session limit) (r : right.Session limit) (i : Fin n) (j : Fin m) :
    ((Session.separated l r).queryMemo (i.castAdd m) (j.natAdd n)).work = {Work.zero with layerVisits := 1} := by
  have hi := splitOrdinal_left (m := m) i
  have hj := splitOrdinal_right (n := n) j
  simp only [separated,queryMemo,run,queryOneWay,Result.visitLayer]
  split <;> simp_all [Work.zero,scanBridges]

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

import CVLab.InteractionExamples
import Std

namespace CVLab.FiniteBlocking

structure Notice (n : Nat) where
  target : Fin n
  upper : Bool
  deriving DecidableEq, Repr

structure Flags where
  upper : Bool
  lower : Bool
  deriving DecidableEq, Repr

def Flags.get (flags : Flags) (upper : Bool) : Bool :=
  if upper then flags.upper else flags.lower

def Flags.set (flags : Flags) (upper : Bool) : Flags :=
  if upper then { flags with upper := true } else { flags with lower := true }

def Flags.both (flags : Flags) : Bool := flags.upper && flags.lower

theorem Flags.get_set (flags : Flags) (a b : Bool) :
    (flags.set a).get b = ((a == b) || flags.get b) := by
  cases a <;> cases b <;> simp [Flags.get,Flags.set]

theorem Flags.set_keeps_both (flags : Flags) (a : Bool) (before : flags.both = true) :
    (flags.set a).both = true := by
  rcases flags with ⟨up,low⟩
  cases a <;> cases up <;> cases low <;> simp_all [Flags.set,Flags.both]

/-- Each forced vertex sends a fixed list of notices. A recipient is forced
    when both flags are set and it is eligible. -/
structure Network (n : Nat) where
  eligible : Fin n → Bool
  seeds : Fin n → Flags
  outgoing : Vector (List (Notice n)) n

def Network.Blocked (net : Network n) (full : Fin n → Prop) (i : Fin n) (side : Bool) : Prop :=
  (net.seeds i).get side = true ∨ ∃ j, full j ∧ ⟨i,side⟩ ∈ net.outgoing.get j

def Network.Closed (net : Network n) (full : Fin n → Prop) : Prop :=
  ∀ i, net.eligible i = true → net.Blocked full i true → net.Blocked full i false → full i

def Network.Forced (net : Network n) (i : Fin n) : Prop :=
  ∀ full, net.Closed full → full i

structure State (n : Nat) where
  marked : Vector Flags n
  todo : List (Fin n)
  done : List (Fin n)

def State.ready (net : Network n) (s : State n) (i : Fin n) : Bool :=
  net.eligible i && (s.marked.get i).both

private def Network.initial (net : Network n) : State n :=
  let marked := Vector.ofFn net.seeds
  ⟨marked,(List.finRange n).filter (fun i => net.eligible i && (net.seeds i).both),[]⟩

/-- Insert a vertex only on the transition to readiness. Thus repeated
    notices never duplicate pending work. -/
private def Network.notify (net : Network n) (s : State n) (arc : Notice n) : State n :=
  let before := s.marked.get arc.target
  let after := before.set arc.upper
  let novel := net.eligible arc.target && after.both && !before.both
  ⟨s.marked.set arc.target.val after arc.target.isLt,
    if novel then arc.target :: s.todo else s.todo,s.done⟩

private theorem notify_marked (net : Network n) (s : State n) (arc : Notice n) (i : Fin n) :
    (net.notify s arc).marked.get i =
      if i = arc.target then (s.marked.get i).set arc.upper else s.marked.get i := by
  unfold Network.notify
  by_cases here : i = arc.target
  · subst i
    rw [if_pos rfl]
    exact Vector.getElem_set_self arc.target.isLt
  · rw [if_neg here]
    exact Vector.getElem_set_ne arc.target.isLt i.isLt (fun eq => here (Fin.ext eq.symm))

private theorem notify_bit (net : Network n) (s : State n) (arc : Notice n) (i : Fin n) (side : Bool) :
    ((net.notify s arc).marked.get i).get side = true ↔
      (s.marked.get i).get side = true ∨ (⟨i,side⟩ : Notice n) = arc := by
  rw [notify_marked]
  rcases arc with ⟨target,which⟩
  by_cases here : i = target
  · subst i
    rw [if_pos rfl,Flags.get_set,Bool.or_eq_true,beq_iff_eq]
    simp only [Notice.mk.injEq,true_and]
    exact ⟨fun h => h.elim (fun eq => .inr eq.symm) Or.inl,
      fun h => h.elim Or.inr (fun eq => .inl eq.symm)⟩
  · simp [here]

private def Network.spread (net : Network n) (s : State n) (arcs : List (Notice n)) : State n :=
  arcs.foldl net.notify s

private theorem spread_bit (net : Network n) (s : State n) (arcs : List (Notice n)) (i : Fin n) (side : Bool) :
    ((net.spread s arcs).marked.get i).get side = true ↔
      (s.marked.get i).get side = true ∨ (⟨i,side⟩ : Notice n) ∈ arcs := by
  induction arcs generalizing s with
  | nil => simp [Network.spread]
  | cons a rest prior =>
    change ((net.spread (net.notify s a) rest).marked.get i).get side = true ↔ _
    rw [prior,notify_bit,List.mem_cons]
    exact or_assoc

private theorem spread_done (net : Network n) (s : State n) (arcs : List (Notice n)) :
    (net.spread s arcs).done = s.done := by
  induction arcs generalizing s with
  | nil => rfl
  | cons a rest prior => exact prior (net.notify s a)

private def QueueFits (net : Network n) (s : State n) : Prop :=
  (s.done ++ s.todo).Nodup ∧ ∀ i, s.ready net i = true ↔ i ∈ s.done ++ s.todo

private theorem notify_queue (net : Network n) (s : State n) (arc : Notice n) (fits : QueueFits net s) :
    QueueFits net (net.notify s arc) := by
  let novel := net.eligible arc.target && ((s.marked.get arc.target).set arc.upper).both &&
    !(s.marked.get arc.target).both
  have readHere : (net.notify s arc).ready net arc.target =
      (net.eligible arc.target && ((s.marked.get arc.target).set arc.upper).both) := by
    rw [State.ready,notify_marked,if_pos rfl]
  have readElse (i : Fin n) (other : i ≠ arc.target) :
      (net.notify s arc).ready net i = s.ready net i := by
    rw [State.ready,notify_marked,if_neg other]
    rfl
  by_cases add : novel = true
  · have ⟨newReady,oldFlag⟩ := Bool.and_eq_true_iff.mp add
    have wasNot : s.ready net arc.target ≠ true := by
      intro yes
      have first := (Bool.and_eq_true_iff.mp yes).2
      rw [first] at oldFlag
      contradiction
    have unseen : arc.target ∉ s.done ++ s.todo := fun seen => wasNot ((fits.2 _).mpr seen)
    have actual : (net.notify s arc).todo = arc.target :: s.todo := by
      change (if novel then _ else _) = _
      exact if_pos add
    change (s.done ++ (net.notify s arc).todo).Nodup ∧
      ∀ i, (net.notify s arc).ready net i = true ↔ i ∈ s.done ++ (net.notify s arc).todo
    rw [actual]
    refine ⟨(List.perm_middle (a := arc.target)).nodup_iff.mpr (List.nodup_cons.mpr ⟨unseen,fits.1⟩),?_⟩
    intro i
    by_cases here : i = arc.target
    · subst i
      rw [readHere,newReady]
      simp
    · rw [readElse i here,fits.2]
      simp [List.mem_append,here]
  · have actual : (net.notify s arc).todo = s.todo := by
      change (if novel then _ else _) = _
      exact if_neg add
    change (s.done ++ (net.notify s arc).todo).Nodup ∧
      ∀ i, (net.notify s arc).ready net i = true ↔ i ∈ s.done ++ (net.notify s arc).todo
    rw [actual]
    refine ⟨fits.1,?_⟩
    intro i
    by_cases here : i = arc.target
    · subst i
      rw [readHere,← fits.2]
      constructor
      · intro yes
        by_cases old : (s.marked.get arc.target).both = true
        · exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp yes).1,old⟩
        · have off := Bool.eq_false_iff.mpr old
          exact False.elim (add (Bool.and_eq_true_iff.mpr ⟨yes,by rw [off]; rfl⟩))
      · intro yes
        obtain ⟨eligible,old⟩ := Bool.and_eq_true_iff.mp yes
        exact Bool.and_eq_true_iff.mpr ⟨eligible,Flags.set_keeps_both _ _ old⟩
    · rw [readElse i here,fits.2]

private theorem spread_queue (net : Network n) (s : State n) (arcs : List (Notice n)) (fits : QueueFits net s) :
    QueueFits net (net.spread s arcs) := by
  induction arcs generalizing s with
  | nil => exact fits
  | cons a rest prior => exact prior _ (notify_queue net s a fits)

private structure Invariant (net : Network n) (s : State n) : Prop where
  queue : QueueFits net s
  exact : ∀ i side, (s.marked.get i).get side = true ↔ net.Blocked (· ∈ s.done) i side
  forced : ∀ i ∈ s.done ++ s.todo, net.Forced i

private theorem initial_ok (net : Network n) : Invariant net net.initial := by
  have marks (i : Fin n) : net.initial.marked.get i = net.seeds i := Vector.getElem_ofFn i.isLt
  have pending (i : Fin n) : i ∈ net.initial.done ++ net.initial.todo ↔
      (net.eligible i && (net.seeds i).both) = true := by
    simp [Network.initial,mem_finRange]
  constructor
  · refine ⟨(finRange_distinct n).filter _,?_⟩
    intro i
    rw [pending,State.ready,marks]
  · intro i side
    rw [marks]
    simp [Network.Blocked,Network.initial]
  · intro i included full closed
    obtain ⟨eligible,flags⟩ := Bool.and_eq_true_iff.mp ((pending i).mp included)
    obtain ⟨upper,lower⟩ := Bool.and_eq_true_iff.mp flags
    exact closed i eligible (.inl upper) (.inl lower)

private def Network.process (net : Network n) (s : State n) (head : Fin n) (rest : List (Fin n)) : State n :=
  net.spread ⟨s.marked,rest,head :: s.done⟩ (net.outgoing.get head)

private theorem process_ok (net : Network n) (s : State n) (head : Fin n) (rest : List (Fin n))
    (pending : s.todo = head :: rest) (valid : Invariant net s) :
    Invariant net (net.process s head rest) := by
  let next := net.process s head rest
  have shifted : (s.done ++ s.todo).Perm ((head :: s.done) ++ rest) := by
    rw [pending]
    exact List.perm_middle
  have moved : QueueFits net ⟨s.marked,rest,head :: s.done⟩ :=
    ⟨shifted.nodup_iff.mp valid.queue.1,fun i => (valid.queue.2 i).trans shifted.mem_iff⟩
  have queue : QueueFits net next := spread_queue _ _ _ moved
  have finished : next.done = head :: s.done := spread_done _ _ _
  have marks (i : Fin n) (side : Bool) :
      (next.marked.get i).get side = true ↔ net.Blocked (· ∈ next.done) i side := by
    rw [finished]
    change ((net.spread ⟨s.marked,rest,head :: s.done⟩ (net.outgoing.get head)).marked.get i).get side = true ↔ _
    rw [spread_bit]
    change ((s.marked.get i).get side = true ∨ _) ↔ _
    rw [valid.exact]
    unfold Network.Blocked
    constructor
    · rintro ((seed|⟨j,old,notified⟩)|now)
      · exact .inl seed
      · exact .inr ⟨j,List.mem_cons_of_mem _ old,notified⟩
      · exact .inr ⟨head,List.mem_cons_self,now⟩
    · rintro (seed|⟨j,visited,notified⟩)
      · exact .inl (.inl seed)
      · rcases List.mem_cons.mp visited with rfl|old
        · exact .inr notified
        · exact .inl (.inr ⟨j,old,notified⟩)
  refine ⟨queue,marks,?_⟩
  intro i includes full closed
  have chosen (j : Fin n) (was : j ∈ next.done) : full j := by
    have previous : j ∈ s.done ++ s.todo :=
      shifted.mem_iff.mpr (List.mem_append_left _ (finished ▸ was))
    exact valid.forced j previous full closed
  have ready := (queue.2 i).mpr includes
  obtain ⟨eligible,flags⟩ := Bool.and_eq_true_iff.mp ready
  obtain ⟨upper,lower⟩ := Bool.and_eq_true_iff.mp flags
  have lift (side : Bool) (b : net.Blocked (· ∈ next.done) i side) : net.Blocked full i side := by
    rcases b with seed|⟨j,seen,arc⟩
    · exact .inl seed
    · exact .inr ⟨j,chosen j seen,arc⟩
  exact closed i eligible (lift true ((marks i true).mp upper)) (lift false ((marks i false).mp lower))

private def Network.run (net : Network n) : Nat → State n → State n
  | 0, s => s
  | fuel+1,s => match s.todo with
    | [] => s
    | head :: rest => net.run fuel (net.process s head rest)

private theorem process_done (net : Network n) (s : State n) (head : Fin n) (rest : List (Fin n)) :
    (net.process s head rest).done = head :: s.done := spread_done _ _ _

private theorem run_ok (net : Network n) (fuel : Nat) (s : State n) (enough : n ≤ s.done.length+fuel)
    (safe : Invariant net s) :
    Invariant net (net.run fuel s) ∧ (net.run fuel s).todo = [] := by
  induction fuel generalizing s with
  | zero =>
    change Invariant net s ∧ s.todo = []
    have least := nodup_length_of_subset (s.done ++ s.todo) (List.finRange n) safe.queue.1
      (fun i _ => mem_finRange i)
    simp only [List.length_append,List.length_finRange] at least
    exact ⟨safe,List.length_eq_zero_iff.mp (by omega)⟩
  | succ fuel prior =>
    cases next : s.todo with
    | nil => simpa [Network.run,next] using And.intro safe next
    | cons head rest =>
      rw [Network.run,next]
      exact prior _ (by rw [process_done]; simp only [List.length_cons]; omega)
        (process_ok net s head rest next safe)

/-- Each vertex is popped at most once. Its outgoing list is consumed
    at that pop, so the work depends on the stored graph. -/
def Network.solve (net : Network n) : State n :=
  net.run n net.initial

private theorem solve_ok (net : Network n) :
    Invariant net net.solve ∧ net.solve.todo = [] :=
  run_ok net n net.initial (by simp [Network.initial]) (initial_ok net)

theorem Network.done_distinct (net : Network n) : net.solve.done.Nodup := by
  have p := (solve_ok net).1.queue.1
  simpa [(solve_ok net).2] using p

theorem Network.done_bound (net : Network n) : net.solve.done.length ≤ n := by
  simpa only [List.length_finRange] using
    nodup_length_of_subset net.solve.done (List.finRange n) net.done_distinct (fun i _ => mem_finRange i)

theorem Network.marked_exact (net : Network n) (i : Fin n) (side : Bool) :
    (net.solve.marked.get i).get side = true ↔ net.Blocked (· ∈ net.solve.done) i side :=
  (solve_ok net).1.exact i side

theorem Network.ready_exact (net : Network n) (i : Fin n) :
    net.solve.ready net i = true ↔ i ∈ net.solve.done := by
  simpa [(solve_ok net).2] using (solve_ok net).1.queue.2 i

theorem Network.done_exact (net : Network n) (i : Fin n) :
    i ∈ net.solve.done ↔ net.Forced i := by
  have ok := solve_ok net
  constructor
  · intro found
    exact ok.1.forced i (List.mem_append_left _ found)
  · intro forced
    apply forced
    intro j eligible up low
    exact (net.ready_exact j).mp (Bool.and_eq_true_iff.mpr ⟨eligible,
      Bool.and_eq_true_iff.mpr ⟨(net.marked_exact j true).mpr up,(net.marked_exact j false).mpr low⟩⟩)

private def insert (lists : Vector (List α) n) (entry : Fin n × α) : Vector (List α) n :=
  lists.set entry.1.val (entry.2 :: lists.get entry.1) entry.1.isLt

/-- Store input events under their source addresses, without deduplicating
    coincident edges. Each insertion takes one array update. -/
def bucket (events : List (Fin n × α)) : Vector (List α) n :=
  events.foldl insert (Vector.replicate n [])

private theorem mem_insert (lists : Vector (List α) n) (entry : Fin n × α) (i : Fin n) (a : α) :
    a ∈ (insert lists entry).get i ↔ a ∈ lists.get i ∨ (i,a) = entry := by
  rcases entry with ⟨owner,value⟩
  by_cases same : i = owner
  · subst i
    have found : (insert lists (owner,value)).get owner = value :: lists.get owner :=
      Vector.getElem_set_self owner.isLt
    rw [found,List.mem_cons]
    simp only [Prod.mk.injEq,true_and]
    exact or_comm
  · have found : (insert lists (owner,value)).get i = lists.get i :=
      Vector.getElem_set_ne owner.isLt i.isLt (fun eq => same (Fin.ext eq.symm))
    rw [found]
    simp [same]

theorem mem_bucket (events : List (Fin n × α)) (i : Fin n) (a : α) :
    a ∈ (bucket events).get i ↔ (i,a) ∈ events := by
  have read (items : List (Fin n × α)) (start : Vector (List α) n) :
      a ∈ (items.foldl insert start).get i ↔ a ∈ start.get i ∨ (i,a) ∈ items := by
    induction items generalizing start with
    | nil => simp
    | cons head rest prior =>
      rw [List.foldl_cons,prior,mem_insert,List.mem_cons]
      exact or_assoc
  unfold bucket
  rw [read]
  have blank : (Vector.replicate n ([] : List α)).get i = [] := Vector.getElem_replicate i.isLt
  rw [blank]
  simp

end CVLab.FiniteBlocking

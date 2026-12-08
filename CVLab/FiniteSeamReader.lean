import CVLab.OrderedCycles

namespace CVLab.FiniteSeamReader

/-- An arc carries one bit computed at its start from the two incident labels.
At its end, a channel may be inactive or return a Boolean observation. -/
structure Reader (labels channels : Nat) where
  emit : Fin labels → Fin labels → Bool
  observe : Fin labels → Fin labels → Bool → Fin channels → Option Bool

namespace Reader

private theorem finRange_member (a : Fin n) : a ∈ List.finRange n :=
  List.mem_iff_getElem.mpr ⟨a.val,by simp,by simp⟩

private theorem get_idxOf {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (x : α)
    (found : x ∈ xs) : xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => simp at found
  | cons first rest ih =>
    by_cases same : first = x
    · subst first
      simp
    · have inside := (List.mem_cons.mp found).resolve_left (Ne.symm same)
      simpa only [List.idxOf_cons,beq_eq_false_iff_ne.mpr same,Bool.false_eq_true,if_false,
        List.getElem?_cons_succ] using ih inside

/-- The baseline always has a predecessor in the unrestricted label alphabet. -/
def baseline (r : Reader n k) (a : Fin n) : Bool := r.emit a a

def reachableAlternative (r : Reader n k) (a : Fin n) : Bool :=
  (List.finRange n).any fun previous => r.emit previous a != r.baseline a

def distinguishable (r : Reader n k) (a : Fin n) : Bool :=
  (List.finRange n).any fun out => (List.finRange k).any fun channel =>
    r.observe a out false channel != r.observe a out true channel

/-- An extra state is needed only for a realizable, observable alternative. -/
def splits (r : Reader n k) (a : Fin n) : Bool := r.reachableAlternative a && r.distinguishable a

def descriptors (r : Reader n k) : List (Fin n × Bool) :=
  (List.finRange n).map (fun a => (a,false)) ++ ((List.finRange n).filter r.splits).map (fun a => (a,true))

theorem descriptors_length (r : Reader n k) :
    r.descriptors.length = n + ((List.finRange n).filter r.splits).length := by
  simp [descriptors]

theorem descriptors_bound (r : Reader n k) : r.descriptors.length ≤ 2*n := by
  have extra := List.length_filter_le r.splits (List.finRange n)
  rw [List.length_finRange] at extra
  rw [descriptors_length]
  omega

def description (r : Reader n k) (previous incoming : Fin n) : Fin n × Bool :=
  (incoming,r.splits incoming && r.emit previous incoming != r.baseline incoming)

private theorem description_mem (r : Reader n k) (prev inc : Fin n) : r.description prev inc ∈ r.descriptors := by
  unfold description descriptors
  cases keep : r.splits inc && r.emit prev inc != r.baseline inc
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨inc,finRange_member inc,rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr
      ⟨inc,List.mem_filter.mpr ⟨finRange_member inc,(Bool.and_eq_true_iff.mp keep).1⟩,rfl⟩))

def rank (r : Reader n k) (previous incoming : Fin n) : Fin r.descriptors.length :=
  ⟨r.descriptors.idxOf (r.description previous incoming),List.idxOf_lt_length (r.description_mem ..)⟩

def descriptor (r : Reader n k) (state : Fin r.descriptors.length) : Fin n × Bool :=
  r.descriptors[state.val]

theorem descriptor_rank (r : Reader n k) (prev inc : Fin n) :
    r.descriptor (r.rank prev inc) = r.description prev inc := by
  have found := get_idxOf r.descriptors (r.description prev inc) (r.description_mem prev inc)
  change r.descriptors[(r.rank prev inc).val]? = some (r.description prev inc) at found
  rw [List.getElem?_eq_getElem (r.rank prev inc).isLt] at found
  exact Option.some.inj found

theorem descriptor_realized (r : Reader n k) (s : Fin r.descriptors.length) :
    ∃ prev inc, r.description prev inc = r.descriptor s := by
  have included : r.descriptor s ∈ r.descriptors := List.getElem_mem s.isLt
  rcases List.mem_append.mp included with base | other
  · obtain ⟨inc,_,same⟩ := List.mem_map.mp base
    exact ⟨inc,inc,by simpa [description,baseline] using same⟩
  · obtain ⟨inc,listed,same⟩ := List.mem_map.mp other
    have split := (List.mem_filter.mp listed).2
    have reachable := (Bool.and_eq_true_iff.mp split).1
    obtain ⟨prev,_,different⟩ := List.any_eq_true.mp reachable
    exact ⟨prev,inc,by simpa [description,split,different] using same⟩

private theorem descriptors_distinct (r : Reader n k) : r.descriptors.Nodup := by
  have distinct : (List.finRange n).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj before eq
    simp only [List.getElem_finRange] at eq
    exact Nat.ne_of_lt before (congrArg Fin.val eq)
  have marked (xs : List (Fin n)) (unique : xs.Nodup) (b : Bool) :
      (xs.map (fun a => (a,b))).Nodup :=
    List.pairwise_map.mpr (unique.imp fun ne eq => ne (congrArg Prod.fst eq))
  apply List.pairwise_append.mpr
  refine ⟨marked _ distinct false,marked _ (List.filter_sublist.nodup distinct) true,?_⟩
  intro a ha b hb
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
  exact fun same => Bool.noConfusion (congrArg Prod.snd same)

private theorem descriptor_injective (r : Reader n k) (a b : Fin r.descriptors.length)
    (same : r.descriptor a = r.descriptor b) : a = b := by
  apply Fin.ext
  have distinct := List.pairwise_iff_getElem.mp r.descriptors_distinct
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun h => distinct _ _ b.isLt a.isLt h same.symm))
    (Nat.le_of_not_gt (fun h => distinct _ _ a.isLt b.isLt h same))

theorem rank_surjective (r : Reader n k) (s : Fin r.descriptors.length) :
    ∃ previous incoming, r.rank previous incoming = s := by
  obtain ⟨previous,incoming,realized⟩ := r.descriptor_realized s
  exact ⟨previous,incoming,r.descriptor_injective _ _ ((r.descriptor_rank _ _).trans realized)⟩

def tag (r : Reader n k) (s : Fin r.descriptors.length) : Fin n := (r.descriptor s).1

def bit (r : Reader n k) (s : Fin r.descriptors.length) : Bool :=
  if (r.descriptor s).2 then !r.baseline (r.tag s) else r.baseline (r.tag s)

def read (r : Reader n k) (s : Fin r.descriptors.length) (out : Fin n) (channel : Fin k) : Option Bool :=
  r.observe (r.tag s) out (r.bit s) channel

theorem tag_rank (r : Reader n k) (prev inc : Fin n) : r.tag (r.rank prev inc) = inc := by
  simp [tag,descriptor_rank,description]

private theorem observe_without_split (r : Reader n k) (prev inc out : Fin n) (channel : Fin k)
    (joined : r.splits inc = false) :
    r.observe inc out (r.baseline inc) channel = r.observe inc out (r.emit prev inc) channel := by
  by_cases same : r.emit prev inc = r.baseline inc
  · rw [same]
  have reachable : r.reachableAlternative inc = true := List.any_eq_true.mpr
    ⟨prev,finRange_member prev,bne_iff_ne.mpr same⟩
  have quiet : r.distinguishable inc = false := by simpa [splits,reachable] using joined
  have each := List.any_eq_false.mp quiet out (finRange_member out)
  have none : ((List.finRange k).any fun c => r.observe inc out false c != r.observe inc out true c) = false :=
    Bool.eq_false_iff.mpr each
  have identical : r.observe inc out false channel = r.observe inc out true channel := by
    have absent := List.any_eq_false.mp none channel (finRange_member channel)
    exact Classical.byContradiction (fun ne => absent (bne_iff_ne.mpr ne))
  cases left : r.baseline inc <;> cases right : r.emit prev inc <;> simp_all

theorem read_rank (r : Reader n k) (prev inc out : Fin n) (channel : Fin k) :
    r.read (r.rank prev inc) out channel = r.observe inc out (r.emit prev inc) channel := by
  simp only [read,bit,tag_rank,descriptor_rank,description]
  cases split : r.splits inc
  · simp [split,observe_without_split r prev inc out channel split]
  · simp only [split,Bool.true_and]
    cases base : r.baseline inc <;> cases produced : r.emit prev inc <;> simp [base,produced]

/-- Keeping label identity fixed, two incoming histories have one code
exactly when no channel on any continuation distinguishes them. -/
theorem rank_eq_iff (r : Reader n k) (prev₁ prev₂ inc : Fin n) :
    r.rank prev₁ inc = r.rank prev₂ inc ↔
      ∀ out channel, r.observe inc out (r.emit prev₁ inc) channel = r.observe inc out (r.emit prev₂ inc) channel := by
  constructor
  · intro same out channel
    rw [← r.read_rank prev₁,← r.read_rank prev₂,same]
  · intro all
    apply Fin.ext
    change r.descriptors.idxOf (r.description prev₁ inc) = r.descriptors.idxOf (r.description prev₂ inc)
    by_cases pulse : r.emit prev₁ inc = r.emit prev₂ inc
    · rw [description,description,pulse]
    cases split : r.splits inc
    · simp [description,split]
    · have different := (Bool.and_eq_true_iff.mp split).2
      obtain ⟨out,_,context⟩ := List.any_eq_true.mp different
      obtain ⟨channel,_,separate⟩ := List.any_eq_true.mp context
      have identical := all out channel
      exfalso
      cases a : r.emit prev₁ inc <;> cases b : r.emit prev₂ inc <;> simp_all

/-- Any deterministic code for all incoming labels and their continuations
must distinguish every generated state. The decoder can be arbitrary. -/
theorem code_lower_bound (r : Reader n k) {Code : Type} (encode : Fin n → Fin n → Code)
    (labelOut : Code → Fin n) (readOut : Code → Fin n → Fin k → Option Bool)
    (labels : ∀ prev inc, labelOut (encode prev inc) = inc)
    (reads : ∀ prev inc out chan, readOut (encode prev inc) out chan = r.observe inc out (r.emit prev inc) chan) :
    ∃ embedding : Fin r.descriptors.length → Code, ∀ a b, embedding a = embedding b → a = b := by
  classical
  let prev (s : Fin r.descriptors.length) := Classical.choose (r.rank_surjective s)
  let inc (s : Fin r.descriptors.length) := Classical.choose (Classical.choose_spec (r.rank_surjective s))
  have selected (s : Fin r.descriptors.length) : r.rank (prev s) (inc s) = s :=
    Classical.choose_spec (Classical.choose_spec (r.rank_surjective s))
  refine ⟨fun s => encode (prev s) (inc s),?_⟩
  intro a b same
  have sameLabel : inc a = inc b := (labels _ _).symm.trans ((congrArg labelOut same).trans (labels _ _))
  rw [← selected a,← selected b,← sameLabel]
  apply (r.rank_eq_iff _ _ _).mpr
  intro out chan
  have named := reads (prev b) (inc b) out chan
  have other := (reads (prev a) (inc a) out chan).symm.trans
    ((congrArg (fun code => readOut code out chan) same).trans named)
  rwa [← sameLabel] at other

/-- A dense table shares the generated state catalogue across all spatial sites. -/
structure Table (n k states : Nat) where
  labels : Vector (Fin n) states
  reads : Vector (Vector (Vector (Option Bool) k) n) states
  next : Vector (Vector (Fin states) n) states

def table (r : Reader n k) : Table n k r.descriptors.length :=
  let catalog := r.descriptors
  let features := Vector.ofFn fun a => (r.baseline a,r.splits a)
  let sources := Vector.ofFn fun s : Fin catalog.length =>
    let (a,alternative) := catalog[s.val]
    let base := features[a.val].1
    (a,if alternative then !base else base)
  let destination (previous incoming : Fin n) : Fin catalog.length :=
    let f := features[incoming.val]
    let d := (incoming,f.2 && r.emit previous incoming != f.1)
    ⟨catalog.idxOf d,List.idxOf_lt_length (by
      simpa only [catalog,d,f,features,Vector.getElem_ofFn,description] using r.description_mem previous incoming)⟩
  let nextByLabel := Vector.ofFn fun a => Vector.ofFn (destination a)
  ⟨sources.map Prod.fst,
    sources.map (fun (a,pulse) => Vector.ofFn fun out => Vector.ofFn (r.observe a out pulse)),
    sources.map (fun (a,_) => nextByLabel[a.val])⟩

theorem table_label (r : Reader n k) (state : Fin r.descriptors.length) :
    r.table.labels[state.val] = r.tag state := by
  simp only [table,Vector.getElem_map,Vector.getElem_ofFn,tag,descriptor]
  rfl

theorem table_read (r : Reader n k) (state : Fin r.descriptors.length) (out : Fin n) (channel : Fin k) :
    r.table.reads[state.val][out.val][channel.val] = r.read state out channel := by
  simp only [table,Vector.getElem_map,Vector.getElem_ofFn,read,bit,tag,descriptor]
  rfl

theorem table_next (r : Reader n k) (state : Fin r.descriptors.length) (out : Fin n) :
    r.table.next[state.val][out.val] = r.rank (r.tag state) out := by
  simp only [table,Vector.getElem_map,Vector.getElem_ofFn,rank,tag,descriptor,description]
  rfl

theorem table_reads_exact (r : Reader n k) (previous incoming outgoing : Fin n) (channel : Fin k) :
    r.table.reads[(r.rank previous incoming).val][outgoing.val][channel.val] =
      r.observe incoming outgoing (r.emit previous incoming) channel := by
  rw [table_read,r.read_rank]

theorem table_next_exact (r : Reader n k) (previous incoming outgoing : Fin n) :
    r.table.next[(r.rank previous incoming).val][outgoing.val] = r.rank incoming outgoing := by
  rw [table_next,r.tag_rank]

/-- Read a finite continuation with the same shared table at each step. -/
def Table.replay (t : Table n k size) (state : Fin size) : List (Fin n) → List (Vector (Option Bool) k)
  | [] => []
  | out::tail => t.reads[state.val][out.val] :: t.replay t.next[state.val][out.val] tail

def observeFuture (r : Reader n k) (previous incoming : Fin n) : List (Fin n) → List (Vector (Option Bool) k)
  | [] => []
  | out::tail =>
    Vector.ofFn (r.observe incoming out (r.emit previous incoming)) :: r.observeFuture incoming out tail

theorem replay_exact (r : Reader n k) (previous incoming : Fin n) (future : List (Fin n)) :
    r.table.replay (r.rank previous incoming) future = r.observeFuture previous incoming future := by
  induction future generalizing previous incoming with
  | nil => rfl
  | cons out rest ih =>
    rw [Table.replay,observeFuture,table_next_exact,ih,List.cons.injEq]
    refine ⟨?_,rfl⟩
    apply Vector.ext
    intro i bound
    rw [Vector.getElem_ofFn]
    exact r.table_reads_exact previous incoming out ⟨i,bound⟩

theorem rank_future_iff (r : Reader n k) (prev₁ prev₂ inc : Fin n) :
    r.rank prev₁ inc = r.rank prev₂ inc ↔
      ∀ future, r.observeFuture prev₁ inc future = r.observeFuture prev₂ inc future := by
  constructor
  · intro same future
    rw [← r.replay_exact prev₁,← r.replay_exact prev₂,same]
  · intro all
    apply (r.rank_eq_iff _ _ _).mpr
    intro out channel
    have only := all [out]
    simp only [observeFuture,List.cons.injEq,and_true] at only
    have read := congrArg (fun v : Vector (Option Bool) k => v[channel.val]) only
    simpa only [Vector.getElem_ofFn] using read

end Reader

end CVLab.FiniteSeamReader

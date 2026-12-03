import CVLab.HighLifeSeparatorProjection

namespace CVLab.HighLifeRowBlocks.Clause

private abbrev Matrix (n : Nat) := Vector (Vector Bool n) n

private def Matrix.entry (m : Matrix n) (i j : Fin n) : Bool := (m.get i).get j

private def Matrix.put (m : Matrix n) (i j : Fin n) : Matrix n :=
  m.set i ((m.get i).set j true)

private theorem Matrix.entry_put (m : Matrix n) (i j u v : Fin n) :
    (m.put i j).entry u v = true ↔ (i = u ∧ j = v) ∨ m.entry u v = true := by
  by_cases row : i = u
  · subst u
    by_cases col : j = v
    · subst v
      simp [Matrix.put,Matrix.entry,Vector.get]
    · have val : j.val ≠ v.val := fun e => col (Fin.ext e)
      simp [Matrix.put,Matrix.entry,Vector.get,val,col]
  · have val : i.val ≠ u.val := fun e => row (Fin.ext e)
    simp [Matrix.put,Matrix.entry,Vector.get,val,row]

private def insertArrow (m : Matrix n) : Clause (Fin n) → Matrix n
  | .arrow i j => m.put i j
  | _ => m

private theorem arrows_fold (clauses : List (Clause (Fin n))) (m : Matrix n) (i j : Fin n) :
    (clauses.foldl insertArrow m).entry i j = true ↔
      m.entry i j = true ∨ .arrow i j ∈ clauses := by
  induction clauses generalizing m with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons,ih,List.mem_cons]
    cases c with
    | reject => simp [insertArrow]
    | pin => simp [insertArrow]
    | arrow u v =>
      simp only [insertArrow,Matrix.entry_put,Clause.arrow.injEq]
      constructor
      · rintro ((⟨rfl,rfl⟩ | old) | rest)
        · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
        · exact Or.inl old
        · exact Or.inr (Or.inr rest)
      · rintro (old | ⟨rfl,rfl⟩ | rest)
        · exact Or.inl (Or.inr old)
        · exact Or.inl (Or.inl ⟨rfl,rfl⟩)
        · exact Or.inr rest

private def adjacency (clauses : List (Clause (Fin n))) : Matrix n :=
  clauses.foldl insertArrow (Vector.ofFn fun i => Vector.ofFn fun j => i == j)

private theorem adjacency_entry (clauses : List (Clause (Fin n))) (i j : Fin n) :
    (adjacency clauses).entry i j = true ↔ i = j ∨ .arrow i j ∈ clauses := by
  rw [adjacency,arrows_fold]
  simp [Matrix.entry,Vector.get]

private def Matrix.pivot (m : Matrix n) (v : Fin n) : Matrix n :=
  Vector.ofFn fun i => Vector.ofFn fun j => m.entry i j || (m.entry i v && m.entry v j)

private theorem Matrix.pivot_entry (m : Matrix n) (v i j : Fin n) :
    (m.pivot v).entry i j = true ↔ m.entry i j = true ∨ (m.entry i v = true ∧ m.entry v j = true) := by
  simp [Matrix.pivot,Matrix.entry,Vector.get]

private def Matrix.ClosedAt (m : Matrix n) (v : Fin n) : Prop :=
  ∀ i j, m.entry i v = true → m.entry v j = true → m.entry i j = true

private theorem Matrix.pivot_closed (m : Matrix n) (v : Fin n) :
    (m.pivot v).ClosedAt v := by
  intro i j first second
  apply (m.pivot_entry v i j).mpr
  have fromV := (m.pivot_entry v v j).mp second
  have toV := (m.pivot_entry v i v).mp first
  exact Or.inr ⟨toV.elim id And.left,fromV.elim id And.right⟩

private theorem Matrix.pivot_keep (m : Matrix n) (v w : Fin n) (closed : m.ClosedAt w) :
    (m.pivot v).ClosedAt w := by
  intro i j first second
  apply (m.pivot_entry v i j).mpr
  rcases (m.pivot_entry v i w).mp first with iw | ⟨iv,vw⟩ <;>
    rcases (m.pivot_entry v w j).mp second with wj | ⟨wv,vj⟩
  · exact Or.inl (closed i j iw wj)
  · exact Or.inr ⟨closed i v iw wv,vj⟩
  · exact Or.inr ⟨iv,closed v j vw wj⟩
  · exact Or.inr ⟨iv,vj⟩

private theorem Matrix.fold_closed (m : Matrix n) (pivots : List (Fin n)) (v : Fin n)
    (closed : m.ClosedAt v ∨ v ∈ pivots) : (pivots.foldl Matrix.pivot m).ClosedAt v := by
  induction pivots generalizing m with
  | nil => simpa using closed
  | cons p rest ih =>
    apply ih
    rcases closed with prior | scheduled
    · exact Or.inl (m.pivot_keep p v prior)
    · rcases List.mem_cons.mp scheduled with rfl | later
      · exact Or.inl (m.pivot_closed v)
      · exact Or.inr later

private theorem Matrix.fold_contains (m : Matrix n) (pivots : List (Fin n)) (i j : Fin n)
    (prior : m.entry i j = true) : (pivots.foldl Matrix.pivot m).entry i j = true := by
  induction pivots generalizing m with
  | nil => exact prior
  | cons p rest ih => exact ih _ ((m.pivot_entry p i j).mpr (Or.inl prior))

theorem Between.trans {clauses : List (Clause Name)} {i j k : Name}
    (ij : Between clauses i j) (jk : Between clauses j k) : Between clauses i k := by
  induction jk with
  | refl => exact ij
  | step _ edge prior => exact .step prior edge

private theorem Matrix.fold_sound (m : Matrix n) (pivots : List (Fin n)) (clauses : List (Clause (Fin n)))
    (sound : ∀ i j, m.entry i j = true → Between clauses i j) :
    ∀ i j, (pivots.foldl Matrix.pivot m).entry i j = true → Between clauses i j := by
  induction pivots generalizing m with
  | nil => exact sound
  | cons p rest ih =>
    apply ih
    intro i j connected
    rcases (m.pivot_entry p i j).mp connected with prior | ⟨ip,pj⟩
    · exact sound _ _ prior
    · exact (sound _ _ ip).trans (sound _ _ pj)

private def closure (clauses : List (Clause (Fin n))) : Matrix n :=
  (List.finRange n).foldl Matrix.pivot (adjacency clauses)

private theorem closure_exact (clauses : List (Clause (Fin n))) (i j : Fin n) :
    (closure clauses).entry i j = true ↔ Between clauses i j := by
  constructor
  · apply Matrix.fold_sound
    intro u v connected
    rcases (adjacency_entry clauses u v).mp connected with rfl | edge
    · exact .refl
    · exact .step .refl edge
  · intro path
    have includes (u v : Fin n) (edge : u = v ∨ .arrow u v ∈ clauses) :
        (closure clauses).entry u v = true :=
      Matrix.fold_contains _ _ u v ((adjacency_entry clauses u v).mpr edge)
    induction path with
    | refl => exact includes i i (Or.inl rfl)
    | @step u v prior edge ih =>
      exact Matrix.fold_closed _ _ u (Or.inr (mem_finRange u)) i v ih (includes u v (Or.inr edge))

private def pinNames (bit : Bool) (clauses : List (Clause Name)) : List Name :=
  clauses.filterMap fun c =>
    match c with
    | .pin key b => if b = bit then some key else none
    | _ => none

private theorem mem_pinNames (bit : Bool) (clauses : List (Clause Name)) (key : Name) :
    key ∈ pinNames bit clauses ↔ .pin key bit ∈ clauses := by
  rw [pinNames,List.mem_filterMap]
  constructor
  · rintro ⟨c,member,hit⟩
    cases c with
    | reject => contradiction
    | arrow => contradiction
    | pin k b =>
      by_cases h : b = bit
      · subst b
        simp at hit
        rwa [hit] at member
      · simp [h] at hit
  · intro member
    exact ⟨_,member,by simp⟩

/-- Boolean interface summary over a fixed positional boundary. Lists of
    assignments need not be constructed when these tables are compiled. -/
structure Summary (k : Nat) where
  conflict : Bool
  positive : Vector Bool k
  negative : Vector Bool k
  paths : Matrix k

@[nospecialize] private def copyEdges (paths : Matrix n) (expose : Fin k → Fin n) : Matrix k :=
  Vector.ofFn fun i => Vector.ofFn fun j => paths.entry (expose i) (expose j)

private def hasReject (clauses : List (Clause Name)) : Bool :=
  clauses.any (fun c => match c with | .reject => true | _ => false)

private theorem hasReject_exact (clauses : List (Clause Name)) : hasReject clauses = true ↔ .reject ∈ clauses := by
  rw [hasReject,List.any_eq_true]
  constructor
  · rintro ⟨c,member,check⟩
    cases c with
    | reject => exact member
    | pin => contradiction
    | arrow => contradiction
  · exact fun member => ⟨_,member,rfl⟩

@[nospecialize] def summarize (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n) : Summary k :=
  let paths := closure clauses
  let on := pinNames true clauses
  let off := pinNames false clauses
  ⟨hasReject clauses || on.any (fun a => off.any (paths.entry a)),
   Vector.ofFn fun i => on.any fun a => paths.entry a (expose i),
   Vector.ofFn fun i => off.any (paths.entry (expose i)),
   copyEdges paths expose⟩

namespace Summary

def portClauses (s : Summary k) (i : Fin k) : List (Clause (Fin k)) :=
  (if s.positive.get i then [.pin i true] else []) ++
  (if s.negative.get i then [.pin i false] else []) ++
  ((List.finRange k).filterMap fun j => if s.paths.entry i j then some (.arrow i j) else none)

def asClauses (s : Summary k) : List (Clause (Fin k)) :=
  if s.conflict then [.reject] else (List.finRange k).flatMap s.portClauses

def Accepts (s : Summary k) (v : Fin k → Bool) : Prop :=
  s.conflict = false ∧
    (∀ i, s.positive.get i = true → v i = true) ∧
    (∀ i, s.negative.get i = true → v i = false) ∧
    (∀ i j, s.paths.entry i j = true → v i = true → v j = true)

private theorem filterMap_all {f : α → Option β} {test : β → Bool} {rows : List α} :
    (rows.filterMap f).all test = true ↔ ∀ x ∈ rows, ∀ y, f x = some y → test y = true := by
  simp only [List.all_eq_true,List.mem_filterMap]
  exact ⟨fun good x mem y eq => good y ⟨x,mem,eq⟩,fun good y ⟨x,mem,eq⟩ => good x mem y eq⟩

private theorem portClauses_exact (s : Summary k) (i : Fin k) (v : Fin k → Bool) :
    (s.portClauses i).all (eval v) = true ↔
      (s.positive.get i = true → v i = true) ∧
      (s.negative.get i = true → v i = false) ∧
      ∀ j, s.paths.entry i j = true → v i = true → v j = true := by
  have tested (bit : Bool) (active : Bool) :
      ((if active then [Clause.pin i bit] else []).all (eval v)) = true ↔
      (active = true → v i = bit) := by cases active <;> simp [eval]
  have links : ((List.finRange k).filterMap
      (fun j => if s.paths.entry i j then some (Clause.arrow i j) else none)).all (eval v) = true ↔
      ∀ j, s.paths.entry i j = true → v i = true → v j = true := by
    rw [filterMap_all]
    constructor
    · intro good j found
      have checked := good j (mem_finRange j) (.arrow i j) (by simp [found])
      cases h : v i <;> simp_all [eval]
    · intro good j _ c eq
      by_cases active : s.paths.entry i j = true
      · have exactClause : .arrow i j = c := by simpa [active] using eq
        subst c
        by_cases h : v i = true
        · simp [eval,h,good j active h]
        · simp [eval,Bool.eq_false_iff.mpr h]
      · simp [active] at eq
  simp only [portClauses,List.all_append,Bool.and_eq_true_iff,tested,links,and_assoc]

theorem asClauses_exact (s : Summary k) (v : Fin k → Bool) :
    s.asClauses.all (eval v) = true ↔ s.Accepts v := by
  cases h : s.conflict with
  | true => simp [asClauses,Accepts,eval,h]
  | false =>
    have form : s.asClauses = (List.finRange k).flatMap s.portClauses := by simp [asClauses,h]
    simp only [form,Accepts,h,true_and,List.all_eq_true,List.mem_flatMap]
    constructor
    · intro valid
      have atPort (i : Fin k) := (portClauses_exact s i v).mp
        (List.all_eq_true.mpr fun c mem => valid c ⟨i,mem_finRange i,mem⟩)
      exact ⟨fun i => (atPort i).1,fun i => (atPort i).2.1,fun i => (atPort i).2.2⟩
    · rintro ⟨positive,negative,paths⟩ c ⟨i,_,selected⟩
      exact List.all_eq_true.mp ((portClauses_exact s i v).mpr ⟨positive i,negative i,paths i⟩) c selected

/-- Whether the interface records an implication path between two slots. -/
def reaches (s : Summary k) (i j : Fin k) : Bool := s.paths.entry i j

theorem Accepts.follow {s : Summary k} {v : Fin k → Bool} (fit : s.Accepts v)
    {i j : Fin k} (path : s.reaches i j = true) (on : v i = true) : v j = true :=
  fit.2.2.2 i j path on

end Summary

theorem summarize_positive (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n) (i : Fin k) :
    (summarize clauses expose).positive.get i = true ↔
      ∃ a, .pin a true ∈ clauses ∧ Between clauses a (expose i) := by
  simp [summarize,Vector.get,List.any_eq_true,mem_pinNames,closure_exact]

theorem summarize_negative (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n) (i : Fin k) :
    (summarize clauses expose).negative.get i = true ↔
      ∃ b, .pin b false ∈ clauses ∧ Between clauses (expose i) b := by
  simp [summarize,Vector.get,List.any_eq_true,mem_pinNames,closure_exact]

theorem summarize_reaches (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n) (i j : Fin k) :
    (summarize clauses expose).reaches i j = true ↔ Between clauses (expose i) (expose j) := by
  have eq : (summarize clauses expose).reaches i j = (closure clauses).entry (expose i) (expose j) := by
    simp [Summary.reaches,summarize,copyEdges,Matrix.entry,Vector.get]
  rw [eq,closure_exact]

theorem summarize_exact (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n) (v : Fin k → Bool) :
    (summarize clauses expose).Accepts v ↔ BoundaryCondition clauses expose v := by
  have inconsistent : (summarize clauses expose).conflict = false ↔
      .reject ∉ clauses ∧
        (∀ a b, .pin a true ∈ clauses → .pin b false ∈ clauses → ¬ Between clauses a b) := by
    change (hasReject clauses || (pinNames true clauses).any
      (fun a => (pinNames false clauses).any ((closure clauses).entry a))) = false ↔ _
    rw [Bool.or_eq_false_iff]
    constructor
    · rintro ⟨no,paths⟩
      refine ⟨fun listed => (Bool.eq_false_iff.mp no) ((hasReject_exact clauses).mpr listed),?_⟩
      intro a b on off path
      apply Bool.eq_false_iff.mp paths
      exact List.any_eq_true.mpr ⟨a,(mem_pinNames true clauses a).mpr on,
        List.any_eq_true.mpr ⟨b,(mem_pinNames false clauses b).mpr off,(closure_exact clauses a b).mpr path⟩⟩
    · rintro ⟨no,impossible⟩
      refine ⟨Bool.eq_false_iff.mpr (fun yes => no ((hasReject_exact clauses).mp yes)),Bool.eq_false_iff.mpr ?_⟩
      intro yes
      obtain ⟨a,on,more⟩ := List.any_eq_true.mp yes
      obtain ⟨b,off,path⟩ := List.any_eq_true.mp more
      exact impossible a b ((mem_pinNames true clauses a).mp on) ((mem_pinNames false clauses b).mp off)
        ((closure_exact clauses a b).mp path)
  have edges (i j : Fin k) : (summarize clauses expose).paths.entry i j = true ↔
      Between clauses (expose i) (expose j) := summarize_reaches clauses expose i j
  simp only [Summary.Accepts,inconsistent,summarize_positive,summarize_negative,edges]
  constructor
  · rintro ⟨⟨no,consistent⟩,on,off,links⟩
    exact ⟨no,consistent,fun i a pin reach => on i ⟨a,pin,reach⟩,
      fun i a pin reach => off i ⟨a,pin,reach⟩,links⟩
  · intro condition
    exact ⟨⟨condition.noReject,condition.noInternalConflict⟩,
      fun i ⟨a,chosen,path⟩ => condition.positive i a chosen path,
      fun i ⟨a,chosen,path⟩ => condition.negative i a chosen path,condition.implication⟩

theorem summarize_models (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n) (v : Fin k → Bool) :
    (summarize clauses expose).Accepts v ↔
      ∃ full : Fin n → Bool, clauses.all (eval full) = true ∧ ∀ i, full (expose i) = v i :=
  (summarize_exact clauses expose v).trans (boundaryCondition_exact clauses expose v)

@[nospecialize] def Summary.check (s : Summary k) (value : Fin k → Bool) : Bool :=
  !s.conflict && (List.finRange k).all fun i =>
    (!s.positive.get i || value i) && (!s.negative.get i || !value i) &&
      (!value i || (List.finRange k).all fun j => !s.paths.entry i j || value j)

theorem Summary.check_exact (s : Summary k) (value : Fin k → Bool) :
    s.check value = true ↔ s.Accepts value := by
  have literal (p q : Bool) : (!p || q) = true ↔ (p = true → q = true) := by
    cases p <;> cases q <;> decide
  simp only [check,Accepts,Bool.and_eq_true_iff,literal,Bool.not_eq_true',List.all_eq_true,
    mem_finRange,true_implies]
  constructor
  · rintro ⟨no,each⟩
    exact ⟨no,fun i => (each i).1.1,fun i => (each i).1.2,
      fun i j link on => (each i).2 on j link⟩
  · rintro ⟨no,pos,neg,links⟩
    exact ⟨no,fun i => ⟨⟨pos i,neg i⟩,fun on j link => links i j link on⟩⟩

/-- A newly pinned boundary slot shares the path matrix. Its consequences
    can be propagated later when the summary passes through a join. -/
def Summary.addPin (s : Summary k) (i : Fin k) (bit : Bool) : Summary k :=
  if bit then {s with positive := s.positive.set i true}
  else {s with negative := s.negative.set i true}

private theorem vector_set_gate (flags : Vector Bool k) (i : Fin k) (v : Fin k → Bool) (b : Bool) :
    (∀ j, (flags.set i true).get j = true → v j = b) ↔
      (∀ j, flags.get j = true → v j = b) ∧ v i = b := by
  have marked (j : Fin k) : (flags.set i true).get j = true ↔ i = j ∨ flags.get j = true := by
    by_cases h : i = j
    · subst j
      simp [Vector.get]
    · have distinct : i.val ≠ j.val := fun equal => h (Fin.ext equal)
      simp [Vector.get,h,distinct]
  simp only [marked]
  constructor
  · intro all
    exact ⟨fun j found => all j (Or.inr found),all i (Or.inl rfl)⟩
  · rintro ⟨all,reading⟩ j (rfl | found)
    · exact reading
    · exact all j found

theorem Summary.addPin_exact (s : Summary k) (i : Fin k) (bit : Bool) (v : Fin k → Bool) :
    (s.addPin i bit).Accepts v ↔ s.Accepts v ∧ v i = bit := by
  cases bit <;> simp [addPin,Accepts,vector_set_gate,and_assoc,and_left_comm,and_comm]

/-- The unrestricted table has already propagated the original positive
    pins. New true interface values add only their outgoing consequences. -/
@[nospecialize] def Summary.choose (table : Summary n) (expose : Fin k → Fin n)
    (v : Fin k → Bool) : Fin n → Bool :=
  fun key => table.positive.get key ||
    (List.finRange k).any (fun i => v i && table.paths.entry (expose i) key)

theorem choose_read (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n)
    (v : Fin k → Bool) (key : Fin n) :
    (summarize clauses id).choose expose v key = true ↔
      (∃ a, .pin a true ∈ clauses ∧ Between clauses a key) ∨
      ∃ i, v i = true ∧ Between clauses (expose i) key := by
  have exactCopy (a b : Fin n) : (copyEdges (closure clauses) id).entry a b = (closure clauses).entry a b := by
    simp [copyEdges,Matrix.entry,Vector.get]
  simp [Summary.choose,summarize,Vector.get,List.any_eq_true,mem_finRange,mem_pinNames,exactCopy,closure_exact]

theorem choose_dominated (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n)
    (v : Fin k → Bool) (other : Fin n → Bool) (model : clauses.all (eval other) = true)
    (boundary : ∀ i, v i = true → other (expose i) = true)
    (key : Fin n) (selected : (summarize clauses id).choose expose v key = true) :
    other key = true := by
  rcases (choose_read clauses expose v key).mp selected with ⟨a,pinned,path⟩ | ⟨i,atEdge,path⟩
  · exact path.preserves other model (pin_value clauses other model pinned)
  · exact path.preserves other model (boundary i atEdge)

theorem choose_extends (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n)
    (v : Fin k → Bool) (fits : (summarize clauses expose).Accepts v) :
    let full := (summarize clauses id).choose expose v
    clauses.all (eval full) = true ∧ ∀ i, full (expose i) = v i := by
  obtain ⟨other,model,onEdge⟩ := (summarize_models clauses expose v).mp fits
  let full := (summarize clauses id).choose expose v
  have subset (key : Fin n) (selected : full key = true) : other key = true :=
    choose_dominated clauses expose v other model (fun i t => (onEdge i).trans t) key selected
  have chooseTrue (key : Fin n) := choose_read clauses expose v key
  change clauses.all (eval full) = true ∧ ∀ i, full (expose i) = v i
  refine ⟨List.all_eq_true.mpr ?_,?_⟩
  · intro c member
    cases c with
    | reject => exact List.all_eq_true.mp model _ member
    | pin key bit =>
      cases bit with
      | true =>
        have hit : full key = true := (chooseTrue key).mpr (Or.inl ⟨key,member,.refl⟩)
        simp [eval,hit]
      | false =>
        have quiet : full key = false := Bool.eq_false_iff.mpr fun selected =>
          Bool.noConfusion ((pin_value clauses other model member).symm.trans (subset key selected))
        simp [eval,quiet]
    | arrow src dst =>
      by_cases h : full src = true
      · have hit : full dst = true := (chooseTrue dst).mpr (by
          rcases (chooseTrue src).mp h with ⟨a,pinned,path⟩ | ⟨i,edge,path⟩
          · exact Or.inl ⟨a,pinned,path.step member⟩
          · exact Or.inr ⟨i,edge,path.step member⟩)
        simp [eval,h,hit]
      · simp [eval,Bool.eq_false_iff.mpr h]
  · intro i
    cases e : v i with
    | true => exact (chooseTrue _).mpr (Or.inr ⟨i,e,.refl⟩)
    | false =>
      exact Bool.eq_false_iff.mpr fun hit => Bool.noConfusion (((onEdge i).trans e).symm.trans (subset _ hit))

def Summary.restrict (table : Summary n) (expose : Fin k → Fin n) : Summary k :=
  ⟨table.conflict,Vector.ofFn (table.positive.get ∘ expose),
    Vector.ofFn (table.negative.get ∘ expose),copyEdges table.paths expose⟩

theorem restrict_summarize (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n) :
    (summarize clauses id).restrict expose = summarize clauses expose := by
  simp only [Summary.restrict,summarize]
  congr 1
  · apply Vector.ext
    simp [Vector.get]
  · apply Vector.ext
    simp [Vector.get]
  · apply Vector.ext
    intro i h
    apply Vector.ext
    simp [copyEdges,Matrix.entry,Vector.get]

end CVLab.HighLifeRowBlocks.Clause

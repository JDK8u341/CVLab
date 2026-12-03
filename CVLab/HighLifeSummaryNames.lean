import CVLab.HighLifeSummaryProgram

namespace CVLab.HighLifeRowBlocks.Clause

private def mentions (key : Name) : Clause Name → Prop
  | .reject => False
  | .pin j _ => key = j
  | .arrow a b => key = a ∨ key = b

def Uses (clauses : List (Clause Name)) (key : Name) : Prop :=
  ∃ c ∈ clauses, mentions key c

theorem uses_rename (clauses : List (Clause Name)) (renameTo : Name → Other) (key : Other)
    (use : Uses (clauses.map (rename renameTo)) key) : ∃ name, renameTo name = key := by
  obtain ⟨_,inMap,reads⟩ := use
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp inMap
  cases c with
  | reject => contradiction
  | pin name _ => exact ⟨name,reads.symm⟩
  | arrow a b =>
    rcases reads with left | right
    · exact ⟨a,left.symm⟩
    · exact ⟨b,right.symm⟩

private theorem eval_congr_on (clauses : List (Clause Name)) (a b : Name → Bool)
    (same : ∀ key, Uses clauses key → a key = b key) :
    clauses.all (eval a) = clauses.all (eval b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  have read (c : Clause Name) (member : c ∈ clauses) : eval a c = eval b c := by
    cases c with
    | reject => rfl
    | pin key bit =>
      simp only [eval,same key ⟨_,member,rfl⟩]
    | arrow src dst =>
      simp only [eval,same src ⟨_,member,Or.inl rfl⟩,same dst ⟨_,member,Or.inr rfl⟩]
  exact ⟨fun first c m => (read c m).symm ▸ first c m,fun second c m => (read c m) ▸ second c m⟩

/-- The shared global names of the children occur in the bag, and each
    child exposes every name it uses from the bag. -/
structure NamedAssembly (a : Assembly l r k) (name : Fin a.size → Name)
    (left right : List (Clause Name)) : Prop where
  distinct : ∀ {i j}, name i = name j → i = j
  leftVisible : ∀ j, Uses left (name j) → ∃ i, a.leftSlot i = j
  rightVisible : ∀ j, Uses right (name j) → ∃ i, a.rightSlot i = j
  common : ∀ key, Uses left key → Uses right key → ∃ j, name j = key

theorem NamedAssembly.amalgamate (a : Assembly l r k) (name : Fin a.size → Name)
    (left right : List (Clause Name)) (valid : NamedAssembly a name left right) (bag : Fin a.size → Bool)
    (f g : Name → Bool)
    (lef : left.all (eval f) = true) (rig : right.all (eval g) = true)
    (leftPins : ∀ i, f (name (a.leftSlot i)) = bag (a.leftSlot i))
    (rightPins : ∀ i, g (name (a.rightSlot i)) = bag (a.rightSlot i)) :
    ∃ full : Name → Bool, (∀ j, full (name j) = bag j) ∧
      left.all (eval full) = true ∧ right.all (eval full) = true ∧
      (∀ key, Uses left key → full key = f key) ∧
      (∀ key, Uses right key → full key = g key) := by
  classical
  let full : Name → Bool := fun key =>
    if yes : ∃ j, name j = key then bag (Classical.choose yes)
    else if Uses left key then f key else g key
  have inBag (j : Fin a.size) : full (name j) = bag j := by
    let seen : ∃ i, name i = name j := ⟨j,rfl⟩
    have same : Classical.choose seen = j := valid.distinct (Classical.choose_spec seen)
    simp [full,dif_pos seen,same]
  have first (key : Name) (used : Uses left key) : full key = f key := by
    by_cases known : ∃ j, name j = key
    · obtain ⟨j,rfl⟩ := known
      obtain ⟨i,atSlot⟩ := valid.leftVisible j used
      rw [inBag,← atSlot,leftPins]
    · simp [full,dif_neg known,used]
  have second (key : Name) (used : Uses right key) : full key = g key := by
    by_cases known : ∃ j, name j = key
    · obtain ⟨j,rfl⟩ := known
      obtain ⟨i,atSlot⟩ := valid.rightVisible j used
      rw [inBag,← atSlot,rightPins]
    · have separate : ¬ Uses left key := fun shared => known (valid.common key shared used)
      simp [full,dif_neg known,separate,used]
  refine ⟨full,inBag,?_,?_,first,second⟩
  · rw [eval_congr_on left full f first,lef]
  · rw [eval_congr_on right full g second,rig]

theorem NamedAssembly.join_models (a : Assembly l r k) (name : Fin a.size → Fin n)
    (left right : List (Clause (Fin n))) (valid : NamedAssembly a name left right) (v : Fin k → Bool) :
    (a.join (summarize left (name ∘ a.leftSlot)) (summarize right (name ∘ a.rightSlot))).Accepts v ↔
      ∃ full : Fin n → Bool,
        (a.localClauses.map (rename name) ++ left ++ right).all (eval full) = true ∧
        ∀ i, full (name (a.keep i)) = v i := by
  rw [a.join_exact]
  simp only [summarize_models,Function.comp_apply]
  constructor
  · rintro ⟨bag,localOK,⟨f,onLeft,leftPins⟩,⟨g,onRight,rightPins⟩,onTop⟩
    obtain ⟨full,inBag,lf,rt,_,_⟩ := valid.amalgamate a name left right bag f g onLeft onRight leftPins rightPins
    refine ⟨full,?_,fun i => (inBag _).trans (onTop i)⟩
    have read : full ∘ name = bag := funext inBag
    rw [List.all_append,List.all_append,renamed_models,read,localOK,lf,rt]
    rfl
  · rintro ⟨full,satisfies,top⟩
    simp only [List.all_append,Bool.and_eq_true_iff,renamed_models] at satisfies
    exact ⟨full ∘ name,satisfies.1.1,⟨full,satisfies.1.2,fun _ => rfl⟩,
      ⟨full,satisfies.2,fun _ => rfl⟩,top⟩

private def owners : Clause Name → List Name
  | .reject => []
  | .pin key _ => [key]
  | .arrow src dst => [src,dst]

@[nospecialize] private def support (clauses : List (Clause Name)) : List Name :=
  clauses.flatMap owners

private theorem support_exact (clauses : List (Clause Name)) (key : Name) :
    key ∈ support clauses ↔ Uses clauses key := by
  simp only [support,List.mem_flatMap,Uses]
  apply exists_congr
  intro c
  cases c <;> simp [owners,mentions]

@[nospecialize] def checkNamedAssembly [DecidableEq Name] (a : Assembly l r k)
    (name : Fin a.size → Name) (left right : List (Clause Name)) : Bool :=
  let bag := List.finRange a.size
  let lslots := List.finRange l
  let rslots := List.finRange r
  let ls := support left
  let rs := support right
  bag.all (fun i => bag.all (fun j => name i != name j || i == j)) &&
  bag.all (fun j => !(ls.contains (name j)) || lslots.any (fun i => a.leftSlot i == j)) &&
  bag.all (fun j => !(rs.contains (name j)) || rslots.any (fun i => a.rightSlot i == j)) &&
  ls.all (fun key => !(rs.contains key) || bag.any (fun j => name j == key))

theorem checkNamedAssembly_exact [DecidableEq Name] (a : Assembly l r k)
    (name : Fin a.size → Name) (left right : List (Clause Name)) :
    checkNamedAssembly a name left right = true ↔ NamedAssembly a name left right := by
  have implies (p q : Bool) : (!p || q) = true ↔ (p = true → q = true) := by
    cases p <;> cases q <;> decide
  simp only [checkNamedAssembly,Bool.and_eq_true_iff,bne,implies,List.all_eq_true,List.any_eq_true,
    List.contains_iff_mem,support_exact,mem_finRange,true_and,true_implies,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨one,left⟩,right⟩,common⟩
    exact ⟨fun same => one _ _ same,left,right,common⟩
  · intro ok
    exact ⟨⟨⟨fun _ _ => ok.distinct,ok.leftVisible⟩,ok.rightVisible⟩,ok.common⟩

@[nospecialize] private def actualNames [DecidableEq Name] (clauses : List (Clause Name))
    (expose : Fin k → Name) : List Name :=
  BoundaryMachine.distinctStates (((List.finRange k).map expose) ++ support clauses)

private theorem actualNames_cover [DecidableEq Name] (clauses : List (Clause Name))
    (expose : Fin k → Name) (key : Name) :
    key ∈ actualNames clauses expose ↔ (∃ i, expose i = key) ∨ Uses clauses key := by
  simp only [actualNames,BoundaryMachine.mem_distinctStates,List.mem_append,List.mem_map,
    mem_finRange,true_and,support_exact]

@[nospecialize] private def denseName [DecidableEq Name] (keys : List Name) (key : Name) :
    Fin (keys.length+1) :=
  ⟨keys.idxOf key,by
    by_cases member : key ∈ keys
    · exact Nat.lt_succ_of_lt (List.idxOf_lt_length member)
    · rw [List.idxOf_eq_length member]
      exact Nat.lt_succ_self _⟩

@[nospecialize] private def denseValue [DecidableEq Name] (keys : List Name) (value : Name → Bool)
    (i : Fin (keys.length+1)) : Bool := (keys[i.val]?.map value).getD false

private theorem denseValue_at [DecidableEq Name] (keys : List Name) (key : Name) (value : Name → Bool)
    (member : key ∈ keys) : denseValue keys value (denseName keys key) = value key := by
  have bound := List.idxOf_lt_length member
  have found : keys[keys.idxOf key]'bound = key :=
    beq_iff_eq.mp (@List.findIdx_getElem Name (fun j => j == key) keys bound)
  simp [denseValue,denseName,List.getElem?_eq_getElem bound,found]

/-- Allocate the closure matrix over locally used names. One extra unused
    address gives the index function a total result on other names. -/
@[nospecialize] def summarizeLocal [DecidableEq Name] (clauses : List (Clause Name))
    (expose : Fin k → Name) : Summary k :=
  let used := actualNames clauses expose
  summarize (clauses.map (rename (denseName used))) (denseName used ∘ expose)

theorem summarizeLocal_exact [DecidableEq Name] (clauses : List (Clause Name))
    (expose : Fin k → Name) (v : Fin k → Bool) :
    (summarizeLocal clauses expose).Accepts v ↔
      ∃ full : Name → Bool, clauses.all (eval full) = true ∧ ∀ i, full (expose i) = v i := by
  simp only [summarizeLocal,summarize_models,renamed_models,Function.comp_apply]
  let keys := actualNames clauses expose
  constructor
  · rintro ⟨dense,valid,read⟩
    exact ⟨dense ∘ denseName keys,valid,read⟩
  · rintro ⟨full,valid,read⟩
    let d := denseValue keys full
    refine ⟨d,?_,fun i => (denseValue_at keys (expose i) full
      ((actualNames_cover clauses expose (expose i)).mpr (Or.inl ⟨i,rfl⟩))).trans (read i)⟩
    rw [eval_congr_on clauses (d ∘ denseName keys) full]
    · exact valid
    · intro key used
      exact denseValue_at keys key full ((actualNames_cover clauses expose key).mpr (Or.inr used))

structure LocalWitness (Name : Type) (k : Nat) where
  size : Nat
  table : Summary size
  index : Name → Fin size
  ports : Fin k → Fin size

def LocalWitness.summary (w : LocalWitness Name k) : Summary k := w.table.restrict w.ports

@[nospecialize] def LocalWitness.choose (w : LocalWitness Name k) (v : Fin k → Bool) : Name → Bool :=
  let selected := w.table.choose w.ports v
  fun key => selected (w.index key)

@[nospecialize] def prepareLocal [DecidableEq Name] (clauses : List (Clause Name))
    (expose : Fin k → Name) : LocalWitness Name k :=
  let keys := actualNames clauses expose
  let atName := denseName keys
  ⟨keys.length+1,summarize (clauses.map (rename atName)) id,atName,atName ∘ expose⟩

theorem prepareLocal_summary [DecidableEq Name] (clauses : List (Clause Name)) (expose : Fin k → Name) :
    (prepareLocal clauses expose).summary = summarizeLocal clauses expose := by
  exact restrict_summarize _ _

theorem prepareLocal_extends [DecidableEq Name] (clauses : List (Clause Name)) (expose : Fin k → Name)
    (v : Fin k → Bool) (fits : (prepareLocal clauses expose).summary.Accepts v) :
    let full := (prepareLocal clauses expose).choose v
    clauses.all (eval full) = true ∧ ∀ i, full (expose i) = v i := by
  rw [prepareLocal_summary] at fits
  have extension := choose_extends (clauses.map (rename (denseName (actualNames clauses expose))))
    (denseName (actualNames clauses expose) ∘ expose) v fits
  simp only [renamed_models] at extension
  exact extension

theorem prepareLocal_dominated [DecidableEq Name] (clauses : List (Clause Name)) (expose : Fin k → Name)
    (v : Fin k → Bool) (other : Name → Bool) (valid : clauses.all (eval other) = true)
    (edge : ∀ i, v i = true → other (expose i) = true)
    (key : Name) (used : Uses clauses key ∨ ∃ i, expose i = key)
    (one : (prepareLocal clauses expose).choose v key = true) : other key = true := by
  let keys := actualNames clauses expose
  let dense := denseValue keys other
  have agree (key : Name) (inKeys : (∃ i, expose i = key) ∨ Uses clauses key) :
      dense (denseName keys key) = other key := denseValue_at keys key other ((actualNames_cover ..).mpr inKeys)
  have model : (clauses.map (rename (denseName keys))).all (eval dense) = true := by
    rw [renamed_models]
    exact (eval_congr_on clauses (dense ∘ denseName keys) other (fun key h => agree key (Or.inr h))).trans valid
  have larger (i : Fin k) (h : v i = true) : dense (denseName keys (expose i)) = true :=
    (agree _ (Or.inl ⟨i,rfl⟩)).trans (edge i h)
  have result := choose_dominated _ (denseName keys ∘ expose) v dense model larger (denseName keys key) one
  rw [agree key (used.elim Or.inr Or.inl)] at result
  exact result

/-- Each node stores only its local operations and children. A global
    name map at a join lives in the accompanying semantic certificate. -/
inductive NamedNetwork (n : Nat) : Nat → Type where
  | leaf (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n) : NamedNetwork n k
  | join (a : Assembly l r k) (left : NamedNetwork n l) (right : NamedNetwork n r) : NamedNetwork n k

/-- The flattened clauses and the global name maps are used in proofs.
    They are erased when evaluating the tree's compiled summary. -/
inductive NamedNetwork.Represents (n : Nat) : {k : Nat} → NamedNetwork n k →
    (Fin k → Fin n) → List (Clause (Fin n)) → Prop where
  | leaf (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n) :
      Represents n (.leaf clauses expose) expose clauses
  | join (a : Assembly l r k) (name : Fin a.size → Fin n)
      (one : Represents n left (name ∘ a.leftSlot) first)
      (two : Represents n right (name ∘ a.rightSlot) second)
      (ok : NamedAssembly a name first second) :
      Represents n (.join a left right) (name ∘ a.keep) (a.localClauses.map (rename name) ++ first ++ second)

def NamedNetwork.compile : NamedNetwork n k → Summary k
  | .leaf clauses expose => summarizeLocal clauses expose
  | .join a left right => a.join left.compile right.compile

theorem NamedNetwork.compile_exact {program : NamedNetwork n k} {expose : Fin k → Fin n}
    {clauses : List (Clause (Fin n))} (certificate : Represents n program expose clauses) (v : Fin k → Bool) :
    program.compile.Accepts v ↔
      ∃ full : Fin n → Bool, clauses.all (eval full) = true ∧ ∀ i, full (expose i) = v i := by
  induction certificate with
  | leaf clauses showAt => exact summarizeLocal_exact clauses showAt v
  | join a name one two valid leftExact rightExact =>
    rw [NamedNetwork.compile,a.join_exact]
    simp only [leftExact,rightExact,Function.comp_apply]
    rw [← valid.join_models a name _ _ v,a.join_exact]
    simp only [summarize_models,Function.comp_apply]

end CVLab.HighLifeRowBlocks.Clause

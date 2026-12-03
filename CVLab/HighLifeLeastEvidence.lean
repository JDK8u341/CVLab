import CVLab.HighLifeConditionalProbes

namespace CVLab.HighLifeRowBlocks.Clause.Summary

variable {q k : Nat}

private theorem choose_true (s : Summary q) (root : Fin k → Fin q)
    (input : Fin k → Bool) (key : Fin q) :
    s.choose root input key = true ↔
      s.positive.get key = true ∨ ∃ j, input j = true ∧ s.reaches (root j) key = true := by
  simp [Summary.choose,Summary.reaches,List.any_eq_true,mem_finRange]

private theorem choose_mono (s : Summary q) (root : Fin k → Fin q) {a b : Fin k → Bool}
    (includes : ∀ i, a i = true → b i = true) (key : Fin q) :
    s.choose root a key = true → s.choose root b key = true := by
  intro on
  apply (s.choose_true root b key).mpr
  rcases (s.choose_true root a key).mp on with fixed | ⟨j,active,path⟩
  · exact Or.inl fixed
  · exact Or.inr ⟨j,includes j active,path⟩

/-- The largest legal valuation that is false on `off`, whenever one exists. -/
def available (s : Summary q) (off : List (Fin q)) (key : Fin q) : Bool :=
  !s.negative.get key && !(off.any (s.reaches key))

private theorem available_true (s : Summary q) (off : List (Fin q)) (key : Fin q) :
    s.available off key = true ↔
      s.negative.get key = false ∧ ∀ j ∈ off, s.reaches key j = false := by
  simp [available,List.any_eq_false]

private theorem disjoint {s : Summary q} (seedOk : s.Accepts seed) {key : Fin q}
    (on : s.positive.get key = true) : s.negative.get key = false := by
  apply Bool.eq_false_iff.mpr
  intro off
  exact Bool.noConfusion ((seedOk.2.2.1 key off).symm.trans (seedOk.2.1 key on))

def consistent (s : Summary q) : Bool :=
  !s.conflict && (List.finRange q).all (fun key => !s.positive.get key || !s.negative.get key)

theorem Closed.consistent_exact {s : Summary q} (closed : s.Closed) :
    s.consistent = true ↔ ∃ seed, s.Accepts seed := by
  have compatible (key : Fin q) :
      (s.positive.get key = false ∨ s.negative.get key = false) ↔
        (s.positive.get key = true → s.negative.get key = false) := by
    cases s.positive.get key <;> simp
  have normalized : s.consistent = true ↔
      s.conflict = false ∧ ∀ key, s.positive.get key = true → s.negative.get key = false := by
    simp [consistent,List.all_eq_true,mem_finRange,Bool.or_eq_true,compatible]
  rw [normalized]
  constructor
  · rintro ⟨conflict,pins⟩
    refine ⟨s.positive.get,conflict,fun _ hit => hit,?_,fun _ _ edge on => closed.propagateOn on edge⟩
    intro key off
    exact Bool.eq_false_iff.mpr (fun on => Bool.noConfusion ((pins key on).symm.trans off))
  · rintro ⟨seed,seedOk⟩
    exact ⟨seedOk.1,fun _ on => disjoint seedOk on⟩

theorem Closed.available_accepts {s : Summary q} (closed : s.Closed) (seedOk : s.Accepts seed)
    (off : List (Fin q)) (clear : ∀ key ∈ off, s.positive.get key = false) :
    s.Accepts (s.available off) ∧ (∀ key ∈ off, s.available off key = false) := by
  refine ⟨⟨seedOk.1,?_,?_,?_⟩,?_⟩
  · intro key fixed
    refine (s.available_true off key).mpr ⟨disjoint seedOk fixed,fun j used => ?_⟩
    exact Bool.eq_false_iff.mpr (fun path => Bool.noConfusion ((clear j used).symm.trans
      (closed.propagateOn fixed path)))
  · intro key neg
    simp [available,neg]
  · intro i j path chosen
    obtain ⟨neg,avoids⟩ := (s.available_true off i).mp chosen
    apply (s.available_true off j).mpr
    exact ⟨Bool.eq_false_iff.mpr (fun offJ => Bool.noConfusion (neg.symm.trans
        (closed.propagateOff offJ path))),
      fun x used => Bool.eq_false_iff.mpr (fun there => Bool.noConfusion ((avoids x used).symm.trans
        (closed.trans path there)))⟩
  · intro key member
    exact Bool.eq_false_iff.mpr (fun hit => Bool.noConfusion
      (((s.available_true off key).mp hit).2 key member |>.symm.trans (closed.refl key)))

theorem available_largest {s : Summary q} {v : Fin q → Bool} (valid : s.Accepts v)
    (off : List (Fin q)) (avoids : ∀ key ∈ off, v key = false) (key : Fin q)
    (on : v key = true) : s.available off key = true := by
  apply (s.available_true off key).mpr
  exact ⟨Bool.eq_false_iff.mpr (fun neg => Bool.noConfusion ((valid.2.2.1 key neg).symm.trans on)),
    fun j used => Bool.eq_false_iff.mpr (fun path => Bool.noConfusion ((avoids j used).symm.trans
      (valid.follow path on)))⟩

/-- Cache the surviving root choices before evaluating any output slot. -/
def maxLeast (s : Summary q) (root : Fin k → Fin q) (off : List (Fin q)) : Fin q → Bool :=
  let active := Vector.ofFn (s.available off ∘ root)
  s.choose root active.get

theorem maxLeast_eq (s : Summary q) (root : Fin k → Fin q) (off : List (Fin q)) :
    s.maxLeast root off = s.choose root (s.available off ∘ root) := by
  have values : (Vector.ofFn (s.available off ∘ root)).get = s.available off ∘ root := by
    funext i
    exact Vector.getElem_ofFn i.isLt
  simp only [maxLeast,values]

def Explains (s : Summary q) (root : Fin k → Fin q) (on off : List (Fin q)) (input : Fin k → Bool) : Prop :=
  let value := s.choose root input
  s.Accepts value ∧ (∀ i, value (root i) = input i) ∧
    (∀ key ∈ on, value key = true) ∧ (∀ key ∈ off, value key = false)

def feasible (s : Summary q) (root : Fin k → Fin q) (on off : List (Fin q)) : Bool :=
  s.consistent && (off.all fun key => !s.positive.get key) && on.all (s.maxLeast root off)

/-- Mixed probe evidence is checked without enumerating feasible root boundaries. -/
theorem Closed.feasible_exact {s : Summary q} (closed : s.Closed)
    (root : Fin k → Fin q) (on off : List (Fin q)) :
    s.feasible root on off = true ↔ ∃ input, s.Explains root on off input := by
  have checks : s.feasible root on off = true ↔
      s.consistent = true ∧ (∀ key ∈ off, s.positive.get key = false) ∧
        (∀ key ∈ on, s.maxLeast root off key = true) := by
    simp [feasible,List.all_eq_true,and_assoc]
  rw [checks]
  constructor
  · rintro ⟨consistent,clear,hits⟩
    obtain ⟨_,seedOk⟩ := closed.consistent_exact.mp consistent
    obtain ⟨availableOK,availableOff⟩ := closed.available_accepts seedOk off clear
    obtain ⟨chosenOK,exactRoot,lower⟩ := closed.choose_least root (s.available off ∘ root) availableOK (fun _ => rfl)
    refine ⟨s.available off ∘ root,chosenOK,exactRoot,?_,?_⟩
    · intro key member
      rw [← s.maxLeast_eq root off]
      exact hits key member
    · intro key member
      exact Bool.eq_false_iff.mpr (fun hit => Bool.noConfusion ((availableOff key member).symm.trans
        (lower _ availableOK (fun _ => rfl) key hit)))
  · rintro ⟨input,valid,exactRoot,hits,avoids⟩
    refine ⟨closed.consistent_exact.mpr ⟨_,valid⟩,?_,?_⟩
    · intro key member
      exact Bool.eq_false_iff.mpr (fun hit => Bool.noConfusion ((avoids key member).symm.trans (valid.2.1 key hit)))
    · intro key member
      rw [s.maxLeast_eq root off]
      refine s.choose_mono root (fun i hit => available_largest valid off avoids (root i) ?_) key (hits key member)
      exact (exactRoot i).trans hit

/-- Whether a requested cell value is compatible with the observed probe values. -/
def possibleCell (s : Summary q) (root : Fin k → Fin q) (on off : List (Fin q)) :
    CellRecipe (Fin q) → Bool → Bool
  | .literal fixed, value => (fixed == value) && s.feasible root on off
  | .bit key flip, value =>
    if value != flip then s.feasible root (key :: on) off else s.feasible root on (key :: off)
  | .implication src dst, true => s.feasible root on (src :: off) || s.feasible root (dst :: on) off
  | .implication src dst, false => s.feasible root (src :: on) (dst :: off)

private theorem explains_on (s : Summary q) (root : Fin k → Fin q) (on off : List (Fin q))
    (input : Fin k → Bool) (key : Fin q) :
    s.Explains root (key :: on) off input ↔ s.Explains root on off input ∧ s.choose root input key = true := by
  simp [Explains,List.forall_mem_cons,and_comm,and_left_comm,and_assoc]

private theorem explains_off (s : Summary q) (root : Fin k → Fin q) (on off : List (Fin q))
    (input : Fin k → Bool) (key : Fin q) :
    s.Explains root on (key :: off) input ↔ s.Explains root on off input ∧ s.choose root input key = false := by
  simp [Explains,List.forall_mem_cons,and_comm,and_left_comm,and_assoc]

theorem Closed.possibleCell_exact {s : Summary q} (closed : s.Closed)
    (root : Fin k → Fin q) (on off : List (Fin q)) (recipe : CellRecipe (Fin q)) (value : Bool) :
    s.possibleCell root on off recipe value = true ↔
      ∃ input, s.Explains root on off input ∧ recipe.eval (s.choose root input) = value := by
  cases recipe with
  | literal fixed =>
    simp [possibleCell,closed.feasible_exact,CellRecipe.eval,and_comm]
  | bit key flip =>
    cases flip <;> cases value <;>
      simp [possibleCell,closed.feasible_exact,CellRecipe.eval,explains_on,explains_off]
  | implication src dst =>
    cases value <;>
      simp [possibleCell,closed.feasible_exact,CellRecipe.eval,explains_on,explains_off,
        Bool.or_eq_true,Bool.or_eq_false_iff,and_assoc,and_or_left,exists_or]

end CVLab.HighLifeRowBlocks.Clause.Summary

namespace CVLab.HighLifeRowBlocks.Clause

theorem Projection.root_exact {net : NamedNetwork n k} {expose : Fin k → Fin n}
    {names : Fin q → Fin n} (projection : Projection clauses names)
    (certificate : NamedNetwork.Represents n net expose clauses)
    (root : Fin k → Fin q) (sameRoot : ∀ i, names (root i) = expose i) (input : Fin k → Bool) :
    net.withWitness.summary.Accepts input ↔ projection.summary.Explains root [] [] input := by
  rw [NamedNetwork.witness_summary,NamedNetwork.compile_exact certificate]
  constructor
  · rintro ⟨full,valid,edge⟩
    have fits := (projection.exactModels (full ∘ names)).mpr ⟨full,valid,fun _ => rfl⟩
    have pin (i : Fin k) : (full ∘ names) (root i) = input i := by
      rw [Function.comp_apply,sameRoot]
      exact edge i
    obtain ⟨chosen,rootPins,_⟩ := projection.closed.choose_least root input fits pin
    exact ⟨chosen,rootPins,by simp,by simp⟩
  · rintro ⟨fits,rootPins,_,_⟩
    obtain ⟨full,valid,slots⟩ := (projection.exactModels _).mp fits
    exact ⟨full,valid,fun i => by rw [← sameRoot]; exact (slots (root i)).trans (rootPins i)⟩

/-- Query either possible value of a physical pixel with only partial observations of its witness. -/
theorem Projection.possiblePixel_exact {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (routes : Fin q → ReadName net expose clauses) (projection : Projection clauses (ReadName.key ∘ routes))
    (certificate : NamedNetwork.Represents n net expose clauses)
    (root : Fin k → Fin q) (sameRoot : ∀ i, (routes (root i)).key = expose i)
    (on off : List (Fin q)) (wire : Int → Fin q) (p : Pixel) (v : Bool) :
    projection.summary.possibleCell root on off (p.recipe wire) v = true ↔
      ∃ session : Session net.withWitness,
        (∀ key ∈ on, session.read (routes key).address (routes key).valid = true) ∧
        (∀ key ∈ off, session.read (routes key).address (routes key).valid = false) ∧
        session.decode (routes ∘ wire) p.clock p.point = v := by
  have accepts := projection.root_exact certificate root sameRoot
  have report (session : Session net.withWitness) (key : Fin q) :
      session.read (routes key).address (routes key).valid = projection.summary.choose root session.requested key :=
    projection.direct_least root sameRoot session key (routes key).valid
  have pixel (session : Session net.withWitness) :
      session.decode (routes ∘ wire) p.clock p.point = (p.recipe wire).eval (projection.summary.choose root session.requested) := by
    rw [p.recipe_read,Session.decode]
    have source : (fun i => session.read ((routes ∘ wire) i).address ((routes ∘ wire) i).valid) =
        projection.summary.choose root session.requested ∘ wire := funext (fun i => report session (wire i))
    rw [source]
  rw [projection.closed.possibleCell_exact]
  constructor
  · rintro ⟨input,⟨fits,pins,observedOn,observedOff⟩,cell⟩
    let session : Session net.withWitness := ⟨input,(accepts input).mpr ⟨fits,pins,by simp,by simp⟩⟩
    exact ⟨session,fun key used => (report session key).trans (observedOn key used),
      fun key used => (report session key).trans (observedOff key used),(pixel session).trans cell⟩
  · rintro ⟨session,observedOn,observedOff,cell⟩
    have ⟨fits,pins,_,_⟩ := (accepts session.requested).mp session.valid
    exact ⟨session.requested,⟨fits,pins,fun key used => (report session key).symm.trans (observedOn key used),
      fun key used => (report session key).symm.trans (observedOff key used)⟩,(pixel session).symm.trans cell⟩

end CVLab.HighLifeRowBlocks.Clause

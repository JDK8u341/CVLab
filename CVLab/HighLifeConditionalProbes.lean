import CVLab.HighLifeWindowPlan

namespace CVLab.HighLifeRowBlocks.Clause

namespace Summary

/-- Closure properties needed for comparing admissible valuations. They
    hold even after projecting a graph onto named interface slots. -/
structure Closed (s : Summary n) : Prop where
  refl : ∀ i, s.reaches i i = true
  trans : ∀ {i j k}, s.reaches i j = true → s.reaches j k = true → s.reaches i k = true
  propagateOn : ∀ {i j}, s.positive.get i = true → s.reaches i j = true → s.positive.get j = true
  propagateOff : ∀ {i j}, s.negative.get j = true → s.reaches i j = true → s.negative.get i = true

def Twin (s : Summary n) (i j : Fin n) : Prop :=
  s.reaches i j = true ∧ s.reaches j i = true

theorem Closed.twin_refl {s : Summary n} (closed : s.Closed) (i : Fin n) : s.Twin i i :=
  ⟨closed.refl i,closed.refl i⟩

theorem Closed.twin_trans {s : Summary n} (closed : s.Closed) {i j k : Fin n}
    (one : s.Twin i j) (two : s.Twin j k) : s.Twin i k :=
  ⟨closed.trans one.1 two.1,closed.trans two.2 one.2⟩

theorem Twin.symm {s : Summary n} {i j : Fin n} (twins : s.Twin i j) : s.Twin j i :=
  ⟨twins.2,twins.1⟩

theorem Twin.agrees {s : Summary n} {i j : Fin n} (twins : s.Twin i j)
    {value : Fin n → Bool} (fit : s.Accepts value) : value i = value j :=
  Bool.eq_iff_iff.mpr ⟨fit.follow twins.1,fit.follow twins.2⟩

def Free (s : Summary n) (i : Fin n) : Prop := s.positive.get i = false ∧ s.negative.get i = false

/-- The upper value includes the descendants of the chosen slot. The lower
    value drops precisely this mutual-reachability class. -/
def raiseClass (s : Summary n) (i : Fin n) : Fin n → Bool :=
  fun j => s.positive.get j || s.reaches i j

def lowerClass (s : Summary n) (i : Fin n) : Fin n → Bool :=
  fun j => s.raiseClass i j && !s.reaches j i

theorem Closed.raise_accepts {s : Summary n} (closed : s.Closed) (valid : s.Accepts seed)
    (i : Fin n) (free : s.Free i) : s.Accepts (s.raiseClass i) := by
  refine ⟨valid.1,?_,?_,?_⟩
  · intro j pos
    simp [raiseClass,pos]
  · intro j neg
    have noP : s.positive.get j = false := Bool.eq_false_iff.mpr fun pos =>
      Bool.noConfusion (((valid.2.2.1 j neg).symm).trans (valid.2.1 j pos))
    have noPath : s.reaches i j = false := Bool.eq_false_iff.mpr fun path =>
      Bool.noConfusion (free.2.symm.trans (closed.propagateOff neg path))
    simp [raiseClass,noP,noPath]
  · intro src dst edge on
    simp only [raiseClass,Bool.or_eq_true] at on ⊢
    rcases on with pos | path
    · exact Or.inl (closed.propagateOn pos edge)
    · exact Or.inr (closed.trans path edge)

theorem Closed.lower_accepts {s : Summary n} (closed : s.Closed) (valid : s.Accepts seed)
    (i : Fin n) (free : s.Free i) : s.Accepts (s.lowerClass i) := by
  have raised := closed.raise_accepts valid i free
  refine ⟨valid.1,?_,?_,?_⟩
  · intro j pos
    have blocks : s.reaches j i = false := Bool.eq_false_iff.mpr fun path =>
      Bool.noConfusion (free.1.symm.trans (closed.propagateOn pos path))
    simp [lowerClass,raised.2.1 j pos,blocks]
  · intro j neg
    simp [lowerClass,raised.2.2.1 j neg]
  · intro src dst edge on
    have ⟨before,blocked⟩ := Bool.and_eq_true_iff.mp on
    simp only [Bool.not_eq_true'] at blocked
    have none : s.reaches dst i = false := Bool.eq_false_iff.mpr fun path =>
      Bool.noConfusion (blocked.symm.trans (closed.trans edge path))
    simp [lowerClass,raised.follow edge before,none]

theorem Closed.class_bits {s : Summary n} (closed : s.Closed) (i : Fin n) :
    s.lowerClass i i = false ∧ s.raiseClass i i = true := by
  simp [lowerClass,raiseClass,closed.refl]

theorem Closed.class_agrees {s : Summary n} (closed : s.Closed) (i : Fin n) (free : s.Free i)
    (j : Fin n) (outside : ¬ s.Twin i j) : s.lowerClass i j = s.raiseClass i j := by
  by_cases path : s.reaches j i = true
  · have notReach : s.reaches i j = false :=
      Bool.eq_false_iff.mpr (fun there => outside ⟨there,path⟩)
    have notPos : s.positive.get j = false := Bool.eq_false_iff.mpr fun pos =>
      Bool.noConfusion (free.1.symm.trans (closed.propagateOn pos path))
    simp [lowerClass,raiseClass,notReach,notPos]
  · simp [lowerClass,Bool.eq_false_iff.mpr path]

def reverse (s : Summary n) : Summary n :=
  ⟨s.conflict,s.negative,s.positive,Vector.ofFn fun i => Vector.ofFn fun j => s.reaches j i⟩

theorem reverse_reaches (s : Summary n) (i j : Fin n) : s.reverse.reaches i j = s.reaches j i := by
  change ((Vector.ofFn (fun (a : Fin n) => Vector.ofFn (fun (b : Fin n) => s.reaches b a))).get i).get j =
    s.reaches j i
  simp [Vector.get]

theorem Closed.reverse {s : Summary n} (closed : s.Closed) : s.reverse.Closed := by
  refine ⟨fun j => ?_,?_ ,?_,?_⟩
  · rw [reverse_reaches]; exact closed.refl j
  · intro i j k one two
    simp only [reverse_reaches] at *
    exact closed.trans two one
  · intro i j off edge
    rw [reverse_reaches] at edge
    exact closed.propagateOff off edge
  · intro i j on edge
    rw [reverse_reaches] at edge
    exact closed.propagateOn on edge

theorem reverse_accepts (s : Summary n) (value : Fin n → Bool) :
    s.reverse.Accepts value ↔ s.Accepts (fun i => !value i) := by
  constructor
  · intro fits
    refine ⟨fits.1,?_,?_,?_⟩
    · intro i h
      simp [fits.2.2.1 i h]
    · intro i h
      simp [fits.2.1 i h]
    · intro i j path on
      cases h : value j with
      | false => simp [h]
      | true =>
        have step := fits.follow (show s.reverse.reaches j i = true by rwa [reverse_reaches]) h
        simp [step] at on
  · intro fits
    refine ⟨fits.1,?_,?_,?_⟩
    · intro i h
      simpa using fits.2.2.1 i h
    · intro i h
      simpa using fits.2.1 i h
    · intro i j path on
      cases h : value j with
      | true => rfl
      | false =>
        change s.reverse.reaches i j = true at path
        rw [reverse_reaches] at path
        have step := fits.follow path (by simp [h])
        simp [on] at step

end Summary

theorem summarize_closed (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n) :
    (summarize clauses expose).Closed := by
  constructor
  · intro i
    exact (summarize_reaches clauses expose i i).mpr .refl
  · intro i j q one two
    exact (summarize_reaches clauses expose i q).mpr
      (((summarize_reaches clauses expose i j).mp one).trans ((summarize_reaches clauses expose j q).mp two))
  · intro i j yes edge
    obtain ⟨a,pin,path⟩ := (summarize_positive clauses expose i).mp yes
    exact (summarize_positive clauses expose j).mpr ⟨a,pin,path.trans ((summarize_reaches clauses expose i j).mp edge)⟩
  · intro i j no edge
    obtain ⟨b,pin,path⟩ := (summarize_negative clauses expose j).mp no
    exact (summarize_negative clauses expose i).mpr ⟨b,pin,((summarize_reaches clauses expose i j).mp edge).trans path⟩

def Summary.reduce (s : Summary n) : CellRecipe (Fin n) → CellRecipe (Fin n)
  | .literal value => .literal value
  | .bit key flip =>
    if s.positive.get key then .literal (!flip)
    else if s.negative.get key then .literal flip else .bit key flip
  | .implication a b =>
    if s.negative.get a || s.positive.get b || s.reaches a b then .literal true
    else if s.positive.get a && s.negative.get b then .literal false
    else if s.positive.get a then .bit b false
    else if s.negative.get b then .bit a true
    else .implication a b

theorem Summary.reduce_exact (s : Summary n) (v : Fin n → Bool) (good : s.Accepts v)
    (recipe : CellRecipe (Fin n)) : (s.reduce recipe).eval v = recipe.eval v := by
  cases recipe with
  | literal => rfl
  | bit key flip =>
    by_cases p : s.positive.get key = true
    · cases flip <;> simp [reduce,CellRecipe.eval,p,good.2.1 key p]
    · by_cases q : s.negative.get key = true
      · simp [reduce,CellRecipe.eval,p,q,good.2.2.1 key q]
      · simp [reduce,p,q]
  | implication a b =>
    by_cases off : s.negative.get a = true
    · simp [reduce,CellRecipe.eval,off,good.2.2.1 a off]
    by_cases on : s.positive.get b = true
    · simp [reduce,CellRecipe.eval,on,good.2.1 b on]
    by_cases link : s.reaches a b = true
    · have implied : (!v a || v b) = true := by
        by_cases live : v a = true
        · simp [live,good.follow link live]
        · simp [Bool.eq_false_iff.mpr live]
      simp [reduce,CellRecipe.eval,link,implied]
    by_cases aOn : s.positive.get a = true <;> by_cases bOff : s.negative.get b = true
    · simp [reduce,CellRecipe.eval,off,on,link,aOn,bOff,good.2.1 a aOn,good.2.2.1 b bOff]
    · simp [reduce,CellRecipe.eval,off,on,link,aOn,bOff,good.2.1 a aOn]
    · cases h : v a <;> simp [reduce,CellRecipe.eval,off,on,link,aOn,bOff,good.2.2.1 b bOff,h]
    · simp [reduce,off,on,link,aOn,bOff]

private def Sensitive (s : Summary n) (recipe : CellRecipe (Fin n)) (key : Fin n) : Prop :=
  ∃ a b, s.Accepts a ∧ s.Accepts b ∧
    (∀ j, ¬ s.Twin key j → a j = b j) ∧ recipe.eval a ≠ recipe.eval b

private theorem bit_sensitive {s : Summary n} (closed : s.Closed) (good : s.Accepts seed)
    (i : Fin n) (free : s.Free i) (flip : Bool) : Sensitive s (.bit i flip) i := by
  obtain ⟨low,high⟩ := closed.class_bits i
  refine ⟨s.lowerClass i,s.raiseClass i,closed.lower_accepts good i free,
    closed.raise_accepts good i free,closed.class_agrees i free,?_⟩
  cases flip <;> simp [CellRecipe.eval,low,high]

private theorem arrow_source_sensitive {s : Summary n} (closed : s.Closed) (good : s.Accepts seed)
    (i j : Fin n) (free : s.Free i) (off : s.positive.get j = false) (absent : s.reaches i j = false) :
    Sensitive s (.implication i j) i := by
  obtain ⟨low,high⟩ := closed.class_bits i
  have away : ¬ s.Twin i j := by simp [Summary.Twin,absent]
  have hiOff : s.raiseClass i j = false := by simp [Summary.raiseClass,off,absent]
  have loOff := (closed.class_agrees i free j away).trans hiOff
  refine ⟨s.lowerClass i,s.raiseClass i,closed.lower_accepts good i free,
    closed.raise_accepts good i free,closed.class_agrees i free,?_⟩
  simp [CellRecipe.eval,low,high,hiOff,loOff]

private theorem arrow_target_sensitive {s : Summary n} (closed : s.Closed) (good : s.Accepts seed)
    (i j : Fin n) (free : s.Free j) (off : s.negative.get i = false) (absent : s.reaches i j = false) :
    Sensitive s (.implication i j) j := by
  have reverseGood : s.reverse.Accepts (fun i => !seed i) :=
    (s.reverse_accepts _).mpr (by simpa using good)
  have reverseFree : s.reverse.Free j := ⟨free.2,free.1⟩
  obtain ⟨a,b,va,vb,same,different⟩ :=
    arrow_source_sensitive closed.reverse reverseGood j i reverseFree off (by rwa [Summary.reverse_reaches])
  refine ⟨fun k => !a k,fun k => !b k,(s.reverse_accepts _).mp va,(s.reverse_accepts _).mp vb,?_,?_⟩
  · intro k outside
    have away : ¬ s.reverse.Twin j k := by
      simp only [Summary.Twin,Summary.reverse_reaches]
      exact fun backwards => outside ⟨backwards.2,backwards.1⟩
    simp [same k away]
  · simpa [CellRecipe.eval,Bool.or_comm] using different

theorem Summary.reduce_sensitive (s : Summary n) (closed : s.Closed) (good : s.Accepts seed)
    (recipe : CellRecipe (Fin n)) (key : Fin n) (needed : key ∈ (s.reduce recipe).sources) :
    Sensitive s (s.reduce recipe) key := by
  cases recipe with
  | literal => simp [reduce,CellRecipe.sources] at needed
  | bit i flip =>
    by_cases on : s.positive.get i = true
    · simp [reduce,on,CellRecipe.sources] at needed
    by_cases off : s.negative.get i = true
    · simp [reduce,on,off,CellRecipe.sources] at needed
    have same : key = i := by simpa [reduce,on,off,CellRecipe.sources] using needed
    subst key
    simpa [reduce,on,off] using bit_sensitive closed good i
      ⟨Bool.eq_false_iff.mpr on,Bool.eq_false_iff.mpr off⟩ flip
  | implication i j =>
    by_cases off : s.negative.get i = true
    · simp [reduce,off,CellRecipe.sources] at needed
    by_cases on : s.positive.get j = true
    · simp [reduce,on,CellRecipe.sources] at needed
    by_cases edge : s.reaches i j = true
    · simp [reduce,edge,CellRecipe.sources] at needed
    by_cases x : s.positive.get i = true <;> by_cases y : s.negative.get j = true
    · simp [reduce,off,on,edge,x,y,CellRecipe.sources] at needed
    · have same : key = j := by simpa [reduce,off,on,edge,x,y,CellRecipe.sources] using needed
      subst key
      simpa [reduce,off,on,edge,x,y] using bit_sensitive closed good j
        ⟨Bool.eq_false_iff.mpr on,Bool.eq_false_iff.mpr y⟩ false
    · have same : key = i := by simpa [reduce,off,on,edge,x,y,CellRecipe.sources] using needed
      subst key
      simpa [reduce,off,on,edge,x,y] using bit_sensitive closed good i
        ⟨Bool.eq_false_iff.mpr x,Bool.eq_false_iff.mpr off⟩ true
    · have either : key = i ∨ key = j := by simpa [reduce,off,on,edge,x,y,CellRecipe.sources] using needed
      rcases either with rfl | rfl
      · simpa [reduce,off,on,edge,x,y] using arrow_source_sensitive closed good key j
          ⟨Bool.eq_false_iff.mpr x,Bool.eq_false_iff.mpr off⟩ (Bool.eq_false_iff.mpr on) (Bool.eq_false_iff.mpr edge)
      · simpa [reduce,off,on,edge,x,y] using arrow_target_sensitive closed good i key
          ⟨Bool.eq_false_iff.mpr on,Bool.eq_false_iff.mpr y⟩ (Bool.eq_false_iff.mpr off) (Bool.eq_false_iff.mpr edge)

theorem Summary.probes_exact (s : Summary n) (closed : s.Closed) (good : s.Accepts seed)
    (recipes : List (CellRecipe (Fin n))) (observed : List (Fin n)) :
    (∀ a b, s.Accepts a → s.Accepts b → (∀ j ∈ observed, a j = b j) →
      recipes.map (CellRecipe.eval a) = recipes.map (CellRecipe.eval b)) ↔
      ∀ key ∈ (recipes.map s.reduce).flatMap CellRecipe.sources, ∃ j ∈ observed, s.Twin key j := by
  constructor
  · intro determines key used
    obtain ⟨small,appears,depends⟩ := List.mem_flatMap.mp used
    obtain ⟨recipe,listed,rfl⟩ := List.mem_map.mp appears
    obtain ⟨a,b,va,vb,same,diff⟩ := s.reduce_sensitive closed good recipe key depends
    apply Classical.byContradiction
    intro no
    have eq := determines a b va vb (fun j present => same j (fun linked => no ⟨j,present,linked⟩))
    apply diff
    rw [s.reduce_exact a va,s.reduce_exact b vb]
    exact List.map_inj_left.mp eq recipe listed
  · intro covers a b va vb agree
    apply List.map_congr_left
    intro recipe appears
    rw [← s.reduce_exact a va recipe,← s.reduce_exact b vb recipe]
    apply CellRecipe.eval_congr
    intro key used
    obtain ⟨j,present,twins⟩ := covers key
      (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem appears,used⟩)
    exact (twins.agrees va).trans ((agree j present).trans (twins.agrees vb).symm)

def Summary.representative (s : Summary n) (key : Fin n) : Fin n :=
  ((List.finRange n).find? (fun j => s.reaches key j && s.reaches j key)).getD key

theorem Summary.representative_twin (s : Summary n) (closed : s.Closed) (key : Fin n) :
    s.Twin key (s.representative key) := by
  unfold representative
  cases eq : (List.finRange n).find? (fun j => s.reaches key j && s.reaches j key) with
  | none => exact closed.twin_refl key
  | some result =>
    exact Bool.and_eq_true_iff.mp (List.find?_some (p := fun j => s.reaches key j && s.reaches j key) eq)

theorem Summary.representative_eq (s : Summary n) (closed : s.Closed) (i j : Fin n) :
    s.representative i = s.representative j ↔ s.Twin i j := by
  constructor
  · intro same
    have second := s.representative_twin closed j
    rw [← same] at second
    exact closed.twin_trans (s.representative_twin closed i) second.symm
  · intro twins
    have test : (fun k => s.reaches i k && s.reaches k i) = fun k => s.reaches j k && s.reaches k j := by
      funext k
      apply Bool.eq_iff_iff.mpr
      rw [Bool.and_eq_true_iff,Bool.and_eq_true_iff]
      exact ⟨closed.twin_trans twins.symm,closed.twin_trans twins⟩
    have on : (s.reaches i i && s.reaches i i) = true := by simp [closed.refl i]
    have someMatch : ((List.finRange n).find? (fun k => s.reaches i k && s.reaches k i)).isSome = true :=
      List.find?_isSome.mpr ⟨i,mem_finRange i,on⟩
    obtain ⟨k,found⟩ := Option.isSome_iff_exists.mp someMatch
    have other : (List.finRange n).find? (fun k => s.reaches j k && s.reaches k j) = some k := test ▸ found
    simp [representative,found,other]

def Summary.probes (s : Summary n) (recipes : List (CellRecipe (Fin n))) : List (Fin n) :=
  let requested := ((recipes.map s.reduce).flatMap CellRecipe.sources).map s.representative
  (List.finRange n).filter requested.contains

theorem Summary.mem_probes (s : Summary n) (recipes : List (CellRecipe (Fin n))) (key : Fin n) :
    key ∈ s.probes recipes ↔ ∃ i ∈ (recipes.map s.reduce).flatMap CellRecipe.sources,
      s.representative i = key := by
  simp only [probes,List.mem_filter,mem_finRange,true_and,List.contains_iff_mem,List.mem_map]

/-- One representative per necessary class attains the lower bound, even
    if the competitor may query any of the supplied interface slots. -/
theorem Summary.probes_minimal (s : Summary n) (closed : s.Closed) (good : s.Accepts seed)
    (recipes : List (CellRecipe (Fin n))) :
    let determines := fun observed : List (Fin n) =>
      ∀ a b, s.Accepts a → s.Accepts b → (∀ j ∈ observed, a j = b j) →
        recipes.map (CellRecipe.eval a) = recipes.map (CellRecipe.eval b)
    determines (s.probes recipes) ∧
      ∀ other, determines other → (s.probes recipes).length ≤ other.length := by
  refine ⟨(s.probes_exact closed good recipes _).mpr ?_,?_⟩
  · intro key used
    exact ⟨s.representative key,(s.mem_probes _ _).mpr ⟨key,used,rfl⟩,s.representative_twin closed key⟩
  · intro other determines
    have covers := (s.probes_exact closed good recipes other).mp determines
    have nodup : (s.probes recipes).Nodup := (finRange_distinct _).filter _
    have bound := nodup_length_of_subset (s.probes recipes) (other.map s.representative) nodup
      (fun name occurs => by
        obtain ⟨key,required,rfl⟩ := (s.mem_probes recipes name).mp occurs
        obtain ⟨otherKey,listed,equiv⟩ := covers key required
        exact List.mem_map.mpr ⟨otherKey,listed,((s.representative_eq closed key otherKey).mpr equiv).symm⟩)
    simpa using bound

theorem Summary.Closed.choose_least {s : Summary q} (closed : s.Closed)
    (root : Fin k → Fin q) (input : Fin k → Bool)
    (fits : s.Accepts model) (extendsRoot : ∀ i, model (root i) = input i) :
    let chosen := s.choose root input
    s.Accepts chosen ∧ (∀ i, chosen (root i) = input i) ∧
      ∀ other, s.Accepts other → (∀ i, other (root i) = input i) →
        ∀ key, chosen key = true → other key = true := by
  let chosen := s.choose root input
  have formula (i : Fin q) : chosen i = true ↔
      s.positive.get i = true ∨ ∃ j, input j = true ∧ s.reaches (root j) i = true := by
    simp [chosen,Summary.choose,Summary.reaches,List.any_eq_true,mem_finRange]
  have lower (other : Fin q → Bool) (valid : s.Accepts other) (pins : ∀ i, other (root i) = input i) :
      ∀ key, chosen key = true → other key = true := by
    intro key hit
    rcases (formula key).mp hit with fixed | ⟨j,on,path⟩
    · exact valid.2.1 key fixed
    · exact valid.follow path ((pins j).trans on)
  have retains : ∀ i, chosen (root i) = input i := by
    intro i
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun hit => (extendsRoot i).symm ▸ lower model fits extendsRoot _ hit,
      fun hit => (formula _).mpr (Or.inr ⟨i,hit,closed.refl _⟩)⟩
  refine ⟨⟨fits.1,fun i fixed => (formula i).mpr (Or.inl fixed),?_,?_⟩,retains,lower⟩
  · intro i off
    exact Bool.eq_false_iff.mpr fun hit => Bool.noConfusion
      ((fits.2.2.1 i off).symm.trans (lower model fits extendsRoot _ hit))
  · intro i j edge hit
    apply (formula j).mpr
    rcases (formula i).mp hit with fixed | ⟨p,on,path⟩
    · exact Or.inl (closed.propagateOn fixed edge)
    · exact Or.inr ⟨p,on,closed.trans path edge⟩

structure Projection (clauses : List (Clause (Fin n))) (names : Fin q → Fin n) where
  summary : Summary q
  closed : summary.Closed
  exactModels : ∀ v, summary.Accepts v ↔
    ∃ full : Fin n → Bool, clauses.all (eval full) = true ∧ ∀ j, full (names j) = v j

/-- Reuse local name compression to avoid allocation over the ambient name universe. -/
def Projection.buildLocal (clauses : List (Clause (Fin n))) (names : Fin q → Fin n) : Projection clauses names :=
  ⟨summarizeLocal clauses names,(by unfold summarizeLocal; exact summarize_closed _ _),summarizeLocal_exact clauses names⟩

theorem NamedNetwork.compile_closed (net : NamedNetwork n k) : net.compile.Closed := by
  cases net with
  | leaf clauses expose =>
    unfold NamedNetwork.compile summarizeLocal
    exact summarize_closed _ _
  | join a left right =>
    exact summarize_closed (a.constraints left.compile right.compile) a.keep

/-- Use a second compiled projection tree for the probe names. Its named
    certificate binds it to the same original formula as the witness tree. -/
def Projection.ofNetwork {net : NamedNetwork n q} {names : Fin q → Fin n}
    (certificate : NamedNetwork.Represents n net names clauses) : Projection clauses names :=
  ⟨net.compile,net.compile_closed,NamedNetwork.compile_exact certificate⟩

/-- If the projection contains the root and the target, its local
    propagation computes the same target bit as a certified witness path. -/
theorem Projection.direct_least {net : NamedNetwork n k} {expose : Fin k → Fin n}
    {names : Fin q → Fin n} (projection : Projection clauses names)
    (root : Fin k → Fin q) (sameRoot : ∀ i, names (root i) = expose i)
    (session : Session net.withWitness) (target : Fin q)
    (route : At n net expose clauses address (names target)) :
    session.read address route = projection.summary.choose root session.requested target := by
  obtain ⟨full,valid,edge,least,query⟩ :=
    At.global_least route.represents session.requested session.valid
  have cut (i : Fin k) : (full ∘ names) (root i) = session.requested i := by
    rw [Function.comp_apply,sameRoot]
    exact edge i
  have accepted := (projection.exactModels (full ∘ names)).mpr ⟨full,valid,fun _ => rfl⟩
  obtain ⟨chosenOK,atRoot,below⟩ := projection.closed.choose_least root session.requested accepted cut
  obtain ⟨extension,model,values⟩ := (projection.exactModels _).mp chosenOK
  have atInterface (i : Fin k) : extension (expose i) = session.requested i := by
    rw [← sameRoot]
    exact (values (root i)).trans (atRoot i)
  have equal : full (names target) = projection.summary.choose root session.requested target := by
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun hit => (values target).symm ▸ least _ extension model atInterface hit,
      below _ accepted cut target⟩
  unfold Session.read
  exact Option.some.inj ((Option.some_get _).trans ((query _ _ route).trans (congrArg some equal)))

def projectedRecipes (s : Summary q) (wire : Int → Fin q) (pixels : List Pixel) :
    List (CellRecipe (Fin q)) :=
  let representatives := Vector.ofFn s.representative
  pixels.map fun p => (s.reduce (p.recipe wire)).map representatives.get

theorem projectedRecipes_exact (s : Summary q) (closed : s.Closed) (wire : Int → Fin q)
    (pixels : List Pixel) (v : Fin q → Bool) (fits : s.Accepts v) :
    (projectedRecipes s wire pixels).map (CellRecipe.eval v) =
      pixels.map (fun p => read (v ∘ wire) p.clock p.point) := by
  have chosen : v ∘ (Vector.ofFn s.representative).get = v := by
    funext j
    have index : (Vector.ofFn s.representative).get j = s.representative j := Vector.getElem_ofFn j.isLt
    exact (congrArg v index).trans ((s.representative_twin closed j).agrees fits).symm
  simp only [projectedRecipes,List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,CellRecipe.eval_map,chosen]
  rw [s.reduce_exact v fits,p.recipe_read]

theorem projectedRecipes_sources (s : Summary q) (wire : Int → Fin q) (pixels : List Pixel) :
    (projectedRecipes s wire pixels).flatMap CellRecipe.sources =
      (((pixels.map (fun p => p.recipe wire)).map s.reduce).flatMap CellRecipe.sources).map s.representative := by
  have lookup : (Vector.ofFn s.representative).get = s.representative := by
    funext i
    exact Vector.getElem_ofFn i.isLt
  simp only [projectedRecipes,lookup,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def,
    CellRecipe.sources_map]

def Projection.compileWindow {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (routes : Fin q → ReadName net expose clauses) (projection : Projection clauses (ReadName.key ∘ routes))
    (wire : Int → Fin q) (pixels : List Pixel) : WindowPlan n :=
  WindowPlan.ofRecipes ((projectedRecipes projection.summary wire pixels).map (fun r => r.map routes))

theorem Projection.window_keys {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (routes : Fin q → ReadName net expose clauses) (projection : Projection clauses (ReadName.key ∘ routes))
    (wire : Int → Fin q) (pixels : List Pixel) (key : Fin n) :
    key ∈ (projection.compileWindow routes wire pixels).keys ↔
      key ∈ (projection.summary.probes (pixels.map (fun p => p.recipe wire))).map (ReadName.key ∘ routes) := by
  rw [Projection.compileWindow]
  refine (WindowPlan.ofRecipes_keys _ key).trans ?_
  have names (recipes : List (CellRecipe (Fin q))) :
      ((recipes.map (fun r => r.map routes)).map (fun r => r.map ReadName.key)).flatMap CellRecipe.sources =
        (recipes.flatMap CellRecipe.sources).map (ReadName.key ∘ routes) := by
    simp only [List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def,CellRecipe.sources_map]
  change key ∈ (((projectedRecipes projection.summary wire pixels).map (fun r => r.map routes)).map
    (fun r => r.map ReadName.key)).flatMap CellRecipe.sources ↔ _
  rw [names,projectedRecipes_sources]
  simp only [List.mem_map,Summary.mem_probes]

/-- The interface lower bound applies to the physical outputs themselves.
    A competitor here may read any fixed set of the projected names. -/
theorem Projection.physical_probes {names : Fin q → Fin n}
    (projection : Projection clauses names) (wire : Int → Fin q)
    (pixels : List Pixel) (seedOk : projection.summary.Accepts seed) (observed : List (Fin q)) :
    (∀ a b : Fin n → Bool, clauses.all (eval a) = true → clauses.all (eval b) = true →
      (∀ i ∈ observed, a (names i) = b (names i)) →
      pixels.map (fun p => read (a ∘ names ∘ wire) p.clock p.point) =
        pixels.map (fun p => read (b ∘ names ∘ wire) p.clock p.point)) ↔
      ∀ key ∈ ((pixels.map (fun p => p.recipe wire)).map projection.summary.reduce).flatMap CellRecipe.sources,
        ∃ j ∈ observed, projection.summary.Twin key j := by
  rw [← projection.summary.probes_exact projection.closed seedOk]
  have output (v : Fin q → Bool) :
      (pixels.map (fun p => p.recipe wire)).map (CellRecipe.eval v) =
        pixels.map (fun p => read (v ∘ wire) p.clock p.point) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    exact p.recipe_read wire v
  constructor
  · intro decides a b aOK bOK agree
    obtain ⟨fullA,yesA,atA⟩ := (projection.exactModels a).mp aOK
    obtain ⟨fullB,yesB,atB⟩ := (projection.exactModels b).mp bOK
    rw [output,output,← show fullA ∘ names = a from funext atA,← show fullB ∘ names = b from funext atB]
    exact decides fullA fullB yesA yesB
      (fun i listed => (atA i).trans ((agree i listed).trans (atB i).symm))
  · intro decides a b aOK bOK agree
    have aFits : projection.summary.Accepts (a ∘ names) :=
      (projection.exactModels _).mpr ⟨a,aOK,fun _ => rfl⟩
    have bFits : projection.summary.Accepts (b ∘ names) :=
      (projection.exactModels _).mpr ⟨b,bOK,fun _ => rfl⟩
    exact (output (a ∘ names)).symm.trans ((decides _ _ aFits bFits agree).trans (output (b ∘ names)))

theorem Projection.window_budget {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (routes : Fin q → ReadName net expose clauses) (projection : Projection clauses (ReadName.key ∘ routes))
    (wire : Int → Fin q) (pixels : List Pixel) (seedOk : projection.summary.Accepts seed)
    (observed : List (Fin q))
    (determines : ∀ a b : Fin n → Bool, clauses.all (eval a) = true → clauses.all (eval b) = true →
      (∀ i ∈ observed, a (routes i).key = b (routes i).key) →
      pixels.map (fun p => read (fun i => a (routes (wire i)).key) p.clock p.point) =
        pixels.map (fun p => read (fun i => b (routes (wire i)).key) p.clock p.point)) :
    (projection.compileWindow routes wire pixels).keys.length ≤ observed.length := by
  let recipes := pixels.map (fun p => p.recipe wire)
  have coverage := (projection.physical_probes wire pixels seedOk observed).mp determines
  have enough := (projection.summary.probes_exact projection.closed seedOk recipes observed).mpr coverage
  have lower := (projection.summary.probes_minimal projection.closed seedOk recipes).2 observed enough
  have unique := WindowPlan.ofRecipes_unique
    ((projectedRecipes projection.summary wire pixels).map (fun r => r.map routes))
  have count := nodup_length_of_subset (projection.compileWindow routes wire pixels).keys
    ((projection.summary.probes recipes).map (ReadName.key ∘ routes)) unique
    (fun key present => (projection.window_keys routes wire pixels key).mp present)
  exact Nat.le_trans count (by simpa using lower)

theorem Projection.window_exact {net : NamedNetwork n k} {expose : Fin k → Fin n}
    (routes : Fin q → ReadName net expose clauses) (projection : Projection clauses (ReadName.key ∘ routes))
    (wire : Int → Fin q) (pixels : List Pixel) (session : Session net.withWitness)
    (rep : NamedNetwork.Represents n net expose clauses) :
    (projection.compileWindow routes wire pixels).read net.withWitness session.requested =
      session.window (routes ∘ wire) pixels := by
  obtain ⟨full,valid,_,_,atAddress⟩ := At.global_least rep session.requested session.valid
  rw [Projection.compileWindow,WindowPlan.read_recipes _ _ full atAddress]
  rw [Session.window_exact session (routes ∘ wire) pixels rep]
  let values := full ∘ ReadName.key ∘ routes
  have fits : projection.summary.Accepts values :=
    (projection.exactModels values).mpr ⟨full,valid,fun _ => rfl⟩
  have same := projectedRecipes_exact projection.summary projection.closed wire pixels values fits
  have valuesEq : (CellRecipe.eval (full ∘ ReadName.key) ∘ fun r => CellRecipe.map routes r) =
      CellRecipe.eval values := by
    funext r
    exact CellRecipe.eval_map r routes (full ∘ ReadName.key)
  rw [List.map_map,valuesEq]
  refine same.trans ?_
  apply List.map_congr_left
  intro p _
  change read (values ∘ wire) p.clock p.point = _
  apply congrArg (fun word => read word p.clock p.point)
  funext i
  let route := routes (wire i)
  change full route.key = session.read route.address route.valid
  unfold Session.read
  exact (Option.some.inj ((Option.some_get _).trans (atAddress _ _ route.valid))).symm

end CVLab.HighLifeRowBlocks.Clause

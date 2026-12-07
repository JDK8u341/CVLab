import CVLab.PeriodTwoProjectedPreimage
import CVLab.FrontierWitness
import CVLab.ColumnSweep
import CVLab.PeriodTwoConeMemo
import CVLab.PackedBitRouting

namespace CVLab.PeriodicColumns.ReceiverPreimage

private def frontierRows (pins : List (Point × Bool)) (seed : Config) : Signal 1 :=
  fun y lane =>
    let p : Point := (lane.val,y)
    match pinnedAt pins p with
    | some bit => bit
    | none => seed p

private def makeClause (pins : List (Point × Bool)) (center : Int) (q : Reading k) : LocalClause Point :=
  let sites := (q.initialSites center).filter (fun p => (pinnedAt pins p).isNone)
  let accepts := fun seed => readCell (frontierRows pins seed) (q.site center).2 q.age.val q.lane == q.value
  ⟨sites,accepts,by
    intro a b agree
    unfold accepts
    rw [readCell_exact,readCell_exact]
    have same : agreeWithin q.age.val (q.site center) (place (frontierRows pins a)) (place (frontierRows pins b)) := by
      intro p inside
      let representative : Point := ((residue 1 p.1).val,p.2)
      have supported := q.site_in_cone center p inside
      change (match pinnedAt pins representative with | some bit => bit | none => a representative) =
        (match pinnedAt pins representative with | some bit => bit | none => b representative)
      cases fixed : pinnedAt pins representative with
      | some _ => rfl
      | none =>
        exact agree representative (List.mem_filter.mpr ⟨supported,by simp [fixed]⟩)
    change (evolve highLife q.age.val (place (frontierRows pins a)) (q.site center) == q.value) =
      (evolve highLife q.age.val (place (frontierRows pins b)) (q.site center) == q.value)
    rw [evolve_local highLife q.age.val same]⟩

private theorem clause_holds (pins : List (Point × Bool)) (center : Int) (q : Reading k) (seed : Config) :
    (makeClause pins center q).accepts seed = true ↔ q.Holds center (place (frontierRows pins seed)) := by
  simp only [makeClause,beq_iff_eq,readCell_exact,Reading.Holds,Reading.site]

private abbrev Located (k : Nat) := Int × Reading k

private def locate (base : Int) (word : List (List (Reading k))) : List (Located k) :=
  (List.finRange word.length).flatMap fun i => word[i.val].map (fun q => (base+i.val,q))

private def rowOf (request : Located k) : Int := (request.2.site request.1).2

private def byRow (requests : List (Located k)) : List (Located k) :=
  ColumnSweep.orderBy rowOf requests

private def locatedClause (pins : List (Point × Bool)) (request : Located k) : LocalClause Point :=
  makeClause pins request.1 request.2

private def clauses (pins : List (Point × Bool)) (base : Int) (word : List (List (Reading k))) :
    List (LocalClause Point) :=
  (locate base word).map (locatedClause pins)

private theorem all_clauses (pins : List (Point × Bool)) (base : Int) (word : List (List (Reading k))) (seed : Config) :
    (∀ clause ∈ clauses pins base word, clause.accepts seed = true) ↔
      Fits base word (place (frontierRows pins seed)) := by
  constructor
  · intro good i q requested
    have listed : (base+i.val,q) ∈ locate base word :=
      List.mem_flatMap.mpr ⟨i,mem_finRange i,List.mem_map.mpr ⟨q,requested,rfl⟩⟩
    exact (clause_holds pins (base+i.val) q seed).mp (good _ (List.mem_map_of_mem listed))
  · intro good clause found
    obtain ⟨request,listed,rfl⟩ := List.mem_map.mp found
    obtain ⟨i,_,mapped⟩ := List.mem_flatMap.mp listed
    obtain ⟨q,requested,same⟩ := List.mem_map.mp mapped
    subst request
    exact (clause_holds _ _ _ _).mpr (good i q requested)

structure FrontierProgram where
  pins : List (Point × Bool)
  witness : FrontierWitness.Witness

def FrontierProgram.decode (program : FrontierProgram) : Config :=
  place (frontierRows program.pins (FrontierWitness.read program.witness))

theorem FrontierProgram.periodic (program : FrontierProgram) : Periodic 1 program.decode :=
  place_periodic _

private def compileClauses (pins : List (Point × Bool)) (requests : List (LocalClause Point)) :
    Option FrontierProgram :=
  (FrontierWitness.solve requests).map fun witness => ⟨pins,witness⟩

private theorem compileClauses_sound (pins : List (Point × Bool)) (requests : List (LocalClause Point))
    {program : FrontierProgram} (found : compileClauses pins requests = some program) :
    ∃ witness : FrontierWitness.Witness, program = ⟨pins,witness⟩ ∧
      ∀ q ∈ requests, q.accepts (FrontierWitness.read witness) = true := by
  cases picked : FrontierWitness.solve requests with
  | none => simp [compileClauses,picked] at found
  | some witness =>
    have same : (⟨pins,witness⟩ : FrontierProgram) = program := by
      simpa [compileClauses,picked] using found
    exact ⟨witness,same.symm,FrontierWitness.solve_sound requests picked⟩

/-- Process readings in input order, releasing each site at its last use. -/
def compileFrontier (base : Int) (word : List (List (Reading k))) : Option FrontierProgram :=
  let pins := fixedSites base word
  compileClauses pins (clauses pins base word)

theorem compileFrontier_sound (base : Int) (word : List (List (Reading k)))
    {program : FrontierProgram} (found : compileFrontier base word = some program) :
    Fits base word program.decode := by
  obtain ⟨witness,rfl,good⟩ := compileClauses_sound _ _ found
  exact (all_clauses _ base word (FrontierWitness.read witness)).mp good

theorem compileFrontier_exact (base : Int) (word : List (List (Reading k))) :
    (compileFrontier base word).isSome = true ↔ ∃ seed : Config, Periodic 1 seed ∧ Fits base word seed := by
  constructor
  · intro admitted
    cases found : compileFrontier base word with
    | none => simp [found] at admitted
    | some program => exact ⟨_,program.periodic,compileFrontier_sound base word found⟩
  · rintro ⟨seed,periodic,fits⟩
    let pins := fixedSites base word
    have initial : place (frontierRows pins seed) = seed := by
      funext p
      let representative : Point := ((residue 1 p.1).val,p.2)
      have agrees : seed representative = seed p := congrFun (place_sample seed periodic) p
      change (match pinnedAt pins representative with | some bit => bit | none => seed representative) = seed p
      cases pinned : pinnedAt pins representative with
      | none => exact agrees
      | some bit => exact (pinnedAt_sound base word seed fits representative pinned).symm.trans agrees
    have accepts := (FrontierWitness.solve_exact (clauses pins base word)).mpr
      ⟨seed,(all_clauses pins base word seed).mpr (initial.symm ▸ fits)⟩
    change ((FrontierWitness.solve (clauses pins base word)).map
      (fun witness => FrontierProgram.mk pins witness)).isSome = true
    cases found : FrontierWitness.solve (clauses pins base word) <;> simp_all only [Option.map_none',Option.map_some',Option.isSome_none,Option.isSome_some,Bool.false_eq_true]

theorem compileFrontier_same_admission (base : Int) (word : List (List (Reading k))) :
    (compileFrontier base word).isSome = (compileProjected k base word).isSome :=
  Bool.eq_iff_iff.mpr ((compileFrontier_exact base word).trans (compileProjected_exact k base word).symm)

private def orderedClauses (pins : List (Point × Bool)) (base : Int)
    (word : List (List (Reading k))) : List (LocalClause Point) :=
  (byRow (locate base word)).map (locatedClause pins)

private theorem orderedClauses_perm (pins : List (Point × Bool)) (base : Int)
    (word : List (List (Reading k))) : (orderedClauses pins base word).Perm (clauses pins base word) :=
  (ColumnSweep.orderBy_perm rowOf (locate base word)).map (locatedClause pins)

/-- Process readings by absolute receiver row, keeping their original
addresses and pins. The selected witness can depend on the order. -/
def compileOrderedFrontier (base : Int) (word : List (List (Reading k))) : Option FrontierProgram :=
  let pins := fixedSites base word
  compileClauses pins (orderedClauses pins base word)

theorem compileOrderedFrontier_sound (base : Int) (word : List (List (Reading k)))
    {program : FrontierProgram} (found : compileOrderedFrontier base word = some program) :
    Fits base word program.decode := by
  obtain ⟨witness,rfl,good⟩ := compileClauses_sound _ _ found
  apply (all_clauses _ base word (FrontierWitness.read witness)).mp
  exact fun q listed => good q ((orderedClauses_perm _ base word).mem_iff.mpr listed)

theorem compileOrderedFrontier_same_admission (base : Int) (word : List (List (Reading k))) :
    (compileOrderedFrontier base word).isSome = (compileFrontier base word).isSome := by
  simp only [compileOrderedFrontier,compileFrontier,compileClauses,Option.isSome_map']
  exact FrontierWitness.solve_admission_perm (orderedClauses_perm _ base word)

theorem compileOrderedFrontier_exact (base : Int) (word : List (List (Reading k))) :
    (compileOrderedFrontier base word).isSome = true ↔
      ∃ seed : Config, Periodic 1 seed ∧ Fits base word seed := by
  rw [compileOrderedFrontier_same_admission,compileFrontier_exact]

private def memoClause (pins : List (Point × Bool)) (request : Located k) :
    FrontierWitness.CachedClause (ConeMemo.Cache capacity) where
  clause := locatedClause pins request
  accept seed cache :=
    let (row,updated) := cache.readRow (frontierRows pins seed) (rowOf request) request.2.age.val
    (row.at request.2.lane == request.2.value,updated)
  exact seed cache := by
    change ((cache.readRow (frontierRows pins seed) (rowOf request) request.2.age.val).1.at request.2.lane ==
      request.2.value) = (readCell (frontierRows pins seed) (rowOf request) request.2.age.val request.2.lane ==
      request.2.value)
    rw [ConeMemo.Cache.readRow_exact,readCell_exact]

/-- Row-ordered search sharing cone computations across candidates and
requests. The outgoing cache can be used in another search. -/
def compileMemoFrontier (cache : ConeMemo.Cache capacity) (base : Int) (word : List (List (Reading k))) :
    Option FrontierProgram × ConeMemo.Cache capacity :=
  let pins := fixedSites base word
  let requests := byRow (locate base word)
  let (witness,updated) := FrontierWitness.solveCached cache (requests.map (memoClause pins))
  (witness.map (fun found => ⟨pins,found⟩),updated)

theorem compileMemoFrontier_exact (cache : ConeMemo.Cache capacity) (base : Int) (word : List (List (Reading k))) :
    (compileMemoFrontier cache base word).1 = compileOrderedFrontier base word := by
  unfold compileMemoFrontier compileOrderedFrontier compileClauses orderedClauses
  dsimp only
  rw [FrontierWitness.solveCached_exact,List.map_map]
  rfl

private def coneLayout (pins : List (Point × Bool)) (active fresh : List Point) (bottom : Int)
    (i : Fin (ConeMemo.width age)) : PackedBitRouting.Source :=
  let p := ConeMemo.inputSite bottom i.val
  match pinnedAt pins p with
  | some value => .fixed value
  | none => if fresh.contains p then .added (fresh.idxOf p) else .held (active.idxOf p)

private theorem routed_pack (pins : List (Point × Bool)) (active fresh : List Point) (bottom : Int)
    (age held : Nat) (bits : SiteBits fresh) :
    let plan := PackedBitRouting.plan (coneLayout pins active fresh bottom : Fin (ConeMemo.width age) → _)
    plan.extend (plan.base held) bits.val =
      ConeMemo.pack (frontierRows pins (FrontierWitness.projectedInput active fresh held bits)) bottom age := by
  dsimp only
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases valid : i < ConeMemo.width age
  · let index : Fin (ConeMemo.width age) := ⟨i,valid⟩
    change Nat.testBit _ index.val = _
    rw [PackedBitRouting.plan_bit _ held bits.val index,ConeMemo.pack_bit _ _ _ index]
    simp only [coneLayout,frontierRows,ConeMemo.inputSite,Prod.snd,ConeMemo.inputLane,Fin.val_mk]
    split
    · rfl
    · simp only [FrontierWitness.projectedInput,decodeSites]
      split <;> simp [PackedBitRouting.Source.read, *]
  · have outside := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt valid)
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Fin.isLt _) outside)).trans
      (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Fin.isLt _) outside)).symm

private def keyedClause (pins : List (Point × Bool)) (request : Located k) :
    FrontierWitness.KeyedClause (ConeMemo.Cache capacity) where
  clause := locatedClause pins request
  prepare active :=
    let age := request.2.age.val
    let bottom := rowOf request-(age : Int)
    let fresh := FrontierWitness.freshSites active (locatedClause pins request)
    let layout : Fin (ConeMemo.width age) → _ := coneLayout pins active fresh bottom
    let plan := PackedBitRouting.plan layout
    ⟨ConeMemo.width age,plan.base,fun base bits cache =>
      let (row,updated) := cache.readCode age (plan.extend base bits.val)
      (row.at request.2.lane == request.2.value,updated)⟩
  exact active held bits cache := by
    dsimp only
    rw [routed_pack]
    change ((cache.readRow _ (rowOf request) request.2.age.val).1.at request.2.lane == request.2.value) = _
    rw [ConeMemo.Cache.readRow_exact]
    unfold locatedClause makeClause
    simp only [readCell_exact,rowOf]

structure KeyedCompilation (capacity : Nat) where
  program : Option FrontierProgram
  cache : ConeMemo.Cache capacity
  work : FrontierWitness.SearchWork

/-- Assemble the cone word from packed frontier bits. Allocate a new
witness only after its observation has passed. -/
def compileKeyedFrontier (cache : ConeMemo.Cache capacity) (base : Int) (word : List (List (Reading k))) :
    KeyedCompilation capacity :=
  let pins := fixedSites base word
  let requests := byRow (locate base word)
  let result := FrontierWitness.solveKeyed cache (requests.map (keyedClause pins))
  ⟨result.witness.map (fun found => ⟨pins,found⟩),result.cache,result.work⟩

theorem compileKeyedFrontier_exact (cache : ConeMemo.Cache capacity) (base : Int) (word : List (List (Reading k))) :
    (compileKeyedFrontier cache base word).program = compileOrderedFrontier base word := by
  unfold compileKeyedFrontier compileOrderedFrontier compileClauses orderedClauses
  dsimp only
  rw [FrontierWitness.solveKeyed_exact,List.map_map]
  rfl

/-- For each request, count the bits carried in and the bits newly
introduced. These counts exclude age-zero fixed sites. -/
def frontierProfile (base : Int) (word : List (List (Reading k))) : List (Nat × Nat) :=
  FrontierWitness.profile (clauses (fixedSites base word) base word)

def orderedFrontierProfile (base : Int) (word : List (List (Reading k))) : List (Nat × Nat) :=
  FrontierWitness.profile (orderedClauses (fixedSites base word) base word)

private theorem locatedClause_bounds (pins : List (Point × Bool)) (request : Located k) (p : Point)
    (inside : p ∈ (locatedClause pins request).sites) :
    (p.1 = 0 ∨ p.1 = 1) ∧ rowOf request-(request.2.age.val : Int) ≤ p.2 ∧
      p.2 ≤ rowOf request+(request.2.age.val : Int) :=
  request.2.initialSites_bounds request.1 p (List.mem_filter.mp inside).1

/-- With maximum age `age`, the carried and fresh addresses of a row-ordered
request fit together in a band of `2*age+1` rows in the two-column quotient. -/
theorem orderedFrontierProfile_width (base : Int) (word : List (List (Reading k))) (age : Nat)
    (ages : ∀ i : Fin word.length, ∀ q ∈ word[i.val], q.age.val ≤ age) :
    ∀ count ∈ orderedFrontierProfile base word, count.1+count.2 ≤ 2*(2*age+1) := by
  let pins := fixedSites base word
  let requests := byRow (locate base word)
  have ageOf (q : Located k) (listed : q ∈ requests) : q.2.age.val ≤ age := by
    have located := (ColumnSweep.orderBy_perm rowOf (locate base word)).mem_iff.mp listed
    obtain ⟨i,_,atBlock⟩ := List.mem_flatMap.mp located
    obtain ⟨reading,inWord,rfl⟩ := List.mem_map.mp atBlock
    exact ages i reading inWord
  have sorted : requests.Pairwise (fun a b => rowOf a ≤ rowOf b) :=
    ColumnSweep.orderBy_sorted rowOf (locate base word)
  change ∀ count ∈ FrontierWitness.profile (requests.map (locatedClause pins)), _
  apply FrontierWitness.profile_bounded
  · intro q _
    exact (q.2.initialSites_nodup q.1).filter _
  · intro before q after split
    have inOrder := split ▸ sorted
    have listed : q ∈ requests := by rw [split]; exact List.mem_append_right _ List.mem_cons_self
    have currentAge := ageOf q listed
    refine ⟨twoColumnRows (rowOf q-(age : Int)) (2*age+1),by simp only [twoColumnRows_length,Nat.le_refl],?_⟩
    intro p present
    apply (mem_twoColumnRows _ _ _).mpr
    rcases present with direct | ⟨early,late⟩
    · have ⟨lane,lo,hi⟩ := locatedClause_bounds pins q p direct
      exact ⟨lane,by omega,by omega⟩
    · obtain ⟨left,foundLeft,insideLeft⟩ := early
      obtain ⟨right,foundRight,insideRight⟩ := late
      obtain ⟨a,prior,rfl⟩ := List.mem_map.mp foundLeft
      obtain ⟨b,later,rfl⟩ := List.mem_map.mp foundRight
      have ageA := ageOf a (by rw [split]; exact List.mem_append_left _ prior)
      have ageB := ageOf b (by rw [split]; exact List.mem_append_right _ later)
      have aBelow := inOrder.rel_of_mem_append prior List.mem_cons_self
      have bAbove : rowOf q ≤ rowOf b := by
        rcases List.mem_cons.mp later with rfl | afterQ
        · exact Int.le_refl _
        · exact (List.pairwise_cons.mp (List.pairwise_append.mp inOrder).2.1).1 b afterQ
      have ⟨lane,_,hi⟩ := locatedClause_bounds pins a p insideLeft
      have ⟨_,lo,_⟩ := locatedClause_bounds pins b p insideRight
      exact ⟨lane,by omega,by omega⟩

theorem orderedFrontierProfile_length (base : Int) (word : List (List (Reading k))) :
    (orderedFrontierProfile base word).length = word.flatten.length := by
  simp only [orderedFrontierProfile,FrontierWitness.profile_length,orderedClauses,List.length_map,
    byRow,ColumnSweep.orderBy,List.length_mergeSort,locate,List.length_flatMap,List.length_flatten]
  congr 1
  apply List.ext_getElem
  · simp
  · intro n lhs rhs
    simp only [List.getElem_map,List.getElem_finRange,Fin.coe_cast,Fin.val_mk]

theorem orderedFrontier_candidate_bound (base : Int) (word : List (List (Reading k))) (age : Nat)
    (ages : ∀ i : Fin word.length, ∀ q ∈ word[i.val], q.age.val ≤ age) :
    FrontierWitness.candidateBound (orderedFrontierProfile base word) ≤
      word.flatten.length * 2^(2*(2*age+1)) := by
  rw [← orderedFrontierProfile_length base word]
  exact FrontierWitness.candidateBound_le _ _ (orderedFrontierProfile_width base word age ages)

end CVLab.PeriodicColumns.ReceiverPreimage

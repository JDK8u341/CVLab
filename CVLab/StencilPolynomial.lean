import CVLab.StencilPreimage

namespace CVLab.StencilCompletion

open BooleanPolynomial

private def maskEquals (center : SpacetimeSite) (raw : Mask) : BooleanPolynomial SpacetimeSite :=
  (List.finRange 9).foldr (fun i rest =>
    let cell : SpacetimeSite := (center.1,add center.2 offsets[i])
    .mul (if raw.val.testBit i.val then .var cell else .add (.const true) (.var cell)) rest) (.const true)

private theorem checkMask (center : SpacetimeSite) (raw : Mask) (trace : Trace) :
    (maskEquals center raw).eval trace = true ↔ readMask center.2 (layer trace center.1) = raw := by
  have fold (indices : List (Fin 9)) :
      (indices.foldr (fun i (rest : BooleanPolynomial SpacetimeSite) =>
        let cell : SpacetimeSite := (center.1,add center.2 offsets[i])
        .mul (if raw.val.testBit i.val then .var cell else .add (.const true) (.var cell)) rest)
        (.const true)).eval trace = true ↔
        ∀ i ∈ indices, trace (center.1,add center.2 offsets[i]) = raw.val.testBit i.val := by
    induction indices with
    | nil => simp [eval]
    | cons i rest ih =>
      have field : ((if raw.val.testBit i.val then
          BooleanPolynomial.var (center.1,add center.2 offsets[i])
        else BooleanPolynomial.add (.const true) (.var (center.1,add center.2 offsets[i]))).eval trace) = true ↔
          trace (center.1,add center.2 offsets[i]) = raw.val.testBit i.val := by
        cases h : raw.val.testBit i.val
        · rw [if_neg (by simp [h])]
          change Bool.xor true (trace (center.1,add center.2 offsets[i])) = true ↔ _
          cases trace (center.1,add center.2 offsets[i]) <;> decide
        · rw [if_pos rfl]
          rfl
      simp only [List.foldr_cons,eval,Bool.and_eq_true_iff,field,ih,List.forall_mem_cons]
  rw [maskEquals,fold]
  constructor
  · intro checks
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases bound : i < 9
    · rw [readMask_bit _ _ ⟨i,bound⟩]
      exact checks _ (mem_finRange _)
    · rw [mask_bit_outside _ (by omega : 9 ≤ i),mask_bit_outside _ (by omega : 9 ≤ i)]
  · intro equal i _
    have one := readMask_bit center.2 (layer trace center.1) i
    rw [equal] at one
    exact one.symm

private def polynomialOr {α : Type} (a b : BooleanPolynomial α) : BooleanPolynomial α :=
  .add (.const true) (.mul (.add (.const true) a) (.add (.const true) b))

private theorem polynomialOr_eval {α : Type} (a b : BooleanPolynomial α) (read : α → Bool) :
    (polynomialOr a b).eval read = (a.eval read || b.eval read) := by
  cases one : a.eval read <;> cases two : b.eval read <;> simp [polynomialOr,eval,one,two]

private def labelMasks (high : Bool) (code : Mask) : List Mask :=
  (List.finRange 512).filter fun raw => representative high raw == code

/-- A fixed nine-input predicate over GF(2). Each candidate minterm
    describes a single stencil, independently of ambient board size. -/
def labelPolynomial (high : Bool) (query : TimedRequest) : BooleanPolynomial SpacetimeSite :=
  (labelMasks high query.2.2).foldr
    (fun raw rest => polynomialOr (maskEquals (query.1,query.2.1) raw) rest) (.const false)

set_option maxHeartbeats 2000000 in
theorem labelPolynomial_exact (high : Bool) (query : TimedRequest) (trace : Trace) :
    (labelPolynomial high query).eval trace = true ↔
      representative high (readMask query.2.1 (layer trace query.1)) = query.2.2 := by
  let center := (query.1,query.2.1)
  have fold (masks : List Mask) :
      (masks.foldr (fun raw rest => polynomialOr (maskEquals center raw) rest)
        (.const false)).eval trace = true ↔
        ∃ raw ∈ masks, readMask center.2 (layer trace center.1) = raw := by
    induction masks with
    | nil => simp [eval]
    | cons head tail ih =>
      simp only [List.foldr_cons,polynomialOr_eval,Bool.or_eq_true_iff,checkMask,ih,List.mem_cons]
      constructor
      · rintro (headOK | ⟨raw,listed,eq⟩)
        · exact ⟨head,Or.inl rfl,headOK⟩
        · exact ⟨raw,Or.inr listed,eq⟩
      · rintro ⟨raw,rfl | listed,eq⟩
        · exact Or.inl eq
        · exact Or.inr ⟨raw,listed,eq⟩
  change (labelPolynomial high query).eval trace = true ↔ _
  rw [labelPolynomial,fold]
  simp only [labelMasks,List.mem_filter,mem_finRange,true_and,beq_iff_eq]
  constructor
  · rintro ⟨raw,wanted,equal⟩
    exact (congrArg (representative high) equal).trans wanted
  · intro wanted
    exact ⟨_,wanted,rfl⟩

def layoutPolynomial (high : Bool) (requests : List TimedRequest) : BooleanPolynomial SpacetimeSite :=
  requests.foldr (fun query rest => .mul (labelPolynomial high query) rest) (.const true)

theorem layoutPolynomial_exact (high : Bool) (requests : List TimedRequest) (trace : Trace) :
    (layoutPolynomial high requests).eval trace = true ↔
      ∀ query ∈ requests, representative high (readMask query.2.1 (layer trace query.1)) = query.2.2 := by
  induction requests with
  | nil => simp [layoutPolynomial,eval]
  | cons head tail ih =>
    change ((labelPolynomial high head).eval trace && (layoutPolynomial high tail).eval trace) = true ↔ _
    simp only [Bool.and_eq_true_iff,labelPolynomial_exact,ih,List.forall_mem_cons]

def polynomialRule (high : Bool) : LocalPolynomialRule (rule high) :=
  if h : high = true then h ▸ highLifeLocalPolynomial else
    (Bool.eq_false_iff.mpr h) ▸ lifeLocalPolynomial

/-- Evaluating a timed request uses the existing shared sparse causal
    evaluator. Only the initial assignment is supplied externally. -/
def evaluateTimed (high : Bool) (requests : List TimedRequest) (seed : Config) : Bool :=
  evaluatePlanarCondition (polynomialRule high) (layoutPolynomial high requests) seed

theorem evaluateTimed_exact (high : Bool) (requests : List TimedRequest) (seed : Config) :
    evaluateTimed high requests seed = true ↔ FitsTimed high requests seed := by
  rw [evaluateTimed,evaluatePlanarCondition_exact,layoutPolynomial_exact]
  rfl

theorem timedLocal_synthesis (high : Bool) (requests : List TimedRequest) :
    (∃ seed, FitsTimed high requests seed) ↔
      ∃ trace, (SpacetimeSystem (rule high)).ValidOn
        (fun check => check ∈ planarObservationChecks (layoutPolynomial high requests).variables) trace ∧
        ∀ query ∈ requests, representative high (readMask query.2.1 (layer trace query.1)) = query.2.2 := by
  have equivalence := planarObservationSynthesis_iff (rule high) (layoutPolynomial high requests)
  simpa only [layoutPolynomial_exact,planarTrace,layer,FitsTimed] using equivalence

def timedReadouts (requests : List TimedRequest) : List SpacetimeSite :=
  requests.flatMap fun q => (List.finRange 9).map fun i => (q.1,add q.2.1 offsets[i])

theorem timedReadouts_length (requests : List TimedRequest) :
    (timedReadouts requests).length = 9*requests.length := by
  simp [timedReadouts,List.length_flatMap,List.map_const',Nat.mul_comm]

def timedUpdateSites (requests : List TimedRequest) : List SpacetimeSite :=
  distinctPlanarChecks (timedReadouts requests)

private theorem addSums (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons head rest ih => simp [ih,Nat.add_assoc]

theorem timedUpdateSites_bound (requests : List TimedRequest) :
    (timedUpdateSites requests).length ≤
      (requests.map fun q => 9 * polynomialConeUpdates q.1).sum := by
  refine Nat.le_trans (length_distinctPlanarChecks_le (timedReadouts requests)) ?_
  apply Nat.le_of_eq
  induction requests with
  | nil => rfl
  | cons query tail ih =>
    change (((List.finRange 9).map (fun i => (query.1,add query.2.1 offsets[i])) ++ timedReadouts tail)
      |>.map (fun target => polynomialConeUpdates target.1) |>.sum) = _
    simp only [List.map_append,addSums,List.map_map,Function.comp_def,List.map_cons,List.sum_cons,
      List.map_const',List.length_finRange,List.sum_replicate_nat,ih]

def evaluateTimedSparse (high : Bool) (requests : List TimedRequest) (seed : Config) : Bool :=
  let reads := timedReadouts requests
  let state := sparseCausalObserve (polynomialRule high) (timedUpdateSites requests) reads
    (fun cell => if cell.1 = 0 then seed cell.2 else false)
  requests.all fun query =>
    representative high (readMask query.2.1 (layer state query.1)) == query.2.2

/-- Nine Boolean readouts per label share an update at every coincident
    ancestor. This is an evaluation algorithm for a supplied boundary. -/
theorem evaluateTimedSparse_exact (high : Bool) (requests : List TimedRequest) (seed : Config) :
    evaluateTimedSparse high requests seed = true ↔ FitsTimed high requests seed := by
  let checks := timedUpdateSites requests
  let boundary : Trace := fun cell => if cell.1 = 0 then seed cell.2 else false
  let observed := sparseCausalObserve (polynomialRule high) checks (timedReadouts requests) boundary
  let complete := sparseCausalTrace (polynomialRule high) checks boundary
  have valid : (SpacetimeSystem (rule high)).ValidOn
      (fun check => check ∈ planarObservationChecks (timedReadouts requests)) complete := by
    intro site listed
    change (SpacetimeSystem (rule high)).holds site (sparseCausalTrace _ _ _)
    rw [sparseCausalTrace_sound]
    exact causalTrace_valid (polynomialRule high) checks.contains boundary site
      (List.contains_iff_mem.mpr (mem_distinctPlanarChecks.mpr listed))
  have base : layer complete 0 = seed := by
    funext site
    change sparseCausalTrace (polynomialRule high) checks boundary (0,site) = _
    rw [sparseCausalTrace_sound,causalTrace_unwritten _ _ _ _ rfl]
    rfl
  change (requests.all fun query =>
    representative high (readMask query.2.1 (layer observed query.1)) == query.2.2) = true ↔ _
  simp only [List.all_eq_true,beq_iff_eq,FitsTimed]
  apply forall_congr'
  intro query
  apply forall_congr'
  intro listed
  have equal : readMask query.2.1 (layer observed query.1) =
      readMask query.2.1 (evolve (rule high) query.1 seed) := by
    apply readMask_congr
    intro i
    let target : SpacetimeSite := (query.1,add query.2.1 offsets[i])
    have here : target ∈ timedReadouts requests := List.mem_flatMap.mpr
      ⟨query,listed,List.mem_map.mpr ⟨i,mem_finRange _,rfl⟩⟩
    have actual := planarObservation_sound (rule high) (timedReadouts requests) complete valid target here
    rw [base] at actual
    exact (sparseCausalObserve_sound (polynomialRule high) checks (timedReadouts requests)
      boundary target here).trans actual
  rw [equal]

end CVLab.StencilCompletion

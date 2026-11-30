import CVLab.AffineGate
import CVLab.SignedCausalExamples

namespace CVLab

def mooreInputs (input : Config) (site : Point) : Fin 9 → Bool :=
  Fin.cases (input site) (fun offset : Fin 8 => input (add site (moore.get ⟨offset.val,offset.isLt⟩)))

def mooreTruth (rule : Rule) (inputs : Fin 9 → Bool) : Bool :=
  rule (inputs 0) ((List.finRange 8).countP (fun port => inputs port.succ))

theorem mooreTruth_exact (rule : Rule) (input : Config) (site : Point) :
    mooreTruth rule (mooreInputs input site) = step rule input site := by
  have enumerated : (List.finRange 8).map (fun offset : Fin 8 => moore.get ⟨offset.val,offset.isLt⟩) = moore := by decide +kernel
  have neighbors : ((List.finRange 8).countP (fun offset => mooreInputs input site offset.succ)) =
      neighborCount input site := by
    have reads := congrArg (fun offsets => (offsets.filter (fun d => input (add site d))).length) enumerated
    dsimp only at reads
    rw [List.filter_map,List.length_map] at reads
    simpa only [neighborCount,mooreInputs,Fin.cases_succ,List.countP_eq_length_filter,Function.comp_def] using reads
  change rule (mooreInputs input site 0) _ = _
  rw [neighbors]
  rfl

/-- The fit can be used as a local replacement certificate in the planar
    program whenever the incoming affine wiring is correct. -/
theorem mooreAffineRewrite {names : Nat} (rule : Rule) (incoming : Fin 9 → AffinePort names)
    (readout : AffinePort 9) (found : AffineGate.fit (mooreTruth rule) incoming = some readout)
    (env : Fin names → Bool) (input : Config) (site : Point)
    (reads : ∀ port, (incoming port).eval env = mooreInputs input site port) :
    (readout.subst incoming).eval env = step rule input site := by
  have fitted := AffineGate.fit_sound (mooreTruth rule) incoming found env
  rw [show (fun port => (incoming port).eval env) = mooreInputs input site from funext reads,
    mooreTruth_exact] at fitted
  exact fitted

def parityAffineMooreInputs (port : Fin 9) : AffinePort 2 :=
  match port.val with
  | 1 => (AffinePort.coordinate 0).add (AffinePort.coordinate 1)
  | 2 => AffinePort.coordinate 1
  | 4 => AffinePort.coordinate 0
  | 6 | 7 => AffinePort.constant 2 true
  | _ => AffinePort.constant 2 false

private def bitPair (first second : Bool) (name : Fin 2) : Bool :=
  if name = 0 then first else second

private theorem bitPair_exact (env : Fin 2 → Bool) : bitPair (env 0) (env 1) = env := by
  funext name
  have two := (by decide +kernel : ∀ name : Fin 2, name = 0 ∨ name = 1) name
  rcases two with rfl | rfl <;> rfl

private theorem parityAffineMoore_value (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (env : Fin 2 → Bool) :
    mooreTruth rule (fun port => (parityAffineMooreInputs port).eval env) = false := by
  have checked : ∀ a b : Bool,
      mooreTruth rule (fun port => (parityAffineMooreInputs port).eval (bitPair a b)) = false := by
    rcases supported with rfl | rfl <;> decide +kernel
  simpa only [bitPair_exact] using checked (env 0) (env 1)

/-- The four-check parity example is constant on its exact incoming affine
    subspace. The fit recognizes this even at the full nine-cell stencil. -/
theorem parityAffineMoore_fits (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    (AffineGate.fit (mooreTruth rule) parityAffineMooreInputs).isSome = true := by
  apply AffineGate.fit_complete _ _ (AffinePort.constant 9 false)
  intro env
  simpa only [AffinePort.eval_subst,AffinePort.eval_constant] using (parityAffineMoore_value rule supported env).symm

private def parityIncomingBits (env : Fin 2 → Bool) (name : Bool) : Bool :=
  if name then env 1 else env 0

private def parityWireReads (trace : Trace) (env : Fin 2 → Bool) : Prop :=
  trace (1,(-1,-1)) = Bool.xor (env 0) (env 1) ∧ trace (1,(-1,0)) = env 0 ∧ trace (1,(0,-1)) = env 1

private theorem parityAffineMoore_reads {rule : Rule} (encoding : LocalPolynomialRule rule)
    (env : Fin 2 → Bool)
    (parity : parityWireReads (sparseCausalTrace encoding signedParityChecks
        (fun site => (signedParityBoundary site).eval (parityIncomingBits env))) env)
    (port : Fin 9) :
    let trace := sparseCausalTrace encoding signedParityChecks
        (fun site => (signedParityBoundary site).eval (parityIncomingBits env))
    (parityAffineMooreInputs port).eval env = mooreInputs (layer trace 1) (0,0) port := by
  let trace := sparseCausalTrace encoding signedParityChecks
    (fun site => (signedParityBoundary site).eval (parityIncomingBits env))
  change (parityAffineMooreInputs port).eval env = mooreInputs (layer trace 1) (0,0) port
  change trace (1,(-1,-1)) = _ ∧ trace (1,(-1,0)) = _ ∧ trace (1,(0,-1)) = _ at parity
  rcases parity with ⟨a,b,c⟩
  have fixed (point : Point) (unwritten : causalWritten signedParityChecks.contains (1,point) = false) :
      trace (1,point) = (signedParityBoundary (1,point)).eval (parityIncomingBits env) := by
    unfold trace
    rw [sparseCausalTrace_sound,causalTrace_unwritten encoding _ _ _ unwritten]
  have casesPort := (by decide +kernel : ∀ i : Fin 9,
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) port
  rcases casesPort with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (AffinePort.constant 2 false).eval env = trace (1,(0,0))
    rw [fixed (0,0) (by decide +kernel),AffinePort.eval_constant]
    rfl
  · change ((AffinePort.coordinate 0).add (AffinePort.coordinate 1)).eval env = trace (1,(-1,-1))
    rw [AffinePort.eval_add,AffinePort.eval_variable,AffinePort.eval_variable,a]
  · change (AffinePort.coordinate 1).eval env = trace (1,(0,-1))
    rw [AffinePort.eval_variable,c]
  · change (AffinePort.constant 2 false).eval env = trace (1,(1,-1))
    rw [fixed (1,-1) (by decide +kernel),AffinePort.eval_constant]
    rfl
  · change (AffinePort.coordinate 0).eval env = trace (1,(-1,0))
    rw [AffinePort.eval_variable,b]
  · change (AffinePort.constant 2 false).eval env = trace (1,(1,0))
    rw [fixed (1,0) (by decide +kernel),AffinePort.eval_constant]
    rfl
  · change (AffinePort.constant 2 true).eval env = trace (1,(-1,1))
    rw [fixed (-1,1) (by decide +kernel),AffinePort.eval_constant]
    rfl
  · change (AffinePort.constant 2 true).eval env = trace (1,(0,1))
    rw [fixed (0,1) (by decide +kernel),AffinePort.eval_constant]
    rfl
  · change (AffinePort.constant 2 false).eval env = trace (1,(1,1))
    rw [fixed (1,1) (by decide +kernel),AffinePort.eval_constant]
    rfl

theorem parityAffineMoore_rewrites_trace (env : Fin 2 → Bool) :
    let agrees {rule : Rule} (encoding : LocalPolynomialRule rule) :=
      let trace := sparseCausalTrace encoding signedParityChecks
        (fun site => (signedParityBoundary site).eval (parityIncomingBits env))
      ∃ reading, AffineGate.fit (mooreTruth rule) parityAffineMooreInputs = some reading ∧
        (reading.subst parityAffineMooreInputs).eval env = step rule (layer trace 1) (0,0)
    agrees lifeLocalPolynomial ∧ agrees highLifeLocalPolynomial := by
  let bits := parityIncomingBits env
  have actual := signedParity_constant bits
  have reads {rule : Rule} (encoding : LocalPolynomialRule rule)
      (supported : rule = life ∨ rule = highLife)
      (required : parityWireReads (sparseCausalTrace encoding signedParityChecks
          (fun site => (signedParityBoundary site).eval bits)) env) :
      ∃ reading, AffineGate.fit (mooreTruth rule) parityAffineMooreInputs = some reading ∧
        (reading.subst parityAffineMooreInputs).eval env =
          step rule (layer (sparseCausalTrace encoding signedParityChecks
            (fun site => (signedParityBoundary site).eval bits)) 1) (0,0) := by
    have accepted := parityAffineMoore_fits rule supported
    cases result : AffineGate.fit (mooreTruth rule) parityAffineMooreInputs with
    | none => simp [result] at accepted
    | some reading =>
      exact ⟨reading,rfl,mooreAffineRewrite rule _ _ result env _ _ (parityAffineMoore_reads encoding env required)⟩
  exact ⟨reads lifeLocalPolynomial (Or.inl rfl) ⟨actual.1.1,actual.1.2.1,actual.1.2.2.1⟩,
    reads highLifeLocalPolynomial (Or.inr rfl) ⟨actual.2.1,actual.2.2.1,actual.2.2.2.1⟩⟩

def andAffineMooreInputs (port : Fin 9) : AffinePort 2 :=
  match port.val with
  | 1 => AffinePort.coordinate 0
  | 2 => AffinePort.coordinate 1
  | 7 => AffinePort.constant 2 true
  | _ => AffinePort.constant 2 false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem andAffineMoore_rejects (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    AffineGate.fit (mooreTruth rule) andAffineMooreInputs = none := by
  have table : ∀ a b : Bool,
      mooreTruth rule (fun port => (andAffineMooreInputs port).eval (bitPair a b)) = (a && b) := by
    rcases supported with rfl | rfl <;> decide +kernel
  cases result : AffineGate.fit (mooreTruth rule) andAffineMooreInputs with
  | none => rfl
  | some readout =>
    have evaluates := AffineGate.fit_sound _ _ result
    have evaluated (a b : Bool) : (readout.subst andAffineMooreInputs).eval (bitPair a b) = (a && b) :=
      (evaluates (bitPair a b)).trans (table a b)
    have pair := (readout.subst andAffineMooreInputs).eval_preserves_pairs
      (bitPair false false) (bitPair true true) (bitPair false true) (bitPair true false)
      (by decide +kernel)
    simp only [evaluated] at pair
    contradiction

def evenTripleEquation : AffinePort 3 :=
  ((AffinePort.coordinate 0).add (AffinePort.coordinate 1)).add (AffinePort.coordinate 2)

theorem evenTriple_affine_seam (values : Fin 3 → Bool) :
    (∃ labels, AffineSeamTable.solve 3 [evenTripleEquation] = some labels ∧
      labels.realizable values) ↔ EvenTriple values := by
  rw [AffineSeamTable.solve_iff]
  have balance : ∀ a b c : Bool, Bool.xor (Bool.xor a b) c = false ↔ a = Bool.xor b c := by decide
  simp [evenTripleEquation,balance,EvenTriple,AffinePort.eval_variable]

end CVLab

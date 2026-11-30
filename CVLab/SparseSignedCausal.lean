import CVLab.SignedStencil
import CVLab.SparseCausalProgram
import Std.Data.TreeSet.Lemmas

namespace CVLab

/-- Residual names refer to actual written sites. They occupy a namespace
    disjoint from the external variables of the fragment. -/
abbrev CausalSignedName (Name : Type) := Sum Name SpacetimeSite
abbrev CausalSignedPorts (Name : Type) := SpacetimeSite → SignedPort (CausalSignedName Name)
abbrev CausalSignedTable (Name : Type) := Std.TreeMap SpacetimeSite (SignedPort (CausalSignedName Name))

def causalSignedEnvironment {Name : Type} (bits : Name → Bool) (trace : Trace) :
    CausalSignedName Name → Bool
  | .inl name => bits name
  | .inr site => trace site

def signedCausalStencil {Name : Type} (ports : SpacetimeSite → SignedPort Name) (gate : SpacetimeSite) :
    SignedStencil Name :=
  ⟨ports gate,moore.map fun offset => ports (gate.1,add gate.2 offset)⟩

private theorem signedCausalStencil_eval {Name : Type} (rule : Rule)
    (ports : SpacetimeSite → SignedPort Name) (gate : SpacetimeSite) (bits : Name → Bool) :
    (signedCausalStencil ports gate).eval rule bits =
      step rule (layer (fun site => (ports site).eval bits) gate.1) gate.2 := by
  cases gate
  simp [signedCausalStencil,SignedStencil.eval,step,layer,neighborCount,List.countP_eq_length_filter,List.filter_map,Function.comp_def]

def causalWrittenSites (checks : List SpacetimeSite) : Std.TreeSet SpacetimeSite :=
  Std.TreeSet.ofList (checks.map causalOutput)

theorem causalWrittenSites_iff (checks : List SpacetimeSite) (site : SpacetimeSite) :
    (causalWrittenSites checks).contains site = causalWritten checks.contains site := by
  apply Bool.eq_iff_iff.mpr
  change site ∈ causalWrittenSites checks ↔ causalWritten checks.contains site = true
  simp only [causalWrittenSites,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_map]
  cases site with
  | mk t p =>
    cases t with
    | zero =>
      constructor
      · rintro ⟨⟨t,q⟩,_,same⟩
        have time := congrArg Prod.fst same
        simp [causalOutput] at time
      · intro bad
        contradiction
    | succ previous =>
      simp only [causalWritten,List.contains_iff_mem]
      constructor
      · rintro ⟨⟨t,q⟩,listed,same⟩
        have matchGate : (t,q) = (previous,p) := by
          simpa only [causalOutput,Prod.mk.injEq,Nat.add_one,Nat.succ.injEq] using same
        exact matchGate ▸ listed
      · intro listed
        exact ⟨_,listed,rfl⟩

def signedCausalInputs {Name : Type} (written : Std.TreeSet SpacetimeSite)
    (boundary : SpacetimeSite → SignedPort Name) : CausalSignedPorts Name :=
  fun site => if written.contains site then .lit (.inr site) false
    else (boundary site).subst (fun name => .lit (.inl name) false)

@[nospecialize] def signedCausalValue {Name : Type} [DecidableEq Name] (rule : Rule) (ports : CausalSignedPorts Name)
    (gate : SpacetimeSite) : SignedPort (CausalSignedName Name) :=
  ((signedCausalStencil ports gate).simplify rule).getD (.lit (.inr (causalOutput gate)) false)

@[nospecialize] def runSignedCausalCheck {Name : Type} [DecidableEq Name] (rule : Rule) (base : CausalSignedPorts Name)
    (computed : CausalSignedTable Name) (gate : SpacetimeSite) : CausalSignedTable Name :=
  computed.insert (causalOutput gate) (signedCausalValue rule (readCausalValues base computed) gate)

private theorem signedCausalValue_sound {Name : Type} [DecidableEq Name] (rule : Rule)
    (ports : CausalSignedPorts Name) (bits : Name → Bool) (trace : Trace) (gate : SpacetimeSite)
    (valid : (SpacetimeSystem rule).holds gate trace)
    (describes : ∀ site, (ports site).eval (causalSignedEnvironment bits trace) = trace site) :
    (signedCausalValue rule ports gate).eval (causalSignedEnvironment bits trace) = trace (causalOutput gate) := by
  unfold signedCausalValue
  cases result : (signedCausalStencil ports gate).simplify rule with
  | none => simp [SignedPort.eval,causalSignedEnvironment]
  | some port =>
    have interpreted := (signedCausalStencil ports gate).simplify_sound rule result
      (causalSignedEnvironment bits trace)
    rw [signedCausalStencil_eval,show (fun site => (ports site).eval (causalSignedEnvironment bits trace)) = trace
      from funext describes] at interpreted
    rcases gate with ⟨_,_⟩
    exact interpreted.symm.trans valid.symm

private theorem foldSignedCausal_sound {Name : Type} [DecidableEq Name] (rule : Rule)
    (gates : List SpacetimeSite) (base : CausalSignedPorts Name) (computed : CausalSignedTable Name)
    (bits : Name → Bool) (trace : Trace) (valid : ∀ gate ∈ gates, (SpacetimeSystem rule).holds gate trace)
    (before : ∀ site, (readCausalValues base computed site).eval (causalSignedEnvironment bits trace) = trace site) :
    ∀ site, (readCausalValues base (gates.foldl (runSignedCausalCheck rule base) computed) site).eval
      (causalSignedEnvironment bits trace) = trace site := by
  induction gates generalizing computed with
  | nil => exact before
  | cons gate rest ih =>
    apply ih _ (fun g listed => valid g (List.mem_cons_of_mem _ listed))
    intro site
    unfold runSignedCausalCheck
    rw [readCausalValues_insert]
    by_cases written : site = causalOutput gate
    · subst site
      rw [if_pos rfl]
      exact signedCausalValue_sound rule _ bits trace gate (valid gate List.mem_cons_self) before
    · rw [if_neg written]
      exact before site

def signedCausalStep {Name : Type} [DecidableEq Name] (rule : Rule)
    (ports : CausalSignedPorts Name) (gate : SpacetimeSite) : CausalSignedPorts Name :=
  fun site => if site = causalOutput gate then signedCausalValue rule ports gate else ports site

private theorem signedCausalFold_read {Name : Type} [DecidableEq Name] (rule : Rule)
    (base : CausalSignedPorts Name) (gates : List SpacetimeSite) (computed : CausalSignedTable Name) :
    readCausalValues base (gates.foldl (runSignedCausalCheck rule base) computed) =
      gates.foldl (signedCausalStep rule) (readCausalValues base computed) := by
  induction gates generalizing computed with
  | nil => rfl
  | cons gate rest ih =>
    simp only [List.foldl_cons,ih]
    congr 1
    funext site
    exact readCausalValues_insert base computed _ _ _

/-- Construct the literal summary using one sorted sweep over the sparse
    updates. A result outside the literal domain keeps its residual name. -/
def sparseSignedCausal {Name : Type} [DecidableEq Name] (rule : Rule) (checks : List SpacetimeSite)
    (boundary : SpacetimeSite → SignedPort Name) : CausalSignedPorts Name :=
  let base := signedCausalInputs (causalWrittenSites checks) boundary
  readCausalValues base ((sparseCausalSchedule checks).foldl (runSignedCausalCheck rule base) ∅)

theorem sparseSignedCausal_replay {Name : Type} [DecidableEq Name] (rule : Rule)
    (checks : List SpacetimeSite) (boundary : SpacetimeSite → SignedPort Name) :
    sparseSignedCausal rule checks boundary =
      (sparseCausalSchedule checks).foldl (signedCausalStep rule)
        (fun site => if causalWritten checks.contains site then .lit (.inr site) false
          else (boundary site).subst (fun name => .lit (.inl name) false)) := by
  unfold sparseSignedCausal
  rw [signedCausalFold_read,readCausalValues_empty]
  congr 1
  funext site
  simp only [signedCausalInputs,causalWrittenSites_iff]

theorem sparseSignedCausal_sound {Name : Type} [DecidableEq Name] (rule : Rule)
    (checks : List SpacetimeSite) (boundary : SpacetimeSite → SignedPort Name) (bits : Name → Bool)
    (trace : Trace) (valid : ∀ gate ∈ checks, (SpacetimeSystem rule).holds gate trace)
    (incoming : ∀ site, causalWritten checks.contains site = false → trace site = (boundary site).eval bits) :
    ∀ site, (sparseSignedCausal rule checks boundary site).eval (causalSignedEnvironment bits trace) = trace site := by
  unfold sparseSignedCausal
  apply foldSignedCausal_sound
  · intro gate listed
    apply valid
    simpa only [sparseCausalSchedule,List.mem_mergeSort] using listed
  · rw [readCausalValues_empty]
    intro site
    unfold signedCausalInputs
    rw [causalWrittenSites_iff]
    cases written : causalWritten checks.contains site
    · have imported (name : Name) :
          (SignedPort.lit (.inl name) false : SignedPort (CausalSignedName Name)).eval
            (causalSignedEnvironment bits trace) = bits name := by
        simp [SignedPort.eval,causalSignedEnvironment]
      simpa only [written,Bool.false_eq_true,if_false,SignedPort.eval_subst,imported] using
        (incoming site written).symm
    · simp [SignedPort.eval,causalSignedEnvironment]

theorem sparseSignedCausal_trace {Name : Type} [DecidableEq Name] {rule : Rule}
    (encoding : LocalPolynomialRule rule) (checks : List SpacetimeSite)
    (boundary : SpacetimeSite → SignedPort Name) (bits : Name → Bool) (site : SpacetimeSite) :
    let trace := sparseCausalTrace encoding checks (fun s => (boundary s).eval bits)
    (sparseSignedCausal rule checks boundary site).eval (causalSignedEnvironment bits trace) = trace site := by
  simp only [sparseCausalTrace_sound]
  apply sparseSignedCausal_sound
  · intro gate listed
    exact causalTrace_valid encoding _ _ gate (List.contains_iff_mem.mpr listed)
  · intro s unwritten
    exact causalTrace_unwritten encoding _ _ s unwritten

end CVLab

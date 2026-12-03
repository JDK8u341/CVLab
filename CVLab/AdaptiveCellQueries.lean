import CVLab.FinitePatterns

namespace CVLab.AdaptiveCellQueries

/-- The decoder can compute with its own state. Its only access to the
    unknown plane is the Boolean answer to its chosen point. -/
structure Policy (State Answer : Type) where
  start : State
  next : State → Sum Answer (Point × (Bool → State))

/-- Record the sites actually read. An exhausted budget still permits a
    final answer, provided the policy requests no further cell. -/
def trace (p : Policy State Answer) (f : Config) (s : State) : Nat → List Point × Option Answer
  | 0 => match p.next s with
    | .inl a => ([], some a)
    | .inr _ => ([], none)
  | k+1 => match p.next s with
    | .inl a => ([], some a)
    | .inr (q,more) =>
      let after := trace p f (more (f q)) k
      (q :: after.1, after.2)

theorem trace_length (p : Policy State Answer) (f : Config) (s : State) (budget : Nat) :
    (trace p f s budget).1.length ≤ budget := by
  induction budget generalizing s with
  | zero => cases h : p.next s <;> simp [trace,h]
  | succ k ih =>
    cases h : p.next s with
    | inl a => simp [trace,h]
    | inr req => obtain ⟨q,more⟩ := req; simpa [trace,h] using ih (more (f q))

/-- The second plane follows the same adaptive path and returns the same
    result if it agrees on the sites visited by the first plane. -/
theorem trace_congr (p : Policy State Answer) (f g : Config) (s : State) (budget : Nat)
    (same : ∀ q ∈ (trace p f s budget).1, f q = g q) :
    trace p f s budget = trace p g s budget := by
  induction budget generalizing s with
  | zero => rfl
  | succ k ih =>
    cases h : p.next s with
    | inl a => simp [trace,h]
    | inr req =>
      obtain ⟨q,more⟩ := req
      simp only [trace,h] at same ⊢
      have head := same q List.mem_cons_self
      have tail := ih (more (f q)) (fun r hr => same r (List.mem_cons_of_mem q hr))
      rw [← head,tail]

theorem finished_add (p : Policy State Answer) (f : Config) (s : State) (k extra : Nat)
    (a : Answer) (finished : (trace p f s k).2 = some a) :
    (trace p f s (k+extra)).2 = some a := by
  induction k generalizing s with
  | zero =>
    cases h : p.next s with
    | inl result => cases extra <;> simpa [trace,h] using finished
    | inr step => simp [trace,h] at finished
  | succ k ih =>
    rw [Nat.succ_add]
    cases h : p.next s with
    | inl result => simpa [trace,h] using finished
    | inr step =>
      obtain ⟨q,more⟩ := step
      simp only [trace,h] at finished ⊢
      exact ih _ finished

/-- Transform only the returned answer. In particular, an identifier can be
    computed as data before installing a coordinate decoder that reuses it. -/
def Policy.mapAnswer (p : Policy State A) (g : A → B) : Policy State B where
  start := p.start
  next s := (p.next s).map g id

theorem trace_mapAnswer (p : Policy State A) (g : A → B) (f : Config) (s : State) (k : Nat) :
    trace (p.mapAnswer g) f s k = ((trace p f s k).1,(trace p f s k).2.map g) := by
  induction k generalizing s with
  | zero => cases h : p.next s <;> simp [Policy.mapAnswer,trace,h,Sum.map]
  | succ k ih =>
    cases h : p.next s with
    | inl a => simp [Policy.mapAnswer,trace,h,Sum.map]
    | inr req =>
      obtain ⟨q,more⟩ := req
      have mapped := ih (more (f q))
      simpa [Policy.mapAnswer,trace,h,Sum.map] using
        And.intro (congrArg Prod.fst mapped) (congrArg Prod.snd mapped)

/-- A fixed measurement schedule executed by the same oracle interface.
    Only the current suffix and the answers along this one run are stored. -/
def fixed (sites : List Point) (decode : List Bool → Answer) : Policy (List Point × List Bool) Answer where
  start := (sites,[])
  next state := match state with
    | ([],bits) => .inl (decode bits.reverse)
    | (q::qs,bits) => .inr (q,fun b => (qs,b::bits))

private theorem trace_fixed_aux (sites : List Point) (decode : List Bool → Answer)
    (f : Config) (qs : List Point) (bits : List Bool) :
    trace (fixed sites decode) f (qs,bits) qs.length =
      (qs,some (decode (bits.reverse ++ qs.map f))) := by
  induction qs generalizing bits with
  | nil => simp [trace,fixed]
  | cons q qs ih =>
    let after := trace (fixed sites decode) f (qs,f q :: bits) qs.length
    change (q :: after.1,after.2) = _
    dsimp only [after]
    rw [ih]
    simp [List.append_assoc]

theorem trace_fixed (sites : List Point) (decode : List Bool → Answer) (f : Config) :
    trace (fixed sites decode) f (fixed sites decode).start sites.length =
      (sites,some (decode (sites.map f))) := by
  simpa [fixed] using trace_fixed_aux sites decode f sites []

end CVLab.AdaptiveCellQueries

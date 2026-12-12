import CVLab.FrontSixthManyWitness

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne

open FrontStream (span)
open Universal (RightZero locate)
open Dense

variable {n z : Nat}

/-- Positive one-in-three clauses. A variable can appear in different
    operand positions in arbitrarily many requests. -/
structure Clause (n : Nat) where
  i : Fin n
  j : Fin n
  k : Fin n

def Clause.TrueAt (c : Clause n) (b : Fin n → Bool) :=
  (b c.i).toNat + (b c.j).toNat + (b c.k).toNat = 1

def Satisfies (cs : List (Clause n)) (b : Fin n → Bool) := ∀ c ∈ cs, c.TrueAt b

def Clause.request (c : Clause n) : Request n :=
  ⟨[.action,.action,.action],false,60,
    .node .concat (.cons .here (.cons (.there .here) .nil))
      (.node .concat (.cons .here (.cons (.there (.there (.there .here))) .nil)) (.ret .here)),
    .cons (.var c.i) (.cons (.var c.j) (.cons (.var c.k) .nil)),25⟩

theorem size (c : Clause n) :
    c.request.graph.nodes = 2 ∧ c.request.graph.edges = 4 ∧ c.request.Γ.length = 3 ∧
      c.request.target = 25 := ⟨rfl,rfl,rfl,rfl⟩

theorem holds (c : Clause n) (x : Fin n → Input) :
    c.request.holds x ↔ span (x c.i) + span (x c.j) + span (x c.k) = 25 := by
  change span ((x c.i ++ x c.j) ++ x c.k) = 25 ↔ _
  rw [span_append,span_append]

def bits (x : Fin n → Input) (i : Fin n) := decide (span (x i) = 9)

def payload (b : Fin n → Bool) : Payload n 1 :=
  Vector.ofFn (fun i => BitVec.ofNat 1 (b i).toNat)

def inputs (z : Nat) (b : Fin n → Bool) := materialize (fun _ => z) (payload b)

theorem width (zero : RightZero z) (len : locate z = 8) (b : Fin n → Bool) (i : Fin n) :
    span (inputs z b i) = 8 + (b i).toNat := by
  simp only [inputs,materialize_span,widths,payload,Vector.getElem_ofFn,
    PairMeasure.width,PairMeasure.free,if_pos zero,len]
  cases b i <;> decide

theorem roundtrip (zero : RightZero z) (len : locate z = 8) (b : Fin n → Bool) :
    bits (inputs z b) = b := by
  funext i
  rw [bits,width zero len]
  cases b i <;> decide

theorem verify_exact (zero : RightZero z) (len : locate z = 8)
    (cs : List (Clause n)) (b : Fin n → Bool) :
    verify (cs.map Clause.request) (fun _ => z) (payload b) ↔ Satisfies cs b := by
  rw [verify_iff]
  change Joint _ _ (inputs z b) ↔ _
  have ok : ∀ i, Universal.compile (inputs z b i) = z := materialize_code _ _
  rw [Joint,and_iff_right ok]
  simp only [List.forall_mem_map,holds,width zero len,Satisfies,Clause.TrueAt]
  exact forall_congr' (fun _ => forall_congr' (fun _ => by omega))

/-- Unused variables can have arbitrarily large spans. Every occurrence
    in a satisfied clause has span eight or nine. -/
theorem extract (len : locate z = 8) {cs : List (Clause n)} {x : Fin n → Input}
    (ok : Joint (cs.map Clause.request) (fun _ => z) x) : Satisfies cs (bits x) := by
  have lo (i : Fin n) : 8 ≤ span (x i) := by
    have h := Universal.locate_le (Layout.compile (x i))
    rwa [Universal.forget_compile,ok.1 i,len,Universal.distance,Layout.compile_span] at h
  intro c member
  have sum := (holds c x).mp (ok.2 _ (List.mem_map.mpr ⟨c,member,rfl⟩))
  have bound (i : Fin n) (le : span (x i) ≤ 9) : span (x i) = 8 + (bits x i).toNat := by
    have := lo i
    by_cases nine : span (x i) = 9
    · simp [bits,nine]
    · simp [bits,nine]
      omega
  have := lo c.i
  have := lo c.j
  have := lo c.k
  have h1 := bound c.i (by omega)
  have h2 := bound c.j (by omega)
  have h3 := bound c.k (by omega)
  unfold Clause.TrueAt
  omega

theorem reduction (zero : RightZero z) (len : locate z = 8) (cs : List (Clause n)) :
    Feasible (cs.map Clause.request) (fun _ => z) ↔ ∃ b, Satisfies cs b := by
  constructor
  · rintro ⟨x,ok⟩
    exact ⟨_,extract len ok⟩
  · rintro ⟨b,ok⟩
    exact ⟨_,(verify_iff _ _ _).mp ((verify_exact zero len cs b).mpr ok)⟩

/-- All requests have the same relative output, independently of the
    wiring. On a solution their placement codes are identical as well. -/
theorem identical_output (zero : RightZero z) (c : Clause n) :
    c.request.relative (fun _ => z) = z := zero _

theorem placement (zero : RightZero z) {cs : List (Clause n)} {x : Fin n → Input}
    (ok : Joint (cs.map Clause.request) (fun _ => z) x) {c : Clause n} (member : c ∈ cs) :
    Universal.lift? z 25 = some (Layout.compile (c.request.expand x)) := by
  have h := c.request.lift_output ok.1 (ok.2 _ (List.mem_map.mpr ⟨c,member,rfl⟩))
  rwa [identical_output zero] at h

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne

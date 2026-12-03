import CVLab.AdaptiveCellQueries
import CVLab.MiddleRowInterface

namespace CVLab.AdaptiveCellQueries

/-- Record the returned bits least-significant first, padding the unused
    suffix with zero when the policy returns before spending its budget. -/
def transcriptValue (p : Policy State Answer) (f : Config) (s : State) : Nat → Nat
  | 0 => 0
  | k+1 => match p.next s with
    | .inl _ => 0
    | .inr (q,more) => 2*transcriptValue p f (more (f q)) k + (f q).toNat

theorem transcriptValue_lt (p : Policy State Answer) (f : Config) (s : State) (k : Nat) :
    transcriptValue p f s k < 2^k := by
  induction k generalizing s with
  | zero => simp [transcriptValue]
  | succ k ih =>
    cases h : p.next s with
    | inl a => simp [transcriptValue,h,Nat.two_pow_pos]
    | inr req =>
      obtain ⟨q,more⟩ := req
      have htail := ih (more (f q))
      simp only [transcriptValue,h,Nat.pow_succ]
      cases bit : f q <;> simp [bit] at * <;> omega

/-- Equal padded words from the *same state* produce identical sites and
    answers, including stopping and budget exhaustion. -/
theorem trace_eq_of_transcript (p : Policy State Answer) (f g : Config) (s : State) (k : Nat)
    (same : transcriptValue p f s k = transcriptValue p g s k) :
    trace p f s k = trace p g s k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    cases h : p.next s with
    | inl a => simp [trace,h]
    | inr req =>
      obtain ⟨q,more⟩ := req
      simp only [transcriptValue,h] at same
      have bit : f q = g q := by
        cases hf : f q <;> cases hg : g q <;> simp_all <;> omega
      rw [bit] at same
      have tail := ih (more (g q)) (by omega)
      simp only [trace,h,bit,tail]

/-- Each answer requires a distinct k-bit transcript. The policy's
    internal state, the choice of locations and the answer type are unrestricted. -/
theorem answer_capacity (p : Policy State Answer) (k : Nat) (configs : Fin m → Config)
    (answers : Fin m → Answer) (distinct : ∀ a b, answers a = answers b → a = b)
    (correct : ∀ i, (trace p (configs i) p.start k).2 = some (answers i)) :
    m ≤ 2^k := by
  apply finCode_card_le (fun i => (⟨transcriptValue p (configs i) p.start k,transcriptValue_lt ..⟩ : Fin (2^k)))
  intro a b same
  have equalTrace := trace_eq_of_transcript p (configs a) (configs b) p.start k (congrArg Fin.val same)
  have equalAnswer := congrArg Prod.snd equalTrace
  rw [correct a,correct b] at equalAnswer
  exact distinct a b (Option.some.inj equalAnswer)

end CVLab.AdaptiveCellQueries

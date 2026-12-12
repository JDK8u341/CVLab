import CVLab.FrontSixthResetSchema

-- The packed replays use shared width tables. Check the certificates in order.
set_option Elab.async false

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset

open FrontFifth.History (ShortCode baseAge)
open FrontFifth.History.ShortTail (output)

/-- Reuse the ten pulse samples. One more sixth-line bit at the
    first age distinguishes the extra cases with no elapsed tail. -/
def sample (w : Bool → Fin 4 → Vector Response 7) : Nat :=
  Pulse.observe (fun rule r => (0,w rule r)) + 1024 * (w false 0)[2].2.toNat

private def replay (rule : Bool) (r : Fin 4) (code : ShortCode) : Signature :=
  packedKey r (fun w => (rows rule r)[w.val]) code

private theorem replay_eq (rule : Bool) (r : Fin 4) (code : ShortCode) :
    replay rule r code = key rule (baseAge r) code :=
  packedKey_exact rule r _ (fun w => by simp only [rows,Vector.getElem_ofFn]) code

private def extra (i : Fin 29) : Bool :=
  i == 0 || i == 6 || i == 12 || i == 13

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem extra_exact (i : Fin 29) :
    (window (Pulse.shape i).1 (108+Pulse.a i) false 0)[2].2 = extra i := by
  simp only [window,signal,← replay_eq]
  revert i
  decide +kernel

private def endpoints (j : Fin 7) : Nat :=
  (#v[109,111,115,116,118,120,122] : Vector Nat 7)[j.val]

private def endpointBits (j : Fin 7) : Nat :=
  (#v[8,6,34,12,1096,1032,1288] : Vector Nat 7)[j.val]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem endpoint_exact (j : Fin 7) :
    sample (window 0 (endpoints j)) = endpointBits j := by
  unfold sample Pulse.observe
  simp only [window,signal,← replay_eq]
  revert j
  decide +kernel

private abbrev Index := Sum (Fin 29) (Fin 7)

private def pair : Index → Fin 7 × Nat
  | .inl i => ((Pulse.shape i).1,108+Pulse.a i)
  | .inr j => (0,endpoints j)

private def bits : Index → Nat
  | .inl i => Pulse.patternAt i + 1024 * (extra i).toNat
  | .inr j => endpointBits j

private theorem measured (i : Index) :
    sample (window (pair i).1 (pair i).2) = bits i := by
  cases i with
  | inr j => exact endpoint_exact j
  | inl i =>
    have matchPulse : (fun rule r => ((0 : Fin 7),window (Pulse.shape i).1 (108+Pulse.a i) rule r)) =
        (fun rule (r : Fin 4) => Pulse.sig rule r (11+2*r.val-Pulse.a i) i) := by
      funext rule r
      rw [window,show 119+2*r.val-(108+Pulse.a i) = 11+2*r.val-Pulse.a i by omega]
      rfl
    simp only [pair,bits,sample,matchPulse,Pulse.observed,extra_exact]

private theorem separated (i j : Index) : bits i = bits j → i = j := by
  cases i with
  | inl i => cases j with
    | inl j => revert i j; decide +kernel
    | inr j => revert i j; decide +kernel
  | inr i => cases j with
    | inl j => revert i j; decide +kernel
    | inr j => revert i j; decide +kernel

private theorem lit (i : Index) : bits i ≠ 0 := by
  cases i with
  | inl i => revert i; decide +kernel
  | inr i => revert i; decide +kernel

private theorem covers (h : Fin 7) (a : Nat) (ha : allowed h a) : ∃ i, pair i = (h,a) := by
  let all : List Index := (List.finRange 29).map Sum.inl ++ (List.finRange 7).map Sum.inr
  have full : ∀ h : Fin 7, (bases h).all (fun x => all.any (fun i => pair i == (h,x))) = true := by
    unfold all
    decide +kernel
  obtain ⟨i,_,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp (full h) a ha)
  exact ⟨i,eq_of_beq hit⟩

theorem sample_sep (h j : Fin 7) (a b : Nat) (ha : allowed h a) (hb : allowed j b)
    (eq : sample (window h a) = sample (window j b)) : h = j ∧ a = b := by
  obtain ⟨u,hu⟩ := covers h a ha
  obtain ⟨v,hv⟩ := covers j b hb
  have same : bits u = bits v := by rw [← measured,← measured,hu,hv,eq]
  exact Prod.mk.inj (hu.symm.trans ((congrArg pair (separated u v same)).trans hv))

theorem sample_lit (h : Fin 7) (a : Nat) (ha : allowed h a) : sample (window h a) ≠ 0 := by
  obtain ⟨u,hu⟩ := covers h a ha
  have e := measured u
  rw [hu] at e
  rw [e]
  exact lit u

theorem window_sep (h j : Fin 7) (a b : Nat) (ha : allowed h a) (hb : allowed j b)
    (eq : ∀ rule r, window h a rule r = window j b rule r) : h = j ∧ a = b :=
  sample_sep h j a b ha hb (congrArg sample (funext fun rule => funext (eq rule)))

theorem window_lit (h : Fin 7) (a : Nat) (ha : allowed h a) :
    ¬ ∀ rule r, window h a rule r = signal h 15 rule r := by
  intro dark
  apply sample_lit h a ha
  exact congrArg sample (funext fun rule => funext (dark rule))

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset

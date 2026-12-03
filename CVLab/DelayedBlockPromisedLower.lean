import CVLab.DelayedBlockRectangleAdaptive

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.ProbeComplexity

open AdaptiveCellQueries

/-- The policy needs to identify only planes with at least one active name. -/
def IdentifiesNonempty {high : Bool} (atlas : Atlas high) (n budget : Nat)
    (policy : Policy State Config) : Prop :=
  ∀ (a : Slice n) (t : Nat), (∃ i, member a i = true) →
    (AdaptiveCellQueries.trace policy (renderRule atlas a t) policy.start budget).2 =
      some (renderRule atlas a t)

/-- Two promised singleton scenes agree on an arbitrary short dark transcript.
    Adding a live marker of the first as one extra forbidden observation
    chooses the second with a concrete point separating their full planes. -/
theorem short_promised_twins {high : Bool} (atlas : Atlas high) (n : Nat) (qs : List Point)
    (short : qs.length < 2*n-1) :
    ∃ (i j : Fin n) (s t : Fin 3),
      (∀ q ∈ qs, renderRule atlas (singleton i) s.val q = false) ∧
      (∀ q ∈ qs, renderRule atlas (singleton j) t.val q = false) ∧
      renderRule atlas (singleton i) s.val ≠ renderRule atlas (singleton j) t.val := by
  obtain ⟨i,s,first,_⟩ := short_dark_singleton atlas n qs (by omega)
  let marker := markerSite high s.val i
  have more : (marker :: qs).length < 2*n := by simp only [List.length_cons]; omega
  obtain ⟨j,t,second,_⟩ := short_dark_singleton atlas n (marker :: qs) more
  refine ⟨i,j,s,t,first,fun q hq => second q (List.mem_cons_of_mem _ hq),?_⟩
  intro same
  have live : renderRule atlas (singleton i) s.val marker = true :=
    (renderRule_marker atlas _ _ _).trans ((member_singleton i i).mpr rfl)
  rw [same,second marker List.mem_cons_self] at live
  contradiction

/-- Even though the dark plane is outside the promise, its simulated path
    must be long: two admissible singleton scenes can replay any shorter path. -/
theorem promised_dark_trace_lower {high : Bool} (atlas : Atlas high) (n budget : Nat)
    (policy : Policy State Config) (correct : IdentifiesNonempty atlas n budget policy) :
    2*n-1 ≤ (AdaptiveCellQueries.trace policy (fun _ => false) policy.start budget).1.length := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨i,j,s,t,first,second,ne⟩ := short_promised_twins atlas n _ short
  have replay (k : Fin n) (u : Fin 3)
      (dark : ∀ q ∈ (AdaptiveCellQueries.trace policy (fun _ => false) policy.start budget).1,
        renderRule atlas (singleton k) u.val q = false) :
      (AdaptiveCellQueries.trace policy (fun _ => false) policy.start budget).2 =
        some (renderRule atlas (singleton k) u.val) := by
    have same := trace_congr policy (fun _ => false) (renderRule atlas (singleton k) u.val)
      policy.start budget (fun q hq => (dark q hq).symm)
    exact (congrArg Prod.snd same).trans (correct _ _ ⟨k,(member_singleton k k).mpr rfl⟩)
  exact ne (Option.some.inj ((replay i s first).symm.trans (replay j t second)))

theorem promised_lower {high : Bool} (atlas : Atlas high) (n budget : Nat)
    (policy : Policy State Config) (correct : IdentifiesNonempty atlas n budget policy) :
    2*n-1 ≤ budget :=
  Nat.le_trans (promised_dark_trace_lower atlas n budget policy correct) (trace_length ..)

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.ProbeComplexity

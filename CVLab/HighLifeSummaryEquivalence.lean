import CVLab.HighLifeLeastEvidence

namespace CVLab.HighLifeRowBlocks.Clause.Summary

variable {k : Nat}

private theorem bottom_fits {s : Summary k} (closed : s.Closed) {seed : Fin k → Bool} (valid : s.Accepts seed) :
    s.Accepts s.positive.get := by
  refine ⟨valid.1,fun _ => id,?_,fun _ _ path on => closed.propagateOn on path⟩
  intro i off
  apply Bool.eq_false_iff.mpr
  intro on
  exact Bool.noConfusion ((valid.2.2.1 i off).symm.trans (valid.2.1 i on))

private theorem forces_positive {s : Summary k} (closed : s.Closed) (seed : s.Accepts sample) (i : Fin k) :
    s.positive.get i = true ↔ ∀ v, s.Accepts v → v i = true :=
  ⟨fun pin _ good => good.2.1 i pin,fun all => all _ (bottom_fits closed seed)⟩

private theorem forces_negative {s : Summary k} (closed : s.Closed) (seed : s.Accepts sample) (i : Fin k) :
    s.negative.get i = true ↔ ∀ v, s.Accepts v → v i = false := by
  refine ⟨fun pin _ good => good.2.2.1 i pin,fun all => ?_⟩
  have largest := (closed.available_accepts seed [] (by simp)).1
  simpa [available] using all _ largest

/-- Material implication in every legal valuation, with endpoint pins taken into account. -/
def entailsArrow (s : Summary k) (i j : Fin k) : Bool := s.negative.get i || s.positive.get j || s.reaches i j

theorem entailsArrow_exact {s : Summary k} (closed : s.Closed) (seed : s.Accepts sample) (i j : Fin k) :
    s.entailsArrow i j = true ↔ ∀ v, s.Accepts v → v i = true → v j = true := by
  simp only [entailsArrow,Bool.or_eq_true]
  constructor
  · rintro ((fixed | fixed) | link) v good hit
    · exact Bool.noConfusion ((good.2.2.1 i fixed).symm.trans hit)
    · exact good.2.1 j fixed
    · exact good.follow link hit
  · intro all
    by_cases off : s.negative.get i = true
    · exact Or.inl (Or.inl off)
    by_cases on : s.positive.get j = true
    · exact Or.inl (Or.inr on)
    by_cases link : s.reaches i j = true
    · exact Or.inr link
    exfalso
    have active : s.raiseClass i i = true := by simp [raiseClass,closed.refl]
    have down : s.raiseClass i j = false := by simp [raiseClass,Bool.eq_false_iff.mpr on,Bool.eq_false_iff.mpr link]
    by_cases forced : s.positive.get i = true
    · exact on (all _ (bottom_fits closed seed) forced)
    · exact Bool.noConfusion (down.symm.trans
        (all _ (closed.raise_accepts seed i ⟨Bool.eq_false_iff.mpr forced,Bool.eq_false_iff.mpr off⟩) active))

/-- Boolean entailment between two closed boundary tables. -/
def implies (s t : Summary k) : Bool :=
  !s.consistent || (t.consistent && (List.finRange k).all (fun i =>
    (!t.positive.get i || s.positive.get i) && (!t.negative.get i || s.negative.get i) &&
    (List.finRange k).all (fun j => !t.reaches i j || s.entailsArrow i j)))

theorem implies_exact {s t : Summary k} (left : s.Closed) (right : t.Closed) :
    s.implies t = true ↔ ∀ v, s.Accepts v → t.Accepts v := by
  have entail (p q : Bool) : (!p || q) = true ↔ (p = true → q = true) := by cases p <;> cases q <;> decide
  by_cases existsModel : s.consistent = true
  · obtain ⟨seed,seedOk⟩ := left.consistent_exact.mp existsModel
    unfold implies
    simp only [existsModel,Bool.not_true,Bool.false_or,Bool.and_eq_true_iff,List.all_eq_true,mem_finRange,true_implies,entail]
    constructor
    · rintro ⟨consistent,checks⟩ v good
      have ⟨w,valid⟩ := right.consistent_exact.mp consistent
      exact ⟨valid.1,fun i fixed => good.2.1 i ((checks i).1.1 fixed),
        fun i fixed => good.2.2.1 i ((checks i).1.2 fixed),
        fun i j link on => (entailsArrow_exact left seedOk i j).mp ((checks i).2 j link) v good on⟩
    · intro all
      refine ⟨right.consistent_exact.mpr ⟨seed,all _ seedOk⟩,fun i => ⟨⟨?_,?_⟩,?_⟩⟩
      · exact fun pin => (forces_positive left seedOk i).mpr (fun v good => (all v good).2.1 i pin)
      · exact fun pin => (forces_negative left seedOk i).mpr (fun v good => (all v good).2.2.1 i pin)
      · exact fun j path => (entailsArrow_exact left seedOk i j).mpr (fun v good => (all v good).follow path)
  · simp [implies,Bool.eq_false_iff.mpr existsModel]
    exact fun v accepted => (existsModel (left.consistent_exact.mpr ⟨v,accepted⟩)).elim

def equivalent (s t : Summary k) : Bool := s.implies t && t.implies s

theorem equivalent_exact {s t : Summary k} (left : s.Closed) (right : t.Closed) :
    s.equivalent t = true ↔ ∀ v, s.Accepts v ↔ t.Accepts v := by
  rw [equivalent,Bool.and_eq_true_iff,implies_exact left right,implies_exact right left]
  exact ⟨fun ⟨go,back⟩ v => ⟨go v,back v⟩,fun same => ⟨fun v => (same v).mp,fun v => (same v).mpr⟩⟩

end CVLab.HighLifeRowBlocks.Clause.Summary

namespace CVLab.HighLifeRowBlocks.Clause

/-- Reuse a cached root for boundary checks when the edited interface has the same models. -/
def SummaryPath.updateRoot (path : SummaryPath h k) (cached : Summary k) (before after : Summary h) : Summary k × Nat :=
  if before.equivalent after then (cached,0) else (path.plug after,path.reads)

theorem SummaryPath.updateRoot_exact (path : SummaryPath h k) (cached : Summary k) (before after : Summary h)
    (oldClosed : before.Closed) (newClosed : after.Closed)
    (valid : ∀ v, cached.Accepts v ↔ (path.plug before).Accepts v) (v : Fin k → Bool) :
    (path.updateRoot cached before after).1.Accepts v ↔ (path.plug after).Accepts v := by
  unfold updateRoot
  split
  · rename_i same
    exact (valid v).trans (path.plug_congr before after ((Summary.equivalent_exact oldClosed newClosed).mp same) v)
  · rfl

end CVLab.HighLifeRowBlocks.Clause

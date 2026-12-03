import CVLab.NamedDownwardFactors

namespace CVLab.NamedLiteralClosure

open NamedDownwardFactors (allows)

abbrev Literal (α : Type) := α × Bool

def flip (l : Literal α) : Literal α := (l.1,!l.2)

def Holds (w : α → Bool) (l : Literal α) := w l.1 = l.2

/-- A binary Boolean clause can be read as either of two contrapositive implications. -/
structure Rules (α : Type) where
  implies : Literal α → Literal α → Prop
  contrapose : ∀ {a b}, implies a b → implies (flip b) (flip a)

def Legal (r : Rules α) (w : α → Bool) := ∀ a b, r.implies a b → Holds w a → Holds w b

def Models (r : Rules α) (p : α → Fin 3) (w : α → Bool) := (∀ i, allows (p i) (w i) = true) ∧ Legal r w

def Complete (r : Rules α) (p : α → Fin 3) :=
  ∀ i b, allows (p i) b = true → ∃ w, Models r p w ∧ w i = b

def digit (b : Bool) : Fin 3 := if b then 2 else 1

theorem allows_digit (b v : Bool) : allows (digit b) v = (v == b) := by decide +revert

/-- A request's consequences include the request, follow all implications,
    and hold in every legal model satisfying the request. -/
structure Consequences (r : Rules α) (request : Literal α) (f : Literal α → Prop) : Prop where
  own : f request
  closed : ∀ {a b}, f a → r.implies a b → f b
  sound : ∀ w, Legal r w → Holds w request → ∀ l, f l → Holds w l

def Touched (f : Literal α → Prop) (i : α) := ∃ b, f (i,b)

/-- The concrete updater may store these overwrites in any representation. -/
structure Writes (f : Literal α → Prop) (old new : α → Fin 3) : Prop where
  set : ∀ i b, f (i,b) → new i = digit b
  keep : ∀ i, ¬ Touched f i → new i = old i

private theorem flip_of_miss (w : α → Bool) (l : Literal α) (h : ¬ Holds w l) : Holds w (flip l) := by
  rcases l with ⟨i,b⟩
  change w i = !b
  cases v : w i <;> cases b <;> simp_all [Holds]

private theorem clash (w : α → Bool) (l : Literal α) (a : Holds w l) (b : Holds w (flip l)) : False := by
  change w l.1 = !l.2 at b
  rw [a] at b
  cases h : l.2 <;> simp [h] at b

/-- Keep a former witness outside the consequences and copy a witness for the
    request inside. Contraposition verifies implications crossing the boundary. -/
private theorem repair {r : Rules α} {req : Literal α} {f} (facts : Consequences r req f)
    {w v : α → Bool} (valid : Legal r w) (donor : Legal r v) (hit : Holds v req) :
    ∃ out, Legal r out ∧ (∀ i, Touched f i → out i = v i) ∧ (∀ i, ¬ Touched f i → out i = w i) := by
  classical
  let out i := if Touched f i then v i else w i
  have forced {l} (h : f l) : Holds out l := by
    have touched : Touched f l.1 := ⟨_,h⟩
    simpa [out,Holds,touched] using facts.sound v donor hit l h
  have recover {l : Literal α} (t : Touched f l.1) (h : Holds out l) : f l := by
    obtain ⟨b,fb⟩ := t
    have atName : out l.1 = b := forced fb
    have eq : b = l.2 := atName.symm.trans h
    change f (l.1,l.2)
    rw [← eq]; exact fb
  refine ⟨out,?_,fun i h => if_pos h,fun i h => if_neg h⟩
  intro a b edge yes
  by_cases ta : Touched f a.1
  · exact forced (facts.closed (recover ta yes) edge)
  by_cases tb : Touched f b.1
  · apply Classical.byContradiction
    intro miss
    exact clash out a yes (forced (facts.closed (recover (l := flip b) tb (flip_of_miss out b miss)) (r.contrapose edge)))
  · have prior : Holds w a := by simpa [Holds,out,ta] using yes
    simpa [Holds,out,tb] using valid a b edge prior

/-- One accepted literal changes exactly the formerly free digits forced by
    its implication closure. All other marginal answers keep their witnesses. -/
theorem condition {r : Rules α} {req : Literal α} {f} {old new : α → Fin 3}
    (facts : Consequences r req f) (edits : Writes f old new) (prior : Complete r old)
    (allowed : allows (old req.1) req.2 = true) :
    Complete r new ∧ ∀ w, Models r new w ↔ Models r old w ∧ Holds w req := by
  classical
  obtain ⟨v,model,hit⟩ := prior _ _ allowed
  have inside {i b} (h : f (i,b)) : v i = b := facts.sound v model.2 hit _ h
  have subset (i b) (ok : allows (new i) b = true) : allows (old i) b = true := by
    by_cases t : Touched f i
    · obtain ⟨a,fixed⟩ := t
      have eq : b = a := by simpa [edits.set i a fixed,allows_digit] using ok
      simpa only [eq,inside fixed] using (show allows (old i) (v i) = true from model.1 i)
    · simpa only [edits.keep i t] using ok
  constructor
  · intro i b ok
    obtain ⟨w,oldModel,atName⟩ := prior i b (subset i b ok)
    obtain ⟨out,legal,within,away⟩ := repair facts oldModel.2 model.2 hit
    have agree (j) (h : Touched f j) : allows (new j) (out j) = true := by
      obtain ⟨a,fixed⟩ := h
      rw [edits.set j a fixed,allows_digit,within j ⟨_,fixed⟩,inside fixed]
      simp
    refine ⟨out,⟨fun j => ?_,legal⟩,?_⟩
    · by_cases t : Touched f j
      · exact agree j t
      · rw [edits.keep j t,away j t]; exact oldModel.1 j
    · by_cases t : Touched f i
      · obtain ⟨a,fixed⟩ := t
        have eq : b = a := by simpa [edits.set i a fixed,allows_digit] using ok
        exact (within i ⟨_,fixed⟩).trans ((inside fixed).trans eq.symm)
      · exact (away i t).trans atName
  · intro w
    constructor
    · rintro ⟨domains,legal⟩
      exact ⟨⟨fun i => subset i _ (domains i),legal⟩,by
        simpa [edits.set _ _ facts.own,allows_digit,Holds] using domains req.1⟩
    · rintro ⟨⟨domains,legal⟩,read⟩
      refine ⟨fun i => ?_,legal⟩
      by_cases t : Touched f i
      · obtain ⟨a,fixed⟩ := t
        have value : w i = a := facts.sound w legal read _ fixed
        simp [edits.set i a fixed,allows_digit,value]
      · simpa [edits.keep i t] using domains i

end CVLab.NamedLiteralClosure

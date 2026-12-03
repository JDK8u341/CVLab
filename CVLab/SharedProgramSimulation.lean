import CVLab.SharedProgram

namespace CVLab.SharedProgram

universe u

variable {Kind : Type u} {A B : Kind → Type u} {Op : List Kind → Kind → Type u}

def Args.Related (rel : ∀ k, A k → B k → Prop) : {ks : List Kind} → Args A ks → Args B ks → Prop
  | [],.nil,.nil => True
  | _::_,.cons a as,.cons b bs => rel _ a b ∧ Args.Related rel as bs

private theorem related_reads (rel : ∀ k, A k → B k → Prop) (a : Env A Γ) (b : Env B Γ)
    (agree : ∀ {k} (r : Ref Γ k), rel k (a.lookup r) (b.lookup r)) (refs : Args (Ref Γ) ks) :
    Args.Related rel (refs.map (fun r => a.lookup r)) (refs.map (fun r => b.lookup r)) := by
  induction refs with
  | nil => trivial
  | cons r rs ih => exact ⟨agree r,ih⟩

/-- The same bound references select related values in the two evaluators.
    Only primitive instructions need a representation-specific proof. -/
theorem Program.eval_related (rel : ∀ k, A k → B k → Prop)
    (first : Interpreter Op A) (second : Interpreter Op B)
    (primitive : ∀ {ks k} (op : Op ks k) (as : Args A ks) (bs : Args B ks),
      Args.Related rel as bs → rel k (first op as) (second op bs))
    (p : Program Op Γ k) (a : Env A Γ) (b : Env B Γ)
    (agree : ∀ {j} (r : Ref Γ j), rel j (a.lookup r) (b.lookup r)) :
    rel k (p.eval first a) (p.eval second b) := by
  induction p with
  | ret ref => exact agree ref
  | node op refs body ih =>
    apply ih
    intro key ref
    cases ref with
    | here => exact primitive op _ _ (related_reads rel a b agree refs)
    | there old => exact agree old

end CVLab.SharedProgram

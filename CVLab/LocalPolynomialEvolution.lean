import CVLab.BooleanPolynomial
import CVLab.Locality

namespace CVLab

open BooleanPolynomial

/-- One symbolic update is shared everywhere in the plane. Its input names
    are displacements from the updated site. -/
structure LocalPolynomialRule (rule : Rule) where
  formula : BooleanPolynomial Point
  stencil : ∀ offset ∈ formula.variables, within 1 (0,0) offset
  sound : ∀ input p, formula.eval (fun offset => input (add p offset)) = step rule input p

private def neighborPolynomial (degree : Nat) : BooleanPolynomial Point :=
  elementary (moore.map BooleanPolynomial.var) degree

private theorem neighborPolynomial_sound (degree : Nat) (input : Config) (p : Point) :
    (neighborPolynomial degree).eval (fun offset => input (add p offset)) =
      parity (choose (neighborCount input p) degree) := by
  rw [neighborPolynomial,eval_elementary,List.filter_map,List.length_map]
  rfl

private theorem neighborPolynomial_stencil (degree : Nat) {offset : Point}
    (listed : offset ∈ (neighborPolynomial degree).variables) : within 1 (0,0) offset := by
  obtain ⟨term,available,depends⟩ := elementary_variables _ _ listed
  obtain ⟨d,present,rfl⟩ := List.mem_map.mp available
  have equal : offset = d := List.mem_singleton.mp depends
  subst offset
  exact moore_bounds present

private def lifePolynomial : BooleanPolynomial Point :=
  .add (.add (neighborPolynomial 3) (neighborPolynomial 7))
    (.mul (.var (0,0)) (.add
      (.add (neighborPolynomial 2) (neighborPolynomial 3))
      (.add (neighborPolynomial 6) (neighborPolynomial 7))))

private theorem lifePolynomial_sound (input : Config) (p : Point) :
    lifePolynomial.eval (fun offset => input (add p offset)) = step life input p := by
  have center : add p (0,0) = p := by apply Prod.ext <;> simp [add]
  rw [step_eq_anf]
  simp only [lifePolynomial,eval,neighborPolynomial_sound,center,← parity_add]
  unfold step lifeANF
  simp only [birthDegrees,correctionDegrees,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  cases live : input p
  · simp only [live,Bool.false_and,Bool.xor_false,bit,Bool.false_eq_true,if_false,Nat.zero_mul,Nat.add_zero]
    apply Bool.eq_iff_iff.mpr
    simp [parity]
  · simp only [live,Bool.true_and,bit,if_true,Nat.one_mul,← parity_add,Nat.add_assoc]
    apply Bool.eq_iff_iff.mpr
    simp [parity]

private theorem lifePolynomial_stencil (offset : Point) (listed : offset ∈ lifePolynomial.variables) :
    within 1 (0,0) offset := by
  simp only [lifePolynomial,variables,List.mem_append,List.mem_singleton] at listed
  rcases listed with (three | seven) | center | (two | three) | six | seven
  all_goals first | exact neighborPolynomial_stencil _ (by assumption) | rw [center]; decide

def lifeLocalPolynomial : LocalPolynomialRule life :=
  ⟨lifePolynomial,lifePolynomial_stencil,lifePolynomial_sound⟩

private def highLifePolynomial : BooleanPolynomial Point :=
  .add lifePolynomial (.mul (.add (.const true) (.var (0,0)))
    (.add (neighborPolynomial 6) (neighborPolynomial 7)))

private theorem highLifePolynomial_sound (input : Config) (p : Point) :
    highLifePolynomial.eval (fun offset => input (add p offset)) = step highLife input p := by
  have center : add p (0,0) = p := by apply Prod.ext <;> simp [add]
  rw [step_eq_highLife_anf]
  simp only [highLifePolynomial,eval,lifePolynomial_sound,neighborPolynomial_sound,center,← parity_add]
  unfold step highLifeANF
  rw [← life_eq_anf (input p) ⟨neighborCount input p,neighborCount_bound input p⟩]
  have correction (center living : Bool) (extra : Nat) :
      Bool.xor living (Bool.xor true center && parity extra) =
        parity (bit living + bit (!center)*extra) := by
    rw [parity_add,parity_bit]
    cases center <;> simp [bit,parity]
  rw [correction]
  apply Bool.eq_iff_iff.mpr
  simp [parity]

private theorem highLifePolynomial_stencil (offset : Point)
    (listed : offset ∈ highLifePolynomial.variables) : within 1 (0,0) offset := by
  simp only [highLifePolynomial,variables,List.mem_append,List.mem_singleton,List.not_mem_nil,false_or] at listed
  rcases listed with lifeSites | center | six | seven
  · exact lifePolynomial_stencil _ lifeSites
  · rw [center]
    decide
  · exact neighborPolynomial_stencil _ six
  · exact neighborPolynomial_stencil _ seven

def highLifeLocalPolynomial : LocalPolynomialRule highLife :=
  ⟨highLifePolynomial,highLifePolynomial_stencil,highLifePolynomial_sound⟩

namespace LocalPolynomialRule

variable {rule : Rule}

def pullback (encoding : LocalPolynomialRule rule) (observable : BooleanPolynomial Point) :
    BooleanPolynomial Point :=
  observable.subst fun p => encoding.formula.subst fun offset => .var (add p offset)

theorem eval_pullback (encoding : LocalPolynomialRule rule) (observable : BooleanPolynomial Point)
    (input : Config) :
    (encoding.pullback observable).eval input = observable.eval (step rule input) := by
  simp only [pullback,eval_subst,eval,encoding.sound]

def pullbackTime (encoding : LocalPolynomialRule rule) : Nat → BooleanPolynomial Point → BooleanPolynomial Point
  | 0, observable => observable
  | t+1, observable => encoding.pullbackTime t (encoding.pullback observable)

theorem eval_pullbackTime (encoding : LocalPolynomialRule rule) (time : Nat)
    (observable : BooleanPolynomial Point) (input : Config) :
    (encoding.pullbackTime time observable).eval input = observable.eval (evolve rule time input) := by
  induction time generalizing observable with
  | zero => rfl
  | succ t ih => rw [pullbackTime,ih,eval_pullback,evolve]

end LocalPolynomialRule

end CVLab

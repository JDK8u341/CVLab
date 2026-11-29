import CVLab.Algebra

namespace CVLab

abbrev Point := Int × Int
abbrev Config := Point → Bool
abbrev Rule := Bool → Nat → Bool

def moore : List Point :=
  [(-1,-1), (0,-1), (1,-1), (-1,0), (1,0), (-1,1), (0,1), (1,1)]

def add (p d : Point) : Point := (p.1 + d.1, p.2 + d.2)
def sub (p d : Point) : Point := (p.1 - d.1, p.2 - d.2)

def neighborCount (x : Config) (p : Point) : Nat :=
  (moore.filter fun d => x (add p d)).length

theorem neighborCount_bound (x : Config) (p : Point) : neighborCount x p < 9 := by
  have h := List.length_filter_le (p := fun d => x (add p d)) moore
  change neighborCount x p ≤ 8 at h
  omega

def step (r : Rule) (x : Config) : Config := fun p => r (x p) (neighborCount x p)

theorem step_eq_newton (x : Config) : step life x = step lifeNewton x := by
  funext p
  exact life_eq_newton (x p) ⟨neighborCount x p, neighborCount_bound x p⟩

theorem step_eq_anf (x : Config) : step life x = step lifeANF x := by
  funext p
  exact life_eq_anf (x p) ⟨neighborCount x p, neighborCount_bound x p⟩

theorem step_eq_highLife_anf (x : Config) : step highLife x = step highLifeANF x := by
  funext p
  exact highLife_eq_anf (x p) ⟨neighborCount x p, neighborCount_bound x p⟩

def shift (d : Point) (x : Config) : Config := fun p => x (sub p d)

theorem sub_add_eq_add_sub (p a d : Point) : sub (add p a) d = add (sub p d) a := by
  apply Prod.ext <;> simp [add, sub] <;> omega

theorem step_shift (r : Rule) (x : Config) (d : Point) :
    step r (shift d x) = shift d (step r x) := by
  funext p
  simp [step, shift, neighborCount, sub_add_eq_add_sub]

def evolve (r : Rule) : Nat → Config → Config
  | 0, x => x
  | n + 1, x => step r (evolve r n x)

theorem evolve_add (r : Rule) (m n : Nat) (x : Config) :
    evolve r (m + n) x = evolve r n (evolve r m x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.add_succ, evolve, ih]

theorem evolve_shift (r : Rule) (n : Nat) (x : Config) (d : Point) :
    evolve r n (shift d x) = shift d (evolve r n x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [evolve, ih, step_shift]

theorem evolve_eq_of_step_eq {r s : Rule} (h : ∀ x, step r x = step s x)
    (n : Nat) (x : Config) : evolve r n x = evolve s n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [evolve, ih, h]

theorem evolve_eq_anf (n : Nat) (x : Config) : evolve life n x = evolve lifeANF n x :=
  evolve_eq_of_step_eq step_eq_anf n x

theorem evolve_eq_newton (n : Nat) (x : Config) :
    evolve life n x = evolve lifeNewton n x :=
  evolve_eq_of_step_eq step_eq_newton n x

theorem evolve_eq_highLife_anf (n : Nat) (x : Config) :
    evolve highLife n x = evolve highLifeANF n x :=
  evolve_eq_of_step_eq step_eq_highLife_anf n x

def returns (r : Rule) (period : Nat) (d : Point) (x : Config) : Prop :=
  evolve r period x = shift d x

theorem repeat_return (r : Rule) {period : Nat} {d : Point} {x : Config}
    (h : returns r period d x) (t : Nat) :
    evolve r (period + t) x = shift d (evolve r t x) := by
  rw [evolve_add, h, evolve_shift]

end CVLab

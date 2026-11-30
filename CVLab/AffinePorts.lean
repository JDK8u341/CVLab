import CVLab.SignedPorts

namespace CVLab

/-- An affine Boolean expression on a finite typed boundary. The coefficient
    vector is kept reduced modulo two during addition and substitution. -/
structure AffinePort (size : Nat) where
  mask : Vector Bool size
  offset : Bool

namespace AffinePort

variable {size : Nat}

def coeff (row : AffinePort size) (name : Fin size) : Bool := row.mask[name.val]

def constant (size : Nat) (value : Bool) : AffinePort size :=
  ⟨Vector.ofFn fun _ => false,value⟩

def coordinate (name : Fin size) : AffinePort size :=
  ⟨Vector.ofFn fun other => decide (other = name),false⟩

def add (first second : AffinePort size) : AffinePort size :=
  ⟨Vector.ofFn fun name => Bool.xor (first.coeff name) (second.coeff name),
    Bool.xor first.offset second.offset⟩

@[simp] theorem coeff_add (first second : AffinePort size) (name : Fin size) :
    (first.add second).coeff name = Bool.xor (first.coeff name) (second.coeff name) := by
  simp [add,coeff]

def evalTerms (row : AffinePort size) (bits : Fin size → Bool) (names : List (Fin size)) : Bool :=
  names.foldr (fun name rest => Bool.xor (row.coeff name && bits name) rest) row.offset

def eval (row : AffinePort size) (bits : Fin size → Bool) : Bool :=
  row.evalTerms bits (List.finRange size)

private theorem evalTerms_add (first second : AffinePort size) (bits : Fin size → Bool)
    (names : List (Fin size)) :
    (first.add second).evalTerms bits names = Bool.xor (first.evalTerms bits names) (second.evalTerms bits names) := by
  induction names with
  | nil => rfl
  | cons name rest ih =>
    simp only [evalTerms,List.foldr_cons,coeff_add] at ih ⊢
    rw [ih]
    have law : ∀ a b v x y : Bool, Bool.xor ((Bool.xor a b) && v) (Bool.xor x y) =
      Bool.xor (Bool.xor (a && v) x) (Bool.xor (b && v) y) := by decide
    exact law _ _ _ _ _

@[simp] theorem eval_add (first second : AffinePort size) (bits : Fin size → Bool) :
    (first.add second).eval bits = Bool.xor (first.eval bits) (second.eval bits) :=
  evalTerms_add first second bits _

private theorem evalTerms_no_coeff (row : AffinePort size) (bits : Fin size → Bool) (names : List (Fin size))
    (zero : ∀ name ∈ names, row.coeff name = false) : row.evalTerms bits names = row.offset := by
  induction names with
  | nil => rfl
  | cons head tail ih =>
    simp only [evalTerms,List.foldr_cons]
    rw [zero head List.mem_cons_self]
    simpa only [Bool.false_and,Bool.false_xor,evalTerms] using ih (fun name listed => zero name (List.mem_cons_of_mem _ listed))

theorem eval_no_coeff (row : AffinePort size) (bits : Fin size → Bool)
    (zero : ∀ name, row.coeff name = false) : row.eval bits = row.offset :=
  evalTerms_no_coeff row bits _ (fun name _ => zero name)

@[simp] theorem eval_constant (size : Nat) (value : Bool) (bits : Fin size → Bool) :
    (constant size value).eval bits = value :=
  eval_no_coeff _ _ (fun name => by simp [coeff,constant])

private theorem finRange_mem (name : Fin size) : name ∈ List.finRange size :=
  List.mem_ofFn.mpr ⟨name,rfl⟩

private theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ordered same
  rw [List.getElem_finRange,List.getElem_finRange] at same
  have equal := congrArg Fin.val same
  change i = j at equal
  omega

private theorem evalTerms_variable (target : Fin size) (bits : Fin size → Bool) (names : List (Fin size))
    (distinct : names.Nodup) :
    (coordinate target).evalTerms bits names = (if target ∈ names then bits target else false) := by
  induction names with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    simp only [evalTerms,List.foldr_cons] at ih ⊢
    rw [ih rest]
    by_cases selected : head = target
    · subst head
      simp [coeff,coordinate,fresh]
    · simp [coeff,coordinate,selected,Ne.symm selected]

@[simp] theorem eval_variable (name : Fin size) (bits : Fin size → Bool) :
    (coordinate name).eval bits = bits name := by
  rw [eval,evalTerms_variable _ _ _ (finRange_nodup size),if_pos (finRange_mem name)]

/-- Affine substitution from one finite typed boundary to another. -/
def subst {input : Nat} (row : AffinePort size) (bind : Fin size → AffinePort input) : AffinePort input :=
  (List.finRange size).foldr
    (fun name rest => if row.coeff name then (bind name).add rest else rest) (constant input row.offset)

theorem eval_subst {input : Nat} (row : AffinePort size) (bind : Fin size → AffinePort input)
    (bits : Fin input → Bool) :
    (row.subst bind).eval bits = row.eval (fun name => (bind name).eval bits) := by
  unfold subst
  change _ = row.evalTerms (fun name => (bind name).eval bits) (List.finRange size)
  generalize List.finRange size = names
  induction names with
  | nil =>
    change (constant input row.offset).eval bits = row.offset
    exact eval_constant _ _ _
  | cons head rest ih =>
    simp only [List.foldr_cons,evalTerms] at ih ⊢
    cases chosen : row.coeff head <;> simp [chosen,ih]

def flipped (name : Fin size) (bits : Fin size → Bool) (key : Fin size) : Bool :=
  if key = name then !bits key else bits key

private theorem evalTerms_flip (row : AffinePort size) (name : Fin size) (bits : Fin size → Bool)
    (names : List (Fin size)) (distinct : names.Nodup) :
    row.evalTerms (flipped name bits) names =
      Bool.xor (row.evalTerms bits names) (if name ∈ names then row.coeff name else false) := by
  induction names with
  | nil => simp [evalTerms]
  | cons head tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    simp only [evalTerms,List.foldr_cons] at ih ⊢
    rw [ih rest]
    by_cases selected : head = name
    · subst head
      simp only [flipped,if_pos rfl,fresh,if_false,List.mem_cons,or_true,true_or,if_true,Bool.xor_false]
      have law : ∀ a b c : Bool, Bool.xor (a && !b) c = Bool.xor (Bool.xor (a && b) c) a := by decide
      exact law _ _ _
    · simp [flipped,selected,Ne.symm selected,Bool.xor_assoc]

theorem eval_flip (row : AffinePort size) (name : Fin size) (bits : Fin size → Bool) :
    row.eval (flipped name bits) = Bool.xor (row.eval bits) (row.coeff name) := by
  rw [eval,eval,evalTerms_flip _ _ _ _ (finRange_nodup size),if_pos (finRange_mem name)]

@[simp] theorem eval_zero (row : AffinePort size) : row.eval (fun _ => false) = row.offset := by
  unfold eval evalTerms
  induction (List.finRange size) with
  | nil => rfl
  | cons head tail ih => simpa [List.foldr_cons,Bool.false_xor] using ih

/-- An affine expression preserves equality of pairwise XOR sums. -/
theorem eval_preserves_pairs (row : AffinePort size) (a b c d : Fin size → Bool)
    (same : ∀ name, Bool.xor (a name) (b name) = Bool.xor (c name) (d name)) :
    Bool.xor (row.eval a) (row.eval b) = Bool.xor (row.eval c) (row.eval d) := by
  unfold eval
  induction (List.finRange size) with
  | nil => rfl
  | cons head tail ih =>
    simp only [evalTerms,List.foldr_cons] at ih ⊢
    have swap : ∀ x xa xb xc xd u v w z : Bool, Bool.xor xa xb = Bool.xor xc xd →
        Bool.xor u v = Bool.xor w z →
        Bool.xor (Bool.xor (x && xa) u) (Bool.xor (x && xb) v) =
          Bool.xor (Bool.xor (x && xc) w) (Bool.xor (x && xd) z) := by decide
    exact swap _ _ _ _ _ _ _ _ _ (same head) ih

theorem eval_injective {first second : AffinePort size} (equal : ∀ bits, first.eval bits = second.eval bits) :
    first = second := by
  have offsets : first.offset = second.offset := by simpa only [eval_zero] using equal (fun _ => false)
  have coefficients (name : Fin size) : first.coeff name = second.coeff name := by
    have derivative := equal (flipped name (fun _ => false))
    rw [eval_flip,eval_flip,eval_zero,eval_zero,offsets] at derivative
    exact Bool.xor_right_inj.mp derivative
  have entries : first.mask = second.mask := by
    apply Vector.ext
    intro i inside
    exact coefficients ⟨i,inside⟩
  cases first
  cases second
  congr

theorem subst_assoc {middle input : Nat} (row : AffinePort size) (child : Fin size → AffinePort middle)
    (outer : Fin middle → AffinePort input) :
    (row.subst child).subst outer = row.subst (fun name => (child name).subst outer) := by
  apply eval_injective
  intro bits
  simp only [eval_subst]

def pivot (row : AffinePort size) : Option (Fin size) :=
  (List.finRange size).find? row.coeff

theorem pivot_some {row : AffinePort size} {name : Fin size} (chosen : row.pivot = some name) :
    row.coeff name = true := List.find?_some chosen

theorem pivot_none {row : AffinePort size} (empty : row.pivot = none) (name : Fin size) :
    row.coeff name = false := Bool.eq_false_iff.mpr (List.find?_eq_none.mp empty name (finRange_mem name))

def eliminating (row equation : AffinePort size) (name : Fin size) : AffinePort size :=
  if row.coeff name then row.add equation else row

def zeroAt (equation : AffinePort size) (name : Fin size) (bits : Fin size → Bool) : Fin size → Bool :=
  if equation.eval bits then flipped name bits else bits

theorem zeroAt_zero (equation : AffinePort size) (name : Fin size) (bits : Fin size → Bool)
    (selected : equation.coeff name = true) : equation.eval (equation.zeroAt name bits) = false := by
  unfold zeroAt
  cases value : equation.eval bits <;> simp [value,selected,eval_flip]

theorem eliminating_eval (row equation : AffinePort size) (name : Fin size) (bits : Fin size → Bool) :
    (row.eliminating equation name).eval bits = row.eval (equation.zeroAt name bits) := by
  unfold eliminating zeroAt
  cases value : equation.eval bits <;> cases coefficient : row.coeff name <;>
    simp [value,coefficient,eval_flip,Bool.xor_comm]

theorem eliminating_coeff (row equation : AffinePort size) (name : Fin size)
    (selected : equation.coeff name = true) : (row.eliminating equation name).coeff name = false := by
  unfold eliminating
  cases marked : row.coeff name <;> simp [marked,selected]

end AffinePort

end CVLab

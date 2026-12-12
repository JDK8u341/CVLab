import CVLab.FrontSixthPairMeasure
import CVLab.FrontSixthRightZero
import CVLab.NonnegativePair

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

open SharedProgram
open FrontFifth.History.OrdinalActionProgram (Kind)
open Graph (Value)
open NaturalGraph (runPlaced runRelative)
open Universal (distance forget locate lift? lift_some RightZero)

variable {Γ : List Kind}

/-- Rigid variables have zero effective weight. This same function
    restricts a proposed extension of such a variable to zero. -/
def free (z n : Nat) := if RightZero z then n else 0

def width (z i : Nat) := locate z + free z i

private theorem valid (z i : Nat) : (lift? z (width z i)).isSome := by
  rw [Universal.lift_iff,width,free]
  split <;> simp

/-- A total parametrization of the entire fibre of z. -/
def atIndex (z i : Nat) := (lift? z (width z i)).get (valid z i)

theorem atIndex_ok (z i : Nat) :
    forget (atIndex z i) = z ∧ distance (atIndex z i) = width z i :=
  (lift_some _ _ _).mp (Option.some_get (valid z i)).symm

theorem inverse (hit : forget x = z) : width z (distance x - locate z) = distance x := by
  have h : (lift? z (distance x)).isSome := by
    rw [(lift_some _ _ x).mpr ⟨hit,rfl⟩]; rfl
  rw [Universal.lift_iff] at h
  unfold width free
  split <;> split at h <;> first | contradiction | omega

theorem onto (hit : forget x = z) : atIndex z (distance x - locate z) = x := by
  obtain ⟨act,len⟩ := atIndex_ok z (distance x - locate z)
  exact Universal.joint_injective (act.trans hit.symm) (len.trans (inverse hit))

def Plan.base (p : Plan) (a b : Nat) := p.atWidth (locate a) (locate b)

theorem Plan.formula (p : Plan) (a b i j : Nat) :
    p.atWidth (width a i) (width b j) =
      p.base a b + (free a p.left*i + free b p.right*j) := by
  rw [width,width,atWidth_add,base,Nat.add_assoc]
  simp only [free]
  split <;> split <;> simp

def Plan.Feasible (p : Plan) (a b target x y : Nat) : Prop :=
  forget x = a ∧ forget y = b ∧ p.atWidth (distance x) (distance y) = target

theorem Plan.reduce (p : Plan) (a b target : Nat) :
    (∃ x y, p.Feasible a b target x y) ↔
      p.base a b ≤ target ∧
        ∃ i j, free a p.left*i + free b p.right*j = target - p.base a b := by
  constructor
  · rintro ⟨x,y,ax,by',len⟩
    have eq := p.formula a b (distance x - locate a) (distance y - locate b)
    rw [inverse ax,inverse by',len] at eq
    exact ⟨by omega,distance x - locate a,distance y - locate b,by omega⟩
  · rintro ⟨small,i,j,eq⟩
    obtain ⟨ax,hx⟩ := atIndex_ok a i
    obtain ⟨by',hy⟩ := atIndex_ok b j
    exact ⟨_,_,ax,by',by rw [hx,hy,p.formula,eq,Nat.add_sub_of_le small]⟩

/-- Only the two effective multiplicities enter the Euclidean algorithm.
    The result is a pair of compatible layout codes for the two inputs. -/
def Plan.solve? (p : Plan) (a b target : Nat) : Option (Nat × Nat) :=
  if p.base a b ≤ target then
    (NonnegativePair.solve? (free a p.left) (free b p.right) (target - p.base a b)).map
      (fun ij => (atIndex a ij.1,atIndex b ij.2))
  else none

theorem Plan.exact (p : Plan) (a b target : Nat) :
    (p.solve? a b target).isSome ↔ ∃ x y, p.Feasible a b target x y := by
  rw [p.reduce,solve?]
  split
  · rename_i small
    simp only [Option.isSome_map',NonnegativePair.exact,small,true_and]
  · rename_i bad
    simp [bad]

theorem Plan.indices (p : Plan) (hit : p.solve? a b target = some (x,y)) :
    p.base a b ≤ target ∧ ∃ i j,
      NonnegativePair.solve? (free a p.left) (free b p.right) (target-p.base a b) = some (i,j) ∧
      atIndex a i = x ∧ atIndex b j = y := by
  unfold solve? at hit
  split at hit
  · obtain ⟨⟨i,j⟩,eq,h⟩ := Option.map_eq_some'.mp hit
    exact ⟨by assumption,i,j,eq,Prod.mk.inj h⟩
  · contradiction

theorem Plan.sound (p : Plan) (hit : p.solve? a b target = some (x,y)) :
    p.Feasible a b target x y := by
  obtain ⟨small,i,j,eq,rfl,rfl⟩ := p.indices hit
  obtain ⟨ax,hx⟩ := atIndex_ok a i
  obtain ⟨by',hy⟩ := atIndex_ok b j
  exact ⟨ax,by',by rw [hx,hy,p.formula,NonnegativePair.sound eq,Nat.add_sub_of_le small]⟩

theorem Plan.least (p : Plan) (hit : p.solve? a b target = some (x,y))
    (other : p.Feasible a b target u v) : distance x ≤ distance u := by
  obtain ⟨_,i,j,eq,rfl,rfl⟩ := p.indices hit
  obtain ⟨left,right,len⟩ := other
  have f := p.formula a b (distance u - locate a) (distance v - locate b)
  rw [inverse left,inverse right,len] at f
  have le := NonnegativePair.least (u := distance u - locate a) (v := distance v - locate b) eq (by omega)
  rw [(atIndex_ok _ _).2]
  have lo := Universal.locate_le u
  rw [left] at lo
  unfold width free
  split <;> omega

def solve? (graph : Program (ActionProgram.Op high t) (.action :: .action :: Γ) .action)
    (codes : Env (Value Nat) Γ) (a b target : Nat) : Option (Nat × Nat) :=
  (plan graph codes).solve? a b target

theorem solve_exact (graph : Program (ActionProgram.Op high t) (.action :: .action :: Γ) .action)
    (codes : Env (Value Nat) Γ) (a b target : Nat) :
    (solve? graph codes a b target).isSome ↔ ∃ x y, forget x = a ∧ forget y = b ∧
      distance (runPlaced graph (.cons x (.cons y codes))) = target := by
  simp only [solve?,Plan.exact,Plan.Feasible,plan_eq]

theorem solve_output (graph : Program (ActionProgram.Op high t) (.action :: .action :: Γ) .action)
    (codes : Env (Value Nat) Γ) (hit : solve? graph codes a b target = some (x,y)) :
    forget x = a ∧ forget y = b ∧
      lift? (runRelative graph (.cons a (.cons b (Multiplicity.mapEnv forget codes)))) target =
        some (runPlaced graph (.cons x (.cons y codes))) := by
  obtain ⟨left,right,len⟩ := (plan graph codes).sound hit
  exact ⟨left,right,lift_output graph codes left right len⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

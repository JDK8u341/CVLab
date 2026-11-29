import Std

namespace CVLab

def life (center : Bool) (neighbors : Nat) : Bool :=
  neighbors == 3 || (center && neighbors == 2)

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def countIndicator (target n : Nat) : Int :=
  ((List.range 9).map fun degree =>
    if target ≤ degree then
      (-1 : Int) ^ (degree - target) * (choose degree target) * (choose n degree)
    else 0).sum

def bit (b : Bool) : Nat := if b then 1 else 0

def lifeNewton (center : Bool) (neighbors : Nat) : Bool :=
  countIndicator 3 neighbors + bit center * countIndicator 2 neighbors == 1

def birthDegrees : List Nat := [3, 7]
def correctionDegrees : List Nat := [2, 3, 6, 7]

def lifeANF (center : Bool) (neighbors : Nat) : Bool :=
  let birth := (birthDegrees.map (choose neighbors)).sum
  let correction := (correctionDegrees.map (choose neighbors)).sum
  (birth + bit center * correction) % 2 == 1

def highLife (center : Bool) (neighbors : Nat) : Bool :=
  life center neighbors || (!center && neighbors == 6)

def highLifeANF (center : Bool) (neighbors : Nat) : Bool :=
  let extra := choose neighbors 6 + choose neighbors 7
  (bit (lifeANF center neighbors) + bit (!center) * extra) % 2 == 1

set_option maxRecDepth 10000 in
theorem newton_value (center : Bool) (n : Fin 9) :
    countIndicator 3 n + bit center * countIndicator 2 n = (bit (life center n) : Int) := by
  exact (by decide : ∀ (center : Bool) (n : Fin 9),
    countIndicator 3 n + bit center * countIndicator 2 n = (bit (life center n) : Int))
    center n

set_option maxRecDepth 10000 in
theorem life_eq_newton (center : Bool) (n : Fin 9) : life center n = lifeNewton center n := by
  exact (by decide : ∀ (center : Bool) (n : Fin 9), life center n = lifeNewton center n) center n

set_option maxRecDepth 10000 in
theorem life_eq_anf (center : Bool) (n : Fin 9) : life center n = lifeANF center n := by
  exact (by decide : ∀ (center : Bool) (n : Fin 9), life center n = lifeANF center n) center n

set_option maxRecDepth 10000 in
theorem highLife_eq_anf (center : Bool) (n : Fin 9) : highLife center n = highLifeANF center n := by
  exact (by decide : ∀ (center : Bool) (n : Fin 9), highLife center n = highLifeANF center n) center n

end CVLab

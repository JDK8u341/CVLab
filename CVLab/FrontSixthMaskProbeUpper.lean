import CVLab.FrontSixthMaskLookahead

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Engine.Probe

open ContiguousSeam.CountTransfer (Pair)

structure Test where
  suffix : List Bool
  entrance : Pair
  exit : Pair

def read (i : Fin 94) (t : Test) :=
  Priority.Code.route i (Priority.Code.rank t.suffix) t.entrance t.exit

/-- Fix all probes before seeing any answers. Ten probes pin the exit
    immediately, one skips a single window, and four skip two windows. -/
def fifteen : List Test :=
  let a : Pair := (false,false)
  let b : Pair := (true,false)
  let c : Pair := (false,true)
  let d : Pair := (true,true)
  [⟨[],a,a⟩,⟨[],a,b⟩,⟨[],a,c⟩,⟨[],a,d⟩,
   ⟨[],b,a⟩,⟨[],b,b⟩,⟨[],b,c⟩,⟨[],b,d⟩,
   ⟨[],c,a⟩,⟨[],c,b⟩,⟨[false],c,b⟩,
   ⟨[false,false],a,a⟩,⟨[false,false],b,a⟩,
   ⟨[false,false],c,a⟩,⟨[false,false],d,a⟩]

theorem fifteen_length : fifteen.length = 15 := rfl

theorem fifteen_short : ∀ t ∈ fifteen, t.suffix.length ≤ 2 := by
  simp [fifteen]

/-- Failure has its own digit, distinct from the four successful pairs. -/
private def digit : Option Pair → Nat
  | none => 0
  | some (x,y) => 1 + x.toNat + 2*y.toNat

def signature (i : Fin 94) : Nat :=
  (fifteen.map (read i)).foldr (fun v n => digit v + 5*n) 0

set_option maxHeartbeats 0 in
private theorem distinct : ((List.finRange 94).map signature).Nodup := by
  decide +kernel

theorem signature_injective {i j : Fin 94} (eq : signature i = signature j) : i = j := by
  let xs := (List.finRange 94).map signature
  have len (k : Fin 94) : k.val < xs.length := by simp [xs]
  have atIndex (k : Fin 94) : xs[k.val]'(len k) = signature k := by simp [xs]
  have ne := List.pairwise_iff_getElem.mp distinct
  rcases Nat.lt_trichotomy i.val j.val with lt|e|gt
  · exact False.elim (ne _ _ (len i) (len j) lt ((atIndex i).trans (eq.trans (atIndex j).symm)))
  · exact Fin.ext e
  · exact False.elim (ne _ _ (len j) (len i) gt ((atIndex j).trans (eq.symm.trans (atIndex i).symm)))

theorem fifteen_sep (i j : Fin 94) (h : ∀ t ∈ fifteen, read i t = read j t) : i = j := by
  apply signature_injective
  rw [signature,signature,List.map_congr_left h]

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Engine.Probe

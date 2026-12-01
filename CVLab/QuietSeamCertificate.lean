import CVLab.QuietSeamLocal
import CVLab.FiniteBoard

namespace CVLab.CausalColumnSeam.QuietProbe

def pairIndex (a b : Bool) : Fin 4 :=
  ⟨bit a+2*bit b,by cases a <;> cases b <;> decide⟩

def stateIndex (a b : Row) : Nat := a.val*8+b.val

def member (set : Nat) (a b : Row) : Bool := set.testBit (stateIndex a b)

private def leftRow (i : Nat) : Row :=
  Fin.ofNat' 8 (i/8)

private def rightRow (i : Nat) : Row :=
  Fin.ofNat' 8 (i%8)

private theorem rows_roundtrip (b c : Row) :
    leftRow (stateIndex b c) = b ∧ rightRow (stateIndex b c) = c :=
  (by decide +kernel : ∀ b c : Row, leftRow (stateIndex b c) = b ∧ rightRow (stateIndex b c) = c) b c

def successors (high : Bool) (count set : Nat) : Nat :=
  packBits (fun i => (List.finRange 8).any fun a =>
    member set a (leftRow i) && accepts high a (leftRow i) (rightRow i) count) 0 64

theorem successors_contains (high : Bool) (count set : Nat) (b c : Row) :
    member (successors high count set) b c = true ↔
      ∃ a : Row, member set a b = true ∧ accepts high a b c count = true := by
  unfold successors member at ⊢
  have fits : stateIndex b c < 64 := by
    have x := b.isLt
    have y := c.isLt
    unfold stateIndex
    omega
  rw [testBit_packBits]
  simp only [Nat.zero_le,Nat.zero_add,true_and,if_pos fits,(rows_roundtrip b c).1,
    (rows_roundtrip b c).2,List.any_eq_true,Bool.and_eq_true_iff,mem_finRange,true_and]

private def included (smaller larger : Nat) : Bool := (smaller &&& larger) == smaller

private theorem included_contains (m n : Nat) (subset : included m n = true) (a b : Row)
    (inside : member m a b = true) : member n a b = true := by
  have eq : (m &&& n) = m := beq_iff_eq.mp subset
  have bits := congrArg (fun x : Nat => x.testBit (stateIndex a b)) eq
  unfold member at inside ⊢
  simpa only [Nat.testBit_and,inside,Bool.true_and] using bits

/-- For each of the four seam pairs, retain a collection of masks of
    reachable two-row exterior states. Inclusion is sufficient for extending
    the prefix, so the checker needs only the minimal reachable masks. -/
private def highLifeMasks : Vector (List Nat) 4 :=
  #v[[43980465548800, 69277822924326, 18066111564152712, 144165767254960128, 144165801082023432, 144166866770738944],
     [25769803878, 3444563867502, 60481729476134, 60610578571622, 60619168506158],
     [53880374245121, 56075119310609, 60473139618048, 317758861555456, 337550079235857, 36089270158505728],
     [73014444049, 1129576403319, 18691706064913, 18695992639761]]

private def lifeMasks : Vector (List Nat) 4 :=
  #v[[43980465548800, 69277822924326, 18066111564152712, 144165767254960128, 144165801082023432, 144166866770755328],
     [25769803878, 3444563867502, 60481729476134, 60610578571622, 60619168506158],
     [53880365856513, 56075110922001, 60473139541760, 60473139618048, 317758861555456, 337550070847249],
     [73014444049, 1129576403319, 18691697676305, 18695992639761]]

private def basis (high : Bool) (i : Fin 4) : List Nat :=
  (if high then highLifeMasks else lifeMasks).get i

def bases (high a b : Bool) := basis high (pairIndex a b)

def closureCheck (high a b c : Bool) : Bool :=
  (bases high a b).all fun mask =>
    let next := successors high (tripleCount a b c) mask
    (bases high b c).any fun offered => included offered next

private theorem closure_checked (high a b c : Bool) : closureCheck high a b c = true := by
  cases high <;> cases a <;> cases b <;> cases c <;> decide +kernel

theorem basis_nonempty (high a b : Bool) : (bases high a b).isEmpty = false := by
  cases high <;> cases a <;> cases b <;> decide +kernel

theorem basis_successor (high a b c : Bool) (old : Nat) (listed : old ∈ bases high a b) :
    ∃ next ∈ bases high b c, ∀ u v, member next u v = true →
      ∃ prior, member old prior u = true ∧ accepts high prior u v (tripleCount a b c) = true := by
  obtain ⟨next,nextListed,within⟩ := List.any_eq_true.mp (List.all_eq_true.mp (closure_checked high a b c) old listed)
  exact ⟨next,nextListed,fun u v here => (successors_contains ..).mp (included_contains _ _ within u v here)⟩

private def checkAt (high : Bool) (keep reject l r : Nat) (a b c : Row) : Bool :=
  member l a b && member r c b && accepts high a b c keep && !active high a b c 1 reject

private def meeting (high : Bool) (keep reject l r : Nat) : Bool :=
  (List.finRange 8).any fun a => (List.finRange 8).any fun b =>
    (List.finRange 8).any fun c => checkAt high keep reject l r a b c

private def meetCheck (high a b c : Bool) : Bool :=
  let keep := tripleCount a b c
  (List.finRange 4).all fun reject =>
    reject.val == keep || (bases high a b).all fun left =>
      (bases high c b).all fun right => meeting high keep reject.val left right

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem meet_checked (high a b c : Bool) : meetCheck high a b c = true := by
  cases high <;> cases a <;> cases b <;> cases c <;> decide +kernel

theorem basis_meet (high a b c : Bool) (reject : Fin 4) (different : reject.val ≠ tripleCount a b c)
    (l r : Nat) (left : l ∈ bases high a b) (right : r ∈ bases high c b) :
    ∃ u v w : Row, member l u v = true ∧ member r w v = true ∧
      accepts high u v w (tripleCount a b c) = true ∧ active high u v w 1 reject.val = false := by
  have known := List.all_eq_true.mp (meet_checked high a b c) reject (mem_finRange reject)
  change (reject.val == tripleCount a b c ||
    (bases high a b).all (fun left => (bases high c b).all fun right => meeting high (tripleCount a b c) reject.val left right)) = true at known
  have separate : (reject.val == tripleCount a b c) = false := Bool.eq_false_iff.mpr (fun yes => different (beq_iff_eq.mp yes))
  simp only [separate,Bool.false_or] at known
  have checked := List.all_eq_true.mp (List.all_eq_true.mp known l left) r right
  obtain ⟨u,_,one⟩ := List.any_eq_true.mp checked
  obtain ⟨v,_,two⟩ := List.any_eq_true.mp one
  obtain ⟨w,_,three⟩ := List.any_eq_true.mp two
  simp only [checkAt,Bool.and_eq_true_iff,Bool.not_eq_true'] at three
  exact ⟨u,v,w,three.1.1.1,three.1.1.2,three.1.2,three.2⟩

end CVLab.CausalColumnSeam.QuietProbe

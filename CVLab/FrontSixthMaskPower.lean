import CVLab.FrontSixthMaskEngine

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

open ContiguousSeam.CountTransfer

def copies (m : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => m ++ copies m n

theorem copies_length (m : List Bool) (n : Nat) : (copies m n).length = n * m.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem copies_add (m : List Bool) (i j : Nat) :
    copies m (i+j) = copies m i ++ copies m j := by
  induction i with
  | zero => simp [copies]
  | succ i ih => rw [Nat.succ_add,copies,ih,copies,List.append_assoc]

namespace Engine

variable {m : List Bool} {a : Engine}

private theorem even_copies (m : List Bool) (n : Nat) (even : n%2 = 0) :
    copies m (n/2) ++ copies m (n/2) = copies m n := by
  rw [← copies_add,show n/2+n/2 = n by omega]

private theorem odd_copies (m : List Bool) (n : Nat) (odd : n%2 ≠ 0) :
    m ++ (copies m (n/2) ++ copies m (n/2)) = copies m n := by
  rw [← copies_add,← copies,show (n/2+n/2).succ = n by omega]

/-- A bit of the exponent adds at most two compositions. The same
    half is supplied to both inputs of the doubling node. The counter
    charges its construction only once. -/
def buildPower (a : Engine) (n : Nat) : Engine × Nat :=
  if n = 0 then (run false 0,0)
  else if n = 1 then (a,0)
  else
    let half := buildPower a (n/2)
    let doubled := half.1.append half.1
    if n%2 = 0 then (doubled,half.2+1) else (a.append doubled,half.2+2)
termination_by n
decreasing_by omega

def power (a : Engine) (n : Nat) := (a.buildPower n).1

theorem build_bounds (a : Engine) (n : Nat) :
    (a.buildPower n).2 ≤ 2 * n.log2 ∧
    (a.power n).data.depth ≤ a.data.depth + (a.buildPower n).2 := by
  unfold power
  have dep (a b : Engine) :
      (a.append b).data.depth = max a.data.depth b.data.depth + 1 := rfl
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [buildPower]
    split
    · simp [run,Reader.run]
    split
    · simp
    have smaller := ih (n/2) (by omega)
    have lg : n.log2 = (n/2).log2 + 1 := by
      rw [Nat.log2,if_pos (by omega)]
    dsimp only
    split <;> simp only [dep] <;> omega

theorem Models.power (h : a.Models m) (n : Nat) : (a.power n).Models (copies m n) := by
  unfold Engine.power
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [buildPower]
    split
    · subst n; exact run_models false 0
    split
    · subst n; simpa [copies]
    have x := ih (n/2) (by omega)
    dsimp only
    split
    · rename_i even
      exact even_copies m n even ▸ x.append x
    · rename_i odd
      exact odd_copies m n odd ▸ h.append (x.append x)

theorem power_length (a : Engine) (n : Nat) : (a.power n).data.len = n * a.data.len := by
  obtain ⟨m,h⟩ := a.certified
  have model : a.Models m := h
  rw [(model.power n).len,copies_length,model.len]

theorem power_visits (a : Engine) (n : Nat) (l r : Pair) (i : Nat) :
    ((a.power n).data.query l r i).2 ≤ a.data.depth + 2*n.log2 := by
  obtain ⟨count,depth⟩ := a.build_bounds n
  exact Nat.le_trans ((a.power n).visits ..) (Nat.le_trans depth (Nat.add_le_add_left count _))

/-- Copies share the reader, not the two endpoint values. The
    canonical witness agrees even when the repetition is regrouped. -/
theorem power_add (a : Engine) (i j : Nat) (l r : Pair)
    (ok : (a.power (i+j)).data.accept l r = true) (k : Nat)
    (inside : k < (i+j)*a.data.len + 2) :
    (a.power (i+j)).bits l r k = ((a.power i).append (a.power j)).bits l r k := by
  obtain ⟨m,h⟩ := a.certified
  have model : a.Models m := h
  have lhs := model.power (i+j)
  rw [copies_add] at lhs
  exact lhs.same ((model.power i).append (model.power j)) ok k (by rwa [power_length])

theorem power_run (b : Bool) (n : Nat) (l r : Pair)
    (ok : entry (fastTable b n) l r = true) (i : Nat) (inside : i < n+2) :
    ((run b 1).power n).bits l r i = fastBit b n l r i := by
  have same : copies (List.replicate 1 b) n = List.replicate n b := by
    clear ok inside
    induction n with
    | zero => rfl
    | succ n ih => rw [copies,ih,List.replicate_succ]; rfl
  have h := (run_models b 1).power n
  rw [same] at h
  exact h.same (run_models b n) (l := l) (r := r) (by rwa [h.hit,← fastTable_eq]) i
    (by simpa [h.len])

theorem assoc (a b c : Engine) (l r : Pair)
    (ok : ((a.append b).append c).data.accept l r = true)
    (i : Nat) (inside : i < ((a.append b).append c).data.len + 2) :
    ((a.append b).append c).bits l r i = (a.append (b.append c)).bits l r i := by
  obtain ⟨u,x⟩ := a.certified
  obtain ⟨v,y⟩ := b.certified
  obtain ⟨w,z⟩ := c.certified
  have h := ((show a.Models u from x).append (show b.Models v from y)).append
    (show c.Models w from z)
  rw [List.append_assoc] at h
  exact h.same (Models.append x (Models.append y z)) ok i inside

end Engine
end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

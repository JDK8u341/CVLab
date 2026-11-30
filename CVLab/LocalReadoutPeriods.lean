import CVLab.OddSupportLinearLower
import CVLab.Lifting

namespace CVLab

/-- A local value is extendable when it occurs in an accepted input. -/
def Extendable {State Local : Type} (accepts : State → Prop) (project : State → Local) (p : Local) : Prop :=
  ∃ input, accepts input ∧ project input = p

/-- For a conjunction of local constraints, the translations preserving
    acceptance are exactly those preserving all extendable projections. -/
theorem localReadout_preserves_iff {State : Type} {Index : Type} {Local : Index → Type}
    (project : (i : Index) → State → Local i) (valid : (i : Index) → Local i → Prop)
    (move : State → State) (moveAt : (i : Index) → Local i → Local i)
    (commutes : ∀ i s, project i (move s) = moveAt i (project i s)) :
    (∀ s, (∀ i, valid i (project i s)) → ∀ i, valid i (project i (move s))) ↔
      ∀ i p, Extendable (fun s => ∀ j, valid j (project j s)) (project i) p →
        Extendable (fun s => ∀ j, valid j (project j s)) (project i) (moveAt i p) := by
  constructor
  · intro stable i p represented
    obtain ⟨s,accepts,rfl⟩ := represented
    exact ⟨move s,stable s accepts,commutes i s⟩
  · intro stable s accepts i
    rw [commutes]
    obtain ⟨t,works,same⟩ := stable i (project i s) ⟨s,accepts,rfl⟩
    exact same ▸ works i

/-- XOR is an involution, so checking invariance of the extendable
    projections in one direction suffices for equality of readout. -/
theorem localReadout_xor_iff {Index : Type} {width : Nat} {localWidth : Index → Nat}
    (accepts : BitVec width → Bool) (project : (i : Index) → BitVec width → BitVec (localWidth i))
    (valid : (i : Index) → BitVec (localWidth i) → Prop)
    (spec : ∀ s, accepts s = true ↔ ∀ i, valid i (project i s))
    (xorProject : ∀ i s d, project i (s ^^^ d) = project i s ^^^ project i d) (delta : BitVec width) :
    (∀ s, accepts (s ^^^ delta) = accepts s) ↔
      ∀ i p, Extendable (fun s => accepts s = true) (project i) p →
        Extendable (fun s => accepts s = true) (project i) (p ^^^ project i delta) := by
  have projection (i : Index) (p : BitVec (localWidth i)) :
      Extendable (fun s => accepts s = true) (project i) p ↔
        Extendable (fun s => ∀ j, valid j (project j s)) (project i) p := by
    simp only [Extendable,spec]
  have stable := localReadout_preserves_iff project valid (fun s => s ^^^ delta)
    (fun i p => p ^^^ project i delta) (fun i s => xorProject i s delta)
  constructor
  · intro equiv i p can
    exact (projection i _).mpr (stable.mp (fun s works => (spec _).mp
      ((equiv s).trans ((spec s).mpr works))) i p ((projection i p).mp can))
  · intro projected s
    have acceptsShift (r : BitVec width) (works : accepts r = true) :
        accepts (r ^^^ delta) = true := (spec _).mpr
      (stable.mpr (fun i p can => (projection i _).mp (projected i p ((projection i p).mpr can)))
        r ((spec r).mp works))
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro shifted
      simpa only [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero] using acceptsShift (s ^^^ delta) shifted
    · exact acceptsShift s

/-- Iteration beyond a witnessed fixed point leaves the state unchanged. -/
theorem iterate_truncate {State : Type} (step : State → State) (seed : State) (k : Nat)
    (fixed : step (iterate step k seed) = iterate step k seed) (n : Nat) :
    iterate step n seed = iterate step (min n k) seed := by
  induction n with
  | zero => simp only [Nat.zero_min]
  | succ n ih =>
    by_cases small : n+1 ≤ k
    · rw [Nat.min_eq_left small]
    · have large : k ≤ n := by omega
      rw [iterate,Nat.min_eq_right (by omega : k ≤ n+1),ih,Nat.min_eq_right large,fixed]

/-- If reachability has stabilized on both sides, all local profiles
    occur within the sum of the two stabilization depths and one block. -/
theorem stabilizedProfiles_complete {Left Right Output : Type}
    (forward : Left → Left) (backward : Right → Right) (start : Left) (finish : Right)
    (left right : Nat)
    (leftFixed : forward (iterate forward left start) = iterate forward left start)
    (rightFixed : backward (iterate backward right finish) = iterate backward right finish)
    (profile : Left → Right → Output) (property : Output → Prop)
    (checked : ∀ j k, j+1+k ≤ left+1+right →
      property (profile (iterate forward j start) (iterate backward k finish))) (j k : Nat) :
    property (profile (iterate forward j start) (iterate backward k finish)) := by
  rw [iterate_truncate forward start left leftFixed j,
    iterate_truncate backward finish right rightFixed k]
  exact checked (min j left) (min k right)
    (by have a := Nat.min_le_right j left; have b := Nat.min_le_right k right; omega)

end CVLab

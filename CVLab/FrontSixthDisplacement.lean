import CVLab.FrontSixthLayout
import CVLab.FrontSixthRelativeUniversal

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal

open Dense (Token)
open Dense

/-- Erase the absolute displacement from a layout code. -/
def forget (z : Nat) : Nat := ordinal (Layout.restore z).word

def distance (z : Nat) : Nat := (Layout.restore z).width

theorem forget_ofWord (a : Word) : forget (Layout.ordinal (Token.ofWord a)) = ordinal a := by
  rw [forget,Layout.restore_ordinal]
  exact (exact _ _).mpr (of_eqv (Dense.get_rank a))

theorem forget_compile (a : Input) : forget (Layout.compile a) = compile a :=
  forget_ofWord _

theorem forget_append (x y : Nat) :
    forget (Layout.append x y) = append (forget x) (forget y) := by
  rw [Layout.append,Token.append,forget_ofWord,forget,forget,append_ordinal]

theorem forget_power (x n : Nat) : forget (Layout.power x n) = power (forget x) n := by
  rw [Layout.power,Token.power,forget_ofWord,forget,power_ordinal]

theorem distance_append (x y : Nat) :
    distance (Layout.append x y) = distance x + distance y := by
  rw [distance,Layout.append,Layout.restore_ordinal]
  exact Word.append_width _ _

theorem distance_power (x n : Nat) : distance (Layout.power x n) = n * distance x := by
  rw [distance,Layout.power,Layout.restore_ordinal]
  exact Word.power_width _ _

/-- Nothing beyond a relative action and an admissible span is needed
    to recover a unique absolute layout code. -/
theorem joint_injective (act : forget x = forget y) (len : distance x = distance y) : x = y := by
  have same : Equiv (Layout.restore x).word (Layout.restore y).word := (exact _ _).mp act
  have equal : Layout.restore x = Layout.restore y := by
    rw [← Token.ofWord_word (Layout.restore x),← Token.ofWord_word (Layout.restore y)]
    exact (Token.equal_iff _ _).mpr (Equiv.eqv same len)
  exact (Layout.ordinal_restore x).symm.trans
    ((congrArg Layout.ordinal equal).trans (Layout.ordinal_restore y))

def lift? (z w : Nat) : Option Nat :=
  let a := restore z
  if fits : (name a).Fits w then some (Layout.ordinal (Token.ofWord (place a w fits))) else none

theorem lift_some (z w x : Nat) : lift? z w = some x ↔ forget x = z ∧ distance x = w := by
  simp only [lift?]
  split
  · rename_i fits
    let y := Layout.ordinal (Token.ofWord (place (restore z) w fits))
    have act : forget y = z := (forget_ofWord _).trans
      (((exact _ _).mpr (place_equiv _ _ fits)).trans (ordinal_restore _))
    have len : distance y = w := by unfold y; rw [distance,Layout.restore_ordinal]; rfl
    exact ⟨fun h => (Option.some.inj h : y = x) ▸ And.intro act len,
      fun h => congrArg some (joint_injective (act.trans h.1.symm) (len.trans h.2.symm))⟩
  · rename_i miss
    refine iff_of_false (by simp) ?_
    rintro ⟨eq,len⟩
    apply miss
    apply (realizable _ _).mp
    refine ⟨(Layout.restore x).word,len,(exact _ _).mp ?_⟩
    exact eq.trans (ordinal_restore _).symm

theorem lift_some_iff (z w : Nat) : (lift? z w).isSome ↔ (name (restore z)).Fits w := by
  simp only [lift?]
  split <;> simp [*]

/-- A canonical single-valued section choosing the shortest placement.
    This section need not respect concatenation. -/
def minimalLayout (z : Nat) := Layout.ordinal (Token.ofWord (restore z))

theorem forget_minimal (z : Nat) : forget (minimalLayout z) = z :=
  (forget_ofWord _).trans (ordinal_restore _)

theorem distance_minimal (z : Nat) : distance (minimalLayout z) = locate z := by
  rw [minimalLayout,distance,Layout.restore_ordinal]
  rfl

theorem locate_le (x : Nat) : locate (forget x) ≤ distance x := by
  rw [forget,locate_ordinal]
  exact shortest_le _

theorem locate_append (x y : Nat) : locate (append x y) ≤ locate x + locate y := by
  have h := locate_le (Layout.append (minimalLayout x) (minimalLayout y))
  rwa [forget_append,forget_minimal,forget_minimal,distance_append,distance_minimal,distance_minimal] at h

/-- The composition constraint for reconstructing a placed expression
    is simply addition of independently verified displacements. -/
theorem lift_append (left : lift? a u = some x) (right : lift? b v = some y) :
    lift? (append a b) (u+v) = some (Layout.append x y) := by
  obtain ⟨ax,ux⟩ := (lift_some _ _ _).mp left
  obtain ⟨by',vy⟩ := (lift_some _ _ _).mp right
  rw [lift_some,forget_append,distance_append,ax,by',ux,vy]
  exact ⟨rfl,rfl⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal

import CVLab.FrontSixthMaskProbeLower
import CVLab.FrontSixthMaskObserve

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Engine.Probe

open Universal (RightZero locate)
open Priority.Code (reprMask rank_reprMask)

variable {z : Nat}

abbrev Transcript := List (Option (Nat × Nat))

/-- Simulate a fixed list of physical queries using just the left code. -/
def expected (ts : List Test) (i : Fin 94) : Transcript :=
  ts.map fun t => (read i t).map widths

/-- Reference implementation, including the actual reconstruction and
    measurement of the two shared inputs for each successful solve. -/
def collect (ts : List Test) (z : Nat) (u : List Bool) : Transcript :=
  ts.map fun t => physicalRead z u t.suffix t.entrance t.exit

theorem collect_eq (zero : RightZero z) (len : locate z = 8) (ts : List Test) (u : List Bool) :
    collect ts z u = expected ts (Priority.Code.rank u) := by
  apply List.map_congr_left
  exact fun t _ => physicalRead_eq zero len _ _ _ _

theorem expected_injective {i j : Fin 94} (h : expected fifteen i = expected fifteen j) :
    i = j := by
  apply fifteen_sep
  intro t mem
  have eq := congrArg (Option.map asBits) (List.map_inj_left.mp h t mem)
  simpa only [widths_inverse] using eq

/-- A malformed transcript need not match any summary. This scans
    only the constant dictionary, never a collection of masks. -/
def identify? (xs : Transcript) : Option (Fin 94) :=
  (List.finRange 94).find? fun i => expected fifteen i == xs

theorem identify_iff (xs : Transcript) (i : Fin 94) :
    identify? xs = some i ↔ expected fifteen i = xs := by
  constructor
  · intro h
    have hit := List.find?_some h
    exact eq_of_beq hit
  · intro h
    cases hit : identify? xs with
    | none =>
      have mem : i ∈ List.finRange 94 := List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp⟩
      exact False.elim (List.find?_eq_none.mp hit i mem (by simp [h]))
    | some j =>
      have ok := List.find?_some hit
      exact congrArg some (expected_injective ((eq_of_beq ok).trans h.symm))

theorem identify_collect (zero : RightZero z) (len : locate z = 8) (u : List Bool) :
    identify? (collect fifteen z u) = some (Priority.Code.rank u) :=
  (identify_iff ..).mpr (collect_eq zero len _ _).symm

/-- Sufficiency is stated in terms of future physical observations,
    without requiring the observer to return any particular code. -/
def Suffices (z : Nat) (ts : List Test) :=
  ∀ u v, collect ts z u = collect ts z v →
    ∀ w l r, physicalRead z u w l r = physicalRead z v w l r

theorem sufficient (zero : RightZero z) (len : locate z = 8) : Suffices z fifteen := by
  intro u v h
  rw [collect_eq zero len,collect_eq zero len] at h
  exact (equivalent zero len u v).mp (expected_injective h)

theorem necessary (zero : RightZero z) (len : locate z = 8)
    {ts : List Test} (ok : Suffices z ts) : 15 ≤ ts.length := by
  apply lower
  intro i j h
  have eq : collect ts z (reprMask i) = collect ts z (reprMask j) := by
    rw [collect_eq zero len,collect_eq zero len,rank_reprMask,rank_reprMask]
    exact List.map_congr_left fun t mem => congrArg (Option.map widths) (h t mem)
  have same := (equivalent zero len _ _).mpr (ok _ _ eq)
  rwa [rank_reprMask,rank_reprMask] at same

theorem optimal (zero : RightZero z) (len : locate z = 8) (k : Nat) :
    (∃ ts : List Test, ts.length ≤ k ∧ Suffices z ts) ↔ 15 ≤ k := by
  constructor
  · rintro ⟨_,size,ok⟩
    exact Nat.le_trans (necessary zero len ok) size
  · exact fun bound => ⟨fifteen,by rwa [fifteen_length],sufficient zero len⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Engine.Probe

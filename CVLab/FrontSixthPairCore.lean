import CVLab.FrontSixthPairJoint
import CVLab.PairDirections

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

open FrontStream (span)

/-- Ignore action restrictions when extracting a reusable constraint set. -/
def FitsAll (rs : List Request) (x y : Nat) := ∀ r ∈ rs, r.row.Holds x y

def anchors (rs : List Request) : List Request :=
  match rs.find? (fun r => decide (¬ r.row.Flat)) with
  | none => []
  | some r =>
    match rs.find? (fun s => decide (¬ r.row.Parallel s.row)) with
    | none => [r]
    | some s => [r,s]

theorem anchors_spec (rs : List Request) :
    anchors rs ⊆ rs ∧ (anchors rs).length ≤ 2 ∧
      ∀ x y u v, FitsAll (anchors rs) x y → FitsAll (anchors rs) u v →
        ∀ s ∈ rs, s.row.Holds u v → s.row.Holds x y := by
  unfold anchors
  cases left : rs.find? (fun r => decide (¬ r.row.Flat)) with
  | none =>
    refine ⟨List.nil_subset _,by simp,?_⟩
    intro x y u v _ _ s member h
    have flat : s.row.Flat := by simpa using (List.find?_eq_none.mp left s member)
    simpa only [Row.Holds,Plan.atWidth,flat.1,flat.2,Nat.zero_mul] using h
  | some r =>
    dsimp only
    have rm := List.mem_of_find?_eq_some left
    have live : ¬ r.row.Flat := by have := List.find?_some left; exact of_decide_eq_true this
    cases right : rs.find? (fun s => decide (¬ r.row.Parallel s.row)) with
    | none =>
      refine ⟨by simp [rm],by simp,?_⟩
      intro x y u v here there s member h
      have same : r.row.Parallel s.row := by simpa using (List.find?_eq_none.mp right s member)
      exact Row.agree live same (here r (by simp)) (there r (by simp)) h
    | some s =>
      have sm := List.mem_of_find?_eq_some right
      have diff : ¬ r.row.Parallel s.row := by have := List.find?_some right; exact of_decide_eq_true this
      refine ⟨by simp [rm,sm],by simp,?_⟩
      intro x y u v here there t _ h
      obtain ⟨rfl,rfl⟩ := Row.unique diff (here r (by simp)) (here s (by simp))
        (there r (by simp)) (there s (by simp))
      exact h

private def Row.naturals? (r : Row) : Option (Nat × Nat) :=
  if r.p.constant ≤ r.target then
    NonnegativePair.solve? r.p.left r.p.right (r.target-r.p.constant)
  else none

private theorem Row.naturals_some {r : Row} (hit : r.naturals? = some (x,y)) : r.Holds x y := by
  unfold naturals? at hit
  split at hit
  · have h := NonnegativePair.sound hit
    unfold Holds Plan.atWidth
    omega
  · contradiction

private theorem Row.naturals_exists {r : Row} (ok : r.Holds x y) : r.naturals?.isSome := by
  unfold Holds Plan.atWidth at ok
  rw [naturals?,if_pos (by omega),NonnegativePair.exact]
  exact ⟨x,y,by omega⟩

theorem fitsAll_iff (rs : List Request) (x y : Nat) :
    FitsAll rs x y ↔ (collect rs).packed.Holds x y := by
  rw [collect_eq,Moments.packed_iff,summarize_exact]
  simp [FitsAll]

/-- Keep at most two independent directions. Test one common point
    against the other rows. A single violated row certifies a conflict. -/
def core (rs : List Request) : List Request :=
  let base := anchors rs
  match (collect base).packed.naturals? with
  | none => base
  | some (x,y) =>
    match rs.find? (fun r => decide (¬ r.row.Holds x y)) with
    | none => base
    | some r => r :: base

theorem core_spec (rs : List Request) : core rs ⊆ rs ∧ (core rs).length ≤ 3 ∧
    ∀ x y, FitsAll (core rs) x y ↔ FitsAll rs x y := by
  obtain ⟨sub,bound,agree⟩ := anchors_spec rs
  have restrict (x y : Nat) (all : FitsAll rs x y) : FitsAll (anchors rs) x y :=
    fun r member => all r (sub member)
  unfold core
  dsimp only
  cases point : (collect (anchors rs)).packed.naturals? with
  | none =>
    refine ⟨sub,Nat.le_trans bound (by decide),fun x y => ⟨fun ok => ?_,restrict x y⟩⟩
    have some := Row.naturals_exists ((fitsAll_iff _ _ _).mp ok)
    simp [point] at some
  | some pair =>
    obtain ⟨u,v⟩ := pair
    dsimp only
    have witness := (fitsAll_iff _ _ _).mpr (Row.naturals_some point)
    cases bad : rs.find? (fun r => decide (¬ r.row.Holds u v)) with
    | none =>
      refine ⟨sub,Nat.le_trans bound (by decide),fun x y => ⟨fun ok r member => ?_,restrict x y⟩⟩
      apply agree x y u v ok witness r member
      simpa using (List.find?_eq_none.mp bad r member)
    | some r =>
      have member := List.mem_of_find?_eq_some bad
      have miss : ¬ r.row.Holds u v := by have := List.find?_some bad; exact of_decide_eq_true this
      have smaller : r :: anchors rs ⊆ rs := List.cons_subset.mpr ⟨member,sub⟩
      refine ⟨smaller,Nat.succ_le_succ bound,fun x y => ⟨fun ok => ?_,
        fun all s h => all s (smaller h)⟩⟩
      have rest : FitsAll (anchors rs) x y := fun s h => ok s (List.mem_cons_of_mem _ h)
      exact False.elim (miss (agree u v x y witness rest r member (ok r (by simp))))

theorem joint_core (rs : List Request) (a b : Nat) (u v : Input) :
    Joint (core rs) a b u v ↔ Joint rs a b u v := by
  rw [Joint,Joint,← collect_iff,← collect_iff,← fitsAll_iff,← fitsAll_iff,(core_spec rs).2.2]

/-- Every failed instance has a certificate of at most three original
    requests. The core works simultaneously for every pair of actions. -/
theorem core_exact (rs : List Request) (a b : Nat) :
    (joint? (core rs) a b).isSome ↔ (joint? rs a b).isSome := by
  simp only [joint_exact,joint_core]

theorem local_iff (rs : List Request) (a b : Nat) :
    (joint? rs a b).isSome ↔
      ∀ sub : List Request, sub ⊆ rs → sub.length ≤ 3 → (joint? sub a b).isSome := by
  constructor
  · intro hit sub incl _
    obtain ⟨u,v,first,second,all⟩ := (joint_exact _ _ _).mp hit
    exact (joint_exact _ _ _).mpr ⟨u,v,first,second,fun r h => all r (incl h)⟩
  · intro small
    exact (core_exact rs a b).mp (small _ (core_spec rs).1 (core_spec rs).2.1)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

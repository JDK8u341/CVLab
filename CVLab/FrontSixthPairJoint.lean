import CVLab.FrontSixthPairRequests
import CVLab.PairPack

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

open Universal (compile distance forget)
open FrontStream (span)
open Dense

/-- Stream the requests directly into a fixed number of accumulators.
    The list of all rows is needed only for the proof. -/
def collect (rs : List Request) : Moments :=
  rs.foldl (fun state r => state.push r.row) .empty

theorem collect_eq (rs : List Request) : collect rs = summarize (rs.map Request.row) := by
  rw [collect,summarize,List.foldl_map]

theorem collect_append (xs ys : List Request) :
    collect (xs++ys) = (collect xs).merge (collect ys) := by
  simp only [collect_eq,List.map_append,summarize_append]

theorem collect_push (xs : List Request) (r : Request) :
    collect (xs++[r]) = (collect xs).push r.row := by
  rw [collect,List.foldl_append]
  rfl

theorem collect_iff (rs : List Request) (u v : Input) :
    (collect rs).packed.Holds (span u) (span v) ↔ ∀ r ∈ rs, r.holds u v := by
  rw [collect_eq,Moments.packed_iff,summarize_exact,requests_hold_iff]

/-- Reuse a summary for different pairs of requested actions.
    Success constructs both inputs before any physical read. -/
def Moments.witness? (m : Moments) (a b : Nat) : Option (Input × Input) :=
  (m.solve? a b).map (fun xy => (replay xy.1,replay xy.2))

def joint? (rs : List Request) (a b : Nat) := (collect rs).witness? a b

def Joint (rs : List Request) (a b : Nat) (u v : Input) : Prop :=
  compile u = a ∧ compile v = b ∧ ∀ r ∈ rs, r.holds u v

theorem joint_feasible (rs : List Request) (a b : Nat) (u v : Input) :
    Joint rs a b u v ↔ (collect rs).packed.p.Feasible a b (collect rs).packed.target
      (Layout.compile u) (Layout.compile v) := by
  rw [Joint,← collect_iff]
  simp only [Row.Holds,Plan.Feasible,Universal.forget_compile,distance,Layout.compile_span]

theorem joint_sound (hit : joint? rs a b = some (u,v)) :
    Joint rs a b u v ∧ u.length ≤ 9 ∧ v.length ≤ 9 := by
  obtain ⟨⟨x,y⟩,solution,h⟩ := Option.map_eq_some'.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  refine ⟨?_,replay_size _,replay_size _⟩
  rw [joint_feasible,replay_compile,replay_compile]
  exact Plan.sound _ solution

theorem joint_exact (rs : List Request) (a b : Nat) :
    (joint? rs a b).isSome ↔ ∃ u v, Joint rs a b u v := by
  constructor
  · intro hit
    obtain ⟨⟨u,v⟩,eq⟩ := Option.isSome_iff_exists.mp hit
    exact ⟨u,v,(joint_sound eq).1⟩
  · rintro ⟨u,v,ok⟩
    simp only [joint?,Moments.witness?,Option.isSome_map',Moments.solve?,Plan.exact]
    exact ⟨_,_,(joint_feasible rs a b u v).mp ok⟩

theorem joint_least (hit : joint? rs a b = some (u,v)) (other : Joint rs a b u' v') :
    span u ≤ span u' := by
  obtain ⟨⟨x,y⟩,solution,h⟩ := Option.map_eq_some'.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  have le := Plan.least _ solution ((joint_feasible rs _ _ _ _).mp other)
  rw [replay_span]
  exact Nat.le_trans le (Nat.le_of_eq (Layout.compile_span _))

theorem Joint.matches (ok : Joint rs a b u v) (member : r ∈ rs) :
    Matches r.graph r.inputs a b r.target u v :=
  (r.matches_iff ok.1 ok.2.1).mpr (ok.2.2 r member)

/-- Every solution produces the same physical layout code at each request. -/
theorem Joint.compatible (ok : Joint rs a b u v) (other : Joint rs a b u' v') (member : r ∈ rs) :
    Layout.compile (Graph.expand r.graph (.cons u (.cons v r.inputs))) =
      Layout.compile (Graph.expand r.graph (.cons u' (.cons v' r.inputs))) :=
  PairMeasure.compatible _ _ (ok.matches member) (other.matches member)

/-- A common witness must refer to the same pair on both sides of the merge. -/
theorem joint_append (xs ys : List Request) (a b : Nat) :
    (joint? (xs++ys) a b).isSome ↔ ∃ u v, Joint xs a b u v ∧ Joint ys a b u v := by
  rw [joint_exact]
  constructor
  · rintro ⟨u,v,first,second,ok⟩
    exact ⟨u,v,⟨first,second,fun r h => ok r (List.mem_append_left _ h)⟩,
      first,second,fun r h => ok r (List.mem_append_right _ h)⟩
  · rintro ⟨u,v,left,right⟩
    refine ⟨u,v,left.1,left.2.1,fun r h => ?_⟩
    exact (List.mem_append.mp h).elim (left.2.2 r) (right.2.2 r)

theorem joint_swap (xs ys : List Request) (a b : Nat) :
    joint? (xs++ys) a b = joint? (ys++xs) a b := by
  rw [joint?,joint?,collect_append,collect_append,Moments.merge_comm]

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

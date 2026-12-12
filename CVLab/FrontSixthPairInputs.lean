import CVLab.FrontSixthPairSolve

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

open SharedProgram
open FrontFifth.History.OrdinalActionProgram (Kind)
open Graph (Value)
open Multiplicity (mapEnv lookup_map)
open Universal (distance forget compile)
open FrontStream (span)
open Dense

variable {Γ : List Kind}
variable (graph : Program (ActionProgram.Op high t) (.action :: .action :: Γ) .action)
variable (inputs : Env (Value Input) Γ)

def replay (x : Nat) : Input := (Layout.restore x).word.replay

theorem replay_compile (x : Nat) : Layout.compile (replay x) = x := by
  rw [replay,Layout.compile,Dense.Token.compile_replay,Layout.ordinal_restore]

theorem replay_size (x : Nat) : (replay x).length ≤ 9 := Word.size _

theorem replay_span (x : Nat) : span (replay x) = distance x := Word.span _

theorem replay_relative (x : Nat) : compile (replay x) = forget x := by
  rw [← Universal.forget_compile,replay_compile]

/-- The fixed slots are inspected only for their widths. -/
def synthesize (a b target : Nat) : Option (Input × Input) :=
  ((measure graph (mapEnv span inputs)).solve? a b target).map (fun xy => (replay xy.1,replay xy.2))

def Matches (a b target : Nat) (u v : Input) : Prop :=
  compile u = a ∧ compile v = b ∧ span (Graph.expand graph (.cons u (.cons v inputs))) = target

theorem match_iff (a b target : Nat) (u v : Input) :
    Matches graph inputs a b target u v ↔
      (measure graph (mapEnv span inputs)).Feasible a b target (Layout.compile u) (Layout.compile v) := by
  simp only [Matches,Plan.Feasible,Universal.forget_compile,span_eq,distance,Layout.compile_span]

theorem synthesize_sound (hit : synthesize graph inputs a b target = some (u,v)) :
    Matches graph inputs a b target u v ∧ u.length ≤ 9 ∧ v.length ≤ 9 := by
  obtain ⟨⟨x,y⟩,solution,h⟩ := Option.map_eq_some'.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  refine ⟨?_,replay_size _,replay_size _⟩
  rw [match_iff,replay_compile,replay_compile]
  exact Plan.sound _ solution

theorem synthesize_exact (a b target : Nat) :
    (synthesize graph inputs a b target).isSome ↔ ∃ u v, Matches graph inputs a b target u v := by
  constructor
  · intro hit
    obtain ⟨⟨u,v⟩,eq⟩ := Option.isSome_iff_exists.mp hit
    exact ⟨u,v,(synthesize_sound graph inputs eq).1⟩
  · rintro ⟨u,v,ok⟩
    rw [synthesize,Option.isSome_map',Plan.exact]
    exact ⟨_,_,(match_iff graph inputs a b target u v).mp ok⟩

theorem synthesize_least (hit : synthesize graph inputs a b target = some (u,v))
    (other : Matches graph inputs a b target u' v') : span u ≤ span u' := by
  obtain ⟨⟨x,y⟩,solution,h⟩ := Option.map_eq_some'.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  have le := Plan.least _ solution ((match_iff graph inputs _ _ _ _ _).mp other)
  rw [replay_span]
  exact Nat.le_trans le (Nat.le_of_eq (Layout.compile_span _))

/-- One joint witness works at every age and for both rules. This output
    uses the original graph and never substitutes the two references independently. -/
theorem matches_layout (ok : Matches graph inputs a b target u v) :
    Universal.lift? (NaturalGraph.runRelative graph (.cons a (.cons b (mapEnv compile inputs))))
      target = some (Layout.compile (Graph.expand graph (.cons u (.cons v inputs)))) := by
  obtain ⟨rfl,rfl,rfl⟩ := ok
  rw [Universal.lift_some,Universal.forget_compile]
  exact ⟨(NaturalGraph.runRelative_exact graph _ _ (lookup_map compile
    (.cons (s := .action) u (.cons (s := .action) v inputs)))).symm,Layout.compile_span _⟩

theorem compatible (first : Matches graph inputs a b target u v)
    (second : Matches graph inputs a b target u' v') :
    Layout.compile (Graph.expand graph (.cons u (.cons v inputs))) =
      Layout.compile (Graph.expand graph (.cons u' (.cons v' inputs))) :=
  Option.some.inj ((matches_layout graph inputs first).symm.trans (matches_layout graph inputs second))

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

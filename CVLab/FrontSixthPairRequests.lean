import CVLab.FrontSixthPairInputs
import CVLab.PairMoments

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

open SharedProgram
open FrontFifth.History.OrdinalActionProgram (Kind)
open Graph (Value)
open Multiplicity (mapEnv)
open Universal (compile)
open FrontStream (span)

/-- Only the first two input slots are shared across requests. Each
    request carries its own typed graph and its fixed tail environment. -/
structure Request where
  Γ : List Kind
  high : Bool
  t : Nat
  graph : Program (ActionProgram.Op high t) (.action :: .action :: Γ) .action
  inputs : Env (Value Input) Γ
  target : Nat

def Request.row (r : Request) : Row :=
  ⟨measure r.graph (mapEnv span r.inputs),r.target⟩

def Request.holds (r : Request) (u v : Input) : Prop :=
  span (Graph.expand r.graph (.cons u (.cons v r.inputs))) = r.target

theorem Request.holds_iff (r : Request) (u v : Input) :
    r.holds u v ↔ r.row.Holds (span u) (span v) := by
  rw [holds,span_eq]
  rfl

theorem Request.matches_iff (r : Request) (first : compile u = a) (second : compile v = b) :
    Matches r.graph r.inputs a b r.target u v ↔ r.holds u v := by
  rw [Matches,and_iff_right first,and_iff_right second]
  rfl

theorem Request.matches_iff_row (r : Request) (first : compile u = a) (second : compile v = b) :
    Matches r.graph r.inputs a b r.target u v ↔ r.row.Holds (span u) (span v) :=
  (r.matches_iff first second).trans (r.holds_iff u v)

/-- Preserve the very same two witnesses through the whole list,
    including repeated requests and requests with an unused input. -/
theorem requests_hold_iff (requests : List Request) (u v : Input) :
    (∀ r ∈ requests, r.holds u v) ↔
      ∀ row ∈ requests.map Request.row, row.Holds (span u) (span v) := by
  constructor
  · intro same row mem
    obtain ⟨r,member,rfl⟩ := List.mem_map.mp mem
    exact (r.holds_iff _ _).mp (same r member)
  · intro same r member
    exact (r.holds_iff _ _).mpr (same _ (List.mem_map.mpr ⟨r,member,rfl⟩))

theorem requests_match_iff (requests : List Request) (first : compile u = a)
    (second : compile v = b) :
    (∀ r ∈ requests, Matches r.graph r.inputs a b r.target u v) ↔
      ∀ row ∈ requests.map Request.row, row.Holds (span u) (span v) := by
  rw [← requests_hold_iff]
  exact ⟨fun all r mem => (r.matches_iff first second).mp (all r mem),
    fun all r mem => (r.matches_iff first second).mpr (all r mem)⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

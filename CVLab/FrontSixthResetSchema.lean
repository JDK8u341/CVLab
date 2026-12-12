import CVLab.FrontSixthHorizonKeys
import CVLab.FrontSixthProfileSignal

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset

open FrontFifth.History (baseAge)
open FrontFifth.History.ShortTail (output)

def bases (h : Fin 7) : List Nat :=
  if h.val = 0 then [109,111,115,116,118,120,122]
  else if h.val ≤ 4 then [109,111,115,116,118,120]
  else if h.val = 5 then [109,111,118,120]
  else [111]

def allowed (h : Fin 7) (a : Nat) : Prop := a ∈ bases h

instance (h : Fin 7) (a : Nat) : Decidable (allowed h a) := by unfold allowed; infer_instance

def signal (h : Fin 7) (d : Nat) (rule : Bool) (r : Fin 4) :=
  (key rule (baseAge r) (output ⟨h,0⟩ d)).2

def window (h : Fin 7) (a : Nat) (rule : Bool) (r : Fin 4) :=
  signal h (119+2*r.val-a) rule r

/-- The first length in each residue class that can leave a signal.
    At elapsed length six only residue seven is active. -/
def start (h : Fin 7) (m : Nat) : Nat :=
  if h.val = 6 then 111
  else if h.val = 5 then (#v[120,121,122,123,124,109,118,111] : Vector Nat 8)[m%8]
  else (#v[120,121,122,115,116,109,118,111] : Vector Nat 8)[m%8]

def live (h : Fin 7) (m : Nat) : Prop :=
  start h m ≤ m ∧ (h.val ≠ 6 ∨ m%8 = 7)

instance (h : Fin 7) (m : Nat) : Decidable (live h m) := by unfold live; infer_instance

def norm (h : Fin 7) (a : Nat) : Nat :=
  if h.val = 0 ∧ a = 122 then 122 else min a 120

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset

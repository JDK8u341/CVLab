import CVLab.FrontSixthBlindPulse
import CVLab.FrontSixthDenseAlgebra

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Blind

/-- A very strong black box. One call returns both rules' full
    observation functions at that age, including all exterior inputs.
    Equality below is extensional. No computability of branches is assumed. -/
abbrev Answer (t : Nat) :=
  ∀ rule : Bool, BlockProgram rule t → (Int → Bool) → (Int → Bool) → Nat → Response

def answer (w : Word) (t : Nat) (late : 60 ≤ t) : Answer t :=
  fun _ q => w.decode q late

/-- The next age can depend on everything learned so far. Branching can
    be infinite, but each path terminates by structural recursion. -/
inductive Tree (α : Type) where
  | done (result : α)
  | ask (t : Nat) (late : 60 ≤ t) (next : Answer t → Tree α)

namespace Tree

def run (w : Word) : Tree α → α × List Nat
  | .done a => (a,[])
  | .ask t late next =>
    let r := run w (next (answer w t late))
    (r.1,t::r.2)

/-- A second input that agrees on the first input's path cannot cause
    any branch, answer or termination time on that path to change. -/
theorem replay (tree : Tree α) (a b : Word)
    (same : ∀ t ∈ (tree.run a).2, ∀ late, answer a t late = answer b t late) :
    tree.run a = tree.run b := by
  induction tree with
  | done => rfl
  | ask t late next ih =>
    simp only [run,List.mem_cons] at same
    have equal := ih (answer a t late) (fun v mem => same v (.inr mem))
    rw [run,run,← same t (.inl rfl) late,equal]

/-- A promise problem. Only the reference and the individual pulses
    have to be distinguished. Different pulses may have the same output. -/
def Detects (tree : Tree α) (width : Nat) (ok : 8 ≤ width) : Prop :=
  ∀ b, ∀ room : 8*b+119 ≤ width,
    (tree.run (dead width ok)).1 ≠ (tree.run (pulse b width room)).1

theorem required (tree : Tree α) (detects : tree.Detects width ok)
    (room : 8*b+119 ≤ width) :
    b ∈ (tree.run (dead width ok)).2.map (fun t => (t-60)/4) := by
  apply Classical.byContradiction
  intro miss
  apply detects b room
  apply congrArg Prod.fst
  apply replay
  intro t mem late
  have outside : (t-60)/4 ≠ b := fun eq => miss (List.mem_map.mpr ⟨t,mem,eq⟩)
  funext rule q past future j
  exact blind b width room q late outside past future j

/-- A linear lower bound on the reference path alone. Counting all
    distinct batches would give the same lower bound. -/
theorem lower (tree : Tree α) (detects : tree.Detects width ok) :
    (width-111)/8 ≤ (tree.run (dead width ok)).2.length := by
  let xs := (tree.run (dead width ok)).2.map (fun t => (t-60)/4)
  have members : ∀ b ∈ List.range ((width-111)/8), b ∈ xs := by
    intro b mem
    have := List.mem_range.mp mem
    exact tree.required detects (by omega)
  simpa only [xs,List.length_range,List.length_map] using
    nodup_length_of_subset _ xs List.nodup_range members

theorem recognizes (tree : Tree Bool) (ok : 8 ≤ width)
    (correct : ∀ w : Word, w.width = width →
      ((tree.run w).1 = true ↔ (dead width ok).Eqv w)) :
    (width-111)/8 ≤ (tree.run (dead width ok)).2.length := by
  refine tree.lower (ok := ok) ?_
  intro b room same
  apply distinct b width room
  apply (correct _ rfl).mp
  rw [← same]
  exact (correct _ rfl).mpr ⟨rfl,fun _ _ _ => rfl⟩

theorem identifies (tree : Tree Dense.Token) (ok : 8 ≤ width)
    (correct : ∀ w : Word, w.width = width → (tree.run w).1 = Dense.Token.ofWord w) :
    (width-111)/8 ≤ (tree.run (dead width ok)).2.length := by
  refine tree.lower (ok := ok) ?_
  intro b room same
  rw [correct _ rfl,correct _ rfl,Dense.Token.equal_iff] at same
  exact distinct b width room same

end Tree

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Blind

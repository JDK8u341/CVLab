import CVLab.FrontSixthAllAgesGraph
import CVLab.FrontSixthAllAgesPower
import CVLab.FrontSixthAgeGraph

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

open SharedProgram

theorem Word.Eqv.symm {a b : Word} (h : a.Eqv b) : b.Eqv a :=
  ⟨h.1.symm,fun q late code => (h.2 q late code).symm⟩

theorem Word.Eqv.trans {a b c : Word} (s : a.Eqv b) (t : b.Eqv c) : a.Eqv c :=
  ⟨s.1.trans t.1,fun q late code => (s.2 q late code).trans (t.2 q late code)⟩

theorem Word.Eqv.power {a b : Word} (h : a.Eqv b) (n : Nat) : (a.power n).Eqv (b.power n) := by
  refine ⟨by rw [Word.power_width,Word.power_width,h.1],?_⟩
  intro rule v q late code
  rw [Word.apply_power,Word.apply_power]
  induction n generalizing code with
  | zero => rfl
  | succ n ih =>
    rw [copies,copies,q.advance_append,q.advance_append,a.apply_replay,b.apply_replay,h.2 q late,ih]

/-- A whole shared chain can be replaced before selecting a rule or a
    target age. Exact placement still costs the bits of the full width. -/
def Graph.powerOfTwo (graph : Program (ActionProgram.Op high t) [] .action) (e : Nat) : Word :=
  (evaluate graph).power (2^e)

theorem Graph.replace_double (graph : Program (ActionProgram.Op high t) [] .action) (e : Nat) :
    (powerOfTwo graph e).Eqv (evaluate (graph.bind (ActionProgram.double high t e))) := by
  have ref := eval_double e graph
  rw [AgeTransfer.Universal.Entry.repeated_copies] at ref
  exact (Word.power_spec (eval_closed graph) (2^e)).trans ref.symm

theorem Graph.replace_window (graph : Program (ActionProgram.Op high t) [] .action) (e : Nat)
    (q : BlockProgram rule v) (late : 60 ≤ v) (code : CompactCode rule v) (bits : List Bool) :
    (powerOfTwo graph e).window q late code bits =
      (evaluate (graph.bind (ActionProgram.double high t e))).window q late code bits :=
  Word.window_eqv (replace_double graph e) q late code bits

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

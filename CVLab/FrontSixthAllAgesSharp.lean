import CVLab.FrontSixthAllAgesPower
import CVLab.FrontSixthCutRead
import CVLab.FrontSixthHorizonKeys

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

open FrontFifth.History (phaseOf)
open FrontFifth.History.ShortTail (output)

/-- The bit of weight sixteen is forced by the certified pulse pattern. -/
private theorem high_bit (f : Bool → Fin 4 → Signature) (h : Pulse.observe f = 784) :
    (f true 1).2[0].2 = true := by
  have bound (j : Fin 7) := Bool.toNat_le (f true 0).2[j.val].2
  have a := bound 0
  have b := bound 1
  have c := bound 2
  have d := bound 3
  have e := Bool.toNat_le (f true 1).2[0].2
  apply Bool.toNat_eq_one.mp
  unfold Pulse.observe at h
  simp only [show (0 : Fin 7).val = 0 from rfl,show (1 : Fin 7).val = 1 from rfl,
    show (2 : Fin 7).val = 2 from rfl,show (3 : Fin 7).val = 3 from rfl] at h a b c d
  let upper := (f true 1).2[1].2.toNat + 2*(f false 2).2[0].2.toNat +
    4*(f false 2).2[1].2.toNat + 8*(f true 2).2[0].2.toNat + 16*(f false 3).2[0].2.toNat
  have range : 753 ≤ 32*upper ∧ 32*upper ≤ 784 := by unfold upper; omega
  have middle (n : Nat) (bound : 753 ≤ 32*n ∧ 32*n ≤ 784) : n = 24 := by omega
  have eq := middle upper range
  unfold upper at eq
  omega

private theorem signal : (Pulse.sig true 1 10 28).2[0].2 = true := by
  have h := Pulse.observed 28
  rw [show Pulse.patternAt 28 = 784 by decide] at h
  have read := high_bit _ h
  change (Pulse.sig true 1 (11+2*(1 : Fin 4).val-Pulse.a 28) 28).2[0].2 = true at read
  rw [show 11+2*(1 : Fin 4).val-Pulse.a 28 = 10 by decide] at read
  exact read

def deadUnit : Input := [⟨false,1⟩]

theorem advance_units (q : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (n : Nat) :
    q.advance late code (copies deadUnit n) = q.appendBlock late code false n := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih =>
    rw [copies,q.advance_append,ih]
    change q.appendBlock late (q.appendBlock late code false 1) false n = _
    rw [q.appendBlock_merge,Nat.add_comm]

def prior (t : Nat) : Input := [⟨false,1⟩,⟨true,2*t-11⟩]

private theorem seven (q : BlockProgram true t) (late : 60 ≤ t) (code : CompactCode true t) :
    q.advance late (q.advance late code (prior t)) (copies deadUnit 7) =
      q.catalog.compress (.inr (output (Pulse.shape 28) 10)) := by
  let m := 2*t-11
  let f := Form.reset m (Pulse.shape 28)
  have valid : f.Valid (m+8) := by
    change 7 ≤ m+1+6 ∧ m+1+6 < m+8
    omega
  have rep : f.replay (m+8) = prior t ++ copies deadUnit 7 := by
    change (⟨false,m+8-(m+1+6)⟩ : FrontStream.Block) :: _ = _
    rw [show m+8-(m+1+6) = 1 by omega]
    rfl
  rw [← q.advance_append,← rep,Form.replay_effect q late f valid]
  change Sum.inr (q.catalog.index (output (Pulse.shape 28) (2*t-1-m))) = _
  rw [show 2*t-1-m = 10 by unfold m; omega]
  rfl

private theorem lit (q : BlockProgram true t) (late : 60 ≤ t) (phase : phaseOf t = 1)
    (bit : Bool) :
    (readCut q late (q.catalog.compress (.inr (output (Pulse.shape 28) 10))) bit).2 = true := by
  let c := output (Pulse.shape 28) 10
  have eq : (key true t c).2[0].2 = true := by
    rw [key_reduce true (by omega),phase]
    exact signal
  rw [key_at true t c 0 (by change 0 < 7-0; decide)] at eq
  change (q.catalog.decode late (q.catalog.compress (.inr c)) (fun _ => bit) 0).2 = true
  rw [q.catalog.decode_compress]
  exact eq

/-- Seven copies do not suffice for uniform stabilization.
    At every HighLife age of phase one, the seventh still transmits
    a sixth-line bit from the incoming history. -/
theorem seven_eight (q : BlockProgram true t) (late : 60 ≤ t) (phase : phaseOf t = 1)
    (code : CompactCode true t) (bit : Bool) :
    let start := q.advance late code (prior t)
    let result := fun n => ((encode deadUnit).power n).cut q late start bit
    (result 7).2 = true ∧ (result 8).2 = false := by
  dsimp only
  have run (n : Nat) : ((encode deadUnit).power n).apply q late (q.advance late code (prior t)) =
      q.advance late (q.advance late code (prior t)) (copies deadUnit n) := by
    rw [(power_encode deadUnit n).2 q late,apply_encode]
  rw [Word.cut,run,seven,Word.cut,run,advance_units,q.appendBlock_dead late _ (by decide : 8 ≤ 8)]
  refine ⟨lit q late phase bit,?_⟩
  change (q.catalog.decode late (q.catalog.compress (.inr ⟨0,none⟩)) (fun _ => bit) 0).2 = false
  rw [q.catalog.decode_compress]
  rfl

/-- Seven copies of this non-live input need not erase the initial
    code. Appending one extra dead cell to the prior switches the bit. -/
theorem seven_depends (q : BlockProgram true t) (late : 60 ≤ t) (phase : phaseOf t = 1)
    (code : CompactCode true t) (bit : Bool) :
    let a := q.advance late code (prior t)
    let b := q.appendBlock late a false 1
    let observe := fun x => ((encode deadUnit).power 7).cut q late x bit
    (observe a).2 ≠ (observe b).2 := by
  have result := seven_eight q late phase code bit
  dsimp only at result ⊢
  have step (x : CompactCode true t) :
      ((encode deadUnit).power 7).apply q late (q.appendBlock late x false 1) =
        ((encode deadUnit).power 8).apply q late x := by
    rw [(power_encode deadUnit 7).2 q late,(power_encode deadUnit 8).2 q late,
      apply_encode,apply_encode,advance_units,advance_units,q.appendBlock_merge]
  have swap (x : CompactCode true t) :
      ((encode deadUnit).power 7).cut q late (q.appendBlock late x false 1) bit =
        ((encode deadUnit).power 8).cut q late x bit := by rw [Word.cut,step,Word.cut]
  rw [result.1,swap,result.2]
  decide

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

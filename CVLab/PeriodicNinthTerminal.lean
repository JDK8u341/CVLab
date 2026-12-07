import CVLab.PeriodicFifthPhases
import CVLab.PeriodicNinthExpiry
import CVLab.PeriodicFifthSeam

namespace CVLab.PeriodicColumns

private def lastWideCycle (lo hi : Int) : Nat := (hi-lo-18).toNat/8

/-- Drop complete pairs of recurrent cycles, preserving the parity
of the last wide Life cycle. A startup cycle is never dropped. -/
def ninthTerminalSkip (lo hi : Int) : Nat :=
  let cycles := lastWideCycle lo hi
  4*(cycles-ninthKeptCycles cycles)

def ninthTerminalWidth (lo hi : Int) : Nat :=
  (hi-lo-2*(ninthTerminalSkip lo hi : Int)+1).toNat

theorem ninthTerminal_budget (high : Bool) (lo hi : Int) :
    ninthTerminalWidth lo hi ≤ 58 ∧ ninthRunExpiry high (ninthTerminalWidth lo hi) ≤ 261 := by
  let cycles := lastWideCycle lo hi
  have cap := ninthKeptCycles_bound cycles
  have valid := ninthKeptCycles_le cycles
  have width : ninthTerminalWidth lo hi ≤ 58 := by
    change (hi-lo-2*((4*(cycles-ninthKeptCycles cycles) : Nat) : Int)+1).toNat ≤ 58
    by_cases wide : lo+18 ≤ hi
    · have range : (cycles : Int) = (hi-lo-18)/8 := by dsimp [cycles,lastWideCycle]; omega
      omega
    · have none : cycles = 0 := by dsimp [cycles,lastWideCycle]; omega
      omega
  have clock : ninthCutClock high 8 ≤ 17 := by cases high <;> decide
  refine ⟨width,?_⟩
  dsimp only [ninthRunExpiry,eighthRunExpiry,seventhRunExpiry,sixthRunExpiry,fifthRunExpiry]
  omega

private theorem ninthTerminal_replay (high : Bool) (lo hi : Int) (t : Nat) (x : Int)
    (age : 0 < t) (terminal : readNinthWide high lo hi t x = none) :
    let skip := ninthTerminalSkip lo hi
    ninthReplay (planarRule high) (liveInterval lo hi) t =
      ninthReplay (planarRule high) (liveInterval (lo+skip) (hi-skip)) (t-skip) := by
  by_cases wide : lo+18 ≤ hi
  · have failed : ¬ lo+1+4*(((t-1)/4 : Nat) : Int)+16 ≤ hi-1-4*(((t-1)/4 : Nat) : Int) := by
      intro would
      have yes := And.intro age would
      change (if 0 < t ∧ lo+1+4*(((t-1)/4 : Nat) : Int)+16 ≤ hi-1-4*(((t-1)/4 : Nat) : Int)
        then some _ else none) = none at terminal
      rw [if_pos yes] at terminal
      contradiction
    have room : lo+18+8*(lastWideCycle lo hi : Int) ≤ hi := by unfold lastWideCycle; omega
    have passed : 4*lastWideCycle lo hi+1 ≤ t := by unfold lastWideCycle; omega
    exact ninthReplay_trim high lo hi (lastWideCycle lo hi) t room passed
  · have none : lastWideCycle lo hi = 0 := by unfold lastWideCycle; omega
    simp [ninthTerminalSkip,none]

private theorem ninthTerminal_endpoints (lo hi : Int) (order : lo ≤ hi) :
    let skip := ninthTerminalSkip lo hi
    let width := ninthTerminalWidth lo hi
    lo+(skip : Int)+width-1 = hi-skip := by
  let cycles := lastWideCycle lo hi
  have small := ninthKeptCycles_le cycles
  have room : 8*(cycles : Int) ≤ hi-lo := by unfold cycles lastWideCycle; omega
  change lo+((4*(cycles-ninthKeptCycles cycles) : Nat) : Int)+
    ((hi-lo-2*((4*(cycles-ninthKeptCycles cycles) : Nat) : Int)+1).toNat : Nat)-1 =
    hi-((4*(cycles-ninthKeptCycles cycles) : Nat) : Int)
  omega

/-- The wide branch reads the phase directly. At collision the reader
replays only the shortened run, with a depth-nine expiry shortcut. -/
def readNinthIsolated (high : Bool) (lo hi : Int) (t : Nat) (x : Int) : Bool :=
  if t = 0 then false else
    match readNinthWide high lo hi t x with
    | some value => value
    | none =>
      let skip := ninthTerminalSkip lo hi
      readNinthRun high (liveInterval (lo+skip) (hi-skip)) (ninthTerminalWidth lo hi) (t-skip) x

theorem readNinthIsolated_exact (high : Bool) (settled : NinthGuardsSettle high)
    (lo hi : Int) (t : Nat) (x : Int) (order : lo ≤ hi) :
    readNinthIsolated high lo hi t x = (ninthReplay (planarRule high) (liveInterval lo hi) t).2 x := by
  unfold readNinthIsolated
  by_cases initial : t = 0
  · subst t
    rfl
  · rw [if_neg initial]
    cases observed : readNinthWide high lo hi t x with
    | some value => exact readNinthWide_exact high lo hi t x value observed
    | none =>
      let skip := ninthTerminalSkip lo hi
      let width := ninthTerminalWidth lo hi
      let a := lo+(skip : Int)
      let b := hi-(skip : Int)
      let short := liveInterval a b
      have endEq : a+(width : Int)-1 = b := ninthTerminal_endpoints lo hi order
      change readNinthRun high short width (t-skip) x = _
      rw [ninthTerminal_replay high lo hi t x (by omega) observed]
      change readNinthRun high short width (t-skip) x =
        (ninthReplay (planarRule high) short (t-skip)).2 x
      rw [ninth_exact _ (ruleChoice high) short 0 _]
      by_cases within : a ≤ x ∧ x < a+width
      · exact readNinthRun_exact high settled short 0 a width (t-skip)
          (fun _ l u => decide_eq_true ⟨l,by omega⟩) (decide_eq_false (by omega))
          (decide_eq_false (by omega)) x within.1 within.2
      · unfold readNinthRun
        split
        · next expired =>
          have hole : short x = false := decide_eq_false (by omega)
          have past : ninthCutClock high 8 ≤ t-skip := by
            have minimum := Nat.le_max_left (ninthCutClock high 8) (eighthRunExpiry width)
            unfold ninthRunExpiry at expired
            omega
          exact (settled short 0 x hole (t-skip) past 8 (by decide)).symm
        · exact readNinthLocal_exact high short 0 (t-skip) x

theorem readNinthIsolated_planar (high : Bool) (settled : NinthGuardsSettle high) (origin lo hi : Int)
    (t : Nat) (x : Int) (order : lo ≤ hi) :
    readNinthIsolated high lo hi t x =
      evolve (planarRule high) t (rowSeed origin (liveInterval lo hi)) (x,origin-t+8) :=
  (readNinthIsolated_exact high settled lo hi t x order).trans
    (ninth_exact _ (ruleChoice high) _ origin t x)

theorem readNinthLifeIsolated_planar (origin lo hi : Int) (t : Nat) (x : Int) (order : lo ≤ hi) :
    readNinthIsolated false lo hi t x = evolve life t (rowSeed origin (liveInterval lo hi)) (x,origin-t+8) :=
  readNinthIsolated_planar false (by unfold NinthGuardsSettle; exact ninthLife_column_blank)
    origin lo hi t x order

end CVLab.PeriodicColumns

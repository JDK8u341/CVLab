import CVLab.QuietSeamFiveRow
import CVLab.QuietSeamPlanarBank

namespace CVLab.CausalColumnSeam.SecondCut

open QuietProbe (coverage liveCoverage deadDeadline bankGuard deadlineRows deadlineRows_exact slotDeadlines_exact)

def sampledRows (origin : Int) (rows : Int → Row) (i : Nat) : Row := rows (origin+(i : Int)-2)

theorem frame_sample (origin : Int) (rows : Int → Row) (i : Nat) :
    streamFrame (sampledRows origin rows) i = window rows (origin+(i : Int)) := by
  funext j
  simp only [streamFrame,sampledRows,window,Int.natCast_add,Int.add_assoc]

def localClear (high : Bool) (origin : Int) (line : Int → Bool) (rows : Nat → Row) (i : Nat) : Bool :=
  clear high (window line (origin+(i : Int))) (streamFrame rows i)

def localPulse (high : Bool) (origin : Int) (line : Int → Bool) (rows : Nat → Row) (i : Nat) : Bool :=
  pulse high (window line (origin+(i : Int))) (streamFrame rows i)

def bankChecks (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (QuietProbe.Observation span)) (i : Nat) : Check :=
  let input := window line (origin+(i : Int))
  let needed := coverage queries i
  let live := liveCoverage queries i
  { test := fun rows =>
      let on := pulse high input rows
      if (!needed || clear high input rows) && (!live || on) then some on else none
    stamp := i+2
    deadline := deadDeadline queries i }

theorem runBank_exact (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (QuietProbe.Observation span))
    (rows : Nat → Row) :
    0 < run (bankChecks high origin line queries) rows span ↔
      ∀ q ∈ queries, q.satisfied (localClear high origin line rows) (localPulse high origin line rows) := by
  rw [run_eq_monitor]
  let alive := localPulse high origin line rows
  let allowed := localClear high origin line rows
  let guard := fun (i : Nat) (_ _ _ : QuietProbe.Row) => bankGuard queries (allowed i) (alive i) i
  let pulse := fun (i : Nat) (_ _ _ : QuietProbe.Row) => alive i
  change 0 < QuietProbe.runRows (deadlineRows guard pulse (deadDeadline queries)) (fun _ => 0) span ↔ _
  rw [deadlineRows_exact]
  exact slotDeadlines_exact queries allowed alive

def physical (q : QuietProbe.Observation span) (high : Bool) (origin : Int) (line : Int → Bool) (rows : Int → Row) : Prop :=
  (∀ j, q.inCone origin j → clear high (window line j) (window rows j) = true) ∧
  evolve (probeRule high) (2+q.delay) (seed line rows) (2+(q.delay : Int),origin+(q.center : Int)) = q.live

theorem physical_exact (q : QuietProbe.Observation span) (high : Bool) (origin : Int) (line : Int → Bool) (rows : Int → Row) :
    physical q high origin line rows ↔
      q.satisfied (localClear high origin line (sampledRows origin rows)) (localPulse high origin line (sampledRows origin rows)) := by
  have quiet : (∀ j, q.inCone origin j → clear high (window line j) (window rows j) = true) ↔
      ∀ i, q.lo ≤ i → i ≤ q.hi → localClear high origin line (sampledRows origin rows) i = true := by
    simpa only [localClear,frame_sample] using q.quantify_cone origin (fun j => clear high (window line j) (window rows j) = true)
  let time := 2+q.delay
  let center := origin+(q.center : Int)
  let value := evolve (probeRule high) time (seed line rows) (2+(q.delay : Int),center)
  let front := localPulse high origin line (sampledRows origin rows)
  have truth (cleared : ∀ j, q.inCone origin j → clear high (window line j) (window rows j) = true) :
      value = true ↔ ∀ i, q.lo ≤ i → i ≤ q.hi → front i = true := by
    have physical := quiet_second_exact high q.delay line rows center (fun j lo hi => cleared j ⟨lo,hi⟩)
    apply physical.trans
    simpa only [front,localPulse,frame_sample,QuietProbe.Observation.inCone,and_imp,center] using q.quantify_cone origin
      (fun j => pulse high (window line j) (window rows j) = true)
  have read (cleared : ∀ j, q.inCone origin j → clear high (window line j) (window rows j) = true) :
      value = q.live ↔
        if q.live then (∀ i, q.lo ≤ i → i ≤ q.hi → front i = true) else (∃ i, q.lo ≤ i ∧ i ≤ q.hi ∧ front i = false) := by
    cases wanted : q.live with
    | true => simpa only [if_true] using truth cleared
    | false =>
      simp only [Bool.false_eq_true,if_false]
      rw [← QuietProbe.false_in_interval q front,← truth cleared]
      cases value <;> simp
  exact ⟨fun ⟨ahead,readout⟩ => ⟨quiet.mp ahead,(read ahead).mp readout⟩,
    fun ⟨ahead,readout⟩ => ⟨quiet.mpr ahead,(read (quiet.mpr ahead)).mpr readout⟩⟩

def placeRows (origin : Int) (span : Nat) (rows : Nat → Row) (j : Int) : Row :=
  if origin-2 ≤ j ∧ j ≤ origin+(span : Int)+1 then rows (j-origin+2).toNat else 0

theorem placeRows_support (origin : Int) (span : Nat) (rows : Nat → Row) (j : Int)
    (away : j < origin-2 ∨ origin+(span : Int)+1 < j) : placeRows origin span rows j = 0 := if_neg (by omega)

theorem sample_placed (origin : Int) (span : Nat) (rows : Nat → Row) (i : Nat) (fits : i ≤ span+3) :
    sampledRows origin (placeRows origin span rows) i = rows i := by
  unfold sampledRows placeRows
  rw [if_pos (by omega),show (origin+(i : Int)-2-origin+2).toNat = i by omega]

def solveBank (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (QuietProbe.Observation span)) : Bool :=
  hasScore (scan (bankChecks high origin line queries) span)

/-- Search uses the 256 four-row boundary states. No part of the scan
    depends on the length of the subsequent blank-front evolution. -/
theorem solveBank_exact (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (QuietProbe.Observation span)) :
    solveBank high origin line queries = true ↔ ∃ rows : Int → Row, ∀ q ∈ queries, physical q high origin line rows := by
  rw [solveBank,hasScore_scan]
  constructor
  · rintro ⟨localRows,accepts⟩
    let rows := placeRows origin span localRows
    have equals : run (bankChecks high origin line queries) (sampledRows origin rows) span =
        run (bankChecks high origin line queries) localRows span := by
      apply run_congr
      exact fun i fits => sample_placed origin span localRows i fits
    have natural := (runBank_exact high origin line queries (sampledRows origin rows)).mp (equals.symm ▸ accepts)
    exact ⟨rows,fun q member => (physical_exact q high origin line rows).mpr (natural q member)⟩
  · rintro ⟨rows,reads⟩
    exact ⟨sampledRows origin rows,(runBank_exact high origin line queries (sampledRows origin rows)).mpr
      (fun q member => (physical_exact q high origin line rows).mp (reads q member))⟩

end CVLab.CausalColumnSeam.SecondCut

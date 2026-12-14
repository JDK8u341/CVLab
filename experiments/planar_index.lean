import CVLab.PlanarIndexLower
import Lean

open CVLab CVLab.PlanarIndex Lean Elab Command

/-! Axiom audit for all CVLab.PlanarIndex theorems, plus executable
    encoding/decoding and point-list checks piped to experiments/planar_index.py. -/

run_cmd do
  let environment ← getEnv
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked := 0
  let mut shared : CollectAxioms.State := {}
  for (name, info) in environment.constants.toList do
    let userName := (privateToUserName? name).getD name
    if (`CVLab.PlanarIndex).isPrefixOf userName then
      if let .axiomInfo premise := info then
        unless premise.isUnsafe && Compiler.isEagerLambdaLiftingName name do
          throwError "Unexpected CVLab.PlanarIndex axiom {name}"
      if let .thmInfo _ := info then
        let (_, next) := ((CollectAxioms.collect name).run environment).run shared
        for i in [shared.axioms.size:next.axioms.size] do
          let axiomName := next.axioms[i]!
          unless allowed.contains axiomName do
            throwError "Theorem {name} depends on unexpected axiom {axiomName}"
        shared := next
        checked := checked + 1
  if checked < 30 then
    throwError "Expected at least 30 PlanarIndex theorems, found {checked}"
  logInfo m!"Audited {checked} CVLab.PlanarIndex theorems."

private def fmtPoints (ps : List Point) : String :=
  String.intercalate ";" (ps.map fun p => s!"{p.1},{p.2}")

def main : IO Unit := do
  -- Verify encodeMatrix / decodeMatrix round-trip exhaustively on 2×3 grids (64 matrices).
  for code in List.finRange (2^(2*3)) do
    let m := decodeMatrix 2 3 code
    let enc := encodeMatrix 2 3 m
    unless enc.toNat == code.val do
      throw (IO.userError s!"Round-trip mismatch at code={code.val}: got {enc.toNat}")
  -- Emit exact Lean-generated gridPoints + probePoints cases for independent Python simulation.
  let mut emitted := 0
  for high in [false, true] do
    -- Exhaustive H=1, K=4 (16 matrices × 4 addresses = 64 cases per rule)
    for mask in [0:16] do
      let bits : Fin 1 → Fin 4 → Bool := fun _ k => mask.testBit k.val
      let leftPts := gridPoints high 1 4 bits
      for k in List.finRange 4 do
        let rightPts := probePoints high (H := 1) ⟨0,by decide⟩ k
        let expected := if bits ⟨0,by decide⟩ k then 1 else 0
        let t := 48 * 4 + (mask % 5)
        let ruleFlag := if high then 1 else 0
        IO.println s!"case {ruleFlag} 1 4 0 {k.val} {t} {expected} | {fmtPoints leftPts} | {fmtPoints rightPts}"
        emitted := emitted + 1
    -- Multi-lane H×K cases (H=2..4, K=2..5)
    let configs : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
      (2, 3, 0b101101, 0, 2, 0),
      (2, 3, 0b101101, 1, 1, 7),
      (3, 4, 0b110100110101, 2, 3, 5),
      (3, 4, 0b110100110101, 1, 0, 12),
      (4, 3, 0b011010111001, 3, 2, 3),
      (4, 3, 0b011010111001, 2, 1, 11)
    ]
    for (H, K, mask, jv, kv, extra) in configs do
      if hJ : jv < H then
        if hK : kv < K then
          let bits : Fin H → Fin K → Bool := fun j k => mask.testBit (j.val * K + k.val)
          let leftPts := gridPoints high H K bits
          let rightPts := probePoints high ⟨jv,hJ⟩ ⟨kv,hK⟩
          let expected := if bits ⟨jv,hJ⟩ ⟨kv,hK⟩ then 1 else 0
          let t := 48 * K + extra
          let ruleFlag := if high then 1 else 0
          IO.println s!"case {ruleFlag} {H} {K} {jv} {kv} {t} {expected} | {fmtPoints leftPts} | {fmtPoints rightPts}"
          emitted := emitted + 1
  IO.println s!"emitted {emitted}"

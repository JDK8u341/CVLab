import CVLab.PeriodicFifthInterfaces
import CVLab.PeriodicFrontProgram

open CVLab CVLab.PeriodicColumns CVLab.PeriodicColumns.FifthInterfaces
open CVLab.PeriodicColumns.TrailColumns (Gap)

private def trace (p : Nat) (row : Row p) (high : Bool) (horizon : Nat) : Array (Array FifthColumn) := Id.run do
  let addresses := (List.finRange (p+1)).toArray
  let mut previous := addresses.map fun i => FifthColumn.seed (row i)
  let mut frames := #[previous]
  for _ in [:horizon] do
    let atColumn (x : Int) := previous[(residue p x).val]?.getD (.seed false)
    previous := addresses.map fun i =>
      let x : Int := i.val
      FifthColumn.next (planarRule high) (atColumn (x-1)) (atColumn x) (atColumn (x+1))
    frames := frames.push previous
  return frames

private def traceRead (p : Nat) (frames : Array (Array FifthColumn)) (x : Int) (age : Nat) : Bool :=
  ((frames[age]!).getD (residue p x).val (.seed false)).fifth

private def checkTriple (a b c : Nat) (positive : 0 < a ∧ 0 < b ∧ 0 < c) (large : Bool) : IO Nat := do
  have posA := positive.1
  have posB := positive.2.1
  have posC := positive.2.2
  let p := a+b+c-1
  let first : Fin (p+1) := ⟨0,by dsimp [p]; omega⟩
  let second : Fin (p+1) := ⟨a,by dsimp [p]; omega⟩
  let third : Fin (p+1) := ⟨a+b,by dsimp [p]; omega⟩
  let ab : Gap p := ⟨first,second⟩
  let bc : Gap p := ⟨second,third⟩
  let ca : Gap p := ⟨third,first⟩
  let s₀ : Seam p := ⟨ca,ab,rfl⟩
  let s₁ : Seam p := ⟨ab,bc,rfl⟩
  let s₂ : Seam p := ⟨bc,ca,rfl⟩
  let shared := s₁.prepare
  let w₀ : RunWindow p := ⟨s₀,s₁,rfl⟩
  let w₁ : RunWindow p := ⟨s₁,s₂,rfl⟩
  let plane : FrontProgram p := ⟨SparseRow.ofZeros p [first,second,third],19,0⟩
  let x : Int := -((p+1 : Nat) : Int)*(if large then 10^100 else 3)
  let y := x+a
  let z := y+b
  let left := w₀.programPrepared x s₀.prepare shared
  let right := w₁.programPrepared y shared s₂.prepare
  unless left.rightPulse == right.leftPulse && left.width == a-1 && right.width == b-1 do
    throw (IO.userError "Adjacent programs failed to share the prepared pulse")
  let mut checked := 0
  for high in [false,true] do
    let frames := if large then #[] else trace p plane.row.alive high 12
    let expected (position : Int) (age : Nat) :=
      if large then (plane.advance age).read high (position,19-age+4)
      else traceRead p frames position age
    let ages := if large then [0,4,5,6,7,10,12,10^100+5] else List.range 13
    for age in ages do
      for (seam,position) in [(s₀,x),(s₁,y),(s₂,z)] do
        unless seam.read age == expected position age do
          throw (IO.userError s!"Incorrect pulse for widths {a}, {b}, {c} at {position}, age {age}")
        checked := checked+1
      for program in [left,right] do
        for i in List.finRange program.width do
          unless program.read high age i == expected (program.start+i.val) age do
            throw (IO.userError s!"Incorrect interior for widths {a}, {b}, {c}, age {age}")
          checked := checked+1
  return checked

private def checkSingle (p : Nat) : IO Nat := do
  let hole : Fin (p+1) := ⟨0,by omega⟩
  let gap : Gap p := ⟨hole,hole⟩
  let seam : Seam p := ⟨gap,gap,rfl⟩
  let row : Row p := fun i => i.val != 0
  for high in [false,true] do
    let frames := trace p row high 12
    for age in [:13] do
      unless gap.width == p+1 && !seam.read age && seam.read age == traceRead p frames (p+1 : Nat) age do
        throw (IO.userError "Single-hole self-loop produced a pulse")
  return 26

def main : IO Unit := do
  let mut count := 0
  for a in List.range 8 do
    for b in List.range 8 do
      for c in List.range 8 do
        count := count+(← checkTriple (a+1) (b+1) (c+1) (by omega) false)
  for p in [:12] do
    count := count+(← checkSingle p)
  let large := ← checkTriple 4 6 (2^90-10) (by decide) true
  IO.println s!"{count} periodic reads matched direct stepping in Life and HighLife; {large} sparse plane reads matched at period 2^90 up to age 10^100+5."

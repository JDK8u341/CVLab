import CVLab.FrontSeventhRLE

open CVLab.FrontSeventh

/-- Purposely include one-cell gaps, short runs, multiple phases, and
    nonzero trim on both ends of the radius-t cone. -/
private def fixture : RLE := Id.run do
  let widths := [1,21,5] ++ List.range' 137 25 ++ [2,9] ++ List.range' 293 25 ++ [1,7]
  let mut runs := #[]
  let mut start := 3
  for w in widths do
    runs := runs.push (start,start+w-1)
    start := start+w+1+w%4
  return ⟨-6100,runs⟩

private def large (n i : Nat) : RLE :=
  let runs := Array.ofFn fun j : Fin n => (3*j.val,3*j.val+1)
  ⟨-(10^105),runs.push (3*n,3*n+142+8*i)⟩

def main (args : List String) : IO Unit := do
  for bad in ([⟨0,#[(1,0)]⟩, ⟨0,#[(1,3),(4,8)]⟩,
      ⟨0,#[(2,9),(7,17)]⟩, ⟨0,#[(9,10),(1,3)]⟩] : List RLE) do
    if bad.checked then throw (IO.userError "Bad RLE admitted.")
  let empty : RLE := ⟨-11,#[]⟩
  unless empty.checked && !(empty.jump true (10^100) (-9)) do
    throw (IO.userError "Empty row mismatch.")
  let n := 100000
  let i := 10^100
  let s := large n i
  let t := 78+4*i
  let x := s.hi n+9-t
  unless s.checked && s.locate? x == some n && s.steps x ≤ s.runs.size.log2+1 do
    throw (IO.userError "Locator failed.")
  for high in [false,true] do
    unless s.jump high t x && !(s.jump high t (s.lo n-1)) do
      throw (IO.userError "Edge pulse or gap failed.")
  if args == ["oracle"] then
    let a := fixture
    unless a.checked do throw (IO.userError "Bad fixture.")
    let count := a.cut a.runs.size + 4
    IO.println s!"seed {a.origin} {count} {a.runs.toList}"
    for high in [false,true] do
      for age in [77,78,79,80,155,156,157,158] do
        let mut lit := []
        for j in [0:count] do
          if a.jump high age (a.origin+j) then lit := j :: lit
        IO.println s!"row {high} {age} {lit.reverse}"
      for age in [0,1,6,12,29,76] do
        for j in [0,3,10,112,241,5508,count-2] do
          let y := a.origin+j
          IO.println s!"early {high} {age} {j} {a.jump high age y}"
  IO.println s!"OK: {s.runs.size} live runs; {s.steps x} interior probes; both rules lit at age 78+4*10^100."

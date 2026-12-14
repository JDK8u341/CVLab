import CVLab.PlanarSupportGate

open CVLab CVLab.PlanarSupport

/-- Deterministic 11×11 soups at four densities, plus a distant outlier
    and repeated entries in the unsorted input list. -/
private def soup (i : Nat) : List Point := Id.run do
  let cutoff := [12,26,43,71][i%4]!
  let mut state := i+9281
  let mut cells := []
  for n in [0:121] do
    state := (state*48271)%2147483647
    if state%100 < cutoff then
      cells := (((n%11 : Nat) : Int)-5,((n/11 : Nat) : Int)-5) :: cells
  return (-500,431) :: cells ++ cells.take 3

private def centers (t : Nat) : List Point :=
  let s : Int := t
  [(0,0),(-2,1),(3,-1),(-5,5),(1,-4),(2,5),(-6,1),(7,2),
   (-4,s+3),(3,-s-3),(s+4,2),(-s-3,-2),(0,s+5),(-s-5,4),(s+6,-s-4)]

def main : IO Unit := do
  for i in [0:16] do
    let cells := soup i
    IO.println s!"soup {i} {cells}"
    for t in [0:14] do
      let queries := (centers t).map fun c => (c.1,c.2,if gate cells t c then 1 else 0)
      IO.println s!"test {t} {queries}"
  for k in ([1,2,3,6,13,100,10^100] : List Nat) do
    let t := 2*k+1
    let pair : List Point := [(-(k : Int),t),(t,1-(k : Int))]
    unless !gate pair t (0,0) && gate ((0,0)::pair) t (0,0) do
      throw (IO.userError "Sharpness witness mismatch")
  unless !gate [] 0 (0,0) && !gate [] (10^100) (0,0) do
    throw (IO.userError "Nonempty gate for empty seed")
  IO.println "checked"

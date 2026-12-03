import CVLab.ThresholdGlobalPair

open CVLab CVLab.ThresholdSeamClosure
open CVLab.ThresholdSeamClosure.EndpointSignatures (portName width denseRoot denseRoot_closed)
open CVLab.ThresholdSeamClosure.GlobalPair
open CVLab.IndependentChainConditionalBudget (Layout)
open CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

private def check {m : Nat} {widths : Fin m → Nat} (seams : List (Seam widths)) : IO Nat := do
  let g := Fiber.geometry seams
  let layout := Layout.build widths
  let root := denseRoot seams layout
  let ports := List.finRange layout.size
  let selected := best g
  let mut smallest := layout.size
  let mut attained := false
  for i in ports do
    for j in ports do
      let p := layout.port i
      let q := layout.port j
      let dense := (root.widthCertificate (denseRoot_closed seams layout) [i,j]).val.chains.length
      smallest := min smallest dense
      if let some ((x,y),b) := selected then
        if portName x == portName p && portName y == portName q && b == dense then
          attained := true
  if ports.isEmpty then
    unless selected.isNone do throw (IO.userError "returned a pair on an empty interface")
  else
    unless attained && (selected.map Prod.snd) == some smallest do
      throw (IO.userError "compressed optimum disagreed with the entire dense pair scan")
  unless (candidates g).length ≤ 1+(m+4*seams.length)+(m+4*seams.length)^2 do
    throw (IO.userError "candidate count exceeded its proved bound")
  pure (ports.length^2)

private abbrev smallWidths : Fin 2 → Nat := fun _ => 5

private def edges : List (Seam smallWidths) :=
  [⟨0,0,1,0⟩,⟨0,3,1,0⟩,⟨0,4,1,2⟩,⟨1,2,0,0⟩,⟨1,4,0,4⟩,
    ⟨0,3,0,0⟩,⟨1,2,1,0⟩,⟨0,3,1,0⟩]

private def small : IO Unit := do
  let mut checked := 0
  for mask in [:2^edges.length] do
    let seams := edges.zipIdx.filterMap fun (e,i) => if mask.testBit i then some e else none
    checked := checked + (← check seams)
  let a ← check ([] : List (Seam (fun (_ : Fin 0) => 0)))
  let b ← check ([] : List (Seam (fun (_ : Fin 2) => 0)))
  let c ← check ([] : List (Seam (fun (_ : Fin 1) => 1)))
  let d ← check ([] : List (Seam (fun (i : Fin 3) => if i.val = 2 then 4 else 0)))
  IO.println s!"Compared 260 global optima with {checked+a+b+c+d} dense ordered pairs."

private abbrev wide (k : Nat) : Fin 1 → Nat := fun _ => 11*k

private def huge (bits : Nat) : IO Unit := do
  let k := 2^bits
  have hk : 0 < k := Nat.two_pow_pos _
  let seams : List (Seam (wide k)) :=
    [⟨0,⟨7*k-1,by change 7*k-1 < 11*k; omega⟩,0,⟨4*k-1,by change 4*k-1 < 11*k; omega⟩⟩]
  let g := Fiber.geometry seams
  let some ((p,q),b) := best g | throw (IO.userError "missing large optimum")
  let lo := min p.2.val q.2.val
  let hi := max p.2.val q.2.val
  let n := 11*k
  let regions := (axes seams).length
  let compared := (candidates g).length
  unless lo+1 < 4*k && 7*k ≤ hi && b == (8*k)/3 && width seams [p,q] == b && regions == 4 && compared == 17 do
    throw (IO.userError s!"unexpected wide optimizer result: {regions} regions, {compared} candidates, probes {(lo,hi)}, budget {b}")
  IO.println s!"At scale 2^{bits}, {compared} candidates from {regions} regions cover {n} markers. Both selected probes are interior and lie on opposite sides of the gap."

private abbrev physicalWidths : Fin 2 → Nat := fun _ => 2

private def physical : IO Unit := do
  let layout := Layout.build physicalWidths
  let seams : List (Seam physicalWidths) := [⟨0,1,1,0⟩,⟨1,0,0,0⟩]
  let ports := List.finRange layout.size
  let some ((p,q),budget) := best (Fiber.geometry seams)
    | throw (IO.userError "missing physical optimum")
  let some first := ports.find? (fun i => layout.name i == portName p)
    | throw (IO.userError "first physical marker was absent")
  let some last := ports.find? (fun i => layout.name i == portName q)
    | throw (IO.userError "second physical marker was absent")
  let keys := (List.range (2^layout.size)).map fun bits => ports.filter fun i => bits.testBit i.val
  for rule in [life,highLife] do
    let mut rows : List (Vector Bool layout.size) := []
    for x in List.finRange 3 do
      for y in List.finRange 3 do
        let t : IndependentGliderQueries.Thresholds physicalWidths := Fin.cases x (fun _ => y)
        if seams.all (fun e => (t e.src).val > e.trigger.val || (t e.dst).val ≤ e.target.val) then
          let actual := evolve rule 3 ((IndependentGliderQueries.grid physicalWidths t).decode 0)
          rows := (Vector.ofFn fun i =>
            let name := layout.name i
            actual (Glider.marker 3 name.1.val name.2))::rows
    let cost (i j : Fin layout.size) (seed : Vector Bool layout.size) : Nat :=
      let fiber := rows.filter fun row => row.get i == seed.get i && row.get j == seed.get j
      keys.foldl (fun best key =>
        let transcript := fiber.map fun row => key.map row.get
        if transcript.eraseDups.length == fiber.length then min best key.length else best) layout.size
    let worst (i j : Fin layout.size) := rows.foldl (fun best seed => max best (cost i j seed)) 0
    let minimum := ports.foldl (fun b i => ports.foldl (fun a j => min a (worst i j)) b) layout.size
    unless worst first last == budget && budget == minimum do
      throw (IO.userError "the selected pair was not optimal for directly evolved physical markers")
  IO.println "The selected pair minimized the directly simulated generation-three budget in Life and HighLife."

def main : IO Unit := do
  small
  huge 128
  huge 512
  physical

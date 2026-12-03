import CVLab.ThresholdManyProbe

open CVLab CVLab.ThresholdSeamClosure
open CVLab.ThresholdSeamClosure.EndpointSignatures (supported portName width denseRoot denseRoot_closed)
open CVLab.ThresholdSeamClosure.ManySpacing
open CVLab.IndependentChainConditionalBudget (Layout)

private abbrev narrow : Fin 2 → Nat := fun _ => 5

private def edges : List (Seam narrow) :=
  [⟨0,3,1,0⟩,⟨1,4,0,3⟩,⟨0,4,0,2⟩,⟨1,2,1,0⟩,⟨0,0,1,4⟩,⟨1,4,0,3⟩]

private def small : IO Unit := do
  let layout := Layout.build narrow
  let ports := List.finRange layout.size
  let mut comparisons := 0
  for mask in [:2^edges.length] do
    let seams := edges.zipIdx.filterMap fun (e,i) => if mask.testBit i then some e else none
    let g := Fiber.geometry seams
    let root := denseRoot seams layout
    for lane in List.finRange 2 do
      for region in (supported seams [] lane).attach do
        let r := region.val
        if room : r.lo+2 < r.hi then
          let localPorts := ports.filter fun i =>
            let p := layout.port i
            p.1 == lane && r.lo ≤ p.2.val && p.2.val+1 < r.hi
          let sets := (List.range (2^localPorts.length)).map fun mask =>
            localPorts.zipIdx.filterMap fun (i,k) => if mask.testBit k then some i else none
          for n in [:r.hi-1-r.lo] do
            if available : n ≤ r.hi-2-r.lo then
              let (selected,budget) := placeWithin g lane r region.property room n available
              let chosen := (List.finRange (n+1)).map (portName ∘ selected)
              let mut minimum := layout.size
              let mut found := false
              for key in sets.filter (fun key => key.length == n+1) do
                let actual := (root.widthCertificate (denseRoot_closed seams layout) key).val.chains.length
                minimum := min minimum actual
                found := found || ((key.map layout.name == chosen) && actual == budget)
              unless found && minimum == budget do
                throw (IO.userError s!"interval minimum failed at seam mask {mask}, lane {lane}, and {n+1} probes")
              comparisons := comparisons+1
  IO.println s!"Compared {comparisons} interval optima over several first-batch lengths with dense reference search."

private abbrev w : Nat := 2^256
private abbrev wide : Fin 1 → Nat := fun _ => w

private def huge : IO Unit := do
  let seams : List (Seam wide) := []
  let g := Fiber.geometry seams
  let mut made := false
  for entry in (supported seams [] 0).attach do
    let r := entry.val
    if room : r.lo+2 < r.hi then
      if enough : 6 ≤ r.hi-2-r.lo then
        let (chosen,budget) := placeWithin g 0 r entry.property room 6 enough
        let ports := (List.finRange 7).map chosen
        unless budget == w/8 && width seams ports == budget do
          throw (IO.userError "wide seven-marker placement disagreed with the independent-chain bound")
        made := true
        IO.println s!"Seven markers on a 256-bit-wide interval achieved the exact budget {budget}."
  unless made do throw (IO.userError "the wide interval was missing")

def main : IO Unit := do
  small
  huge

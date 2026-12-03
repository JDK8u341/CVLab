import CVLab.ThresholdSeamClosure

open CVLab CVLab.ThresholdSeamClosure

private abbrev widths : Fin 2 → Nat := fun _ => 2

private def edges : List (Seam widths) :=
  [(⟨0,0,1,0⟩),⟨0,0,1,1⟩,⟨0,1,1,0⟩,⟨0,1,1,1⟩,
    ⟨1,0,0,0⟩,⟨1,0,0,1⟩,⟨1,1,0,0⟩,⟨1,1,0,1⟩]

private def pair (a b : Nat) (i : Fin 2) := if i = 0 then a else b

private def interval : List (Nat × Nat) := [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]

private def models : List (Fin 2 → Nat) := (List.range 3).flatMap fun a => (List.range 3).map (pair a)

private def test (cuts : Fin 2 → Nat) (edge : Seam widths) : Bool :=
  !(cuts edge.src <= edge.trigger.val) || (cuts edge.dst <= edge.target.val)

private def small : IO Unit := do
  let mut count := 0
  let mut probes := 0
  for mask in [:256] do
    let selected := edges.zipIdx.filterMap fun (e,i) => if mask.testBit i then some e else none
    for a in interval do
      for b in interval do
        let lo := pair a.1 b.1
        let hi := pair a.2 b.2
        let fits := models.filter fun cuts => (List.finRange 2).all (fun i => cuts i <= hi i) && selected.all (test cuts)
        let oracle := fits.any (fun cuts => (List.finRange 2).all (fun i => lo i <= cuts i))
        let upper := close selected hi
        unless feasible selected lo hi == oracle && (List.finRange 2).all (fun i =>
            upper.get i == fits.foldl (fun largest candidate => max largest (candidate i)) 0) do
          throw (IO.userError s!"incorrect coupled feasibility for {mask}, {a}, {b}")
        if mask % 17 == 0 then
          for lane in List.finRange 2 do
            for slot in List.finRange 2 do
              for value in [false,true] do
                let expected := fits.any (fun cuts =>
                  (List.finRange 2).all (fun i => lo i <= cuts i) && (decide (cuts lane ≤ slot.val) == value))
                let nextLo := lowerAfter (widths := widths) lo lane slot value
                let nextHi := upperAfter (widths := widths) hi lane slot value
                unless feasible selected nextLo nextHi == expected do
                  throw (IO.userError "incorrect marker feasibility")
                probes := probes+1
        let newUpper := pair a.1 b.1
        let resumed := close selected (fun i => min (upper.get i) (newUpper i))
        let fresh := close selected (fun i => min (hi i) (newUpper i))
        unless resumed == fresh do
          throw (IO.userError "tightening a saved upper bound changed the result")
        count := count+1
  IO.println s!"Checked {count} coupled intervals including cyclic seam graphs and resumed closure."
  IO.println s!"Checked {probes} possible marker values against the same joint witnesses."

private def wide : IO Unit := do
  let width := (2^128 : Nat)
  let routes : List (Seam (fun (_ : Fin 4) => 2^128)) :=
    [⟨2,⟨3,by decide⟩,3,⟨2,by decide⟩⟩,⟨1,⟨4,by decide⟩,2,⟨3,by decide⟩⟩,
      ⟨0,⟨5,by decide⟩,1,⟨4,by decide⟩⟩]
  let upper : Fin 4 → Nat := fun i => if i = 0 then 5 else width
  let closed := close routes upper
  unless closed.toList == [5,4,3,2] do throw (IO.userError "incomplete wide seam propagation")
  unless !(feasible routes (fun i => if i = 3 then 3 else 0) upper) do
    throw (IO.userError "wide propagation did not report an empty threshold box")
  IO.println s!"Three seams propagated across four domains of {width+1} thresholds each."

def main : IO Unit := do
  small
  wide

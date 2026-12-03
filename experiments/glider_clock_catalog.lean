import CVLab.RectangleGliderClockCatalog

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open LifeHistory LifeHistory.RectangleCover

-- Absolute support generated directly from the five physical cells of a slot.
private def motif : Nat → List Point
  | 0 => [(1,0),(2,1),(0,2),(1,2),(2,2)]
  | 1 => [(0,1),(1,2),(1,3),(2,1),(2,2)]
  | 2 => [(0,2),(1,3),(2,1),(2,2),(2,3)]
  | _ => [(1,1),(1,3),(2,2),(2,3),(3,2)]

private def support (names : List (Nat × Nat)) (time : Nat) : List Point :=
  let d : Int := ↑(time/4)
  let coordinates := names.flatMap fun (u,v) => (motif (time%4)).map fun (x,y) =>
    (7*(u : Int)+4*(v : Int)+d+x,4*(v : Int)+d+y)
  coordinates.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

private def bitNames (l r word : Nat) : List (Nat × Nat) :=
  (List.range r).flatMap fun v => ((List.range l).filter fun u => word.testBit (v*l+u)).map (fun u => (u,v))

private def capacity (l r h : Nat) :=
  if h == 0 then 0 else
    1 + min 16 h*(2^(l*r)-1) + (h-16)*(2^(l*r)-2^(l*(r-1)))

-- Scanning t first gives the first actual representative among inputs with
-- the same finite absolute support; this ordering is independent of the code.
private def checkLayout (l r h classes : Nat)
    (encode : Fin (2^(l*r)) → Fin h → Fin classes)
    (decode : Fin classes → Config) (representative : Fin classes → Nat × Nat) : IO Unit := do
  let mut labelOf : Std.HashMap (List Point) Nat := {}
  let mut planeOf : Std.HashMap Nat (List Point) := {}
  let mut first := 0
  let mut collisions := 0
  let mut queries := 0
  let width := 7*l + 4*r + h/4 + 7
  let height := 4*r + h/4 + 7
  let sites := (List.range width).flatMap fun (x : Nat) =>
    (List.range height).map fun (y : Nat) => ((x : Int)-2,(y : Int)-2)
  for t in List.finRange h do
    for w in List.finRange (2^(l*r)) do
      let cells := support (bitNames l r w.val) t.val
      let label := encode w t
      if let some previous := labelOf[cells]? then
        unless previous == label.val do throw (IO.userError "split one absolute plane between two labels")
        collisions := collisions+1
      else
        if planeOf.contains label.val then throw (IO.userError "merged two different absolute planes")
        unless representative label == (w.val,t.val) do
          throw (IO.userError s!"expected earliest representative {(w.val,t.val)} of label {label} at {(l,r,h)}")
        -- Earliest representatives are tested on every live cell, their whole
        -- one-cell margin and off-support sentinels. Smallest layouts also
        -- check the full enclosing window to detect spurious detached cells.
        let probes := if l*r ≤ 2 then sites else
          cells ++ cells.flatMap (fun (x,y) => [(x,y-1),(x,y+1),(x-1,y),(x+1,y)]) ++
            [(-2,-2),((width : Int),(height : Int)),(0,0)]
        let live := Std.HashSet.ofList cells
        let restored := decode label
        unless probes.all (fun p => restored p == live.contains p) do
          throw (IO.userError s!"coordinate decoder disagrees with the literal cells at {(l,r,h)}, label {label}")
        queries := queries+probes.length
        first := first+1
        labelOf := labelOf.insert cells label.val
        planeOf := planeOf.insert label.val cells
  unless first == capacity l r h && first == classes &&
      (List.finRange classes).all (fun i => planeOf.contains i.val) do
    throw (IO.userError s!"catalog gap or wrong size at {(l,r,h)}: observed {first}, declared {classes}")
  IO.println s!"{l}×{r}, H={h}: {first} labels, {collisions} repeated planes, {queries} decoded coordinates"

private def bounded (bound value : Nat) : Option (Fin bound) :=
  if fits : value < bound then some ⟨value,fits⟩ else none

-- Four explicit word/clock examples suffice here; no range of the 1,387-bit
-- words, finite labels or allowed times is materialized.
set_option exponentiation.threshold 1500 in
private def wide (classes : Nat)
    (encode : Fin (2^(19*73)) → Fin (10^40+49) → Fin classes)
    (decode : Fin classes → Config) (representative : Fin classes → Nat × Nat) : IO Unit := do
  let late := 10^40+19
  let horizon := 10^40+49
  let names := [(0,0),(6,2),(18,65)]
  let base : Nat := 1 + 2^(2*19+6) + 2^(65*19+18)
  -- Seven rows fit above the highest active row. The eighth crosses a boundary.
  let cases : List (Nat × Nat × Nat × Nat) := [
    (base,late,base <<< (7*19),late-7*16),
    (base,34,base <<< (2*19),2),
    (base <<< (7*19),late,base <<< (7*19),late),
    (0,horizon-1,0,0)]
  let mut labels := []
  for (raw,tick,firstWord,firstTime) in cases do
    let some word := bounded (2^(19*73)) raw | throw (IO.userError "word exceeds capacity")
    let some sourceTime := bounded (10^40+49) tick | throw (IO.userError "clock outside horizon")
    let some canonicalWord := bounded (2^(19*73)) firstWord | throw (IO.userError "canonical word exceeds capacity")
    let some canonicalTime := bounded (10^40+49) firstTime | throw (IO.userError "canonical clock outside horizon")
    let label := encode word sourceTime
    unless label == encode canonicalWord canonicalTime && representative label == (firstWord,firstTime) do
      throw (IO.userError "incorrect earliest representative at large time/word size")
    let active := if raw == 0 then [] else if raw == base then names else names.map fun (u,v) => (u,v+7)
    let live := support active tick
    let restored := decode label
    let margins := live.flatMap fun (x,y) => [(x+1,y),(x-1,y),(x,y+1),(x,y-1)]
    let probes := live ++ margins ++ support names tick ++ [(0,0),(-1,-1)]
    unless probes.all (fun p => restored p == live.contains p) do
      throw (IO.userError "large clock decoder disagrees with absolute five-cell coordinates")
    labels := label.val :: labels
  unless labels.eraseDups.length == 4 do throw (IO.userError "merged distinct sparse examples")
  IO.println "19×73 words, H=10^40+49: top-row, first-sixteen and dark representatives decoded at absolute coordinates"

private def unpack (l r h : Nat) (label : Fin (Glider.Words.clockClasses l r h)) : Nat × Nat :=
  let (word,tick) := Glider.Words.representative l r h label
  (word.val,tick.val)

-- Type bounds are erased. The dark constructor and reader must work even
-- when constructing the general block radix would exceed physical memory.
private def darkHuge (size : Nat) : IO Unit := do
  let l := size+1
  let r := size+3
  let h := size+5
  let code := Glider.Words.darkLabel l r h (by dsimp [h]; omega)
  let sites := [Glider.marker 0 size size,(0,0),(-1,1)]
  unless unpack l r h code == (0,0) &&
      Glider.Words.window l r h code sites == [false,false,false] &&
      sites.all (fun p => !(Glider.Words.decodeClock l r h code p)) do
    throw (IO.userError "dark label failed on enormous dimensions")
  IO.println "dark label decoded on axes greater than 10^90 without constructing the general radix"

def main : IO Unit := do
  darkHuge (10^90)
  let cases : List (Nat × Nat × Nat) := [(2,3,0),(0,0,0),(0,3,17),(2,0,33),(1,1,1),
    (1,2,4),(2,1,15),(2,2,16),(2,2,17),(1,3,32),(1,3,33),(1,3,49),(2,3,17)]
  for (l,r,h) in cases do
    checkLayout l r h (Glider.Words.clockClasses l r h) (Glider.Words.encodeClock (l := l) (r := r))
      (Glider.Words.decodeClock l r h) (unpack l r h)
  wide (Glider.Words.clockClasses 19 73 (10^40+49)) (Glider.Words.encodeClock (l := 19) (r := 73))
    (Glider.Words.decodeClock 19 73 (10^40+49)) (unpack 19 73 (10^40+49))

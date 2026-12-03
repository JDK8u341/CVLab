import CVLab.RectangleGliderEquality

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open LifeHistory LifeHistory.RectangleCover

private def span (lo hi : Int) : Slice n :=
  if h : lo ≤ hi then ⟨[⟨lo,hi,h⟩]⟩ else ⟨[]⟩

private def runs (xs : List (Int × Int)) : Slice n :=
  ⟨xs.flatMap fun (lo,hi) => (span lo hi : Slice n).runs⟩

private def wordCover (l r word : Nat) : Cover l r :=
  ofArcs ((List.finRange r).flatMap fun v =>
    ((List.finRange l).filter fun u => word.testBit (v.val*l+u.val)).map (fun u => (u,v)))

-- The oracle starts from the declared row-major word, not the rectangle cover.
private def slots (l r word : Nat) : List (Nat × Nat) :=
  (List.range r).flatMap fun v => ((List.range l).filter fun u => word.testBit (v*l+u)).map (fun u => (u,v))

private def phases : Nat → List Point
  | 0 => [(1,0),(2,1),(0,2),(1,2),(2,2)]
  | 1 => [(0,1),(1,2),(1,3),(2,1),(2,2)]
  | 2 => [(0,2),(1,3),(2,1),(2,2),(2,3)]
  | _ => [(1,1),(1,3),(2,2),(2,3),(3,2)]

private def support (names : List (Nat × Nat)) (t : Nat) : List Point :=
  let drift : Int := ↑(t/4)
  names.flatMap fun (lane,row) => (phases (t%4)).map fun (x,y) =>
    (7*(lane : Int)+4*(row : Int)+drift+x,4*(row : Int)+drift+y)

private def equalSupport (left right : List Point) : Bool :=
  left.all right.contains && right.all left.contains

private def check (a : Cover l r) (b : Cover l' r') (s t : Nat)
    (first second : List (Nat × Nat)) : IO Bool := do
  let expected := equalSupport (support first s) (support second t)
  unless Glider.samePlane a b s t == expected do
    throw (IO.userError s!"plane inequality disagreement at {(l,r)}, {(l',r')}, clocks {s}, {t}, slots {first}, {second}")
  return expected

private def small : IO Unit := do
  let ticks := [(0,0),(0,1),(1,0),(1,1),(0,4),(4,0),(0,8),(0,12),(0,15),
    (0,16),(16,0),(1,17),(17,1),(19,3),(0,32),(32,0),(1,33)]
  let mut equal := 0
  for x in [:16] do
    let a := wordCover 2 2 x
    let first := slots 2 2 x
    for y in [:8] do
      let b := wordCover 1 3 y
      let second := slots 1 3 y
      for (s,t) in ticks do
        if ← check a b s t first second then equal := equal+1
  IO.println s!"{16*8*ticks.length} cross-clock 2×2 / 1×3 comparisons, {equal} exact support equalities"

private def clipping : IO Unit := do
  -- Repeated, overlapping, adjacent and wholly exterior raw runs. Clipping
  -- leaves lanes 0..2 and rows 0..2, with multiple boxes covering some slots.
  let a : Cover 3 4 := [⟨runs [(8,11),(1,2),(-9,0),(1,2)],runs [(2,2),(-5,1),(9,10)]⟩,
    ⟨span 1 2,span 1 2⟩,⟨span (-10) (-4),span 0 3⟩]
  let b : Cover 4 5 := [⟨span 0 2,span 1 3⟩]
  let extra : Cover 4 5 := [⟨span 0 2,span 1 4⟩]
  let first := slots 3 3 511
  let second := first.map fun (u,v) => (u,v+1)
  let extended := second ++ [(0,4),(1,4),(2,4)]
  unless (← check a b 16 0 first second) && (← check b a 0 16 second first) &&
      !(← check a extra 16 0 first extended) && !(← check a b 0 16 first second) do
    throw (IO.userError "shifted dirty covers did not exercise both outcomes")
  let noLanes : Cover 0 7 := [⟨span (-9) 12,span 1 3⟩]
  let noRows : Cover 8 0 := [⟨span 0 7,span (-2) 9⟩]
  let outside : Cover 3 2 := [⟨span 3 7,span 0 1⟩,⟨span 0 2,span (-6) (-1)⟩]
  unless (← check noLanes noRows 1 17 [] []) && (← check noRows outside 19 2 [] []) &&
      !(← check outside b 2 19 [] second) do throw (IO.userError "empty axis boundary")
  IO.println "7 clipping, signed shift and empty-axis comparisons agree with whole finite supports"

@[noinline] private def wide (n h t : Nat) : IO Unit := do
  let half : Int := ↑(n/2)
  let third : Int := ↑(n/3)
  let far : Int := ↑n
  let shift : Int := ↑h
  let a : Cover n n := [⟨span (-8) half,span 3 third⟩,⟨span (far-3) (far-1),span half (half+4)⟩]
  let b (extra : Int) : Cover (n+1) (n+h+1) := [⟨span 0 half,span (3+shift) (third+shift)⟩,
    ⟨span (far-3) (far-1),span (half+shift) (half+4+shift+extra)⟩]
  let s := t+16*h
  let same := b 0
  let longer := b 1
  unless Glider.samePlane a same s t && Glider.samePlane same a t s &&
      !(Glider.samePlane a longer s t) && !(Glider.samePlane longer a t s) &&
      !(Glider.samePlane a same (s+1) t) && !(Glider.samePlane a same (s+4) t) do
    throw (IO.userError "huge rectangle endpoint, clock residue, or reverse shift mismatch")
  let left := Glider.laneCuts a same
  let right := Glider.rowCuts a same (Glider.rowShift s t)
  IO.println s!"width {n}, base time {t}, signed row difference ±{h}; equal and one-row-error decisions agree in both directions"
  IO.println s!"two boxes per cover: {left.length} × {right.length} endpoint candidates, {left.eraseDups.length * right.eraseDups.length} distinct pairs"

def main : IO Unit := do
  small
  clipping
  wide (10^35) (10^28+7) (10^40+3)

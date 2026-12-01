import CVLab.DelayedBlockNamedObservations

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named

private def mask (x : Nat) : Mask := ⟨x.testBit 0,x.testBit 1,x.testBit 2,x.testBit 3⟩

private def graph (seed : Nat) : Graph 4 :=
  let choices := (List.finRange 4).flatMap fun i => (List.finRange 4).map fun j => (i,j)
  let domains := Vector.ofFn fun i : Fin 4 => mask (((73*seed+27*i.val+31)%257)/7%16)
  let east := choices.filter fun e => (17*seed+11*e.1.val+23*e.2.val)%7 ≤ 2
  let north := choices.filter fun e => (29*seed+19*e.1.val+7*e.2.val)%11 ≤ 2
  ⟨domains,east,east.take (seed%2) ++ north⟩

private def code (glyph : Glyph) : Char :=
  Char.ofNat (48+(if glyph.below then 1 else 0)+(if glyph.above then 2 else 0))

private def showNames (values : Vector Glyph n) : String := String.mk (values.toList.map code)

private def chain (n : Nat) : Graph n :=
  let onto := (List.finRange n).filterMap fun i =>
    if h : i.val = 0 then none else some (i,⟨i.val-1,by have := i.isLt; omega⟩)
  let choices := Vector.ofFn fun i : Fin n => mask (if i.val = 0 then 8 else 12)
  ⟨choices,onto,[]⟩

private def conjunction (last : Fin 4) (allowed : Nat) : Problem 4 :=
  ⟨⟨3,5,⟨#[some 0,some 1,none,none,none,
      none,none,none,none,some 2,
      none,none,none,none,some last],rfl⟩⟩,
    [(0,mask 14),(0,mask allowed),(1,mask 8),(2,mask 8),(3,mask 6)]⟩

private def repeated (last : Fin 4) : Problem 4 :=
  ⟨⟨1,3,⟨#[some 0,none,some last],rfl⟩⟩,[]⟩

private def selfEdge : Problem 4 := ⟨⟨1,2,⟨#[some 0,some 0],rfl⟩⟩,[(0,mask 8)]⟩

private def probe (high : Bool) (t : Nat) (b : Int × Int) (localSite : Point) (value : Bool) : Observation :=
  ⟨t,add localSite (IndexedStrips.Tight2.translation (dx high) (dy high) b),value⟩

private def pairedReads (high : Bool) : List Observation :=
  if high then
    [probe high 0 (0,0) (0,2) false,probe high 1000000000000003 (0,2) (-2,4) true]
  else
    [probe high 2 (0,0) (1,0) true,probe high 1000000000000010 (0,2) (0,-2) true]

private def scenarios (high : Bool) : List (Problem 4 × List Observation) :=
  [(conjunction 0 14,[]),(conjunction 0 6,[]),(conjunction 3 6,[]),
   (repeated 0,pairedReads high),(repeated 1,pairedReads high),
   (repeated 0,(pairedReads high).take 1),(repeated 0,(pairedReads high).drop 1),
   (selfEdge,[]),(repeated 0,[⟨1000000000000003,(-510,-811),true⟩])]

#guard ((conjunction 0 6).solve false).isNone
#guard ((conjunction 3 6).solve false).isSome
#guard ((chain 20).network.solve.done.length == 20)

private def sites (high : Bool) : List Point :=
  (List.range (4*dx high+9)).flatMap fun x : Nat =>
    (List.range (2*dy high+12)).map fun y : Nat => ((x : Int)-4,(y : Int)-5)

private def showBits (bits : List Bool) : String :=
  String.mk (bits.map fun b => if b then '1' else '0')

def main : IO Unit := do
  let stress := (chain 4096).network.solve
  IO.println s!"{stress.done.length} {stress.todo.length}"
  for high in [false,true] do
    let atlas := Atlas.build high
    for seed in List.range 128 do
      match (graph seed).solve high with
      | none => IO.println "none"
      | some answer => IO.println (showNames answer.values)
    for (problem,requests) in scenarios high do
      match problem.solveObserved atlas requests with
      | none => IO.println "none"
      | some answer =>
        IO.println (showNames answer.program.values)
        for time in [0,1,2,22,23,24,25,26,39,40,44] do
          IO.println (showBits (answer.program.readWindow atlas time (sites high)))
        IO.println (showBits (requests.map fun req =>
          ((answer.program.readWindow atlas req.time [req.site]).headD false)))

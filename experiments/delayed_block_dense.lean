import CVLab.DelayedBlockDensePrograms
import CVLab.TightRectangleExamples

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense

private def off : Glyph := Glyph.blank
private def low : Glyph := ⟨true,false⟩
private def up : Glyph := ⟨false,true⟩
private def both : Glyph := ⟨true,true⟩

private def choices : List Glyph := [off,low,up,both]

private def patches : List Patch :=
  [⟨3,4,⟨#[both,low,up,off,up,low,both,off,low,both,up,off],rfl⟩⟩,
   ⟨1,2,⟨#[both,both],rfl⟩⟩,⟨1,2,⟨#[up,both],rfl⟩⟩,
   ⟨2,1,⟨#[both,low],rfl⟩⟩,⟨0,4,⟨#[],rfl⟩⟩]

private def mask : Matrix Bool := ⟨2,3,⟨#[true,false,true,false,true,false],rfl⟩⟩
private def adjacent : Matrix Bool := ⟨1,2,⟨#[true,true],rfl⟩⟩

private def distant (high : Bool) : Option (List Bool) := do
  let program ← admit high (fromOutput mask)
  let sites : List Point := [(2*(dx high : Int)-2,4),(1000000000000*(dx high : Int),4)]
  return program.readWindow (Atlas.build high) 1000000000000003 sites

#guard distant false == some [false,false]
#guard distant true == some [true,false]
#guard (admit true (fromOutput adjacent)).isNone
#guard (admit false (fromOutput adjacent)).isSome

private def samples (high : Bool) : List Point :=
  (List.range (3*dx high+9)).flatMap fun x : Nat =>
    (List.range (2*dy high+12)).map fun y : Nat => ((x : Int)-5,(y : Int)-5)

private def printBits (bits : List Bool) : String :=
  String.mk (bits.map fun bit => if bit then '1' else '0')

def main : IO Unit := do
  for high in [false,true] do
    let atlas := Atlas.build high
    IO.println (printBits (choices.flatMap fun a => choices.map fun b => horizontal high a b))
    IO.println (printBits (choices.flatMap fun a => choices.map fun b => vertical high a b))
    for patch in patches ++ [fromOutput mask,fromOutput adjacent] do
      match admit high patch with
      | none => IO.println "rejected"
      | some program =>
        IO.println "accepted"
        for t in List.range 45 do
          IO.println (printBits (program.readWindow atlas t (samples high)))

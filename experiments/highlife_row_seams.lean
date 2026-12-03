import CVLab.HighLifeRowSeams

open CVLab CVLab.HighLifeRowBlocks

private def fromList : (xs : List Bool) → Fragment xs.length
  | [] => Fragment.empty
  | b::xs => cast (congrArg Fragment (Nat.add_comm 1 xs.length))
      ((Fragment.single b).append (fromList xs))

private def openChecks : IO Nat := do
  let mut checks := 0
  for word in ([[false],[true],[true,false],[false,false,true],[false,true,true,false]] : List (List Bool)) do
    let part := fromList word
    for before in [false,true] do
      let outside : Int → Bool := fun i => if i < 0 then before else decide (i%2 = 0)
      let expected : Int → Bool := fun i =>
        if 0 ≤ i && i < (word.length : Int) then word[i.toNat]?.getD false else outside i
      for t in [-5,-4,-3,-2,-1,0,1,2,3,4,5] do
        for i in List.finRange word.length do
          for r in List.finRange 4 do
            let p : Point := (-11,4*(i.val : Int)+r.val)
            unless (part.code (phase t) before i).testBit r.val == read expected t p do
              throw (IO.userError s!"incorrect open reading at clock {t}, point {p}")
            checks := checks+1
  return checks

private def sharedTwice : SharedProgram.Program Operation [1,1] 3 :=
  .node .append (.cons .here (.cons (.there .here) .nil))
    (.node .append (.cons .here (.cons (.there .here) .nil)) (.ret .here))

private def bindingChecks : IO Unit := do
  let input := SharedProgram.Env.cons (Fragment.single true) .nil
  let literal : SharedProgram.Program Operation [1] 1 :=
    .node (.literal false) .nil (.ret .here)
  let result := (literal.bind sharedTwice).eval interpret input
  let reference : Program := ⟨#[false,true,false],by decide,0⟩
  for t in [-7,0,1,2,3,12] do
    for i in [:48] do
      let p : Point := (1,(i : Int)-24)
      unless result.periodicRead (by decide) t p == (reference.advance t).decode p do
        throw (IO.userError "shared and independent inputs were mixed during binding")

private def lastPath : (k : Nat) → Context 1 (Fragment.doublingSize 1 k) × Fragment (Fragment.doublingSize 1 k)
  | 0 => (.here,Fragment.single false)
  | k+1 =>
    let (path,old) := lastPath k
    (.right old path,old.append old)

private def hugeChecks : IO Unit := do
  let rounds := 128
  let len := Fragment.doublingSize 1 rounds
  let present := Fragment.doublingSize_pos 1 rounds (by decide)
  let (path,old) := lastPath rounds
  let updated := path.plug (Fragment.single true)
  let clock : Int := -(10^100)+1
  let word : Int → Bool := fun i => decide (i%(len : Int) = (len : Int)-1)
  for i in [-(10^120 : Int),-(len : Int)-1,-2,-1,0,1,(len : Int)-2,(len : Int)-1,len,len+1] do
    for r in [:4] do
      let point : Point := (10^55,4*i+r)
      unless updated.periodicRead present clock point == read word clock point &&
          old.periodicRead present clock point == read (fun _ => false) clock point do
        throw (IO.userError s!"incorrect persistent edit at slot {i}, row {r}")
  unless old.periodicRead present clock (0,0) && !(updated.periodicRead present clock (0,0)) do
    throw (IO.userError "the final edit must affect the first row across the periodic seam")
  let pair := (Fragment.single false).append (Fragment.single true)
  let many := pair.double rounds
  let nonempty := Fragment.doublingSize_pos 2 rounds (by decide)
  let far : Point := (-32,-(10^125)+13)
  unless many.periodicRead nonempty clock far == pair.periodicRead (by decide) clock far do
    throw (IO.userError "doubling should preserve the periodic plane")
  IO.println s!"Persistent final-letter edit in a shared period of {len} letters; 80 old/new point checks."

def main : IO Unit := do
  let count ← openChecks
  bindingChecks
  IO.println s!"{count} open point checks and 288 typed binding checks."
  hugeChecks

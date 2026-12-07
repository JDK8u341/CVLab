import CVLab.PeriodicFrontProgram
import CVLab.PeriodicUniformJumps

open CVLab CVLab.PeriodicColumns

private def directWindow (high : Bool) (seed : Int → Bool) (a : Int) (width time : Nat) :
    Vector Bool width :=
  runColumnWindow (uniformLocal high) width time (Vector.ofFn fun i => seed (a-time+i.val))

private def checkImpulse (high : Bool) : Bool :=
  let first : Int := -34
  let width := 80
  let origin : Int := -5
  (List.range 32).all fun age =>
    let reference := directWindow high (fun y => y == origin) first width age
    let program : FrontProgram 0 := ⟨SparseRow.full 0,origin,age⟩
    (List.finRange width).all fun i =>
      let y := first+i.val
      program.read high (-21,y) == reference[i.val]

private def checkBlockSeeds : Bool :=
  let a : Int := -37
  let width := 95
  let lifeSeed (j : Int) := j%7 == 1 || j%19 == 2
  let highSeed := liveInterval (-4) 6
  (List.range 36).all fun age =>
    let life := (uniformBlockPlane age (age%2 == 1) (lifeBlockPower (age/2) 1 lifeSeed))
    let lifeReference := directWindow false (uniformBlockBand false lifeSeed) a width age
    let highReference := directWindow true (uniformBlockBand false highSeed) a width age
    (List.finRange width).all fun i =>
      let point : Point := (13,a+i.val)
      life point == lifeReference[i.val] &&
        readHighBlockInterval (-4) 6 age point == highReference[i.val]

set_option exponentiation.threshold 1024 in
private def checkHuge : Bool :=
  let age : Nat := 2^512+1
  let deep : Int := 4*(2^511 : Nat)
  let origin : Int := -((2^300 : Nat) : Int)
  let period : Nat := 2^400
  let row := SparseRow.full (period-1)
  let modified := row.set ⟨0,by decide⟩ false
  let restored := modified.set ⟨0,by decide⟩ true
  let program : FrontProgram (period-1) := ⟨restored,origin,0⟩
  let moved := (program.advance (age-3)).advance 3
  let read (high : Bool) (d : Int) := moved.read high (-63,origin+d-age)
  let shift : Nat := 2^350
  let left : Int := -(shift : Int)
  let highAge : Nat := 2*shift+1
  row.isFull && !modified.isFull && restored.isFull &&
    read false deep && read false (deep+2) && !read false (deep+3) &&
    !read false (deep+4) && read true (deep+2) && !read true (deep+4) &&
    !read false (-1) && !read true (deep+100) &&
    lifeBlockPower shift 1 (fun x => x == left) 0 &&
    readHighBlockInterval (-5) 0 highAge (0,4*(shift : Int)-highAge+2) &&
    !readHighBlockInterval (-5) 0 highAge (0,4*(shift : Int)-highAge+4)

def main : IO Unit := do
  unless [false,true].all checkImpulse do
    throw (IO.userError "the full-row program disagreed with direct evolution")
  unless checkBlockSeeds do
    throw (IO.userError "the block-power or endpoint reader disagreed with direct evolution")
  unless checkHuge do
    throw (IO.userError "a large clock, depth, or persistent index operation decoded incorrectly")
  IO.println "5,120 full-row reads and 6,840 arbitrary-block and interval reads matched direct replay."
  IO.println "The main reader also exercised depths beyond 2^512, a period of 2^400 and a two-read power at 2^350."

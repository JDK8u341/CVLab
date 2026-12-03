import CVLab.DelayedPeriodicEquality

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.LatePeriodic

private def blank : Glyph := ⟨false,false⟩
private def below : Glyph := ⟨true,false⟩
private def above : Glyph := ⟨false,true⟩
private def joint : Glyph := ⟨true,true⟩

private def periods : List Period :=
  [⟨#[blank],by decide⟩,⟨#[below],by decide⟩,⟨#[above],by decide⟩,⟨#[joint],by decide⟩,
   ⟨#[below,above],by decide⟩,⟨#[below,above,below,above],by decide⟩,
   ⟨#[blank,joint,above],by decide⟩,⟨#[blank,blank,above],by decide⟩,
   ⟨#[joint,below,blank,joint,above],by decide⟩]

private def archive := #[blank,below,above,joint]

private def seedIndex (glyph : Glyph) : Nat := glyph.below.toNat+2*glyph.above.toNat

private def support (high : Bool) (time : Nat) (glyph : Glyph) : List Point :=
  (sparsePlaneRun (rule high) glyph.cells time).mergeSort fun a b =>
    a.2 < b.2 || (a.2 == b.2 && a.1 ≤ b.1)

private def realized (high : Bool) (time : Nat) := archive.map (support high time)

/-- Check all slots of a small common period using actual sparse evolution.
    Negative indices deliberately read across the periodic origin. -/
private def reference (a b : Period) (left right : Array (List Point)) : Bool :=
  let common := a.word.size*b.word.size
  (List.range common).all fun n =>
    let i := (n : Int)-(common : Int)
    let x := (a.word[(i%(a.word.size : Int)).toNat]?).getD blank
    let y := (b.word[(i%(b.word.size : Int)).toNat]?).getD blank
    left[seedIndex x]! == right[seedIndex y]!

private def small (high : Bool) : IO Unit := do
  let transient := settles high
  let times := (List.range 4).map (fun i => transient+i)
  let images := times.map (fun time => (time,realized high time))
  let mut positive := 0
  let mut checked := 0
  for a in periods do
    for b in periods do
      unless a.compare b high (transient-1) transient == none &&
        a.compare b high transient (transient-1) == none do
        throw (IO.userError "transient input should be rejected")
      for (s,left) in images do
        for (t,right) in images do
          let expected := reference a b left right
          unless a.compare b high s t == some expected do
            throw (IO.userError s!"sparse late-time reference disagreement for rule {high}, {s}, {t}")
          if expected then positive := positive+1
          checked := checked+1
  IO.println s!"HighLife={high}: {checked} period/time pairs, {positive} physical equalities."

private def huge : IO Unit := do
  let large : Nat := 10^100+84
  let absent : Period := ⟨#[blank],by decide⟩
  let paired : Period := ⟨#[joint,blank,joint,blank,blank],by decide⟩
  let blinker : Period := ⟨#[below,blank],by decide⟩
  unless absent.compare paired false large (large+1) == some true &&
      absent.compare paired true large (large+1) == some false &&
      blinker.compare blinker false large (large+1) == some false &&
      blinker.compare blinker true large (large+2) == some true do
    throw (IO.userError "erasure or parity classification failed at large time")
  IO.println "Verified Life-only payload erasure and both blinker parities at times above 10^100."

def main : IO Unit := do
  small false
  small true
  huge

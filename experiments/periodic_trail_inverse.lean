import CVLab.PeriodicTrailInverse

open CVLab CVLab.PeriodicColumns
open CVLab.PeriodicColumns.FrontInverse (Reading)
open CVLab.PeriodicColumns.TrailInverse (Branch Packet trailSite)

private def referenceBranch (row : Row p) (x : Int) : Branch p → Bool
  | .uniform => (List.finRange (p+1)).all row
  | .hole => !row (residue p x)
  | .run left right _ _ =>
    !row (residue p (x-left.val)) && !row (residue p (x+right.val)) &&
      (List.range (left.val+right.val-1)).all (fun i => row (residue p (x-left.val+1+i)))

private def reference (p : Nat) (front : List Reading) (packets : List (Packet p)) : Option Nat :=
  let scores := (List.range (2^(p+1))).filterMap fun mask =>
    let row : Row p := fun i => mask.testBit i.val
    if (front.all fun q => leadingRow row q.age q.column == q.live) &&
       (packets.all fun packet =>
         let q := packet.reading
         referenceBranch row q.column packet.branch &&
           trailingRow row (fun _ => false) q.age q.column == q.live) then
      some (FrontInverse.zeroCount row)
    else none
  scores.min?

private def smallChecks (p : Nat) : IO Nat := do
  let origin : Int := -7
  let mut feasible := 0
  for mask in [:2^(p+1)] do
    let row : Row p := fun i => mask.testBit i.val
    let sparse := SparseRow.encode p row
    let front : List Reading :=
      [⟨-1,0,sparse.front 0 (-1),true⟩,⟨2,2,sparse.front 2 2,false⟩]
    let column : Int := -2
    let shared := (Branch.ofSparse sparse column).val
    let q : Reading := ⟨column,1,sparse.trail 1 column,true⟩
    let r : Reading := ⟨column,2,sparse.trail 2 column,false⟩
    let s : Reading := ⟨1,3,sparse.trail 3 1,true⟩
    let final : Packet p := ⟨s,(Branch.ofSparse sparse s.column).val⟩
    for packets in [[⟨q,shared⟩,⟨r,shared⟩,final],
        [⟨{q with live := !q.live},shared⟩,⟨r,shared⟩,final],
        [⟨q,.uniform⟩,⟨r,shared⟩,final], [⟨q,shared⟩,⟨r,shared⟩,⟨s,.hole⟩]] do
      let compiled := TrailInverse.compile p origin front packets
      let expected := reference p front packets
      unless compiled.map (fun program => FrontInverse.zeroCount program.row.alive) == expected do
        throw (IO.userError s!"Period {p+1}, seed mask {mask}. The branch solver disagreed with exhaustive search.")
      if let some program := compiled then
        feasible := feasible+1
        let back := packets.map Packet.reading
        let chosen := TrailInverse.replay program front back
        unless chosen == (front.map Reading.live,back.map Reading.live) do
          throw (IO.userError "The common compiled witness did not reproduce the requested bits")
        for high in [false,true] do
          let rule := planarRule high
          let direct := (front.map fun q => evolve rule q.age program.initial (q.site origin),
            back.map fun q => evolve rule q.age program.initial (trailSite origin q))
          unless direct == chosen do
            throw (IO.userError "Mixed replay disagreed with direct planar evolution")
  return feasible

private def conflictCheck : IO Unit := do
  let run : Branch 6 := .run ⟨2,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide)
  let a : Packet 6 := ⟨⟨0,2,true,false⟩,run⟩
  let b : Packet 6 := ⟨⟨0,1,true,true⟩,.uniform⟩
  unless (TrailInverse.compile 6 0 [] [a]).isSome && (TrailInverse.compile 6 0 [] [b]).isSome &&
      (TrailInverse.compile 6 0 [] [a,b]).isNone do
    throw (IO.userError "Individually feasible annotations must conflict when they force different branches in one column")
  let same : Packet 6 := ⟨⟨0,1,true,true⟩,run⟩
  unless (TrailInverse.compile 6 0 [] [a,same]).isSome &&
      (TrailInverse.compile 6 0 [⟨-2,0,true,true⟩] [a]).isNone do
    throw (IO.userError "The same branch should share its endpoint identities with another time and conflict with a live front pin")

private def largeCheck : IO Unit := do
  let period : Nat := 2^90
  let p := period-1
  let middle := period/2
  let d : Fin (p+1) := ⟨middle,by decide⟩
  let branch : Branch p := .run d d (by decide) (by decide)
  let x : Int := -(10^70)*(period : Int)+(middle : Int)
  let origin : Int := -(10^75)
  let age := period/4+1
  let lateAge := 10^100+31
  let front : List Reading := [⟨x,age,true,true⟩,⟨0,0,false,false⟩,⟨x,lateAge,false,false⟩]
  let back : List Reading := [⟨x,age,true,false⟩,⟨x,lateAge,false,true⟩]
  let packets := back.map (fun q => (⟨q,branch⟩ : Packet p))
  let started ← IO.monoNanosNow
  let some program := TrailInverse.compile p origin front packets
    | throw (IO.userError "The same residue should certify both lifted endpoints of this large run")
  let built ← IO.monoNanosNow
  let actual := TrailInverse.replay program front back
  let queried ← IO.monoNanosNow
  unless actual == ([true,false,false],[true,false]) && !program.row.alive ⟨0,by decide⟩ && program.row.alive d do
    throw (IO.userError "The compiled large-period witness disagreed with the requested two-line readout")
  for high in [false,true] do
    let normal := (front.map fun q => (program.advance q.age).read high (q.site origin),
      back.map fun q => (program.advance q.age).read high (trailSite origin q))
    unless normal == actual do
      throw (IO.userError "The indexed mixed replay disagreed with the total front program reader")
  IO.println s!"Period 2^90, two lines, ages above 10^100. Compile {(built-started)/1000} μs. Five indexed reads {(queried-built)/1000} μs."

def main : IO Unit := do
  let mut feasible := 0
  for p in [:5] do
    feasible := feasible + (← smallChecks p)
  IO.println s!"248 mixed cases agreed with exhaustive minima. {feasible} feasible cases replayed under both planar rules."
  conflictCheck
  largeCheck

import CVLab.PeriodicLifeBands

open CVLab CVLab.PeriodicColumns

private def referenceCases : List (LifeBandSeed × (Int → Bool)) :=
  [ (⟨false,[]⟩,fun _ => false),
    (⟨true,[]⟩,fun _ => true),
    (⟨false,[-4]⟩,fun j => decide (-4 ≤ j)),
    (⟨true,[-4]⟩,fun j => decide (j < -4)),
    (⟨false,[-4,3,3,7]⟩,liveInterval (-4) 6),
    (⟨false,[5,-2]⟩,liveInterval (-2) 4),
    ((LifeBandSeed.interval (-5) 3).merge (LifeBandSeed.interval 1 7),
      fun j => decide ((-5 ≤ j ∧ j ≤ 0) ∨ (4 ≤ j ∧ j ≤ 7))),
    (LifeBandSeed.interval 3 2,fun _ => false) ]

private def checkScalar (entry : LifeBandSeed × (Int → Bool)) : Bool :=
  let first : Int := -36
  let width := 80
  (List.range 30).all fun age =>
    let source := uniformBlockBand false entry.2
    let input : Vector Bool (width+2*age) :=
      Vector.ofFn (fun i => source (first-age+i.val))
    let ref := runColumnWindow (uniformLocal false) width age input
    let program : LifeBandProgram := ⟨entry.1,age⟩
    (List.finRange width).all fun i => program.decode (-12,first+i.val) == ref[i.val]

private def checkPlanar (entry : LifeBandSeed × (Int → Bool)) : Bool :=
  (List.range 6).all fun age =>
    let program : LifeBandProgram := ⟨entry.1,age⟩
    let ref := evolve life age (uniformBlockPlane 0 false entry.2)
    (List.range 45).all fun i =>
      let point : Point := ((i%3 : Nat),-20+(i : Int))
      program.decode point == ref point

set_option exponentiation.threshold 1024 in
private def checkHuge : Bool :=
  let q : Nat := 2^512-1
  let age := 2*q+1
  let lo : Int := -((2^455 : Nat) : Int)
  let mid := lo+17
  let hi := lo+(2^401 : Nat)
  let joined := LifeBandSeed.interval lo hi
  let split := (LifeBandSeed.interval lo mid).merge (LifeBandSeed.interval (mid+1) hi)
  let initial : LifeBandProgram := ⟨joined,0⟩
  let program := (initial.advance (age-7)).advance 7
  let other : LifeBandProgram := ⟨split,age⟩
  let complement : LifeBandProgram := ⟨⟨true,joined.edges⟩,age⟩
  let read (j r : Int) := program.decode (-7,4*j-age+r)
  !read (lo-1) 0 && read lo 0 && !read (lo+1) 0 && read (lo+2) 0 &&
    read (hi+1) 0 && read (hi+2) 0 && read (lo+q-1) 0 && read (lo+q) 0 &&
    read (hi+q) 2 && !read (hi+q) 3 && !read (hi+q+1) 0 &&
    [lo-1,lo,mid,mid+1,hi,hi+1,lo+q,hi+q,hi+q+1].all
      (fun j => (read j 0 == other.decode (16,4*j-age)) &&
        (read j 0 == complement.decode (11,4*j-age))) &&
    initial.decode (0,4*lo) && initial.decode (0,4*hi) && !initial.decode (0,4*(hi+1))

def main : IO Unit := do
  unless referenceCases.all checkScalar do
    throw (IO.userError "the endpoint reader disagreed with scalar replay")
  unless (referenceCases.drop 2 |>.take 2).all checkPlanar do
    throw (IO.userError "the endpoint reader disagreed with planar Life")
  unless checkHuge do
    throw (IO.userError "the huge-clock endpoint, rewrite, or persistence regression failed")
  IO.println "19,200 endpoint queries matched scalar replay, and 540 matched direct planar Life."
  IO.println "A negative-origin band wider than 2^401 blocks decoded at block clock 2^512-1."

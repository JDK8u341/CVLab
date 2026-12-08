import CVLab.FrontFifth
import CVLab.PeriodicFrontProgram

open CVLab CVLab.PeriodicColumns

private def ref (row : SparseRow p) (high : Bool) (age : Nat) (x : Int) : FrontFifth.Response :=
  ((((row.front age x,row.trail age x),row.inner age x),row.fourth age x),row.fifth high age x)

private def checkLocal : IO Unit := do
  let mut readCount := 0
  let mut darkCount := 0
  let mut coneCount := 0
  for p in [5,6,7,8,11,18,30,48] do
    let patterns := [List.range (p+1),[],[0],[0,5],[0,4,10],[0,5,13],[0,3,14]]
    for holes in patterns do
      let row := SparseRow.ofZeros p (holes.map (fun (i : Nat) => residue p (Int.ofNat i)))
      let seed := fun z => row.alive (residue p z)
      for age in ([0,2,5,6,8,9,10,11,12,13,17,23,31,65] : List Nat) do
        for i in [:p+1] do
          let x := (i : Int)-3
          let length := if age < 8 then 0 else 2*(age-8)+1
          let start : Int := x-(age : Int)+8
          for high in [false,true] do
            let expected := ref row high age x
            if core : ∀ j : Fin length, seed (start+j.val) = true then
              let certified : FrontFifth.Core seed age x := .live (fun z lo hi => by
                let j : Fin length := ⟨(z-start).toNat,by
                  dsimp [length,start] at *
                  split <;> omega⟩
                have loc : start+(j.val : Int) = z := by dsimp [j,start] at *; omega
                simpa only [loc] using core j)
              unless certified.read high == expected do
                throw (IO.userError s!"Five-line query disagreed at age {age}, period {p+1}, column {x}, holes {holes}")
              readCount := readCount+1
            else
              let isHole := fun j : Fin length => !seed (start+j.val)
              let candidates := List.finRange length
              let some hole := candidates.find? isHole
                | throw (IO.userError "The test failed to locate a central hole")
              -- The checked read can return immediately once the same seed supplies a hole.
              unless expected == FrontFifth.blank && isHole hole do
                throw (IO.userError s!"A central hole left a live answer at age {age}, period {p+1}, column {x}")
              darkCount := darkCount+1
            if age ≤ 3 || (age ≤ 13 && i = 0) then
              let c := fifthCone (planarRule high) seed age x
              unless ((((c.front,c.second),c.third),c.fourth),c.fifth) == expected do
                throw (IO.userError "Five-line read disagreed with the local reference evolution")
              coneCount := coneCount+1
  IO.println s!"Checked {readCount} certified reads, {darkCount} central-hole queries and {coneCount} reference cones."

private def checkLong : IO Unit := do
  let period : Nat := 2^512
  let p := period-1
  let count : Nat := 10^100
  let age : Nat := 4*count+2
  let lo : Int := 0
  let hi : Int := 4*(age : Int)
  let x : Int := (age : Int)-6
  let seed := liveInterval lo hi
  let periodic := SparseRow.ofZeros p [residue p (lo-1),residue p (hi+1)]
  have core : ∀ z, x-(age : Int)+8 ≤ z → z ≤ x+age-8 → seed z = true := by
    intro z h₁ h₂
    exact decide_eq_true (by dsimp only [lo,hi,x] at *; omega)
  let start ← IO.monoNanosNow
  let certified : FrontFifth.Core seed age x := .live core
  let reads := [certified.read false,certified.read true]
  let done ← IO.monoNanosNow
  unless reads == [ref periodic false age x,ref periodic true age x] && reads.head!.2 do
    throw (IO.userError s!"Long five-line query returned {repr reads}")
  IO.println s!"At age 4*10^100+2 the two queries returned {repr reads} in {(done-start)/1000} μs."

def main : IO Unit := do
  checkLocal
  checkLong

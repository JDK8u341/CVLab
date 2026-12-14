import CVLab.PlanarDimerClock

open CVLab.PlanarDimer CVLab.PeriodicColumns

def main : IO Unit := do
  let huge : Nat := 10^100
  -- 10101010101 has one equal pair across the period boundary.
  let odd : Row 10 := fun i => decide (i.val % 2 = 0)
  let even : Row 9 := fun i => decide (i.val % 2 = 0)
  let a := prepare odd 5
  let b := prepare even 5
  unless a.start == some 5 && !a.initial && !(a.value 5) && a.value 6 &&
      a.value huge && !(a.value (huge+1)) do
    throw (IO.userError "Odd-period clock mismatch")
  unless b.start == none && !(b.value huge) && !(b.value (huge+1)) do
    throw (IO.userError "Alternating clock mismatch")
  let mut checks := 0
  for p in [0:8] do
    for mask in [0:2^(p+1)] do
      let r : Row p := fun j => mask.testBit j.val
      for x in [-3,0,2] do
        let c := prepare r x
        for t in [0:9] do
          let raw := repeatRow r
          let d := search raw x 0 t
          unless c.value t == jump (raw x) t d do
            throw (IO.userError s!"Mismatch at p={p}, bits={mask}, x={x}, t={t}")
          checks := checks+1
  IO.println s!"{checks} clock checks; t=10^100 and 10^100+1: odd period true/false, even false/false."

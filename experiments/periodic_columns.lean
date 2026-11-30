import CVLab.PeriodicColumnDegree

open CVLab CVLab.PeriodicColumns

def seed {p : Nat} (y : Int) (x : Fin (p+1)) : Bool :=
  (-8 ≤ y && y ≤ 8) && ((7*y+5*(x.val : Int)+y*y+1) % 11 < 5)

def checkBand (high : Bool) (p : Nat) (base : Int) (height time : Nat) : Bool :=
  let initial := crop (base-(time : Int)) (expandedHeight height time) (seed (p := p))
  let result := runBand (encoding high) height time initial
  let replayed := evolve (planarRule high) time (place (seed (p := p)))
  (List.finRange height).all fun j => (List.finRange (p+1)).all fun i =>
    result[j][i] == replayed (i.val,base+(j.val : Int))

def checks : List Bool :=
  [false,true].map fun high => [0,1,2,4,7].all fun p =>
    checkBand high p (-3) 6 3 && checkBand high p 1 3 2

#guard checks == [true,true]
#eval checks

import CVLab.SingleRowSweepWidth

open CVLab CVLab.RectangularCausalCut

def measuredWidth (r : Rule) (span h time : Nat) : Nat :=
  let sweep := ordered span h time
  (List.range (sweep.length+1)).foldl (fun widest i =>
    max widest (ColumnSweep.suffixBoundary (CausalStrip.Action.clause r) (sweep.take i) (sweep.drop i) []).length) 0

def widths (r : Rule) : List Nat :=
  [(1,1),(1,2),(2,1),(2,2),(3,2)].map fun (h,time) => measuredWidth r 3 h time

#guard widths life == [7,18,11,23,28]
#guard widths highLife == [7,18,11,23,28]
#eval (widths life,widths highLife)

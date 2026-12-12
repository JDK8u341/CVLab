import CVLab.FrontSixthManyCore
import CVLab.FrontSixthManySharp
import CVLab.FrontSixthRelativePowers

open CVLab CVLab.SharedProgram CVLab.FrontSixth.History
open CVLab.FrontSixth.History.ActionRank CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open Relative.Many Relative.Universal
open AffineCore (Equation extract)

private def sample (w : Nat) : Input := [⟨false,w-7⟩,⟨true,7⟩]

/-- Expand only the small graphs. Keep the physical assignment fixed
    across all requests, including all occurrences of each variable. -/
private def physical (rs : List (Request n)) (x : Fin n → Input) : Bool :=
  rs.all fun r => FrontStream.span (r.expand x) == r.target

private def repeated (xs : List α) :=
  let pivot := xs.length/2
  xs.drop pivot ++ xs.take pivot ++ xs.reverse ++ xs

private def sharpCheck (n : Nat) : IO Unit := do
  let rs := Sharp.requests n
  let chosen := core (repeated rs)
  unless rs.length == n+1 && (core rs).length == n+1 && chosen.length == n+1 do
    throw (IO.userError s!"Lost a necessary row at n={n}.")
  for j in [:n+1] do
    let x := fun i : Fin n => sample (if i.val+1 == j then 9 else 8)
    let sub := repeated (rs.eraseIdx j)
    let selected := core sub
    unless (List.finRange n).all (fun i => compile (x i) == 93) &&
        !physical rs x && !physical chosen x && physical sub x && physical selected x &&
        selected.length == n do
      throw (IO.userError s!"Sharp deletion witness failed for n={n}, omission {j}.")

/-- Measure 2*(a+b)+c+3 using a shared sum, a third slot and a literal. -/
private def mix (a b c : Slot n) (target : Nat) : Request n :=
  ⟨[.action,.action,.action],true,62,
    .node .concat (.cons .here (.cons (.there .here) .nil))
      (.node .concat (.cons .here (.cons .here .nil))
        (.node .concat (.cons .here (.cons (.there (.there (.there (.there .here)))) .nil))
          (.node (.block true 3) .nil
            (.node .concat (.cons .here (.cons (.there .here) .nil)) (.ret .here))))),
    .cons a (.cons b (.cons c .nil)), target⟩

private def mixedCheck (a b c : Fin n) (fourth : Option (Fin n)) : IO Unit := do
  let pair := fun j => mix (.var a) (.var j) (.fixed [⟨false,2⟩]) 39
  let tail := [mix (.var b) (.var c) (.var a) 49, mix (.var c) (.var a) (.var b) 48,
    mix (.var a) (.var a) (.var a) 43] ++
    (fourth.toList.map fun d => mix (.var a) (.var d) (.var c) 51)
  let rs := repeated (pair b :: tail)
  let alias := repeated (pair a :: tail)
  let selected := core rs
  let conflict := core alias
  unless selected.length == n && conflict.length == n+1 do
    throw (IO.userError "Unexpected mixed rank.")
  let mut hits := 0
  for k in [:4^n] do
    let x := fun i : Fin n => sample (8 + k / 4^i.val % 4)
    let expected := (List.finRange n).all (fun i => FrontStream.span (x i) == 8+i.val)
    unless (List.finRange n).all (fun i => compile (x i) == 93) &&
        physical rs x == expected && physical selected x == expected &&
        !physical alias x && !physical conflict x do
      throw (IO.userError s!"Changed physical solution at n={n}, assignment {k}.")
    if expected then
      hits := hits+1
      for r in rs do
        unless lift? (r.relative (fun _ => 93)) r.target == some (Dense.Layout.compile (r.expand x)) do
          throw (IO.userError "Discarded output could not be restored.")
  unless hits == 1 do throw (IO.userError "Expected one assignment.")
  IO.println s!"{n} slots, {4^n} assignments, rows {rs.length} to {selected.length}, one solution. Aliased rows to {conflict.length}, no solution."

/-- The expanded list would have 2^334 blocks. Only use the coefficient
    and relative interpreters on this graph. -/
private def shared : IO Unit := do
  let e := 334
  let doubled := fun (i : Fin 2) (k : Nat) =>
    (⟨[.action],false,60,ActionProgram.double false 60 e,.cons (.var i) .nil,k*2^e⟩ : Request 2)
  let a := doubled 0 8
  let b := doubled 1 9
  let wrong := doubled 0 9
  let rs := repeated [a,b,Sharp.projection 0]
  let widths := fun i : Fin 2 => 8+i.val
  let check := fun r : Request 2 => r.plan.eval widths == r.target
  let ok := core rs
  let bad := core (rs ++ [wrong])
  unless a.plan.coeff 0 == 2^e && a.plan.coeff 1 == 0 && a.graph.edges == 2*e &&
      ok.length == 2 && bad.length == 3 && ok.all check && !bad.all check do
    throw (IO.userError "Incorrect shared coefficient or alias conflict.")
  for cutoff in [0,1,2,3,4,5,8] do
    let z := compile (cutoffWitness cutoff)
    unless powerCutoff z == some cutoff && a.relative (fun _ => z) == power z cutoff do
      throw (IO.userError "Graph and power cutoff disagree.")
  let live := compile [⟨true,1⟩]
  unless (powerCutoff live).isNone && a.relative (fun _ => live) == compile [⟨true,2^e⟩] do
    throw (IO.userError "All-live graph lost its width.")
  IO.println s!"Shared graph, {e} doublings, {a.graph.edges} edges. Checked a 335-bit coefficient, seven finite cutoffs and the live case."

/-- A reproducible integer matrix, with a strictly dominant diagonal
    so that the n original rows have full rank. -/
private def randomEntry (row col : Nat) : Int :=
  let u := ((row+1)*48271 + (col+13)*69621) % 2147483647
  let v := u*u % 2147483647
  ((v % 19 : Nat) : Int)-9

private def witness (i : Fin n) : Int := (i.val : Int)-11

private def row (i : Fin n) : Equation n :=
  let v := Vector.ofFn fun j : Fin n =>
    if i == j then ((10*n+1 : Nat) : Int) else randomEntry i.val j.val
  let r : Equation n := ⟨0,fun j => v[j.val]⟩
  { r with constant := -r.eval witness }

private def combination (a b : Equation n) : Equation n :=
  let v := Vector.ofFn fun i => 3*a.coeff i - 2*b.coeff i
  ⟨3*a.constant - 2*b.constant,fun i => v[i.val]⟩

/-- Time extraction only, excluding generation and all witness checks.
    Retain the original integer labels through elimination. -/
private def dense (n : Nat) : IO Unit := do
  let rows := (List.finRange n).map row
  let more := (rows.zip rows.reverse).map fun (a,b) => combination a b
  let some a := rows.head? | throw (IO.userError "Expected a positive dimension.")
  let ok := rows ++ more ++ rows.reverse
  let data ← IO.mkRef ((ok ++ [{a with constant := a.constant+1}]).toArray)
  let table ← data.get
  let get := fun i => table[i]?.getD a
  let labels := List.range ok.length
  let all := labels ++ [ok.length]
  let begin ← IO.monoNanosNow
  let good ← IO.mkRef (extract get labels)
  let mid ← IO.monoNanosNow
  let bad ← IO.mkRef (extract get all)
  let stop ← IO.monoNanosNow
  let left ← good.get
  let right ← bad.get
  let solves := fun (x : Fin n → Int) (rs : List Nat) => rs.all fun i => (get i).eval x == 0
  unless left.length == n && right.length == n+1 && left.all labels.contains &&
      right.all all.contains && solves witness labels && solves witness left &&
      !solves witness all && !solves witness right do
    throw (IO.userError "Dense extraction changed the known solution or lost a contradiction.")
  for i in List.finRange n do
    let other := fun j => witness j + (if i == j then 1 else 0)
    unless !solves other left && !solves other right do
      throw (IO.userError "A perturbed dense witness was accepted.")
  let nz := (rows.map fun r => ((List.finRange n).filter (fun i => r.coeff i != 0)).length).sum
  IO.println s!"Dense n={n}, {nz}/{n*n} nonzero. Consistent {labels.length} to {left.length} in {(mid-begin)/1000} us, inconsistent {all.length} to {right.length} in {(stop-mid)/1000} us."

def main : IO Unit := do
  let sizes := [0,1,2,3,4,8,16,32]
  let begin ← IO.monoNanosNow
  for n in sizes do sharpCheck n
  let stop ← IO.monoNanosNow
  IO.println s!"Sharp sizes {sizes}, {sizes.sum + sizes.length} deletion witnesses including the empty subfamily, {(stop-begin)/1000} us."
  mixedCheck (n := 3) 0 1 2 none
  mixedCheck (n := 4) 0 1 2 (some 3)
  shared
  for n in [16,24,32] do dense n

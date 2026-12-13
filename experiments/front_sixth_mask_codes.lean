import CVLab.FrontSixthMaskLength
import CVLab.FrontSixthMaskPhysical

open CVLab CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open Relative.Many.ExactOne.Chain
open ContiguousSeam.CountTransfer (Pair)

private def ends : List Pair := [(false,false),(false,true),(true,false),(true,true)]

/-- Visit only the local automaton states and their four-by-four tables.
    Use one distinct partner per state for the composition comparison. -/
private def automaton : IO Unit := do
  let mut signatures := []
  for i in List.finRange 40 do
    let mask := MaskCode.reprMask i
    let t := table mask
    unless mask.length ≤ 9 && MaskCode.rank mask == i && MaskCode.decode i == t &&
        !signatures.contains t do
      throw (IO.userError s!"Invalid or repeated representative {i.val}.")
    signatures := t :: signatures
    for l in ends do
      for r in ends do
        unless MaskCode.lookup i l r == entry t l r do
          throw (IO.userError s!"Entry mismatch for {i.val} at {l}, {r}.")
    let j : Fin 40 := ⟨(17*i.val+9)%40,by omega⟩
    let v := MaskCode.reprMask j
    let both := MaskCode.compose i j
    unless MaskCode.rank (mask ++ v) == both &&
        MaskCode.decode both == ContiguousSeam.CountTransfer.join t (table v) do
      throw (IO.userError s!"Composition mismatch for {i.val}, {j.val}.")
  IO.println s!"{signatures.length} distinct automaton tables, 640 endpoint lookups, 40 sampled compositions."

private def lengths : IO Unit := do
  let sizes := [1,2,4,8,12,14,17,19,20,21,21,21]
  let widths := [0,1,2,3,4,4,5,5,5,5,5,5]
  for n in List.range 12 do
    let tables := MaskLength.tables n
    unless tables.length == sizes[n]! && tables.eraseDups.length == sizes[n]! &&
        MaskLength.count n == sizes[n]! && MaskLength.minBits n == widths[n]! do
      throw (IO.userError s!"Incorrect length capacity at {n}.")
  let markers : List (Fin 40) := [13,2,6]
  for r in List.range 3 do
    let n := 3*10^100+r
    let ids := MaskLength.codes n
    unless ids == MaskLength.codes (9+r) && ids == MaskLength.codes (n+3) &&
        ids.length == 21 && MaskLength.minBits n == 5 &&
        markers.filter (fun i => ids.contains i) == [markers[r]!] do
      throw (IO.userError s!"Period or phase marker lost at residue {r}.")
  for n in List.range 256 do
    let m := (List.range n).map (fun i => decide ((i*i+n)%11 < 6))
    let small := MaskLength.number m.length m rfl
    unless MaskLength.unpack m.length small == MaskCode.rank m do
      throw (IO.userError s!"Fixed-length round trip failed at {n}.")
  IO.println s!"Length 0 through 11 counts {sizes}, minimum bits {widths}. Three distinct phases at 3*10^100+r and 256 sampled round trips."

private def loose := false :: List.replicate 8 true
private def full := List.replicate 9 true
private def left : Pair := (false,false)
private def right : Pair := (true,false)

/-- The failure side rules out every joint input with the prescribed
    endpoint spans, even those unrelated to the sample replay below. -/
private theorem physical_example (zero : Relative.Universal.RightZero z)
    (len : Relative.Universal.locate z = 8) :
    Physical z loose left right ∧ ¬Physical z full left right := by
  have hit : distinguish? (table loose) (table full) = some (left,right) := by
    rw [← MaskCode.decode_rank,← MaskCode.decode_rank]
    decide +kernel
  have yes : Physical z loose left right := by
    rw [← physical_iff zero len,← MaskCode.lookup_rank]
    decide +kernel
  exact ⟨yes,fun no => distinguish_physical zero len hit ⟨fun _ => no,fun _ => yes⟩⟩

/-- One common input family witnesses the eight enabled triples.
    The first triple has total span 24, while the others have 25. -/
private def physical : IO Unit := do
  let a := MaskCode.rank loose
  let b := MaskCode.rank full
  let some (l,r) := distinguish? (MaskCode.decode a) (MaskCode.decode b)
    | throw (IO.userError "The masks should be distinguishable.")
  unless l == left && r == right && MaskCode.lookup a l r && !MaskCode.lookup b l r &&
      (distinguish? (MaskCode.decode a) (table loose)).isNone do
    throw (IO.userError "Unexpected distinguishing endpoint conditions.")
  let z := Relative.Universal.compile [⟨false,8⟩]
  unless decide (Relative.Universal.RightZero z) && Relative.Universal.locate z == 8 do
    throw (IO.userError "The replay code must be a right zero of minimum width eight.")
  let signal := fun i : Nat => decide (0 < i ∧ i%3 = 0)
  let rows := (List.range 11).map (replay z signal)
  let widths := rows.map FrontStream.span
  unless rows.all (fun x => Relative.Universal.compile x == z) &&
      (widths[0]!,widths[1]!) == (8+l.1.toNat,8+l.2.toNat) &&
      (widths[9]!,widths[10]!) == (8+r.1.toNat,8+r.2.toNat) do
    throw (IO.userError "Physical replay changed the code or endpoint spans.")
  let some placed := Relative.Universal.lift? z 25
    | throw (IO.userError "Missing span-25 placement.")
  for j in List.range 9 do
    let input := rows[j]! ++ rows[j+1]! ++ rows[j+2]!
    unless FrontStream.span input == (if j == 0 then 24 else 25) &&
        (Dense.Layout.compile input == placed) == loose[j]! do
      throw (IO.userError s!"Physical triple {j} disagrees with the enabled mask.")
  IO.println s!"Masks {a.val} and {b.val} differ at {l}, {r}. Replayed widths {widths}, eight valid placements and one conflicting triple."

def main : IO Unit := do
  automaton
  lengths
  physical

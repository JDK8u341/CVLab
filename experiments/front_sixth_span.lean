import CVLab.FrontSixthLayout
import CVLab.FrontSixthRelativeCapacity
import CVLab.FrontSixthSpanBits

open CVLab.FrontSixth.History.ActionRank CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open Dense

private def large := 4*10^100+62

private def bitsFor (n : Nat) := if n ≤ 1 then 0 else (n-1).log2+1

/-- Exercise the checked reader and writer, then compile a physical replay.
    The relative book is free to choose another width for an equal action. -/
private def checkField (book : Book placed M N) (z : Nat) : IO Unit := do
  let w := bitsFor N
  let bits := BitVec.ofNat w z
  unless bits.toNat == z do throw (IO.userError "Test field overflowed.")
  if z < N then
    let some a := book.parse bits | throw (IO.userError s!"Rejected rank {z}.")
    let replay := encode a.replay
    unless a.width ≤ M && book.rank a == z && book.pack w a == some bits &&
        book.pack w replay == some bits && (book.save a.replay).val == z do
      throw (IO.userError s!"Rank {z} did not survive replay at bound {M}.")
    if placed then
      unless Layout.restore z == Token.ofWord a do
        throw (IO.userError "Unbounded and bounded layout readers disagree.")
  else
    unless (book.parse bits).isNone do throw (IO.userError "Accepted an unused rank.")

/-- Check both rejection branches even for an alphabet that fills its field. -/
private def checkBounds (book : Book placed M N) : IO Unit := do
  let w := bitsFor N
  unless N ≤ 2^w && (book.parse (BitVec.ofNat (w+1) N)).isNone &&
      (book.pack (w+1) (encode [⟨true,M+1⟩])).isNone do
    throw (IO.userError "Failed capacity or span boundary.")
  if w > 0 then
    let z := 2^(w-1)
    let some a := book.parse (BitVec.ofNat w z) | throw (IO.userError "Payload not minimal.")
    let some b := book.parse (BitVec.ofNat w (z-1)) | throw (IO.userError "Missing predecessor.")
    unless (book.pack (w-1) a).isNone && book.pack (w-1) b == some (BitVec.ofNat (w-1) (z-1)) do
      throw (IO.userError "Narrow field did not enforce its exact limit.")

private def small (capacity : Nat → Nat) (make : (m : Nat) → Book placed m (capacity m)) :
    IO Unit := do
  let mut good := 0
  let mut bad := 0
  for m in [:13] do
    let n := capacity m
    let book := make m
    checkBounds book
    for z in [:2^(bitsFor n)] do
      checkField book z
      if z < n then good := good+1 else bad := bad+1
  IO.println s!"M = 0..12, placed={placed}, {good} round trips, {bad} unused fields rejected."

private def samples (book : Book placed M N) (cut expected : Nat) : IO Unit := do
  checkBounds book
  let bits := bitsFor N
  unless bits == expected do throw (IO.userError "Unexpected payload size.")
  let ranks := [0,1,62,63,N/2,cut-1,cut,cut+1,N-2,N-1]
  for z in ranks do
    unless z < N do throw (IO.userError "Invalid rank sample.")
    checkField book z
  IO.println s!"  placed={placed}, {N} ranks, {bits} bits, {ranks.length} round trips."

private def compareBooks (m layoutSize relativeSize layoutBits relativeBits : Nat) : IO Unit := do
  unless Layout.capacity m == layoutSize && Relative.capacity m == relativeSize do
    throw (IO.userError "Unexpected capacity.")
  IO.println s!"M = {m}"
  samples (Layout.book m) (Layout.fast m) layoutBits
  samples (Relative.book m) (Relative.Open.total m) relativeBits
  let z := Layout.capacity m - 1
  let bounded := Locate.steps Layout.fast m z
  let unbounded := Locate.steps Layout.fast z z
  unless (Layout.restore z).width == m && bounded ≤ (m+1).log2+1 &&
      unbounded ≤ (z+1).log2+1 do throw (IO.userError "Unexpected layout search.")
  IO.println s!"  Last layout rank, {bounded} probes with M and {unbounded} with the ordinal as bound."

private def algebra : IO Unit := do
  for x in [0,1,42,Layout.capacity 8704-1,large] do
    let a := (Layout.restore x).word.replay
    for y in [0,7,128,large] do
      let b := (Layout.restore y).word.replay
      unless Layout.append x y == Layout.compile (a++b) do throw (IO.userError "Append mismatch.")
    for n in [0,1,2,7,16] do
      unless Layout.power x n == Layout.compile (copies a n) do throw (IO.userError "Power mismatch.")
  let unit := Layout.compile [⟨true,1⟩]
  let full := Layout.power unit large
  unless full == Layout.compile [⟨true,large⟩] &&
      full == Layout.append (Layout.power unit (large-1)) unit &&
      (Layout.restore full).width == large do throw (IO.userError "Huge power mismatch.")
  IO.println "Unbounded layout verified 20 appends, 25 literal powers and a 335-bit exponent."

private def reset (width m : Nat) : Input :=
  [⟨false,width-m-2⟩,⟨true,m⟩,⟨false,1⟩,⟨true,1⟩]

private def restorePacked (book : Book placed M N) (a : Word) : IO Word := do
  let some b := (book.pack (bitsFor N) a).bind book.parse
    | throw (IO.userError "Failed to restore a legal word.")
  unless Relative.name b == Relative.name a && (!placed || a.width == b.width) do
    throw (IO.userError "Decoded a different action or lost required placement.")
  return b

private def relative : IO Unit := do
  let suffix := fun n => encode [⟨false,n-7⟩,⟨true,7⟩]
  let shift := encode [⟨true,7⟩]
  let flash := encode (reset large 121)
  let other := encode (reset large 118)
  for (label,a,b,minimum) in [("Suffix",suffix large,suffix 8,8),
      ("Flash",flash,encode (reset 128 120),123),("Dark",encode [⟨false,large⟩],encode [⟨false,8⟩],8)] do
    let short := Relative.shortest a
    let placed ← restorePacked (Layout.book large) b
    let relative ← restorePacked (Relative.book large) b
    unless a.width == large && relative.width == large && Relative.name a == Relative.name b &&
        Relative.rank large a == Relative.rank large b &&
        Layout.ordinal (Token.ofWord a) != Layout.ordinal (Token.ofWord b) &&
        short.width == minimum && Relative.name (encode short.replay) == Relative.name a &&
        !(decide ((Relative.name a).Fits (minimum-1))) do
      throw (IO.userError "Incorrect cross-width equivalence or minimum.")
    IO.println s!"{label}, span {b.width} restored at {placed.width} or the equivalent 335-bit span, minimum {short.width}."
  for (a,b) in [(shift,suffix 8),(flash,other)] do
    unless Relative.name a != Relative.name b && Relative.rank large a != Relative.rank large b do
      throw (IO.userError "Merged distinguishable actions.")
  IO.println "Distinguished shift 7 from suffix 7 and reset 121 from reset 118."

def main : IO Unit := do
  small Layout.capacity Layout.book
  small Relative.capacity Relative.book
  compareBooks 8000 506318618 360128 29 19
  compareBooks 8704 600652682 391984 30 19
  compareBooks large (130*10^200-2861*10^100+25037) (181*10^100+935) 672 340
  algebra
  relative

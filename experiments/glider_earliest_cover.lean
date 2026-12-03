import CVLab.RectangleGliderCanonicalClock
import CVLab.RectangleGliderLatest

open CVLab CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover
open Glider

private def span (lo hi : Int) : Slice n :=
  if ok : lo ≤ hi then ⟨[⟨lo,hi,ok⟩]⟩ else ⟨[]⟩

private def measuredEndpoints (c : Cover l r) : Nat :=
  c.foldl (fun acc b => acc + 2*(b.left.runs.length+b.right.runs.length)) 0

-- This reference is called only on small finite layouts. Its row-major bit
-- accumulation visits every matrix entry. Rewinding proceeds one row at a time.
private def dense (c : Cover l r) : Nat := Id.run do
  let mut bits := 0
  for v in List.finRange r do
    for u in List.finRange l do
      if entry c u v then bits := bits ||| (1 <<< (v.val*l+u.val))
  return bits

private def reference (l r w t : Nat) : Nat × Nat := Id.run do
  if w == 0 then return (0,0)
  let mut state := (w,t)
  for _ in [:r] do
    if state.2 < 16 || state.1 ≥ 2^(l*(r-1)) then break
    state := (state.1 <<< l,state.2-16)
  return state

-- Shifts of the dense word supply an independent partial inverse. Bound the
-- shift by r before allocating a power, even when the clock is enormous.
private def wordAt (l r w t s : Nat) : Option Nat := Id.run do
  if w == 0 then return some 0
  if t%16 != s%16 then return none
  let rows := (max s t - min s t)/16
  if rows ≥ r then return none
  let offset := rows*l
  if t ≤ s then
    return if w % (2^offset) == 0 then some (w >>> offset) else none
  let shifted := w <<< offset
  return if shifted < 2^(l*r) then some shifted else none

private def lastWord (l r w t : Nat) : Option (Nat × Nat) := Id.run do
  if w == 0 then return none
  let mut current := (w,t)
  for _ in [:r] do
    if current.1 % (2^l) != 0 then break
    current := (current.1 >>> l,current.2+16)
  return some current

private def checkSmall (c : Cover l r) (expected : Nat) : IO Nat := do
  let w := dense c
  unless w == expected do throw (IO.userError s!"input fixture disagrees with literal word {expected}")
  let clocks := [0,1,15,16,17,31,32,47,48,65,10^40+7]
  for t in clocks do
    let rep := earliestRep c t
    let want := reference l r w t
    let fastWord := Words.canonical (Words.packCover c) t
    unless (dense rep.1,rep.2) == want && (fastWord.1.val,fastWord.2) == want &&
        samePlane c rep.1 t rep.2 && sameRep rep (earliestRep rep.1 rep.2) do
      throw (IO.userError s!"wrong earliest representative of {(l,r,w,t)}")
    let last := latestRep c t
    unless last.map (fun (b,s) => (dense b,s)) == lastWord l r w t &&
        last.map Prod.snd == latestTime c t do
      throw (IO.userError s!"wrong latest representative of {(l,r,w,t)}")
    for s in [0,t,t+1,t+16,t-16,t+32,t-32,t+16*r,t+16*(r+1)] do
      let result := coverAtClock c t s
      unless result.map dense == wordAt l r w t s &&
          result.all (fun b => samePlane c b t s) do
        throw (IO.userError s!"requested-clock reconstruction differs from the dense oracle at {(l,r,w,t,s)}")
  return clocks.length

private def small : IO Unit := do
  let mut cases := 0
  for w in List.finRange (2^(2*3)) do
    let c := Words.wordCover 2 3 w
    cases := cases + (← checkSmall c w.val)
  let invalid : Box 3 4 := ⟨span 5 20,span 3 4000⟩
  let clipped : Box 3 4 := ⟨span (-7) 1,span (-5) 0⟩
  let line : Box 3 4 := ⟨span 2 20,span 1 1⟩
  let overTop : Box 3 4 := ⟨span 2 2,span 3 80⟩
  let below : Box 3 4 := ⟨span 0 2,span (-8) (-2)⟩
  cases := cases + (← checkSmall ([invalid,below] : Cover 3 4) 0)
  cases := cases + (← checkSmall ([invalid,clipped,clipped,line,below] : Cover 3 4) 35)
  cases := cases + (← checkSmall ([invalid,overTop] : Cover 3 4) (2^11))
  cases := cases + (← checkSmall ([⟨span (-2) 3,span 0 2⟩] : Cover 0 5) 0)
  cases := cases + (← checkSmall ([⟨span 0 2,span (-4) 2⟩] : Cover 5 0) 0)
  cases := cases + (← checkSmall ([] : Cover 3 4) 0)
  IO.println s!"{cases} earliest/latest cover-clock comparisons and {9*cases} requested-clock inversions against dense words"

private def enormous (l r : Nat) : Cover l r :=
  let L : Int := l
  let R : Int := r
  let first : Box l r := ⟨span (-7) 4,span (-8) 3⟩
  let edge : Box l r := ⟨span (L-2) (L+9),span (R-9) (R-8)⟩
  let deadLeft : Box l r := ⟨span L (L+1),span (R-1) (R+7)⟩
  let deadRight : Box l r := ⟨span 0 2,span (-10) (-3)⟩
  [first,edge,edge,deadLeft,deadRight]

-- A separate literal description of the occupied slots avoids validating a
-- point read by another call to either endpoint decoder.
private def active (l r : Nat) (lane row : Int) : Bool :=
  decide ((0 ≤ lane ∧ lane ≤ 4 ∧ 0 ≤ row ∧ row ≤ 3) ∨
    ((l : Int)-2 ≤ lane ∧ lane < (l : Int) ∧ (r : Int)-9 ≤ row ∧ row ≤ (r : Int)-8))

private def large : IO Unit := do
  let l := 10^36+19
  let r := 10^38+37
  let t := 16*(10^70+13)+11
  let c := enormous l r
  let beginRep ← IO.monoNanosNow
  let rep := earliestRep c t
  let endRep ← IO.monoNanosNow
  let equal := samePlane c rep.1 t rep.2
  let endCompare ← IO.monoNanosNow
  let L : Int := l
  let R : Int := r
  let slots : List Point := [(0,0),(4,3),(3,4),(0,-1),(-1,0),(L-2,R-9),(L-1,R-8),
    (L,R-8),(L-1,R-7),(L-2,R),(L-2,R+1),(3,-7),(2,-4)]
  unless highestRow c == some (r-8) && rep.2 == t-16*7 && earliestTime c t == rep.2 &&
      rowShift t rep.2 == 7 && equal && sameRep rep (earliestRep rep.1 rep.2) &&
      !samePlane c rep.1 (t+1) rep.2 do
    throw (IO.userError "large clock, row shift, fixed representative or whole-plane equality")
  for (i,j) in slots do
    unless slot c i j == active l r i j && slot rep.1 i (j+7) == active l r i j do
      throw (IO.userError s!"zero-extended slots disagree on {(i,j)}")
  let sites := slots.map (fun (i,j) => marker t i j)
  let expected := slots.map (fun (i,j) => active l r i j)
  let view := prepare rep.1 rep.2
  let one := marker t (L-1) (R-8)
  let beginPoint ← IO.monoNanosNow
  let single := view.read one
  let endPoint ← IO.monoNanosNow
  let readings := view.window sites
  let endWindow ← IO.monoNanosNow
  unless single && readings == expected && (prepare c t).window sites == expected do
    throw (IO.userError "large physical marker or window disagrees with independent slots")
  -- A second sparse relation has only low occupied rows. The clock, rather
  -- than the available headroom, limits a displacement exceeding 10^35 rows.
  let low : Cover l r := [⟨span (-7) 4,span (-8) 3⟩,⟨span L L,span (R-1) (R+3)⟩]
  let jump : Nat := 10^35+3
  let lowClock := 16*jump+5
  let far := earliestRep low lowClock
  unless far.2 == 5 && rowShift lowClock far.2 == (jump : Int) && samePlane low far.1 lowClock far.2 &&
      slot far.1 2 (jump : Int) && slot far.1 2 ((jump : Int)+3) &&
      !slot far.1 2 ((jump : Int)-1) && !slot far.1 2 ((jump : Int)+4) do
    throw (IO.userError "large signed displacement lost the clipped bottom row or a boundary")
  let latestBegin ← IO.monoNanosNow
  let last := latestRep far.1 far.2
  let latestEnd ← IO.monoNanosNow
  let some (restored,restoredClock) := last | throw (IO.userError "huge nonempty representative classified as dark")
  unless restoredClock == lowClock && lowestRow far.1 == some jump && sameSlots restored low 0 &&
      samePlane far.1 restored far.2 restoredClock && (coverAtClock far.1 far.2 (restoredClock+16)).isNone &&
      (coverAtClock far.1 far.2 (restoredClock-1)).isNone do
    throw (IO.userError "wrong latest time or boundary of the huge sparse clock interval")
  let intermediate := far.2+16*(jump/2)
  let some mid := coverAtClock far.1 far.2 intermediate | throw (IO.userError "rejected an interior aligned clock")
  unless samePlane far.1 mid far.2 intermediate do
    throw (IO.userError "interior sparse reconstruction disagrees with the whole plane")
  -- These identical raw rectangles are nested in different row domains.
  -- Both initial planes agree, but only the taller domain permits a row rewind.
  let short : Cover l 4 := [⟨span 0 0,span 3 3⟩]
  let tall : Cover (l+1) 5 := [⟨span 0 0,span 3 3⟩]
  let shortRep := earliestRep short t
  let tallRep := earliestRep tall t
  unless samePlane short tall t t && shortRep.2 == t && tallRep.2 == t-16 &&
      samePlane shortRep.1 tallRep.1 shortRep.2 tallRep.2 do
    throw (IO.userError "different-domain earliest clocks")
  -- An occupied last column also tests changing only the lane bound.
  let narrow : Cover (l-1) r := [⟨span (L-1) (L-1),span 0 0⟩]
  let wide : Cover l r := [⟨span (L-1) (L-1),span 0 0⟩]
  unless earliestTime narrow t == 0 && occupied wide && !samePlane narrow wide t t do
    throw (IO.userError "column-domain clipping")
  let inputEnds := measuredEndpoints c
  let outputEnds := measuredEndpoints rep.1
  let xs := (laneCuts c rep.1).length
  let ys := (rowCuts c rep.1 7).length
  unless (c.length,rep.1.length,inputEnds,outputEnds) == (5,5,20,18) && expected.count true == 4 do
    throw (IO.userError "unexpected fixture size or active probe count")
  IO.println s!"huge l={l}, r={r}, t={t}: {c.length} boxes/{inputEnds} endpoints to {rep.1.length} boxes/{outputEnds} endpoints; checker sampled {xs}*{ys} endpoint pairs"
  IO.println s!"{jump} rows from earliest to latest, one latestRep construction {latestEnd-latestBegin} ns"
  IO.println s!"one run (ns): construct earliestRep {endRep-beginRep}, whole-plane samePlane {endCompare-endRep}, one prepared point {endPoint-beginPoint}, {sites.length}-point prepared window {endWindow-endPoint}"

def main : IO Unit := do
  small
  large

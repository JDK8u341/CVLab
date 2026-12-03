import CVLab.HickersonWordReader
import CVLab.HickersonTopMarker

namespace CVLab.Hickerson.MarkedReader

/-- The first and second bits are taken at (-2,1) and (-1,1) relative
    to the first live cell (ordered by row, then by column). -/
def decodeOffset : Bool → Bool → Option Point
  | false,false => some (-1,1)
  | false,true => some (1,0)
  | true,true => some (2,0)
  | true,false => none

def offsetSites (marker : Point) : List Point :=
  [add marker (-2,1),add marker (-1,1)]

def identifyOffset (marker : Point) (g : Config) : Option Point :=
  decodeOffset (g (add marker (-2,1))) (g (add marker (-1,1)))

private theorem table (a : Label) (start : starts a = true) :
    (add (TopMarker.offset a) (-2,1)).2 < (alphabet.stride a).2 ∧
    (add (TopMarker.offset a) (-1,1)).2 < (alphabet.stride a).2 ∧
    decodeOffset (alphabet.draw a (add (TopMarker.offset a) (-2,1)))
      (alphabet.draw a (add (TopMarker.offset a) (-1,1))) = some (TopMarker.offset a) :=
  (by decide +kernel : ∀ b : Label, starts b = true →
    (add (TopMarker.offset b) (-2,1)).2 < (alphabet.stride b).2 ∧
    (add (TopMarker.offset b) (-1,1)).2 < (alphabet.stride b).2 ∧
    decodeOffset (alphabet.draw b (add (TopMarker.offset b) (-2,1)))
      (alphabet.draw b (add (TopMarker.offset b) (-1,1))) = some (TopMarker.offset b)) a start

theorem identifyOffset_exact (origin marker : Point) (a : Label) (xs : List Label) (start : starts a = true)
    (first : TopMarker.IsFirst (alphabet.render origin (a::xs)) marker) :
    identifyOffset marker (alphabet.render origin (a::xs)) = some (TopMarker.offset a) := by
  obtain rfl := TopMarker.first_unique (TopMarker.first_live a xs start origin) first
  obtain ⟨h₁,h₂,decoded⟩ := table a start
  have assoc (d : Point) : add (add origin (TopMarker.offset a)) d = add origin (add (TopMarker.offset a) d) := by
    simp [add,Int.add_assoc]
  simpa only [identifyOffset,assoc,alphabet.render_inside_head origin a xs _ h₁,
    alphabet.render_inside_head origin a xs _ h₂] using decoded

/-- Read the complete accepted word and its unknown grammar origin. The
    marker is side information supplied before making the two offset reads. -/
def read (marker : Point) (fuel : Nat) (grid : Config) : Option (Point × List Label) := do
  let d ← identifyOffset marker grid
  let origin := sub marker d
  let word ← WordReader.read origin fuel grid
  return (origin,word)

theorem read_complete (origin marker : Point) (fuel : Nat) (a : Label) (xs : List Label)
    (ok : Legal a xs) (size : (a::xs).length ≤ fuel)
    (first : TopMarker.IsFirst (alphabet.render origin (a::xs)) marker) :
    read marker fuel (alphabet.render origin (a::xs)) = some (origin,a::xs) := by
  have calcOffset := identifyOffset_exact origin marker a xs ok.1 first
  have coord := TopMarker.first_unique first (TopMarker.first_live a xs ok.1 origin)
  have anchor : sub marker (TopMarker.offset a) = origin := by
    rw [coord]; apply Prod.ext <;> simp [add,sub]
  simp [read,calcOffset,anchor,WordReader.read_complete origin fuel a xs ok size]

/-- Measured locations are counted with multiplicity. -/
def sites (marker origin : Point) (word : List Label) : List Point :=
  offsetSites marker ++ WordReader.sites origin word

theorem sites_length (marker origin : Point) (a : Label) (xs : List Label) :
    (sites marker origin (a::xs)).length = 10*(a::xs).length+3 := by
  rw [sites,List.length_append,WordReader.sites_length]
  change 2 + _ = _
  omega

end CVLab.Hickerson.MarkedReader

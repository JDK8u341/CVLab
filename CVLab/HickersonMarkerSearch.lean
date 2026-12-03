import CVLab.FirstLiveSearch
import CVLab.HickersonMarkedReader

namespace CVLab.Hickerson.MarkerSearch

/-- Recover the current grammar origin and word from a rectangle promised to
    contain the first live cell. The input plane is accessed only at individual sites. -/
def read (corner : Point) (w h fuel : Nat) (grid : Config) : Option (Point × List Label) := do
  let marker ← FirstLiveSearch.rectangle corner w h grid
  MarkedReader.read marker fuel grid

theorem marker_exact (corner origin : Point) (w h : Nat) (a : Label) (xs : List Label)
    (start : starts a = true) (inside : inRect corner w h (add origin (TopMarker.offset a))) :
    FirstLiveSearch.rectangle corner w h (alphabet.render origin (a::xs)) =
      some (add origin (TopMarker.offset a)) := by
  obtain ⟨lit,first⟩ := TopMarker.first_live a xs start origin
  apply FirstLiveSearch.rectangle_exact corner w h _ _ inside lit
  intro q before
  apply Bool.eq_false_iff.mpr
  intro on
  have earliest := first q on
  unfold TopMarker.BeforeEq at earliest
  omega

theorem read_complete (corner origin : Point) (w h fuel : Nat) (a : Label) (xs : List Label)
    (legal : Legal a xs) (fits : (a::xs).length ≤ fuel)
    (inside : inRect corner w h (add origin (TopMarker.offset a))) :
    read corner w h fuel (alphabet.render origin (a::xs)) = some (origin,a::xs) := by
  rw [read,marker_exact corner origin w h a xs legal.1 inside]
  exact MarkedReader.read_complete origin _ fuel a xs legal fits (TopMarker.first_live a xs legal.1 origin)

/-- A positive rectangular prior on the grammar origin yields this common
    rectangle for every possible first live cell of a legal word. -/
def readIn (corner : Point) (w h fuel : Nat) (grid : Config) : Option (Point × List Label) :=
  read (sub corner (1,0)) (w+3) (h+1) fuel grid

theorem readIn_complete (corner origin : Point) (w h fuel : Nat) (a : Label) (xs : List Label)
    (legal : Legal a xs) (fits : (a::xs).length ≤ fuel) (inside : inRect corner w h origin) :
    readIn corner w h fuel (alphabet.render origin (a::xs)) = some (origin,a::xs) := by
  apply read_complete _ _ _ _ _ _ _ legal fits
  have bound (b : Label) : -1 ≤ (TopMarker.offset b).1 ∧ (TopMarker.offset b).1 ≤ 2 ∧
      0 ≤ (TopMarker.offset b).2 ∧ (TopMarker.offset b).2 ≤ 1 := by
    unfold TopMarker.offset
    split <;> (first | decide | split <;> decide)
  obtain ⟨_,_,_,_⟩ := bound a
  dsimp [inRect,add,sub] at inside ⊢
  omega

end CVLab.Hickerson.MarkerSearch

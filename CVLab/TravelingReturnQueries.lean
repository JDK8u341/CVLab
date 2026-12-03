import CVLab.TravelingReturnClock
import CVLab.LocalOracleSquare
import CVLab.Hickerson
import CVLab.DelayedBlockRectangleGlider

namespace CVLab.TravelingReturnClock

/-- A signed translation and a bounded ordinary evolution are shared by every
    point of a query. No absolute clock or payload of the input is required. -/
structure View where
  offset : Point
  residual : Nat

def prepare (period : Nat) (drift : Point) (z : Int) : View :=
  ⟨displacement drift (z / (period : Int)),phase period z⟩

def oracleSites (period : Nat) (drift : Point) (z : Int) (p : Point) : List Point :=
  let v := prepare period drift z
  LocalOracleSquare.sites v.residual (sub p v.offset)

@[noinline] def View.window (v : View) (rule : Rule) (x : Config) (points : List Point) :=
  points.map fun p => LocalOracleSquare.read rule v.residual x (sub p v.offset)

def readWindow (rule : Rule) (period : Nat) (drift : Point) (z : Int) (x : Config)
    (points : List Point) : List Bool :=
  (prepare period drift z).window rule x points

theorem readWindow_exact (rule : Rule) (period : Nat) (drift : Point) (z : Int)
    (x : Config) (points : List Point) :
    readWindow rule period drift z x points = points.map (run rule period drift z x) := by
  simp only [readWindow,View.window,LocalOracleSquare.read_exact,prepare,run,shift]
  rfl

theorem oracleSites_length (period : Nat) (drift : Point) (z : Int) (p : Point) :
    (oracleSites period drift z p).length = (2*phase period z+1)^2 :=
  LocalOracleSquare.sites_length _ _

theorem oracleSites_nodup (period : Nat) (drift : Point) (z : Int) (p : Point) :
    (oracleSites period drift z p).Nodup :=
  LocalOracleSquare.sites_nodup _ _

/-- Neighboring outputs reuse their overlapping cones in one contracting
    rectangle. The input instance supplies only point queries. -/
def readRect (rule : Rule) (period : Nat) (drift : Point) (z : Int)
    (x : Config) (origin : Point) (w h : Nat) : Patch w h :=
  let v := prepare period drift z
  let p := sub origin v.offset
  let u := v.residual
  Patch.evolveInterior rule w h u
    (Patch.sample x (w+2*u) (h+2*u) (p.1-(u : Int),p.2-(u : Int)))

theorem readRect_exact (rule : Rule) (period : Nat) (drift : Point) (z : Int)
    (x : Config) (origin : Point) (w h : Nat) :
    readRect rule period drift z x origin w h = Patch.sample (run rule period drift z x) w h origin := by
  simp only [readRect,prepare,Patch.evolveInterior_sample]
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [Patch.sample,Vector.getElem_ofFn,run,shift,sub]
  congr 1
  apply Prod.ext <;> dsimp <;> omega

/-- Among configurations carrying the same return certificate the entire
    predecessor plane exists and is unique for every finite delay. -/
theorem predecessor_iff (rule : Rule) {period : Nat} {drift : Point} {x y : Config}
    (positive : 0 < period) (cx : returns rule period drift x) (cy : returns rule period drift y)
    (steps : Nat) : evolve rule steps x = y ↔ x = run rule period drift (-(steps : Int)) y := by
  rw [← run_nat rule positive cx steps]
  constructor
  · rintro rfl
    exact (run_reverse rule positive cx (steps : Int)).symm
  · intro h
    rw [h]
    simpa using run_reverse rule positive cy (-(steps : Int))

end CVLab.TravelingReturnClock

namespace CVLab.Hickerson

open TravelingReturnClock

theorem signed_window_forward (head : Label) (tail : List Label) (legal : Legal head tail)
    (origin : Point) (time : Nat) (points : List Point) :
    readWindow life 3 (-1,0) time (alphabet.render origin (head :: tail)) points =
      points.map (evolve life time (alphabet.render origin (head :: tail))) := by
  rw [readWindow_exact,run_nat life (by decide) (every_legal_word_returns head tail legal origin)]

theorem signed_word_certificate (head : Label) (tail : List Label) (legal : Legal head tail)
    (origin : Point) (z : Int) :
    returns life 3 (-1,0) (run life 3 (-1,0) z (alphabet.render origin (head :: tail))) :=
  run_returns life (by decide) (every_legal_word_returns head tail legal origin) z

theorem signed_word_recover (head : Label) (tail : List Label) (legal : Legal head tail)
    (origin : Point) (z : Int) :
    run life 3 (-1,0) (-z) (run life 3 (-1,0) z (alphabet.render origin (head :: tail))) =
      alphabet.render origin (head :: tail) :=
  run_reverse life (by decide) (every_legal_word_returns head tail legal origin) z

theorem signed_word_sites (z : Int) (p : Point) : (oracleSites 3 (-1,0) z p).length ≤ 25 := by
  rw [oracleSites_length]
  have h := phase_lt 3 (by decide) z
  exact Nat.pow_le_pow_left (by omega : 2*phase 3 z+1 ≤ 5) 2

end CVLab.Hickerson

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider

open TravelingReturnClock

theorem signed_array_recover (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (c : Cover l r) (time : Nat) (z : Int) :
    run rule 4 (1,1) (-z) (run rule 4 (1,1) z (Glider.prepare c time).read) = (Glider.prepare c time).read :=
  run_reverse rule (by decide) (read_four rule supported c time) z

theorem signed_array_sites (z : Int) (p : Point) : (oracleSites 4 (1,1) z p).length ≤ 49 := by
  rw [oracleSites_length]
  have h := phase_lt 4 (by decide) z
  exact Nat.pow_le_pow_left (by omega : 2*TravelingReturnClock.phase 4 z+1 ≤ 7) 2

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider

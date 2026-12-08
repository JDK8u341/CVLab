import CVLab.PeriodicFifthPulseInverse
import CVLab.PeriodicFifthMemory

namespace CVLab.PeriodicColumns.FifthEdgeInverse

open TrailInverse (Branch)

/-- Locate the first live cell just to the right of a required initial hole.
The live run length is five or six, or at least seven. -/
structure Request where
  hole : Int
  wide : Bool
  live : Bool
  upper : Bool := false

def Request.guards (q : Request) : List ThreeLines.Reading :=
  [.outer ⟨q.hole+3,⟨2,false,true,false⟩⟩,.outer ⟨q.hole+4,⟨3,false,q.wide,false⟩⟩]

def Request.pulse (q : Request) : FifthPulseInverse.Request :=
  ⟨q.hole,if q.wide then !q.live else q.live,q.upper⟩

def Request.site (q : Request) (origin : Int) : Point :=
  (q.hole+1,if q.upper then origin+2 else origin-2)

/-- The cell to the right of a seed hole depends on the hole pulse and two prefix tests. -/
private theorem firstCell_right_byProbes (row : Row p) (high : Bool) (z : Int)
    (hole : row (residue p z) = false) :
    (fifthReplay (planarRule high) (fun y => row (residue p y)) 6).2 (z+1) =
      if leadingRow row 2 (z+3) then
        if leadingRow row 3 (z+4) then !fifthPulse (fun y => row (residue p y)) z
        else fifthPulse (fun y => row (residue p y)) z
      else false := by
  let seed := fun y => row (residue p y)
  obtain ⟨branch,matched⟩ := Branch.exists_matches row (z+1)
  cases branch with
  | uniform =>
    have live : row (residue p z) = true := matched _
    rw [hole] at live
    contradiction
  | hole =>
    change seed (z+1) = false at matched
    have short : leadingRow row 2 (z+3) = false := by
      cases hit : leadingRow row 2 (z+3)
      · rfl
      · have bad : seed (z+1) = true := (leadingRow_iff row 2 _).mp hit _ (by omega) (by omega)
        rw [matched] at bad
        contradiction
    simpa [short] using fifth_hole_trace high seed (z+1) matched 6
  | run l r lp rp =>
    obtain ⟨_,rightDead,inside⟩ := matched
    have leftOne : l.val = 1 := by
      by_cases one : l.val = 1
      · exact one
      · have dead := inside z (by omega) (by omega)
        rw [hole] at dead
        contradiction
    let width := r.val
    have live (y : Int) (lo : z+1 ≤ y) (hi : y < z+1+width) : seed y = true :=
      inside y (by omega) hi
    have left : seed (z+1-1) = false := by
      rw [show z+1-1 = z by omega]
      exact hole
    have finish : seed (z+1+width) = false := rightDead
    have probe (k : Nat) : leadingRow row k (z+1+k) = decide (2*k+1 ≤ width) := by
      apply Bool.eq_iff_iff.mpr
      rw [leadingRow_iff,decide_eq_true_eq]
      constructor
      · intro all
        apply Nat.le_of_not_gt
        intro tooShort
        have bad : seed (z+1+width) = true := all _ (by omega) (by omega)
        rw [finish] at bad
        contradiction
      · intro enough y lo hi
        exact live y (by omega) (by omega)
    let run := FifthRunProgram.ofSeed seed (z+1) width
    have atFirst := FifthRunProgram.read_exact seed high (z+1) width 6 ⟨0,rp⟩ live left finish
    change run.read high 6 ⟨0,rp⟩ = _ at atFirst
    rw [← (run.readSix_exact high ⟨0,rp⟩),run.readSix_first,Int.ofNat_zero,Int.add_zero] at atFirst
    rw [← atFirst,show z+3 = z+1+(2 : Nat) by omega,show z+4 = z+1+(3 : Nat) by omega,probe,probe]
    change (if width < 5 then false else if width < 7 then fifthPulse seed (z+1-1) else !fifthPulse seed (z+1-1)) = _
    rw [show z+1-1 = z by omega]
    by_cases short : width < 5 <;> by_cases medium : width < 7 <;>
      simp [short,medium,show 5 ≤ width ↔ ¬ width < 5 by omega,show 7 ≤ width ↔ ¬ width < 7 by omega] <;> rfl

/-- Given the two guards, the leftmost interior read depends on just the left pulse. -/
theorem firstCell_exact (row : Row p) (high : Bool) (z : Int) (wide : Bool)
    (hole : row (residue p z) = false) (five : leadingRow row 2 (z+3) = true)
    (seven : leadingRow row 3 (z+4) = wide) :
    (fifthReplay (planarRule high) (fun y => row (residue p y)) 6).2 (z+1) =
      if wide then !fifthPulse (fun y => row (residue p y)) z else fifthPulse (fun y => row (residue p y)) z := by
  simpa [five,seven] using firstCell_right_byProbes row high z hole

private def reflectedRow (row : Row p) : Row p := fun i => row (residue p (-(i.val : Int)))

private theorem reflectedRow_at (row : Row p) (x : Int) :
    reflectedRow row (residue p x) = row (residue p (-x)) := by
  unfold reflectedRow
  congr 1
  apply Fin.ext
  apply Int.ofNat.inj
  change (↑(residue p (-((residue p x).val : Int))).val : Int) = ↑(residue p (-x)).val
  simp only [residue_value]
  simpa only [Int.zero_sub] using (Int.sub_emod_emod (0 : Int) x (↑(p+1) : Int))

private theorem leading_reflect (row : Row p) (age : Nat) (x : Int) :
    leadingRow (reflectedRow row) age (-x) = leadingRow row age x := by
  apply Bool.eq_iff_iff.mpr
  simp only [leadingRow_iff,reflectedRow_at]
  constructor
  · intro fits z lo hi
    simpa using fits (-z) (by omega) (by omega)
  · intro fits z lo hi
    exact fits (-z) (by omega) (by omega)

private theorem replay_reflect (high : Bool) (row : Int → Bool) (age : Nat) (x : Int) :
    (fifthReplay (planarRule high) row age).2 x = (fifthReplay (planarRule high) (fun y => row (-y)) age).2 (-x) := by
  rw [fifth_exact _ (ruleChoice high) row 0,fifth_exact _ (ruleChoice high) (fun y => row (-y)) 0,row_flip]
  rfl

private theorem pulse_reflect (row : Int → Bool) (x : Int) (dead : row x = false) :
    fifthPulse row x = fifthPulse (fun y => row (-y)) (-x) := by
  have reflected : (fun y => row (-y)) (-x) = false := by simpa using dead
  have here : (fifthReplay (planarRule false) row 5).2 x = fifthPulse row x := fifth_hole_birth false row x dead
  have across : (fifthReplay (planarRule false) (fun y => row (-y)) 5).2 (-x) =
      fifthPulse (fun y => row (-y)) (-x) := fifth_hole_birth false _ _ reflected
  exact here.symm.trans ((replay_reflect false row 5 x).trans across)

def toward (hole : Int) (left : Bool) (distance : Int) : Int :=
  if left then hole-distance else hole+distance

/-- The age-six read beside a seed hole is dark when fewer than five cells start live on that side. -/
theorem firstCell_byProbes (row : Row p) (high : Bool) (z : Int) (left : Bool)
    (hole : row (residue p z) = false) :
    (fifthReplay (planarRule high) (fun y => row (residue p y)) 6).2 (toward z left 1) =
      if leadingRow row 2 (toward z left 3) then
        if leadingRow row 3 (toward z left 4) then !fifthPulse (fun y => row (residue p y)) z
        else fifthPulse (fun y => row (residue p y)) z
      else false := by
  cases left
  · exact firstCell_right_byProbes row high z hole
  · simp only [toward,if_true]
    let seed := fun y => row (residue p y)
    have dead : reflectedRow row (residue p (-z)) = false := by simpa [reflectedRow_at] using hole
    have value := firstCell_right_byProbes (reflectedRow row) high (-z) dead
    rw [show -z+3 = -(z-3) by omega,leading_reflect,
      show -z+4 = -(z-4) by omega,leading_reflect,show -z+1 = -(z-1) by omega] at value
    simp only [reflectedRow_at] at value
    change (fifthReplay (planarRule high) seed 6).2 (z-1) = _
    rw [replay_reflect high seed 6 (z-1),value,← pulse_reflect seed z hole]

/-- Horizontal reflection preserves the guarded read and exchanges the two live sides of the hole. -/
theorem firstCell_side_exact (row : Row p) (high : Bool) (z : Int) (left wide : Bool)
    (hole : row (residue p z) = false) (five : leadingRow row 2 (toward z left 3) = true)
    (seven : leadingRow row 3 (toward z left 4) = wide) :
    (fifthReplay (planarRule high) (fun y => row (residue p y)) 6).2 (toward z left 1) =
      if wide then !fifthPulse (fun y => row (residue p y)) z else fifthPulse (fun y => row (residue p y)) z := by
  simpa [five,seven] using firstCell_byProbes row high z left hole

private theorem firstCell_seven_right (row : Row p) (high : Bool) (z : Int)
    (hole : row (residue p z) = false) :
    (fifthReplay (planarRule high) (fun y => row (residue p y)) 7).2 (z+1) = false := by
  let seed := fun y => row (residue p y)
  obtain ⟨branch,matched⟩ := Branch.exists_matches row (z+1)
  cases branch with
  | uniform =>
    have live : row (residue p z) = true := matched _
    rw [hole] at live
    contradiction
  | hole => simpa using fifth_hole_trace high seed (z+1) matched 7
  | run l r lp rp =>
    obtain ⟨_,last,inside⟩ := matched
    have live (y : Int) (lo : z+1 ≤ y) (hi : y < z+1+r.val) : seed y = true :=
      inside y (by omega) hi
    have left : seed (z+1-1) = false := by simpa using hole
    let run := FifthRunProgram.ofSeed seed (z+1) r.val
    have value := FifthRunProgram.read_exact seed high (z+1) r.val 7 ⟨0,rp⟩ live left last
    change run.read high 7 ⟨0,rp⟩ = _ at value
    rw [run.readSeven_prefix high ⟨0,rp⟩ (by change (0 : Nat) < 2; decide)] at value
    simpa only [Int.ofNat_zero,Int.add_zero] using value.symm

/-- At age seven the immediate neighbor of an initial hole is dark on both sides. -/
theorem firstCell_seven (row : Row p) (high : Bool) (z : Int) (left : Bool)
    (hole : row (residue p z) = false) :
    (fifthReplay (planarRule high) (fun y => row (residue p y)) 7).2 (toward z left 1) = false := by
  cases left
  · exact firstCell_seven_right row high z hole
  · let seed := fun y => row (residue p y)
    have dead : reflectedRow row (residue p (-z)) = false := by simpa [reflectedRow_at] using hole
    have value := firstCell_seven_right (reflectedRow row) high (-z) dead
    simp only [reflectedRow_at] at value
    rw [show -z+1 = -(z-1) by omega] at value
    change (fifthReplay (planarRule high) seed 7).2 (z-1) = _
    exact (replay_reflect high seed 7 (z-1)).trans value

private theorem secondCell_seven_right (row : Row p) (high : Bool) (z : Int) (width : Nat)
    (hole : row (residue p z) = false) (last : row (residue p (z+1+width)) = false)
    (between : ∀ d : Nat, 0 < d → d ≤ width → row (residue p (z+d)) = true) :
    (fifthReplay (planarRule high) (fun y => row (residue p y)) 7).2 (z+2) =
      secondSevenBit width (fifthPulse (fun y => row (residue p y)) z) := by
  let seed := fun y => row (residue p y)
  by_cases enough : 1 < width
  · have live (y : Int) (lo : z+1 ≤ y) (hi : y < z+1+width) : seed y = true := by
      have bit := between (y-z).toNat (by omega) (by omega)
      rwa [show z+((y-z).toNat : Int) = y by omega] at bit
    have left : seed (z+1-1) = false := by simpa using hole
    let run := FifthRunProgram.ofSeed seed (z+1) width
    have value := FifthRunProgram.read_exact seed high (z+1) width 7 ⟨1,enough⟩ live left last
    change run.read high 7 ⟨1,enough⟩ = _ at value
    rw [run.readSeven_prefix high ⟨1,enough⟩ (by change (1 : Nat) < 2; decide)] at value
    change secondSevenBit width (fifthPulse seed (z+1-1)) =
      (fifthReplay (planarRule high) seed 7).2 (z+1+1) at value
    rw [show z+1-1 = z by omega,show z+1+1 = z+2 by omega] at value
    exact value.symm
  · cases width with
    | zero =>
      have next : row (residue p (z+1)) = false := by simpa using last
      have value := firstCell_seven_right row high (z+1) next
      simpa [secondSevenBit,show z+1+1 = z+2 by omega] using value
    | succ k =>
      have zero : k = 0 := by omega
      subst k
      have next : seed (z+2) = false := by simpa [seed,show z+1+1 = z+2 by omega] using last
      simpa [secondSevenBit] using fifth_hole_trace high seed (z+2) next 7

private theorem secondCell_seven_ofSegment (row : Row p) (high : Bool) (z : Int) (left : Bool) (width : Nat)
    (hole : row (residue p z) = false) (last : row (residue p (toward z left (width+1))) = false)
    (between : ∀ d : Nat, 0 < d → d ≤ width → row (residue p (toward z left d)) = true) :
    (fifthReplay (planarRule high) (fun y => row (residue p y)) 7).2 (toward z left 2) =
      secondSevenBit width (fifthPulse (fun y => row (residue p y)) z) := by
  cases left
  · exact secondCell_seven_right row high z width hole
      (by simpa [toward,show z+1+(width : Int) = z+(width+1 : Int) by omega] using last) between
  · let seed := fun y => row (residue p y)
    have dead : reflectedRow row (residue p (-z)) = false := by simpa [reflectedRow_at] using hole
    have finish : reflectedRow row (residue p (-z+1+width)) = false := by
      rw [reflectedRow_at,show -(-z+1+(width : Int)) = toward z true (width+1) by simp [toward]; omega]
      exact last
    have live (d : Nat) (positive : 0 < d) (fits : d ≤ width) :
        reflectedRow row (residue p (-z+d)) = true := by
      rw [reflectedRow_at,show -(-z+(d : Int)) = toward z true d by simp [toward]; omega]
      exact between d positive fits
    have value := secondCell_seven_right (reflectedRow row) high (-z) width dead finish live
    simp only [reflectedRow_at] at value
    rw [show -z+2 = -(z-2) by omega] at value
    change (fifthReplay (planarRule high) seed 7).2 (z-2) = _
    rw [replay_reflect high seed 7 (z-2),value,← pulse_reflect seed z hole]

/-- An adjacent certified gap determines the age-seven read two columns
from its anchor, even when either of those two seed cells is dead. -/
theorem secondCell_seven_gap (gap : TrailColumns.Gap p) (row : Row p) (high : Bool) (z : Int) (left : Bool)
    (placed : residue p z = if left then gap.stop else gap.start) (clear : gap.Clear row) :
    (fifthReplay (planarRule high) (fun y => row (residue p y)) 7).2 (toward z left 2) =
      secondSevenBit (gap.width-1) (fifthPulse (fun y => row (residue p y)) z) := by
  have positive := gap.width_bounds.1
  have width : ((gap.width-1 : Nat) : Int)+1 = (gap.width : Int) := by omega
  cases left
  · change residue p z = gap.start at placed
    refine secondCell_seven_ofSegment row high z false (gap.width-1) (placed ▸ clear.1) ?_ ?_
    · simp only [toward,Bool.false_eq_true,if_false]
      rw [width,gap.endpoint z placed]
      exact clear.2.1
    · intro d lo hi
      exact gap.open_live row clear z (z+d) placed (by omega) (by omega)
  · change residue p z = gap.stop at placed
    have start := gap.startpoint z placed
    refine secondCell_seven_ofSegment row high z true (gap.width-1) (placed ▸ clear.2.1) ?_ ?_
    · simp only [toward,if_true]
      rw [width,start]
      exact clear.1
    · intro d lo hi
      exact gap.open_live row clear (z-gap.width) (z-d) start (by omega) (by omega)

private def withGuards (readings : List ThreeLines.Reading) (requests : List Request) :=
  readings ++ requests.flatMap Request.guards

/-- Physical specification of the requested first-cell reads and their two initial length guards. -/
def Fits (readings : List ThreeLines.Reading) (requests : List Request) (row : Row p) : Prop :=
  ThreeLines.Fits readings row ∧ ∀ q ∈ requests,
    row (residue p q.hole) = false ∧ leadingRow row 2 (q.hole+3) = true ∧ leadingRow row 3 (q.hole+4) = q.wide ∧
      (fifthReplay life (fun y => row (residue p y)) 6).2 (q.hole+1) = q.live

private theorem guards_iff (q : Request) (row : Row p) :
    ThreeLines.Fits q.guards row ↔ leadingRow row 2 (q.hole+3) = true ∧ leadingRow row 3 (q.hole+4) = q.wide := by
  simp [ThreeLines.Fits,Request.guards,ThreeLines.Reading.readFor,ThreeLines.Reading.live,TrailColumns.Probe.read,
    TrailDistance.Query.read]

theorem lower_exact (readings : List ThreeLines.Reading) (requests : List Request) (row : Row p) :
    FifthPulseInverse.Fits (withGuards readings requests) (requests.map Request.pulse) row ↔ Fits readings requests row := by
  rw [FifthPulseInverse.fits_iff _ _ _ false]
  constructor
  · rintro ⟨ordinary,pulses⟩
    refine ⟨fun q used => ordinary q (List.mem_append.mpr (.inl used)),?_⟩
    intro q used
    have guarded : ThreeLines.Fits q.guards row :=
      fun read inside => ordinary read (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨q,used,inside⟩)))
    obtain ⟨five,seven⟩ := (guards_iff q row).mp guarded
    obtain ⟨hole,read⟩ := pulses q.pulse (List.mem_map_of_mem used)
    change row (residue p q.hole) = false at hole
    have pulseEq := (fifth_hole_birth false (fun y => row (residue p y)) q.hole hole).symm.trans read
    change fifthPulse (fun y => row (residue p y)) q.hole = (if q.wide then !q.live else q.live) at pulseEq
    refine ⟨hole,five,seven,?_⟩
    have cell := firstCell_exact row false q.hole q.wide hole five seven
    rw [pulseEq] at cell
    cases guard : q.wide <;> simpa [guard,planarRule] using cell
  · rintro ⟨ordinary,inside⟩
    constructor
    · intro read used
      rcases List.mem_append.mp used with supplied | extra
      · exact ordinary read supplied
      · obtain ⟨q,listed,belongs⟩ := List.mem_flatMap.mp extra
        obtain ⟨_,five,seven,_⟩ := inside q listed
        exact (guards_iff q row).mpr ⟨five,seven⟩ read belongs
    · intro target used
      obtain ⟨q,listed,rfl⟩ := List.mem_map.mp used
      obtain ⟨hole,five,seven,cell⟩ := inside q listed
      have eq := firstCell_exact row false q.hole q.wide hole five seven
      rw [show planarRule false = life by rfl,cell] at eq
      refine ⟨hole,(fifth_hole_birth false (fun y => row (residue p y)) q.hole hole).trans ?_⟩
      change fifthPulse (fun y => row (residue p y)) q.hole = (if q.wide then !q.live else q.live)
      cases guard : q.wide <;> simp_all

def compile (p : Nat) (origin : Int) (readings : List ThreeLines.Reading) (requests : List Request) :
    Option (FrontProgram p) :=
  FifthPulseInverse.compileByRanges p origin (withGuards readings requests) (requests.map Request.pulse)

theorem compile_complete (p : Nat) (origin : Int) (readings : List ThreeLines.Reading) (requests : List Request) :
    (compile p origin readings requests).isSome = true ↔ ∃ row : Row p, Fits readings requests row := by
  unfold compile
  rw [FifthPulseInverse.compileByRanges_exact,FifthPulseInverse.compile_complete]
  exact exists_congr (lower_exact readings requests)

theorem compile_optimal {p : Nat} {origin : Int} {readings : List ThreeLines.Reading} {requests : List Request}
    {program : FrontProgram p} (hit : compile p origin readings requests = some program) (row : Row p)
    (fit : Fits readings requests row) : FrontInverse.zeroCount program.row.alive ≤ FrontInverse.zeroCount row := by
  unfold compile at hit
  rw [FifthPulseInverse.compileByRanges_exact] at hit
  exact FifthPulseInverse.compile_optimal hit row ((lower_exact readings requests row).mpr fit)

theorem compile_physical {p : Nat} {origin : Int} {readings : List ThreeLines.Reading} {requests : List Request}
    {program : FrontProgram p} (hit : compile p origin readings requests = some program) (high : Bool) :
    (∀ q ∈ readings, evolve (planarRule high) q.age program.initial (q.site origin) = q.live) ∧
    (∀ q ∈ requests, evolve (planarRule high) 6 program.initial (q.site origin) = q.live) := by
  unfold compile at hit
  rw [FifthPulseInverse.compileByRanges_exact] at hit
  have physical := FifthPulseInverse.compile_physical hit high
  obtain ⟨holes,chosen,rfl⟩ := Option.map_eq_some'.mp hit
  have accepted := (FifthPulseInverse.solveHoles_sound chosen).2
  have fit := (lower_exact readings requests _).mp accepted
  have pulses := ((FifthPulseInverse.fits_iff _ _ _ high).mp accepted).2
  refine ⟨fun q used => physical.1 q (List.mem_append.mpr (.inl used)),?_⟩
  intro q used
  obtain ⟨hole,five,seven,_⟩ := fit.2 q used
  let row := (SparseRow.ofZeros p holes).alive
  let seed := fun y => row (residue p y)
  have eq := firstCell_exact row high q.hole q.wide hole five seven
  have pulseEq := (fifth_hole_birth high seed q.hole hole).symm.trans (pulses q.pulse (List.mem_map_of_mem used)).2
  change fifthPulse seed q.hole = (if q.wide then !q.live else q.live) at pulseEq
  rw [pulseEq] at eq
  have value : (fifthReplay (planarRule high) seed 6).2 (q.hole+1) = q.live := by
    cases guard : q.wide <;> simpa [guard] using eq
  cases upper : q.upper
  · rw [fifth_exact _ (ruleChoice high) seed origin 6 (q.hole+1)] at value
    simpa [Request.site,upper,FrontProgram.initial,show origin-6+4 = origin-2 by omega] using value
  · rw [fifth_above _ (ruleChoice high) seed origin 6 (q.hole+1)] at value
    simpa [Request.site,upper,FrontProgram.initial,show origin+6-4 = origin+2 by omega] using value

end CVLab.PeriodicColumns.FifthEdgeInverse

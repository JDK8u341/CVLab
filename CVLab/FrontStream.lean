import CVLab.FrontPair
import CVLab.PeriodicThirdRuns

namespace CVLab.FrontStream

open PeriodicColumns

private def firstHoleFrom (live : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => start
  | bound+1 => if live start then firstHoleFrom live (start+1) bound else start

private def firstHole (live : Nat → Bool) (bound : Nat) : Nat :=
  firstHoleFrom live 0 bound

private theorem firstHoleFrom_spec (live : Nat → Bool) (start bound : Nat) :
    let found := firstHoleFrom live start bound
    (start ≤ found ∧ found ≤ start+bound) ∧
      (∀ i, start ≤ i → i < found → live i = true) ∧ (found < start+bound → live found = false) := by
  induction bound generalizing start with
  | zero =>
    dsimp only [firstHoleFrom,Nat.add_zero]
    exact ⟨⟨Nat.le_refl _,Nat.le_refl _⟩,fun _ lo hi => False.elim (by omega),
      fun impossible => False.elim (by omega)⟩
  | succ bound ih =>
    simp only [firstHoleFrom]
    split
    · rename_i first
      obtain ⟨limits,allLive,stop⟩ := ih (start+1)
      refine ⟨⟨by omega,by omega⟩,?_,fun smaller => stop (by omega)⟩
      intro i lo hi
      by_cases same : i = start
      · exact same.symm ▸ first
      · exact allLive i (by omega) hi
    · rename_i first
      exact ⟨⟨by omega,by omega⟩,fun _ lo hi => False.elim (by omega),fun _ => Bool.eq_false_iff.mpr first⟩

private theorem firstHole_spec (live : Nat → Bool) (bound : Nat) :
    let found := firstHole live bound
    found ≤ bound ∧ (∀ i < found, live i = true) ∧ (found < bound → live found = false) := by
  obtain ⟨limits,allLive,stop⟩ := firstHoleFrom_spec live 0 bound
  exact ⟨by simpa only [Nat.zero_add] using limits.2,fun i hi => allLive i (by omega) hi,
    fun shorter => stop (by simpa only [Nat.zero_add] using shorter)⟩

/-- Keep the inputs in the backward cone and use dead sentinels outside. -/
def clipped (row : Int → Bool) (t : Nat) (x z : Int) : Bool :=
  if x-(t : Int) ≤ z ∧ z ≤ x+t then row z else false

inductive Located (row : Int → Bool) (x : Int)
  | dead (empty : row x = false)
  | live (run : FrontPair.Run row) (inside : run.lo ≤ x ∧ x ≤ run.hi)

/-- Skip the certified live core, and inspect each remaining fringe once. -/
def locate (row : Int → Bool) (t : Nat) (x : Int) (skip : Nat) (bounded : skip ≤ t)
    (core : ∀ z, x-(skip : Int) < z → z < x+skip → row z = true) : Located (clipped row t x) x := by
  let window := clipped row t x
  let bound := t-skip+1
  let scanLeft := fun i : Nat => window (x-(skip : Int)-i)
  let scanRight := fun i : Nat => window (x+(skip : Int)+i)
  let left := skip+firstHole scanLeft bound
  let right := skip+firstHole scanRight bound
  have side (reverse : Bool) :
      let distance := if reverse then left else right
      let atDistance := fun i : Nat => if reverse then x-(i : Int) else x+i
      (∀ i < distance, window (atDistance i) = true) ∧ window (atDistance distance) = false := by
    let scan := if reverse then scanLeft else scanRight
    let stop := firstHole scan bound
    let distance := skip+stop
    let signed (i : Nat) := if reverse then x-(i : Int) else x+i
    have align : (if reverse then left else right) = distance := by cases reverse <;> rfl
    have scanned (i : Nat) : scan i = window (signed (skip+i)) := by
      cases reverse <;> simp [scan,scanLeft,scanRight,signed,Int.natCast_add,Int.add_assoc]
      rw [show x-(skip : Int)-i = x-((skip : Int)+i) by omega]
    obtain ⟨endBound,allLive,dead⟩ := firstHole_spec scan bound
    change _ ∧ _
    rw [align]
    constructor
    · intro i inside
      by_cases early : i < skip
      · have z := core (signed i) (by cases reverse <;> simp [signed] <;> omega)
          (by cases reverse <;> simp [signed] <;> omega)
        exact (if_pos (by cases reverse <;> simp [signed] <;> omega)).trans z
      · have found := allLive (i-skip) (by dsimp [distance,stop] at inside ⊢; omega)
        rw [scanned,show skip+(i-skip) = i by omega] at found
        exact found
    · by_cases inRange : stop < bound
      · exact (scanned stop).symm.trans (dead inRange)
      · have atGuard : distance = t+1 := by dsimp [distance,stop,bound] at *; omega
        change window (signed distance) = false
        rw [atGuard]
        exact if_neg (by cases reverse <;> simp [signed] <;> omega)
  have l := side true
  have r := side false
  change (∀ i < left, window (x-(i : Int)) = true) ∧ window (x-(left : Int)) = false at l
  change (∀ i < right, window (x+(i : Int)) = true) ∧ window (x+(right : Int)) = false at r
  if atHole : left = 0 ∨ right = 0 then
    exact .dead (atHole.elim (fun h => by simpa only [h,Int.natCast_zero,Int.sub_zero] using l.2)
      (fun h => by simpa only [h,Int.natCast_zero,Int.add_zero] using r.2))
  else
    have live (z : Int) (lo : x-left+1 ≤ z) (hi : z ≤ x+right-1) : window z = true := by
      by_cases before : z ≤ x
      · have atZ : x-((x-z).toNat : Int) = z := by omega
        exact atZ ▸ l.1 (x-z).toNat (by omega)
      · have atZ : x+((z-x).toNat : Int) = z := by omega
        exact atZ ▸ r.1 (z-x).toNat (by omega)
    exact .live ⟨x-left+1,x+right-1,live,
      by simpa only [show x-(left : Int)+1-1 = x-left by omega] using l.2,
      by simpa only [show x+(right : Int)-1+1 = x+right by omega] using r.2⟩
      ⟨by change x-left+1 ≤ x; omega,by change x ≤ x+right-1; omega⟩

/-- Both moving lines below an initial row at height zero. -/
def Obs (rule : Rule) (t : Nat) (x : Int) (row : Int → Bool) : Bool × Bool :=
  (evolve rule t (rowSeed 0 row) (x,-(t : Int)),evolve rule t (rowSeed 0 row) (x,-(t : Int)+1))

private theorem obs_run (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (t : Nat) (x : Int) (run : FrontPair.Run row) (inside : run.lo ≤ x ∧ x ≤ run.hi) :
    Obs rule t x row = (liveInterval (run.lo+t) (run.hi-t) x,readRun run.lo run.hi t x) := by
  have result := run.query_exact rule supported 0 t x
  simp only [FrontPair.Run.prepare,FrontPair.Prepared.query,if_pos inside,FrontPair.prepareTrail_exact,
    Option.some.injEq,Int.zero_sub] at result
  exact result.symm

/-- The executable part of a readout compatible with the six-cell fringes. -/
structure Readout (α : Type u) where
  blank : α
  fromRun : Int → Int → Nat → Int → α

/-- The observations tested by the stream can share a single run lookup. -/
structure Readout.Exact (reader : Readout α) (obs : Nat → Int → (Int → Bool) → α) : Prop where
  agrees : ∀ (t : Nat) (x : Int) (a b : Int → Bool),
    (∀ z, x-(t : Int) ≤ z → z ≤ x+t → a z = b z) → obs t x a = obs t x b
  translate : ∀ t row edge, obs t (-(t : Int)) (fun z => row (edge+z)) = obs t (edge-t) row
  atDead : ∀ t x row, row x = false → obs t x row = reader.blank
  inRun : ∀ t x {row : Int → Bool} (run : FrontPair.Run row), run.lo ≤ x ∧ x ≤ run.hi →
    obs t x row = reader.fromRun run.lo run.hi t x
  runMargin : ∀ (t : Nat) (x lo hi z : Int),
    x-(t : Int)+6 ≤ z → z ≤ x+t-6 → (z < lo ∨ hi < z) → reader.fromRun lo hi t x = reader.blank

variable {α : Type u} {reader : Readout α} {obs : Nat → Int → (Int → Bool) → α}

theorem Readout.Exact.coreHole (correct : reader.Exact obs)
    (t : Nat) (x : Int) (row : Int → Bool) (z : Int) (lo : x-(t : Int)+6 ≤ z)
    (hi : z ≤ x+t-6) (hole : row z = false) : obs t x row = reader.blank := by
  have clip := correct.agrees t x (clipped row t x) row
    (fun z lo hi => by simp only [clipped,if_pos (And.intro lo hi)])
  rw [← clip]
  cases locate row t x 0 (by omega) (fun _ a b => False.elim (by omega)) with
  | dead empty => exact correct.atDead t x _ empty
  | live run inside =>
    rw [correct.inRun t x run inside]
    apply correct.runMargin t x run.lo run.hi z lo hi
    by_cases bounds : run.lo ≤ z ∧ z ≤ run.hi
    · have h := run.live z bounds.1 bounds.2
      have inCone : x-(t : Int) ≤ z ∧ z ≤ x+t := by omega
      simp [clipped,inCone,hole] at h
    · omega

private def readCore (reader : Readout α) (row : Int → Bool) (t : Nat) (x : Int)
    (skip : Nat) (bounded : skip ≤ t) (core : ∀ z, x-(skip : Int) < z → z < x+skip → row z = true) : α :=
  match locate row t x skip bounded core with
  | .dead _ => reader.blank
  | .live run _ => reader.fromRun run.lo run.hi t x

private theorem readCore_exact (exactRead : reader.Exact obs)
    (row : Int → Bool) (t : Nat) (x : Int) (skip : Nat) (bounded : skip ≤ t)
    (core : ∀ z, x-(skip : Int) < z → z < x+skip → row z = true) :
    readCore reader row t x skip bounded core = obs t x row := by
  have clip := exactRead.agrees t x (clipped row t x) row
    (fun z lo hi => by simp only [clipped,if_pos (And.intro lo hi)])
  rw [← clip]
  unfold readCore
  cases locate row t x skip bounded core with
  | dead empty => exact (exactRead.atDead t x _ empty).symm
  | live run inside => exact (exactRead.inRun t x run inside).symm

abbrev Fringe (width : Nat := 6) := Vector Bool width

private def Fringe.at (bits : Fringe width) (i : Nat) : Bool :=
  if h : i < width then bits[i] else false

private theorem Fringe.at_of_lt (bits : Fringe width) (i : Nat) (inside : i < width) :
    bits.at i = bits[i] := by simp only [Fringe.at,dif_pos inside]

private def Fringe.push (bits : Fringe width) (value : Bool) : Fringe width :=
  Vector.ofFn fun i => if i.val = 0 then value else bits.at (i.val-1)

private def Fringe.Fits (bits : Fringe width) (row : Int → Bool) (edge : Int) : Prop :=
  ∀ i < width, bits.at i = row (edge-1-(i : Int))

private theorem Fringe.push_fits {bits : Fringe width} {row : Int → Bool} {edge : Int}
    (fits : bits.Fits row edge) : (bits.push (row edge)).Fits row (edge+1) := by
  intro i room
  rw [Fringe.at_of_lt _ _ room]
  simp only [Fringe.push,Vector.getElem_ofFn]
  by_cases zero : i = 0
  · subst i
    simp
  · rw [if_neg zero,fits (i-1) (by omega)]
    congr 1
    omega

/-- Two fixed registers and the capped consecutive-live length of a processed prefix. -/
structure History (cap : Nat) (fringe : Nat := 6) where
  run : FrontContinuation.State cap
  recent : Fringe fringe
  boundary : Fringe fringe

def History.Fits (state : History cap fringe) (row : Int → Bool) (edge : Int) : Prop :=
  FrontContinuation.Fits row edge state.run ∧
    state.recent.Fits row edge ∧
    (state.run.val < cap → state.boundary.Fits row (edge-(state.run.val : Int)))

def History.push (state : History cap fringe) (value : Bool) : History cap fringe :=
  let recent := state.recent.push value
  let run := (FrontContinuation.machine cap).next state.run (FrontContinuation.label value)
  ⟨run,recent,if value then state.boundary else recent⟩

theorem History.push_fits {state : History cap fringe} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row edge) : (state.push (row edge)).Fits row (edge+1) := by
  refine ⟨FrontContinuation.next_fits fits.1,Fringe.push_fits fits.2.1,?_⟩
  generalize active : row edge = value
  cases value with
  | false =>
    intro under
    change (state.recent.push false).Fits row (edge+1-((0 : Nat) : Int))
    rw [← active,Int.natCast_zero,Int.sub_zero]
    exact Fringe.push_fits fits.2.1
  | true =>
    intro under
    change min cap (state.run.val+1) < cap at under
    have short : state.run.val+1 < cap := by omega
    change state.boundary.Fits row (edge+1-((min cap (state.run.val+1) : Nat) : Int))
    rw [Nat.min_eq_right (by omega : state.run.val+1 ≤ cap),
      show edge+1-((state.run.val+1 : Nat) : Int) = edge-(state.run.val : Int) by omega]
    exact fits.2.2 (by omega)

private def History.peek (state : History cap fringe) (i : Nat) : Bool :=
  if i < state.run.val then true else state.boundary.at (i-state.run.val)

private theorem History.peek_exact {state : History cap fringe} {row : Int → Bool} {edge : Int}
    (suffix : FrontContinuation.Fits row edge state.run)
    (boundary : state.run.val < cap → state.boundary.Fits row (edge-(state.run.val : Int)))
    (i : Nat) (inside : i < cap) (near : i < state.run.val+fringe) :
    state.peek i = row (edge-1-(i : Int)) := by
  unfold History.peek
  by_cases live : i < state.run.val
  · rw [if_pos live]
    exact (((suffix (i+1) (by omega)).mp (by omega)) _ (by omega) (by omega)).symm
  · rw [if_neg live,boundary (by omega) (i-state.run.val) (by omega)]
    congr 1
    omega

/-- Delay processing until the right-fringe bits have arrived. -/
structure State (t : Nat) (fringe : Nat := 6) where
  past : History (2*t+1) fringe
  delay : Fringe fringe

def State.Fits (state : State t fringe) (row : Int → Bool) (edge : Int) : Prop :=
  state.past.Fits row (edge-fringe) ∧ state.delay.Fits row edge

def State.push (state : State t fringe) (value : Bool) : State t fringe :=
  let outgoing := if fringe = 0 then value else state.delay.at (fringe-1)
  ⟨state.past.push outgoing,state.delay.push value⟩

theorem State.push_fits {state : State t fringe} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row edge) : (state.push (row edge)).Fits row (edge+1) := by
  have next := History.push_fits fits.1
  refine ⟨?_,Fringe.push_fits fits.2⟩
  have pop : (if fringe = 0 then row edge else state.delay.at (fringe-1)) = row (edge-fringe) := by
    split
    · rename_i zero
      simp [zero]
    · rw [fits.2 (fringe-1) (by omega)]
      congr 1
      omega
  change (state.past.push _).Fits row (edge+1-fringe)
  rw [pop,show edge+1-(fringe : Int) = edge-fringe+1 by omega]
  exact next

private def State.window (state : State t fringe) (i : Nat) : Bool :=
  if i < fringe then state.delay.at i else
    if t < fringe then state.past.recent.at (i-fringe) else state.past.peek (i-fringe)

private theorem State.window_exact {state : State t fringe} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row (edge+1)) (ready : t < fringe ∨ 2*t+1-2*fringe ≤ state.past.run.val)
    (i : Nat) (inside : i ≤ 2*t) : state.window i = row (edge-(i : Int)) := by
  unfold State.window
  by_cases delayed : i < fringe
  · rw [if_pos delayed,fits.2 i delayed]
    congr 1
    omega
  · rw [if_neg delayed]
    by_cases small : t < fringe
    · rw [if_pos small,fits.1.2.1 (i-fringe) (by omega)]
      congr 1
      omega
    · rw [if_neg small]
      have long := ready.resolve_left small
      rw [History.peek_exact fits.1.1 fits.1.2.2 (i-fringe) (by omega) (by omega)]
      congr 1
      omega

private def State.localRow (state : State t fringe) (z : Int) : Bool := state.window (-z).toNat

abbrev LiveCore (row : Int → Bool) (t fringe : Nat) (x : Int) : Prop :=
  ∀ z, x-(t : Int)+fringe ≤ z → z ≤ x+t-fringe → row z = true

private theorem State.localCore (state : State t fringe)
    (ready : t < fringe ∨ 2*t+1-2*fringe ≤ state.past.run.val) :
    LiveCore state.localRow t fringe (-(t : Int)) := by
  intro z lo hi
  have large : ¬ t < fringe := by omega
  have old : ¬ (-z).toNat < fringe := by omega
  have long := ready.resolve_left large
  have live : (-z).toNat-fringe < state.past.run.val := by omega
  simp only [State.localRow,State.window,if_neg old,if_neg large,History.peek,if_pos live]

def State.readWindow (state : State t fringe) (blank : α)
    (read : (row : Int → Bool) → LiveCore row t fringe (-(t : Int)) → α) : α :=
  if ready : t < fringe ∨ 2*t+1-2*fringe ≤ state.past.run.val then
    read state.localRow (state.localCore ready)
  else blank

def State.observeWith (state : State t) (reader : Readout α) : α :=
  state.readWindow reader.blank fun row core =>
    readCore reader row t (-(t : Int)) (t-6) (by omega) (fun z lo hi => core z (by omega) (by omega))

def pairReadout : Readout (Bool × Bool) :=
  ⟨(false,false),fun lo hi t x => (liveInterval (lo+t) (hi-t) x,readRun lo hi t x)⟩

/-- Query at the relative column `-t` immediately after the rightmost input
arrives. The actual column is independent of the stored state. -/
def State.observe (state : State t) : Bool × Bool := state.observeWith pairReadout

/-- Translate a cell query horizontally while leaving its strip level fixed. -/
theorem planar_translate (rule : Rule) (t : Nat) (row : Int → Bool) (edge y : Int) :
    evolve rule t (rowSeed 0 (fun z => row (edge+z))) (-(t : Int),y) =
      evolve rule t (rowSeed 0 row) (edge-t,y) := by
  have shiftRow : shift (edge,0) (rowSeed 0 (fun z => row (edge+z))) = rowSeed 0 row := by
    funext ⟨x,y⟩
    simp [shift,sub,rowSeed,show edge+(x-edge) = x by omega]
  have read := congrFun (evolve_shift rule t (rowSeed 0 (fun z => row (edge+z))) (edge,0)) (edge-t,y)
  simp only [shiftRow,shift,sub,Prod.fst,Prod.snd,Int.sub_zero,
    show edge-(t : Int)-edge = -(t : Int) by omega] at read
  exact read.symm

private theorem obs_translate (rule : Rule) (t : Nat) (row : Int → Bool) (edge : Int) :
    Obs rule t (-(t : Int)) (fun z => row (edge+z)) = Obs rule t (edge-t) row :=
  Prod.ext (planar_translate rule t row edge _) (planar_translate rule t row edge _)

theorem planar_agree (rule : Rule) (t : Nat) (x y : Int) {a b : Int → Bool}
    (same : ∀ z, x-(t : Int) ≤ z → z ≤ x+t → a z = b z) :
    evolve rule t (rowSeed 0 a) (x,y) = evolve rule t (rowSeed 0 b) (x,y) := by
  apply evolve_local
  intro q close
  simp only [rowSeed,same q.1 close.1 close.2.1]

private theorem obs_agree (rule : Rule) (t : Nat) (x : Int) {a b : Int → Bool}
    (same : ∀ z, x-(t : Int) ≤ z → z ≤ x+t → a z = b z) : Obs rule t x a = Obs rule t x b :=
  Prod.ext (planar_agree rule t x _ same) (planar_agree rule t x _ same)

theorem State.readWindow_exact {state : State t fringe} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row (edge+1)) (blank : α)
    (read : (row : Int → Bool) → LiveCore row t fringe (-(t : Int)) → α)
    (localRead : ∀ row core, read row core = obs t (-(t : Int)) row)
    (translate : obs t (-(t : Int)) (fun z => row (edge+z)) = obs t (edge-t) row)
    (agrees : ∀ a b, (∀ z, -(t : Int)-t ≤ z → z ≤ -(t : Int)+t → a z = b z) →
      obs t (-(t : Int)) a = obs t (-(t : Int)) b)
    (atHole : ∀ z, edge-2*(t : Int)+fringe ≤ z → z ≤ edge-fringe → row z = false →
      obs t (edge-t) row = blank) :
    state.readWindow blank read = obs t (edge-t) row := by
  have outcome (ready : t < fringe ∨ 2*t+1-2*fringe ≤ state.past.run.val) :
      obs t (-(t : Int)) state.localRow = obs t (edge-t) row := by
    rw [← translate]
    apply agrees
    intro z lo hi
    have valid : (-z).toNat ≤ 2*t := by omega
    rw [State.localRow,state.window_exact fits ready _ valid]
    congr 1
    omega
  unfold State.readWindow
  split
  · rename_i ready
    exact (localRead _ _).trans (outcome ready)
  · rename_i short
    let needed := 2*t+1-2*fringe
    have large : fringe ≤ t := by
      apply Nat.le_of_not_gt
      exact fun small => short (.inl small)
    have missing : ¬ ∀ z, edge+1-fringe-(needed : Int) ≤ z → z < edge+1-fringe → row z = true :=
      fun live => short (.inr ((fits.1.1 needed (by dsimp [needed]; omega)).mpr live))
    have dead : ∃ z, edge-2*(t : Int)+fringe ≤ z ∧ z ≤ edge-fringe ∧ row z = false := by
      apply Classical.byContradiction
      intro noHole
      apply missing
      intro z lo hi
      cases off : row z
      · exact False.elim (noHole ⟨z,by dsimp [needed] at lo; omega,by omega,off⟩)
      · rfl
    obtain ⟨z,lo,hi,off⟩ := dead
    exact (atHole z lo hi off).symm

theorem State.observeWith_exact (exactRead : reader.Exact obs)
    {state : State t} {row : Int → Bool} {edge : Int} (fits : state.Fits row (edge+1)) :
    state.observeWith reader = obs t (edge-t) row := by
  apply State.readWindow_exact fits _ _
  · intro localRow _
    exact readCore_exact exactRead localRow t (-(t : Int)) (t-6) _ _
  · exact exactRead.translate t row edge
  · exact exactRead.agrees t (-(t : Int))
  · intro z lo hi off
    exact exactRead.coreHole t (edge-t) row z (by omega) (by omega) off

theorem pairRun_margin (lo hi : Int) (t : Nat) (x z : Int) (first : x-(t : Int)+6 ≤ z)
    (last : z ≤ x+t-6) (outside : z < lo ∨ hi < z) :
    (liveInterval (lo+t) (hi-t) x,readRun lo hi t x) = (false,false) := by
  apply Prod.ext
  · exact decide_eq_false (by omega)
  · apply Bool.eq_false_iff.mpr
    intro lit
    have bound := readRun_margin_six lo hi t x lit
    omega

theorem pairReadout_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    pairReadout.Exact (Obs rule) where
  agrees t x a b := @obs_agree rule t x a b
  translate := obs_translate rule
  atDead t x row hole := by
    have result := moving_dead row x hole t
    simp only [Obs,← Int.zero_sub (t : Int)]
    rw [← moving_front_seed rule supported,← moving_trail_seed rule supported]
    exact Prod.ext result.1 result.2
  inRun t x _ run inside := obs_run rule supported t x run inside
  runMargin t x lo hi z := pairRun_margin lo hi t x z

theorem dark_if_hole (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (t : Nat) (x z : Int) (lo : x-(t : Int)+6 ≤ z)
    (hi : z ≤ x+t-6) (hole : row z = false) : Obs rule t x row = (false,false) :=
  (pairReadout_exact rule supported).coreHole t x row z lo hi hole

theorem State.observe_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {state : State t} {row : Int → Bool} {edge : Int} (fits : state.Fits row (edge+1)) :
    state.observe = Obs rule t (edge-t) row := State.observeWith_exact (pairReadout_exact rule supported) fits

private def Fringe.load (row : Int → Bool) (edge : Int) (fringe : Nat) : Fringe fringe :=
  Vector.ofFn fun i => row (edge-1-(i.val : Int))

private theorem Fringe.load_fits (row : Int → Bool) (edge : Int) (fringe : Nat) :
    (Fringe.load row edge fringe).Fits row edge := by
  intro i room
  simp only [Fringe.at_of_lt _ _ room,Fringe.load,Vector.getElem_ofFn]

/-- Initialize an arbitrary cut using a previously indexed periodic seed.
The initial capped length comes from a nearest-hole search. -/
def State.ofSparse (row : SparseRow p) (t : Nat) (edge : Int) (fringe : Nat := 6) : State t fringe :=
  let values := fun z => row.alive (residue p z)
  let processed := edge-fringe
  let past := (FrontContinuation.sparseBlock row processed (2*t+1)).past
  ⟨⟨past,Fringe.load values processed fringe,Fringe.load values (processed-(past.val : Int)) fringe⟩,
    Fringe.load values edge fringe⟩

theorem State.ofSparse_fits (row : SparseRow p) (t : Nat) (edge : Int) (fringe : Nat := 6) :
    (State.ofSparse row t edge fringe).Fits (fun z => row.alive (residue p z)) edge := by
  simp only [State.ofSparse,State.Fits,History.Fits]
  exact ⟨⟨(FrontContinuation.sparseBlock row (edge-fringe) (2*t+1)).exactPast,Fringe.load_fits _ _ _,
    fun _ => Fringe.load_fits _ _ _⟩,Fringe.load_fits _ _ _⟩

/-- After the recent and delay registers fill, a repeated live block only
increments the capped length. A repeated dead block clears the state. -/
def State.advanceBlock (state : State t fringe) (value : Bool) (length : Nat) : State t fringe :=
  if length ≤ 2*fringe then iterate (fun s => s.push value) length state
  else
    let warm := iterate (fun s => s.push value) (2*fringe) state
    let bits := Vector.replicate fringe value
    if value then ⟨⟨FrontContinuation.jumpLive warm.past.run (length-(2*fringe)),bits,warm.past.boundary⟩,bits⟩
    else ⟨⟨0,bits,bits⟩,bits⟩

private theorem repeat_fits {state : State t fringe} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row edge) (value : Bool) (length : Nat)
    (constant : ∀ z, edge ≤ z → z < edge+(length : Int) → row z = value) :
    (iterate (fun s => s.push value) length state).Fits row (edge+length) := by
  induction length with
  | zero => simpa only [iterate,Int.natCast_zero,Int.add_zero] using fits
  | succ length ih =>
    rw [iterate,show edge+((length+1 : Nat) : Int) = edge+length+1 by omega]
    have before := ih (fun z lo hi => constant z lo (by omega))
    have updated := State.push_fits before
    rw [constant (edge+length) (by omega) (by omega)] at updated
    exact updated

theorem State.advanceBlock_fits {state : State t fringe} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row edge) (value : Bool) (length : Nat)
    (constant : ∀ z, edge ≤ z → z < edge+(length : Int) → row z = value) :
    (state.advanceBlock value length).Fits row (edge+length) := by
  unfold State.advanceBlock
  split
  · exact repeat_fits fits value length constant
  · rename_i long
    have warmed := repeat_fits fits value (2*fringe) (fun z lo hi => constant z lo (by omega))
    dsimp only
    generalize iterate (fun s => s.push value) (2*fringe) state = warm at warmed ⊢
    have buffer (atEdge : Int) (contained : edge+(fringe : Int) ≤ atEdge ∧ atEdge ≤ edge+length) :
        Fringe.Fits (Vector.replicate fringe value) row atEdge := by
      intro i within
      rw [Fringe.at_of_lt _ _ within,Vector.getElem_replicate]
      exact (constant _ (by omega) (by omega)).symm
    cases value with
    | false =>
      simp only [Bool.false_eq_true,if_false]
      have closed : FrontContinuation.Fits row (edge+length-fringe) (0 : FrontContinuation.State (2*t+1)) := by
        have stops : row (edge+length-fringe-(0 : Nat)-1) = false := constant _ (by omega) (by omega)
        have zero := FrontContinuation.fits_at_dead (cap := 2*t+1) row (edge+length-fringe) 0 stops (fun z a b => by omega)
        simpa only [FrontContinuation.jumpLive,Fin.val_zero,Nat.add_zero,Nat.min_zero] using zero
      have buffers := buffer (edge+length-fringe) ⟨by omega,by omega⟩
      exact ⟨⟨closed,buffers,fun _ => by simpa only [Fin.val_zero,Int.natCast_zero,Int.sub_zero] using buffers⟩,
        buffer _ ⟨by omega,by omega⟩⟩
    | true =>
      change (⟨⟨FrontContinuation.jumpLive warm.past.run (length-(2*fringe)),Vector.replicate fringe true,warm.past.boundary⟩,
        Vector.replicate fringe true⟩ : State t fringe).Fits row (edge+length)
      have cursor : edge+((2*fringe : Nat) : Int)-fringe+((length-(2*fringe) : Nat) : Int) = edge+length-fringe := by omega
      have past : FrontContinuation.Fits row (edge+((2*fringe : Nat) : Int)-fringe) warm.past.run := warmed.1.1
      have correct := FrontContinuation.jumpLive_fits past (length-(2*fringe))
        (fun z lo hi => constant z (by omega) (by omega))
      rw [cursor] at correct
      refine ⟨⟨correct,buffer _ ⟨by omega,by omega⟩,?_⟩,buffer _ ⟨by omega,by omega⟩⟩
      intro under
      change min (2*t+1) (warm.past.run.val+(length-(2*fringe))) < 2*t+1 at under
      have exactSum : warm.past.run.val+(length-(2*fringe)) ≤ 2*t+1 := by omega
      change warm.past.boundary.Fits row ((edge+length-fringe)-((min (2*t+1) (warm.past.run.val+(length-(2*fringe))) : Nat) : Int))
      rw [Nat.min_eq_right exactSum,
        show edge+length-fringe-((warm.past.run.val+(length-(2*fringe)) : Nat) : Int) =
          edge+((2*fringe : Nat) : Int)-fringe-(warm.past.run.val : Int) by omega]
      exact warmed.1.2.2 (by omega)

structure Block where
  value : Bool
  length : Nat

def span (blocks : List Block) : Nat := (blocks.map Block.length).sum

def Covers (row : Int → Bool) (edge : Int) : List Block → Prop
  | [] => True
  | block::rest =>
    (∀ z, edge ≤ z → z < edge+block.length → row z = block.value) ∧
      Covers row (edge+block.length) rest

def State.advance (state : State t fringe) (blocks : List Block) : State t fringe :=
  blocks.foldl (fun s block => s.advanceBlock block.value block.length) state

theorem State.advance_append (state : State t fringe) (left right : List Block) :
    state.advance (left++right) = (state.advance left).advance right :=
  List.foldl_append

theorem State.advance_fits {state : State t fringe} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row edge) (blocks : List Block) (covers : Covers row edge blocks) :
    (state.advance blocks).Fits row (edge+span blocks) := by
  induction blocks generalizing state edge with
  | nil => simpa only [State.advance,List.foldl_nil,span,List.map_nil,List.sum_nil,Int.natCast_zero,Int.add_zero] using fits
  | cons block rest ih =>
    have done := ih (state.advanceBlock_fits fits block.value block.length covers.1) covers.2
    simpa only [State.advance,List.foldl_cons,span,List.map_cons,List.sum_cons,Int.natCast_add,Int.add_assoc] using done

theorem State.advance_read (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {state : State t} {row : Int → Bool} {edge : Int} (fits : state.Fits row edge)
    (blocks : List Block) (covers : Covers row edge blocks) :
    (state.advance blocks).observe = Obs rule t (edge+(span blocks : Int)-1-t) row := by
  have prepared := state.advance_fits fits blocks covers
  rw [show edge+(span blocks : Int) = (edge+(span blocks : Int)-1)+1 by omega] at prepared
  exact State.observe_exact rule supported prepared

private def earlyTrail (t run : Nat) (input : Bool) : Bool :=
  match t with
  | 1 => input && (run == 2)
  | 2 => if input then run == 3 else run == 4
  | 3 => decide (5 ≤ run)
  | _ => false

private def tinyRow (bits : BitVec 7) (z : Int) : Bool :=
  if z ≤ 0 then bits.getLsbD (-z).toNat else false

set_option maxRecDepth 2048 in
set_option maxHeartbeats 3000000 in
private theorem tiny_exhaustive : ∀ (age : Fin 4) (word : Fin 128),
    let bits := BitVec.ofFin word
    (movingReplay (tinyRow bits) age.val).2 (-(age.val : Int)) =
      earlyTrail age.val (firstHole (fun i => bits.getLsbD (i+1)) (2*age.val)) (bits.getLsbD 0) := by
  decide +kernel

/-- Up to age three, the joint decoder uses exactly the original outer-line
state and shares its update. -/
def earlyRead (t : Fin 4) (state : FrontContinuation.State (2*t.val)) (input : Bool) : Bool × Bool :=
  ((FrontContinuation.machine (2*t.val)).read state (FrontContinuation.label input),earlyTrail t.val state.val input)

theorem earlyRead_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (t : Fin 4) {state : FrontContinuation.State (2*t.val)} {row : Int → Bool} {edge : Int}
    (fits : FrontContinuation.Fits row edge state) :
    earlyRead t state (row edge) = Obs rule t.val (edge-t.val) row := by
  let bits : BitVec 7 := (BitVec.ofBoolListLE (List.ofFn fun i : Fin 7 => row (edge-(i.val : Int)))).cast List.length_ofFn
  have bit (i : Nat) (room : i < 7) : bits.getLsbD i = row (edge-(i : Int)) := by
    simp only [bits,BitVec.getLsbD_cast,BitVec.getLsb_ofBoolListLE,List.getD_eq_getElem?_getD,
      List.getElem?_ofFn,dif_pos room,Option.getD_some]
  have count : firstHole (fun i => bits.getLsbD (i+1)) (2*t.val) = state.val := by
    let found := firstHole (fun i => bits.getLsbD (i+1)) (2*t.val)
    obtain ⟨bounded,all,stop⟩ := firstHole_spec (fun i => bits.getLsbD (i+1)) (2*t.val)
    have time := t.isLt
    change found ≤ 2*t.val at bounded
    have enough := (fits found bounded).mpr (fun z lo hi => by
      let i := (edge-1-z).toNat
      have before : i < found := by dsimp [i]; omega
      have answer := all i before
      change bits.getLsbD (i+1) = true at answer
      rw [bit (i+1) (by omega),show edge-((i+1 : Nat) : Int) = z by dsimp [i]; omega] at answer
      exact answer)
    apply Nat.le_antisymm enough
    apply Nat.le_of_not_gt
    intro tooShort
    have dead := stop (by have := state.isLt; omega)
    change bits.getLsbD (found+1) = false at dead
    have trueBit := ((fits (found+1) (by have := state.isLt; omega)).mp (by omega))
      (edge-((found+1 : Nat) : Int)) (by omega) (by omega)
    rw [bit (found+1) (by omega),trueBit] at dead
    contradiction
  have tiny := tiny_exhaustive t bits.toFin
  simp only [BitVec.ofFin_toFin,count,bit 0 (by decide),Int.natCast_zero,Int.sub_zero] at tiny
  have actual : Obs rule t.val (-(t.val : Int)) (tinyRow bits) = Obs rule t.val (edge-t.val) row := by
    rw [← obs_translate rule t.val row edge]
    apply obs_agree
    intro z lo hi
    have room : (-z).toNat < 7 := by have := t.isLt; omega
    rw [tinyRow,if_pos (by omega),bit _ room]
    congr 1
    omega
  apply Prod.ext
  · have first := FrontContinuation.read_physical rule supported 0 t.val fits
    simpa only [earlyRead,Obs,Int.zero_sub] using first
  · have second := congrArg Prod.snd actual
    change evolve rule t.val (rowSeed 0 (tinyRow bits)) (-(t.val : Int),-(t.val : Int)+1) =
      evolve rule t.val (rowSeed 0 row) (edge-t.val,-(t.val : Int)+1) at second
    rw [← Int.zero_sub (t.val : Int),← moving_trail_seed rule supported] at second
    simp only [Int.zero_sub] at second
    rw [tiny] at second
    exact second

private def pastLength (row : Int → Bool) (cap : Nat) : FrontContinuation.State cap :=
  let scanned := fun i : Nat => row (-1-(i : Int))
  ⟨firstHole scanned cap,by have := (firstHole_spec scanned cap).1; omega⟩

private theorem pastLength_fits (row : Int → Bool) (cap : Nat) :
    FrontContinuation.Fits row 0 (pastLength row cap) := by
  intro width limited
  obtain ⟨_,all,stop⟩ := firstHole_spec (fun i : Nat => row (-1-(i : Int))) cap
  let n := firstHole (fun i : Nat => row (-1-(i : Int))) cap
  change width ≤ n ↔ _
  constructor
  · intro enough z lo hi
    let i := (-1-z).toNat
    have before : i < n := by dsimp [i]; omega
    have alive := all i before
    change row (-1-(i : Int)) = true at alive
    rwa [show -1-(i : Int) = z by dsimp [i]; omega] at alive
  · intro live
    apply Nat.le_of_not_gt
    intro before
    have gone := stop (by omega : n < cap)
    change row (-1-(n : Int)) = false at gone
    exact Bool.false_ne_true (gone.symm.trans (live (-1-(n : Int)) (by omega) (by omega)))

private theorem pastLength_at_fits (row : Int → Bool) (cap : Nat) (edge : Int) :
    FrontContinuation.Fits row edge (pastLength (fun z => row (edge+z)) cap) := by
  intro width bound
  have known := pastLength_fits (fun z => row (edge+z)) cap width bound
  constructor
  · intro before z lo hi
    have read := known.mp before (z-edge) (by omega) (by omega)
    change row (edge+(z-edge)) = true at read
    rwa [show edge+(z-edge) = z by omega] at read
  · intro live
    exact known.mpr fun z lo hi => live (edge+z) (by omega) (by omega)

def suffixLength (row : Int → Bool) (cap : Nat) (edge : Int) : FrontContinuation.State cap :=
  pastLength (fun z => row (edge+z)) cap

theorem suffixLength_fits (row : Int → Bool) (cap : Nat) (edge : Int) :
    FrontContinuation.Fits row edge (suffixLength row cap edge) :=
  pastLength_at_fits row cap edge

/-- Construct the code from an unindexed past by reading only the capped
suffix and the three fringes. The sparse initializer avoids the suffix scan. -/
def State.ofSignal (row : Int → Bool) (t : Nat) (edge : Int) (fringe : Nat := 6) : State t fringe :=
  let atCut := edge-fringe
  let past := pastLength (fun z => row (atCut+z)) (2*t+1)
  ⟨⟨past,Fringe.load row atCut fringe,Fringe.load row (atCut-(past.val : Int)) fringe⟩,Fringe.load row edge fringe⟩

theorem State.ofSignal_fits (row : Int → Bool) (t : Nat) (edge : Int) (fringe : Nat := 6) :
    (State.ofSignal row t edge fringe).Fits row edge := by
  simp only [State.ofSignal,State.Fits,History.Fits]
  exact ⟨⟨pastLength_at_fits _ _ _,Fringe.load_fits _ _ _,fun _ => Fringe.load_fits _ _ _⟩,
    Fringe.load_fits _ _ _⟩

private theorem State.congrPast {state : State t fringe} {a b : Int → Bool} {edge : Int}
    (fits : state.Fits a edge) (equal : ∀ z < edge, a z = b z) : state.Fits b edge := by
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro width bounded
      have known := fits.1.1 width bounded
      exact ⟨fun before z lo hi => (equal z (by omega)) ▸ known.mp before z lo hi,
        fun all => known.mpr fun z lo hi => (equal z (by omega)).symm ▸ all z lo hi⟩
    · intro i within
      exact (fits.1.2.1 i within).trans (equal _ (by omega))
    · intro run i within
      exact (fits.1.2.2 run i within).trans (equal _ (by omega))
  · intro i within
    exact (fits.2 i within).trans (equal _ (by omega))

/-- Feed a finite continuation to the already encoded past. -/
def advanceStream (future : Int → Bool) (state : State t fringe) : Nat → State t fringe
  | 0 => state
  | n+1 => (advanceStream future state n).push (future n)

theorem advanceStream_fits (past future : Int → Bool) (t n : Nat) (fringe : Nat := 6) :
    (advanceStream future (State.ofSignal past t 0 fringe) n).Fits (FrontPair.join past future) (n : Int) := by
  induction n with
  | zero =>
    exact State.congrPast (State.ofSignal_fits past t 0 fringe) (fun z before => (if_pos before).symm)
  | succ n ih =>
    have pushed := State.push_fits ih
    simpa only [advanceStream,FrontPair.join,if_neg (show ¬ (n : Int) < 0 by omega),Int.natCast_succ] using pushed

/-- The most recent processed fringe is reconstructed from the capped
live suffix and the fringe at its left boundary. -/
structure CompactState (t fringe : Nat) where
  run : FrontContinuation.State (2*t+1)
  boundary : Fringe fringe
  delay : Fringe fringe
  bounded : fringe ≤ 2*t+1

def CompactState.Fits (state : CompactState t fringe) (row : Int → Bool) (edge : Int) : Prop :=
  FrontContinuation.Fits row (edge-fringe) state.run ∧
    (state.run.val < 2*t+1 → state.boundary.Fits row (edge-fringe-(state.run.val : Int))) ∧
    state.delay.Fits row edge

def State.compact (state : State t fringe) (bounded : fringe ≤ 2*t+1) : CompactState t fringe :=
  ⟨state.past.run,state.past.boundary,state.delay,bounded⟩

theorem State.compact_fits {state : State t fringe} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row edge) (bounded : fringe ≤ 2*t+1) :
    (state.compact bounded).Fits row edge :=
  ⟨fits.1.1,fits.1.2.2,fits.2⟩

def CompactState.restore (state : CompactState t fringe) : State t fringe :=
  let prior : History (2*t+1) fringe := ⟨state.run, state.delay, state.boundary⟩
  let recent : Fringe fringe := Vector.ofFn fun i => prior.peek i.val
  ⟨⟨state.run,recent,state.boundary⟩,state.delay⟩

theorem CompactState.restore_fits {state : CompactState t fringe} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row edge) : state.restore.Fits row edge := by
  refine ⟨⟨fits.1, ?_, fits.2.1⟩, fits.2.2⟩
  intro i within
  rw [Fringe.at_of_lt _ _ within]
  simp only [CompactState.restore,Vector.getElem_ofFn]
  have bounded := state.bounded
  exact History.peek_exact fits.1 fits.2.1 i (by omega) (by omega)

theorem CompactState.compact_restore (state : CompactState t fringe) :
    state.restore.compact state.bounded = state := by
  cases state
  rfl

theorem State.restore_compact {state : State t fringe} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row edge) (bounded : fringe ≤ 2*t+1) :
    (state.compact bounded).restore = state := by
  suffices eq : (state.compact bounded).restore.past.recent = state.past.recent by
    obtain ⟨⟨run,recent,boundary⟩,delay⟩ := state
    exact congrArg (fun bits : Fringe fringe => (⟨⟨run,bits,boundary⟩,delay⟩ : State t fringe)) eq
  apply Vector.ext
  intro i within
  have restored := CompactState.restore_fits (State.compact_fits fits bounded)
  rw [← Fringe.at_of_lt _ _ within,← Fringe.at_of_lt _ _ within]
  exact (restored.1.2.1 i within).trans (fits.1.2.1 i within).symm

private def Fringe.toBits (cells : Fringe fringe) : BitVec fringe :=
  (BitVec.ofBoolListLE cells.toList).cast cells.length_toList

private theorem Fringe.toBits_read (cells : Fringe fringe) (i : Nat) (within : i < fringe) :
    cells.toBits.getLsbD i = cells[i] := by
  have fits : i < cells.toList.length := by simpa only [Vector.length_toList]
  simp only [Fringe.toBits,BitVec.getLsbD_cast,BitVec.getLsb_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem fits,Option.getD_some,Vector.getElem_toList]

/-- A lossless bit encoding of the two registers together with the finite counter. -/
def CompactState.pack (state : CompactState t fringe) : Fin (2*t+2) × BitVec (fringe+fringe) :=
  (state.run,state.boundary.toBits ++ state.delay.toBits)

def CompactState.unpack (code : Fin (2*t+2) × BitVec (fringe+fringe)) (bounded : fringe ≤ 2*t+1) :
    CompactState t fringe :=
  ⟨code.1,Vector.ofFn fun i => code.2.getLsbD (fringe+i.val),
    Vector.ofFn fun i => code.2.getLsbD i.val,bounded⟩

theorem CompactState.unpack_pack (state : CompactState t fringe) :
    unpack state.pack state.bounded = state := by
  have left : (unpack state.pack state.bounded).boundary = state.boundary := by
    apply Vector.ext
    intro i within
    simp only [unpack,pack,Vector.getElem_ofFn,BitVec.getLsbD_append,
      if_neg (by omega : ¬ fringe+i < fringe),show fringe+i-fringe = i by omega,Fringe.toBits_read _ _ within]
  have right : (unpack state.pack state.bounded).delay = state.delay := by
    apply Vector.ext
    intro i within
    simp only [unpack,pack,Vector.getElem_ofFn,BitVec.getLsbD_append,if_pos within,Fringe.toBits_read _ _ within]
  obtain ⟨run,boundary,delay,bounded⟩ := state
  let code := (⟨run,boundary,delay,bounded⟩ : CompactState t fringe).pack
  change (⟨run,(unpack code bounded).boundary,(unpack code bounded).delay,bounded⟩ : CompactState t fringe) =
    ⟨run,boundary,delay,bounded⟩
  change (unpack code bounded).boundary = boundary at left
  change (unpack code bounded).delay = delay at right
  rw [left,right]

theorem CompactState.pack_injective {first second : CompactState t fringe} (same : first.pack = second.pack) :
    first = second :=
  (first.unpack_pack).symm.trans ((congrArg (fun code => unpack code first.bounded) same).trans second.unpack_pack)

/-- The oldest delayed input has just joined the processed prefix. -/
private def CompactState.outgoing (state : CompactState t fringe) (value : Bool) : Bool :=
  if fringe = 0 then value else state.delay.at (fringe-1)

private theorem CompactState.push_live (state : CompactState t fringe) (value : Bool)
    (live : state.outgoing value = true) :
    (state.restore.push value).compact state.bounded =
      ⟨FrontContinuation.jumpLive state.run 1,state.boundary,state.delay.push value,state.bounded⟩ := by
  simp only [State.push,State.compact,CompactState.restore,History.push,
    show (if fringe = 0 then value else state.delay.at (fringe-1)) = true from live]
  rfl

/-- A live input changes the counter alone on the processed side. A dead
input reconstructs only the old fringe needed to form the new boundary. -/
def CompactState.push (state : CompactState t fringe) (value : Bool) : CompactState t fringe :=
  if state.outgoing value then
    ⟨FrontContinuation.jumpLive state.run 1,state.boundary,state.delay.push value,state.bounded⟩
  else (state.restore.push value).compact state.bounded

private theorem CompactState.push_eq (state : CompactState t fringe) (value : Bool) :
    state.push value = (state.restore.push value).compact state.bounded := by
  unfold CompactState.push
  split
  · exact (state.push_live value ‹_›).symm
  · rfl

theorem CompactState.push_fits {state : CompactState t fringe} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row edge) : (state.push (row edge)).Fits row (edge+1) := by
  rw [CompactState.push_eq]
  exact State.compact_fits (State.push_fits (CompactState.restore_fits fits)) _

def CompactState.advanceBlock (state : CompactState t fringe) (value : Bool) (length : Nat) :
    CompactState t fringe :=
  (state.restore.advanceBlock value length).compact state.bounded

theorem CompactState.advanceBlock_fits {state : CompactState t fringe} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row edge) (value : Bool) (length : Nat)
    (constant : ∀ z, edge ≤ z → z < edge+(length : Int) → row z = value) :
    (state.advanceBlock value length).Fits row (edge+length) :=
  State.compact_fits (State.advanceBlock_fits (CompactState.restore_fits fits) value length constant) _

/-- Initialize the two fringes from a previously determined suffix length. -/
def CompactState.withRun (row : Int → Bool) (t fringe : Nat) (edge : Int)
    (run : FrontContinuation.State (2*t+1)) (bounded : fringe ≤ 2*t+1) : CompactState t fringe :=
  let processed := edge-fringe
  ⟨run,Fringe.load row (processed-(run.val : Int)) fringe,Fringe.load row edge fringe,bounded⟩

theorem CompactState.withRun_fits (row : Int → Bool) (t fringe : Nat) (edge : Int)
    (run : FrontContinuation.State (2*t+1)) (bounded : fringe ≤ 2*t+1)
    (known : FrontContinuation.Fits row (edge-fringe) run) :
    (withRun row t fringe edge run bounded).Fits row edge :=
  ⟨known,fun _ => Fringe.load_fits _ _ _,Fringe.load_fits _ _ _⟩

/-- Only the two stored fringes are read at initialization. -/
def CompactState.ofSignal (row : Int → Bool) (t fringe : Nat) (edge : Int) (bounded : fringe ≤ 2*t+1) :
    CompactState t fringe :=
  withRun row t fringe edge (suffixLength row (2*t+1) (edge-fringe)) bounded

theorem CompactState.ofSignal_fits (row : Int → Bool) (t fringe : Nat) (edge : Int) (bounded : fringe ≤ 2*t+1) :
    (ofSignal row t fringe edge bounded).Fits row edge :=
  State.compact_fits (State.ofSignal_fits row t edge fringe) bounded

def CompactState.ofSparse (row : SparseRow p) (t fringe : Nat) (edge : Int) (bounded : fringe ≤ 2*t+1) :
    CompactState t fringe :=
  let seed := fun z => row.alive (residue p z)
  let processed := edge-fringe
  let run := (FrontContinuation.sparseBlock row processed (2*t+1)).past
  ⟨run,Fringe.load seed (processed-(run.val : Int)) fringe,Fringe.load seed edge fringe,bounded⟩

theorem CompactState.ofSparse_fits (row : SparseRow p) (t fringe : Nat) (edge : Int) (bounded : fringe ≤ 2*t+1) :
    (ofSparse row t fringe edge bounded).Fits (fun z => row.alive (residue p z)) edge :=
  State.compact_fits (State.ofSparse_fits row t edge fringe) bounded

def CompactState.advance (state : CompactState t fringe) (blocks : List Block) : CompactState t fringe :=
  blocks.foldl (fun s block => s.advanceBlock block.value block.length) state

theorem CompactState.advance_append (state : CompactState t fringe) (left right : List Block) :
    state.advance (left++right) = (state.advance left).advance right :=
  List.foldl_append

theorem CompactState.advance_fits {state : CompactState t fringe} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row edge) (blocks : List Block) (covers : Covers row edge blocks) :
    (state.advance blocks).Fits row (edge+span blocks) := by
  induction blocks generalizing state edge with
  | nil => simpa only [CompactState.advance,List.foldl_nil,span,List.map_nil,List.sum_nil,Int.natCast_zero,
      Int.add_zero] using fits
  | cons block rest ih =>
    have done := ih (CompactState.advanceBlock_fits fits block.value block.length covers.1) covers.2
    simpa only [CompactState.advance,List.foldl_cons,span,List.map_cons,List.sum_cons,Int.natCast_add,
      Int.add_assoc] using done

def CompactState.advanceStream (future : Int → Bool) (state : CompactState t fringe) : Nat → CompactState t fringe
  | 0 => state
  | n+1 => (state.advanceStream future n).push (future n)

theorem CompactState.advanceStream_from_fits (past future : Int → Bool) {state : CompactState t fringe}
    (fits : state.Fits past 0) (n : Nat) :
    (state.advanceStream future n).Fits (FrontPair.join past future) (n : Int) := by
  induction n with
  | zero =>
    exact State.compact_fits (State.congrPast (b := FrontPair.join past future)
      (restore_fits fits) (fun z before => (if_pos before).symm)) state.bounded
  | succ n ih =>
    have pushed := CompactState.push_fits ih
    simpa only [CompactState.advanceStream,FrontPair.join,if_neg (show ¬ (n : Int) < 0 by omega),Int.natCast_succ] using pushed

theorem CompactState.advanceStream_fits (past future : Int → Bool) (t fringe n : Nat)
    (bounded : fringe ≤ 2*t+1) :
    ((ofSignal past t fringe 0 bounded).advanceStream future n).Fits (FrontPair.join past future) (n : Int) :=
  advanceStream_from_fits past future (ofSignal_fits past t fringe 0 bounded) n

theorem Readout.Exact.stream (correct : reader.Exact obs) (t : Nat) (past future : Int → Bool) (offset : Nat) :
    (advanceStream future (State.ofSignal past t 0) (offset+1)).observeWith reader =
      obs t ((offset : Int)-t) (FrontPair.join past future) := by
  exact State.observeWith_exact correct (by simpa only [Int.natCast_succ] using advanceStream_fits past future t (offset+1))

/-- The finite code works for arbitrary supplied continuations in the same
past/future protocol as the lower bound. -/
theorem scheme (rule : Rule) (supported : rule = life ∨ rule = highLife) (t : Nat) :
    ∃ (encode : (Int → Bool) → State t) (decode : State t → (Int → Bool) → Nat → Bool × Bool),
      FrontPair.Correct rule t encode decode := by
  refine ⟨fun past => State.ofSignal past t 0,fun state future offset =>
    (advanceStream future state (offset+1)).observe,?_⟩
  intro past future offset
  exact (pairReadout_exact rule supported).stream t past future offset

private def advanceEarly (future : Int → Bool) (initial : FrontContinuation.State cap) :
    Nat → FrontContinuation.State cap
  | 0 => initial
  | n+1 => (FrontContinuation.machine cap).next (advanceEarly future initial n) (FrontContinuation.label (future n))

private theorem advanceEarly_fits (past future : Int → Bool) (cap n : Nat) :
    FrontContinuation.Fits (FrontPair.join past future) (n : Int) (advanceEarly future (pastLength past cap) n) := by
  induction n with
  | zero =>
    intro width inside
    have valid := pastLength_fits past cap width inside
    constructor
    · intro length z lo hi
      rw [FrontPair.join,if_pos (by omega)]
      exact valid.mp length z lo hi
    · intro all
      apply valid.mpr
      intro z lo hi
      have same := all z lo hi
      rwa [FrontPair.join,if_pos (by omega)] at same
  | succ n ih =>
    have advance := FrontContinuation.next_fits ih
    change FrontContinuation.Fits _ ((n : Int)+1) ((FrontContinuation.machine cap).next
      (advanceEarly future (pastLength past cap) n) (FrontContinuation.label (FrontPair.join past future n))) at advance
    simpa only [advanceEarly,FrontPair.join,if_neg (show ¬ (n : Int) < 0 by omega),Int.natCast_succ] using advance

/-- The matching finite-state upper bound for ages zero through three. -/
theorem early_scheme (rule : Rule) (supported : rule = life ∨ rule = highLife) (age : Fin 4) :
    ∃ (encode : (Int → Bool) → Fin (2*age.val+1))
      (decode : Fin (2*age.val+1) → (Int → Bool) → Nat → Bool × Bool),
      FrontPair.Correct rule age.val encode decode := by
  refine ⟨fun past => pastLength past (2*age.val),fun state future offset =>
    earlyRead age (advanceEarly future state offset) (future offset),?_⟩
  intro past future offset
  have ready := earlyRead_exact rule supported age (advanceEarly_fits past future (2*age.val) offset)
  simpa only [FrontPair.join,if_neg (show ¬ (offset : Int) < 0 by omega),Obs] using ready

end CVLab.FrontStream

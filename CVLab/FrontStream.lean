import CVLab.FrontPair
import CVLab.PeriodicThirdRuns

namespace CVLab.FrontStream

open PeriodicColumns

private def firstHole (live : Nat → Bool) : Nat → Nat
  | 0 => 0
  | bound+1 => if live 0 then 1+firstHole (fun i => live (i+1)) bound else 0

private theorem firstHole_spec (live : Nat → Bool) (bound : Nat) :
    let found := firstHole live bound
    found ≤ bound ∧ (∀ i < found, live i = true) ∧ (found < bound → live found = false) := by
  induction bound generalizing live with
  | zero => simp [firstHole]
  | succ bound ih =>
    simp only [firstHole]
    split
    · rename_i initial
      obtain ⟨endBound,allLive,stop⟩ := ih (fun i => live (i+1))
      refine ⟨by omega,?_ ,?_⟩
      · intro i inside
        cases i with
        | zero => exact initial
        | succ i => exact allLive i (by omega)
      · intro before
        simpa only [Nat.add_comm] using stop (by omega)
    · rename_i initial
      simp only [Nat.zero_le,Nat.not_lt_zero,false_implies,true_and]
      exact ⟨fun _ => trivial,fun _ => Bool.eq_false_iff.mpr initial⟩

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

abbrev Fringe := Vector Bool 6

private def Fringe.at (bits : Fringe) (i : Nat) : Bool :=
  if h : i < 6 then bits[i] else false

private theorem Fringe.at_of_lt (bits : Fringe) (i : Nat) (inside : i < 6) :
    bits.at i = bits[i] := by simp only [Fringe.at,dif_pos inside]

private def Fringe.push (bits : Fringe) (value : Bool) : Fringe :=
  Vector.ofFn fun i => if i.val = 0 then value else bits.at (i.val-1)

private def Fringe.Fits (bits : Fringe) (row : Int → Bool) (edge : Int) : Prop :=
  ∀ i < 6, bits.at i = row (edge-1-(i : Int))

private theorem Fringe.push_fits {bits : Fringe} {row : Int → Bool} {edge : Int}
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
structure History (cap : Nat) where
  run : FrontContinuation.State cap
  recent : Fringe
  boundary : Fringe

def History.Fits (state : History cap) (row : Int → Bool) (edge : Int) : Prop :=
  FrontContinuation.Fits row edge state.run ∧
    state.recent.Fits row edge ∧
    (state.run.val < cap → state.boundary.Fits row (edge-(state.run.val : Int)))

def History.push (state : History cap) (value : Bool) : History cap :=
  let recent := state.recent.push value
  let run := (FrontContinuation.machine cap).next state.run (FrontContinuation.label value)
  ⟨run,recent,if value then state.boundary else recent⟩

theorem History.push_fits {state : History cap} {row : Int → Bool} {edge : Int}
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

private def History.peek (state : History cap) (i : Nat) : Bool :=
  if i < state.run.val then true else state.boundary.at (i-state.run.val)

private theorem History.peek_exact {state : History cap} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row edge) (i : Nat) (inside : i < cap) (near : i < state.run.val+6) :
    state.peek i = row (edge-1-(i : Int)) := by
  unfold History.peek
  by_cases live : i < state.run.val
  · rw [if_pos live]
    exact (((fits.1 (i+1) (by omega)).mp (by omega)) _ (by omega) (by omega)).symm
  · rw [if_neg live,fits.2.2 (by omega) (i-state.run.val) (by omega)]
    congr 1
    omega

/-- Six more cells defer observation until the last right-fringe bit arrives. -/
structure State (t : Nat) where
  past : History (2*t+1)
  delay : Fringe

def State.Fits (state : State t) (row : Int → Bool) (edge : Int) : Prop :=
  state.past.Fits row (edge-6) ∧ state.delay.Fits row edge

def State.push (state : State t) (value : Bool) : State t :=
  ⟨state.past.push (state.delay.at 5),state.delay.push value⟩

theorem State.push_fits {state : State t} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row edge) : (state.push (row edge)).Fits row (edge+1) := by
  have next := History.push_fits fits.1
  have pop := fits.2 5 (by omega)
  change state.delay.at 5 = row (edge-1-5) at pop
  refine ⟨?_,Fringe.push_fits fits.2⟩
  change (state.past.push (state.delay.at 5)).Fits row (edge+1-6)
  rw [pop,show edge-1-5 = edge-6 by omega,show edge+1-6 = edge-6+1 by omega]
  exact next

private def State.window (state : State t) (i : Nat) : Bool :=
  if i < 6 then state.delay.at i else
    if t < 6 then state.past.recent.at (i-6) else state.past.peek (i-6)

private theorem State.window_exact {state : State t} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row (edge+1)) (ready : t < 6 ∨ 2*t-11 ≤ state.past.run.val)
    (i : Nat) (inside : i ≤ 2*t) : state.window i = row (edge-(i : Int)) := by
  unfold State.window
  by_cases delayed : i < 6
  · rw [if_pos delayed,fits.2 i delayed]
    congr 1
    omega
  · rw [if_neg delayed]
    by_cases small : t < 6
    · rw [if_pos small,fits.1.2.1 (i-6) (by omega)]
      congr 1
      omega
    · rw [if_neg small]
      have long := ready.resolve_left small
      rw [History.peek_exact fits.1 (i-6) (by omega) (by omega)]
      congr 1
      omega

private def State.localRow (state : State t) (z : Int) : Bool := state.window (-z).toNat

private theorem State.localCore (state : State t) (large : 6 ≤ t) (ready : 2*t-11 ≤ state.past.run.val) :
    ∀ z, -(t : Int)-((t-6 : Nat) : Int) < z → z < -(t : Int)+((t-6 : Nat) : Int) →
      state.localRow z = true := by
  intro z lo hi
  have old : ¬ (-z).toNat < 6 := by omega
  have live : (-z).toNat-6 < state.past.run.val := by omega
  simp only [State.localRow,State.window,if_neg old,if_neg (Nat.not_lt_of_ge large),History.peek,if_pos live]

def State.observeWith (state : State t) (reader : Readout α) : α :=
  if small : t < 6 then
    readCore reader state.localRow t (-(t : Int)) 0 (by omega) (fun _ lo hi => False.elim (by omega))
  else if ready : 2*t-11 ≤ state.past.run.val then
    readCore reader state.localRow t (-(t : Int)) (t-6) (by omega) (state.localCore (by omega) ready)
  else reader.blank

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

theorem State.observeWith_exact (exactRead : reader.Exact obs)
    {state : State t} {row : Int → Bool} {edge : Int} (fits : state.Fits row (edge+1)) :
    state.observeWith reader = obs t (edge-t) row := by
  have outcome (ready : t < 6 ∨ 2*t-11 ≤ state.past.run.val) :
      obs t (-(t : Int)) state.localRow = obs t (edge-t) row := by
    rw [← exactRead.translate t row edge]
    apply exactRead.agrees
    intro z lo hi
    have valid : (-z).toNat ≤ 2*t := by omega
    rw [State.localRow,state.window_exact fits ready _ valid]
    congr 1
    omega
  unfold State.observeWith
  split
  · rename_i small
    exact (readCore_exact exactRead ..).trans (outcome (.inl small))
  · rename_i large
    split
    · rename_i ready
      exact (readCore_exact exactRead ..).trans (outcome (.inr ready))
    · rename_i short
      have missing : ¬ ∀ z, edge+1-6-((2*t-11 : Nat) : Int) ≤ z → z < edge+1-6 → row z = true :=
        fun live => short ((fits.1.1 (2*t-11) (by omega)).mpr live)
      have dead : ∃ z, edge-2*(t : Int)+6 ≤ z ∧ z ≤ edge-6 ∧ row z = false := by
        apply Classical.byContradiction
        intro noHole
        apply missing
        intro z lo hi
        cases off : row z
        · exact False.elim (noHole ⟨z,by omega,by omega,off⟩)
        · rfl
      obtain ⟨z,lo,hi,off⟩ := dead
      exact (exactRead.coreHole t (edge-t) row z (by omega) (by omega) off).symm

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

private def Fringe.load (row : Int → Bool) (edge : Int) : Fringe :=
  Vector.ofFn fun i => row (edge-1-(i.val : Int))

private theorem Fringe.load_fits (row : Int → Bool) (edge : Int) : (Fringe.load row edge).Fits row edge := by
  intro i room
  simp only [Fringe.at_of_lt _ _ room,Fringe.load,Vector.getElem_ofFn]

/-- Initialize an arbitrary cut using a previously indexed periodic seed.
The initial capped length comes from a nearest-hole search. -/
def State.ofSparse (row : SparseRow p) (t : Nat) (edge : Int) : State t :=
  let values := fun z => row.alive (residue p z)
  let processed := edge-6
  let past := (FrontContinuation.sparseBlock row processed (2*t+1)).past
  ⟨⟨past,Fringe.load values processed,Fringe.load values (processed-(past.val : Int))⟩,Fringe.load values edge⟩

theorem State.ofSparse_fits (row : SparseRow p) (t : Nat) (edge : Int) :
    (State.ofSparse row t edge).Fits (fun z => row.alive (residue p z)) edge := by
  simp only [State.ofSparse,State.Fits,History.Fits]
  exact ⟨⟨(FrontContinuation.sparseBlock row (edge-6) (2*t+1)).exactPast,Fringe.load_fits _ _,
    fun _ => Fringe.load_fits _ _⟩,Fringe.load_fits _ _⟩

/-- After the two six-bit registers fill, a repeated live block only
increments the capped length. A repeated dead block clears the state. -/
def State.advanceBlock (state : State t) (value : Bool) (length : Nat) : State t :=
  if length ≤ 12 then iterate (fun s => s.push value) length state
  else
    let warm := iterate (fun s => s.push value) 12 state
    let bits := Vector.replicate 6 value
    if value then ⟨⟨FrontContinuation.jumpLive warm.past.run (length-12),bits,warm.past.boundary⟩,bits⟩
    else ⟨⟨0,bits,bits⟩,bits⟩

private theorem repeat_fits {state : State t} {row : Int → Bool} {edge : Int}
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

theorem State.advanceBlock_fits {state : State t} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row edge) (value : Bool) (length : Nat)
    (constant : ∀ z, edge ≤ z → z < edge+(length : Int) → row z = value) :
    (state.advanceBlock value length).Fits row (edge+length) := by
  unfold State.advanceBlock
  split
  · exact repeat_fits fits value length constant
  · rename_i long
    have warmed := repeat_fits fits value 12 (fun z lo hi => constant z lo (by omega))
    dsimp only
    generalize iterate (fun s => s.push value) 12 state = warm at warmed ⊢
    have buffer (atEdge : Int) (contained : edge+6 ≤ atEdge ∧ atEdge ≤ edge+length) :
        Fringe.Fits (Vector.replicate 6 value) row atEdge := by
      intro i within
      rw [Fringe.at_of_lt _ _ within,Vector.getElem_replicate]
      exact (constant _ (by omega) (by omega)).symm
    cases value with
    | false =>
      simp only [Bool.false_eq_true,if_false]
      have closed : FrontContinuation.Fits row (edge+length-6) (0 : FrontContinuation.State (2*t+1)) := by
        have stops : row (edge+length-6-(0 : Nat)-1) = false := constant _ (by omega) (by omega)
        have zero := FrontContinuation.fits_at_dead (cap := 2*t+1) row (edge+length-6) 0 stops (fun z a b => by omega)
        simpa only [FrontContinuation.jumpLive,Fin.val_zero,Nat.add_zero,Nat.min_zero] using zero
      have buffers := buffer (edge+length-6) ⟨by omega,by omega⟩
      exact ⟨⟨closed,buffers,fun _ => by simpa only [Fin.val_zero,Int.natCast_zero,Int.sub_zero] using buffers⟩,
        buffer _ ⟨by omega,by omega⟩⟩
    | true =>
      change (⟨⟨FrontContinuation.jumpLive warm.past.run (length-12),Vector.replicate 6 true,warm.past.boundary⟩,
        Vector.replicate 6 true⟩ : State t).Fits row (edge+length)
      have cursor : edge+12-6+((length-12 : Nat) : Int) = edge+length-6 := by omega
      have past : FrontContinuation.Fits row (edge+12-6) warm.past.run := warmed.1.1
      have correct := FrontContinuation.jumpLive_fits past (length-12)
        (fun z lo hi => constant z (by omega) (by omega))
      rw [cursor] at correct
      refine ⟨⟨correct,buffer _ ⟨by omega,by omega⟩,?_⟩,buffer _ ⟨by omega,by omega⟩⟩
      intro under
      change min (2*t+1) (warm.past.run.val+(length-12)) < 2*t+1 at under
      have exactSum : warm.past.run.val+(length-12) ≤ 2*t+1 := by omega
      change warm.past.boundary.Fits row ((edge+length-6)-((min (2*t+1) (warm.past.run.val+(length-12)) : Nat) : Int))
      rw [Nat.min_eq_right exactSum,
        show edge+length-6-((warm.past.run.val+(length-12) : Nat) : Int) =
          edge+12-6-(warm.past.run.val : Int) by omega]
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

def State.advance (state : State t) (blocks : List Block) : State t :=
  blocks.foldl (fun s block => s.advanceBlock block.value block.length) state

theorem State.advance_append (state : State t) (left right : List Block) :
    state.advance (left++right) = (state.advance left).advance right :=
  List.foldl_append

theorem State.advance_fits {state : State t} {row : Int → Bool} {edge : Int}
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

/-- Construct the code from an unindexed past by reading only the capped
suffix and the three fringes. The sparse initializer avoids the suffix scan. -/
def State.ofSignal (row : Int → Bool) (t : Nat) (edge : Int) : State t :=
  let atCut := edge-6
  let past := pastLength (fun z => row (atCut+z)) (2*t+1)
  ⟨⟨past,Fringe.load row atCut,Fringe.load row (atCut-(past.val : Int))⟩,Fringe.load row edge⟩

theorem State.ofSignal_fits (row : Int → Bool) (t : Nat) (edge : Int) :
    (State.ofSignal row t edge).Fits row edge := by
  simp only [State.ofSignal,State.Fits,History.Fits]
  refine ⟨⟨?_,Fringe.load_fits _ _,fun _ => Fringe.load_fits _ _⟩,Fringe.load_fits _ _⟩
  intro width bound
  have known := pastLength_fits (fun z => row (edge-6+z)) (2*t+1) width bound
  constructor
  · intro before z lo hi
    have read := known.mp before (z-(edge-6)) (by omega) (by omega)
    change row (edge-6+(z-(edge-6))) = true at read
    rwa [show edge-6+(z-(edge-6)) = z by omega] at read
  · intro live
    exact known.mpr fun z lo hi => live (edge-6+z) (by omega) (by omega)

private theorem State.congrPast {state : State t} {a b : Int → Bool} {edge : Int}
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
def advanceStream (future : Int → Bool) (state : State t) : Nat → State t
  | 0 => state
  | n+1 => (advanceStream future state n).push (future n)

theorem advanceStream_fits (past future : Int → Bool) (t n : Nat) :
    (advanceStream future (State.ofSignal past t 0) n).Fits (FrontPair.join past future) (n : Int) := by
  induction n with
  | zero =>
    exact State.congrPast (State.ofSignal_fits past t 0) (fun z before => (if_pos before).symm)
  | succ n ih =>
    have pushed := State.push_fits ih
    simpa only [advanceStream,FrontPair.join,if_neg (show ¬ (n : Int) < 0 by omega),Int.natCast_succ] using pushed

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

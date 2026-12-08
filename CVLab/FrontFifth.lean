import CVLab.FrontQuad
import CVLab.PeriodicFifthTerminal

namespace CVLab.FrontFifth

open PeriodicColumns

abbrev Response := FrontQuad.Response × Bool

def Obs (high : Bool) (t : Nat) (x : Int) (row : Int → Bool) : Response :=
  (FrontQuad.Obs (planarRule high) t x row,evolve (planarRule high) t (rowSeed 0 row) (x,-(t : Int)+4))

def blank : Response := ((((false,false),false),false),false)

def readColumn (column : FifthColumn) : Response :=
  ((((column.front,column.second),column.third),column.fourth),column.fifth)

theorem readColumn_exact (high : Bool) (row : Int → Bool) (t : Nat) (x : Int) :
    readColumn (fifthCone (planarRule high) row t x) = Obs high t x row := by
  simp only [readColumn,fifthCone_exact,FifthRows.column,fifth_prefix,fourth_prefix,innerReplay_pair,
    Obs,FrontQuad.Obs,FrontTriple.Obs,FrontStream.Obs]
  have rule := ruleChoice high
  rw [moving_front_seed _ rule row 0 t x,moving_trail_seed _ rule row 0 t x,
    innerReplay_exact _ rule row 0 t x,fourth_exact _ rule row 0 t x,fifth_exact _ rule row 0 t x,Int.zero_sub]

theorem agrees (high : Bool) (t : Nat) (x : Int) (a b : Int → Bool)
    (same : ∀ z, x-(t : Int) ≤ z → z ≤ x+t → a z = b z) : Obs high t x a = Obs high t x b := by
  rw [← readColumn_exact,← readColumn_exact]
  exact congrArg readColumn (fifthCone_congr _ a b t x x (fun d lo hi => same (x+d) (by omega) (by omega)))

theorem translate (high : Bool) (t : Nat) (row : Int → Bool) (edge : Int) :
    Obs high t (-(t : Int)) (fun z => row (edge+z)) = Obs high t (edge-t) row :=
  Prod.ext ((FrontQuad.reader_exact _ (ruleChoice high)).translate t row edge)
    (FrontStream.planar_translate (planarRule high) t row edge _)

theorem atDead (high : Bool) (t : Nat) (x : Int) (row : Int → Bool)
    (hole : row x = false) (quiet : t ≠ 5) : Obs high t x row = blank := by
  apply Prod.ext ((FrontQuad.reader_exact _ (ruleChoice high)).atDead t x row hole)
  change evolve (planarRule high) t (rowSeed 0 row) (x,-(t : Int)+4) = false
  rw [← Int.zero_sub (t : Int),← fifth_exact _ (ruleChoice high),fifth_hole_trace high row x hole t,if_neg quiet]

private theorem core_of_run (high : Bool) (t : Nat) (x : Int) {row : Int → Bool}
    (run : FrontPair.Run row) (inside : run.lo ≤ x ∧ x ≤ run.hi) :
    let width := (run.hi-run.lo+1).toNat
    let i : Fin width := ⟨(x-run.lo).toNat,by omega⟩
    (fifthReplay (planarRule high) row t).2 x =
      if fifthPortsSettled width ≤ t then readFifthIsolated high run.lo run.hi t x
      else (FifthRunProgram.ofSeed row run.lo width).read high t i := by
  dsimp only
  let width := (run.hi-run.lo+1).toNat
  let i : Fin width := ⟨(x-run.lo).toNat,by omega⟩
  have endEq : run.lo+(width : Int)-1 = run.hi := by dsimp [width]; omega
  have coord : run.lo+(i.val : Int) = x := by dsimp [i]; omega
  have live (z : Int) (lo : run.lo ≤ z) (hi : z < run.lo+width) : row z = true :=
    run.live z lo (by omega)
  have right : row (run.lo+width) = false := by rw [show run.lo+(width : Int) = run.hi+1 by omega]; exact run.after
  change _ = if fifthPortsSettled width ≤ t then _ else (FifthRunProgram.ofSeed row run.lo width).read high t i
  split
  · rename_i settled
    have isolate := fifthRun_late_isolate row high run.lo width t i live run.before right settled
    rw [endEq,coord] at isolate
    exact isolate.trans (readFifthIsolated_exact high run.lo run.hi t x (by omega)).symm
  · have exactAt := FifthRunProgram.read_exact row high run.lo width t i live run.before right
    rw [coord] at exactAt
    exact exactAt.symm

/-- Once the endpoint pulses have settled, an entire live run can be
    read without information about its neighboring runs. -/
theorem inRunLate (high : Bool) (t : Nat) (x : Int) {row : Int → Bool}
    (run : FrontPair.Run row) (inside : run.lo ≤ x ∧ x ≤ run.hi) (late : 12 ≤ t) :
    Obs high t x row = (FrontQuad.readRun run.lo run.hi t x,readFifthIsolated high run.lo run.hi t x) := by
  apply Prod.ext ((FrontQuad.reader_exact _ (ruleChoice high)).inRun t x run inside)
  change evolve (planarRule high) t (rowSeed 0 row) (x,-(t : Int)+4) = _
  rw [← Int.zero_sub (t : Int),← fifth_exact _ (ruleChoice high),core_of_run high t x run inside]
  have settled (w : Nat) : fifthPortsSettled w ≤ t := by
    unfold fifthPortsSettled
    repeat' first | omega | split
  exact if_pos (settled _)

private theorem run_support (high : Bool) (t : Nat) (x : Int) {row : Int → Bool}
    (run : FrontPair.Run row) (inside : run.lo ≤ x ∧ x ≤ run.hi)
    (lit : (Obs high t x row).2 = true) : run.lo+(t : Int)-8 ≤ x ∧ x ≤ run.hi-t+8 := by
  by_cases old : t < 9
  · omega
  change evolve (planarRule high) t (rowSeed 0 row) (x,-(t : Int)+4) = true at lit
  rw [← Int.zero_sub (t : Int),← fifth_exact _ (ruleChoice high),core_of_run high t x run inside] at lit
  split at lit
  · exact readFifthIsolated_support high run.lo run.hi t x (by omega) lit
  · rename_i unsettled
    have b := FifthRunProgram.unsettled_support _ high t _ (by omega) (Nat.lt_of_not_ge unsettled) lit
    change t ≤ (x-run.lo).toNat+8 ∧ t+(x-run.lo).toNat+1 ≤ (run.hi-run.lo+1).toNat+8 at b
    omega

/-- A seed hole in the central interval rules out all five live reads. -/
theorem dark_if_hole (high : Bool) (t : Nat) (x z : Int) (row : Int → Bool)
    (left : x-(t : Int)+8 ≤ z) (right : z ≤ x+t-8) (hole : row z = false) :
    Obs high t x row = blank := by
  let clipped := FrontStream.clipped row t x
  have clip := agrees high t x clipped row
    (fun y lo hi => by simp [clipped,FrontStream.clipped,lo,hi])
  rw [← clip]
  cases FrontStream.locate row t x 0 (by omega) (fun _ lo hi => False.elim (by omega)) with
  | dead empty => exact atDead high t x clipped empty (by omega)
  | live run inside =>
    refine Prod.ext ?_ ?_
    · have first : FrontQuad.Obs (planarRule high) t x clipped = FrontQuad.Obs (planarRule high) t x row :=
        congrArg Prod.fst clip
      exact first.trans (FrontQuad.dark_if_hole _ (ruleChoice high) row t x z (by omega) (by omega) hole)
    · change (Obs high t x clipped).2 = false
      apply Bool.eq_false_iff.mpr
      intro lit
      obtain ⟨lo,hi⟩ := run_support high t x run inside lit
      have h := run.live z (by omega) (by omega)
      simp [clipped,FrontStream.clipped,show x-(t : Int) ≤ z by omega,show z ≤ x+t by omega,hole] at h

/-- Given a certified live central interval, query all five moving lines.
At late ages a single endpoint search reads at most nine columns per side. -/
def readOnCore (high : Bool) (t : Nat) (x : Int) (row : Int → Bool)
    (core : ∀ z, x-(t : Int)+8 ≤ z → z ≤ x+t-8 → row z = true) : Response :=
  if late : 12 ≤ t then
    match FrontStream.locate row t x (t-8) (by omega) (fun z lo hi => core z (by omega) (by omega)) with
    | .dead _ => blank
    | .live run _ => (FrontQuad.readRun run.lo run.hi t x,readFifthIsolated high run.lo run.hi t x)
  else readColumn (fifthCone (planarRule high) row t x)

theorem readOnCore_exact (high : Bool) (t : Nat) (x : Int) (row : Int → Bool)
    (core : ∀ z, x-(t : Int)+8 ≤ z → z ≤ x+t-8 → row z = true) :
    readOnCore high t x row core = Obs high t x row := by
  unfold readOnCore
  split
  · rename_i late
    have clip := agrees high t x (FrontStream.clipped row t x) row
      (fun z lo hi => by simp [FrontStream.clipped,lo,hi])
    rw [← clip]
    split
    · rename_i empty _
      exact (atDead high t x _ empty (by omega)).symm
    · rename_i run inside _
      exact (inRunLate high t x run inside late).symm
  · exact readColumn_exact high row t x

/-- A certified query either knows the core is live or carries the
position of one hole in it. The certificate is tied to the same input
row, age and column as the observation. -/
inductive Core (row : Int → Bool) (t : Nat) (x : Int)
  | live (all : ∀ z, x-(t : Int)+8 ≤ z → z ≤ x+t-8 → row z = true)
  | hole (z : Int) (left : x-(t : Int)+8 ≤ z) (right : z ≤ x+t-8) (dark : row z = false)

@[noinline, nospecialize]
def Core.read (high : Bool) {row : Int → Bool} {t : Nat} {x : Int} : Core row t x → Response
  | .live all => readOnCore high t x row all
  | .hole .. => blank

theorem Core.read_exact (high : Bool) {row : Int → Bool} {t : Nat} {x : Int} (certificate : Core row t x) :
    certificate.read high = Obs high t x row := by
  cases certificate with
  | live all => exact readOnCore_exact high t x row all
  | hole z left right dark => exact (dark_if_hole high t x z row left right dark).symm

/-- A hole flanked by runs of length three and five carries a pulse at
age five, even though the first four lines are dark at the same column. -/
theorem seed_hole_pulse (high : Bool) :
    let row := fun z => liveInterval (-3) (-1) z || liveInterval 1 5 z
    row 0 = false ∧ Obs high 5 0 row = ((((false,false),false),false),true) := by
  let row := fun z => liveInterval (-3) (-1) z || liveInterval 1 5 z
  have hole : row 0 = false := rfl
  refine ⟨hole,Prod.ext ((FrontQuad.reader_exact _ (ruleChoice high)).atDead 5 0 row hole) ?_⟩
  have pulse := fifth_exact (planarRule high) (ruleChoice high) row 0 5 0
  rw [fifth_hole_trace high row 0 hole 5] at pulse
  exact pulse.symm

private def longPast : Int → Bool := liveInterval (-14) (-8)
private def shortPast : Int → Bool := liveInterval (-12) (-8)
private def emptyFuture : Int → Bool := fun _ => false

private theorem short_long_collision :
    FrontStream.State.ofSignal shortPast 11 0 = FrontStream.State.ofSignal longPast 11 0 := rfl

private theorem firstAnswer (high : Bool) :
    (Obs high 11 (-11) (FrontPair.join shortPast emptyFuture)).2 = false ∧
      (Obs high 11 (-11) (FrontPair.join longPast emptyFuture)).2 = true := by
  simp only [← readColumn_exact,readColumn]
  cases high <;> decide +kernel

/-- The exact six-column state from the four-line reader cannot decode
the fifth line, even with the same future available to the decoder. -/
theorem sixState_impossible (high : Bool) :
    ¬ ∃ decode : FrontStream.State 11 → (Int → Bool) → Nat → Response,
      ∀ past future offset, decode (FrontStream.State.ofSignal past 11 0) future offset =
        Obs high 11 ((offset : Int)-11) (FrontPair.join past future) := by
  rintro ⟨decode,correct⟩
  have same := congrArg Prod.snd
    ((correct shortPast emptyFuture 0).symm.trans
      ((congrArg (fun state => decode state emptyFuture 0) short_long_collision).trans
        (correct longPast emptyFuture 0)))
  exact Bool.false_ne_true ((firstAnswer high).1.symm.trans (same.trans (firstAnswer high).2))

/-- Seven fringe columns would discard a live fifth-line answer at age eleven. -/
theorem margin_seven_fails (high : Bool) :
    (FrontPair.join longPast emptyFuture) ((-11 : Int)-11+7) = false ∧
    (Obs high 11 (-11) (FrontPair.join longPast emptyFuture)).2 = true :=
  ⟨rfl,(firstAnswer high).2⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem terminal_39_bits :
    readFifthIsolated false (-19) 19 27 0 = true ∧ readFifthIsolated true (-19) 19 27 0 = false := by
  decide +kernel

/-- The seventh-column cutoff misses a live Life answer at unbounded
    ages. The same isolated runs separate Life from HighLife. -/
theorem margin_seven_fails_long (k : Nat) :
    let age := 4*k+27
    let half := 4*(k : Int)+19
    let seed := liveInterval (-half) half
    seed (-(age : Int)+7) = false ∧ (Obs false age 0 seed).2 = true ∧ (Obs true age 0 seed).2 = false := by
  let age := 4*k+27
  let half := 4*(k : Int)+19
  let seed := liveInterval (-half) half
  have read (high : Bool) : (Obs high age 0 seed).2 = readFifthIsolated high (-19) 19 27 0 := by
    have trimmed := fifthReplay_trim high (-half) half (k+2) age
      (by dsimp [half]; omega) (by dsimp [age]; omega)
    dsimp only at trimmed
    have skipped : 4*(k+2-min 2 (k+2)) = 4*k := by omega
    rw [skipped,show -half+((4*k : Nat) : Int) = -19 by dsimp [half]; omega,
      show half-((4*k : Nat) : Int) = 19 by dsimp [half]; omega,
      show age-4*k = 27 by dsimp [age]; omega] at trimmed
    have physical := fifth_exact (planarRule high) (ruleChoice high) seed 0 age 0
    rw [Int.zero_sub] at physical
    exact physical.symm.trans ((congrArg (fun band : FifthRows => band.2 0) trimmed).trans
      (readFifthIsolated_exact high (-19) 19 27 0 (by decide)).symm)
  have dark : seed (-(age : Int)+7) = false := by
    apply decide_eq_false
    change ¬ (-half ≤ -(age : Int)+7 ∧ -(age : Int)+7 ≤ half)
    dsimp [age,half]
    omega
  exact ⟨dark,(read false).trans terminal_39_bits.1,(read true).trans terminal_39_bits.2⟩

/-- Very small ages need no bits beyond their entire backward window. -/
def fringeWidth (t : Nat) : Nat := min 8 (2*t+1)

abbrev Stream (t : Nat) := FrontStream.CompactState t (fringeWidth t)

private theorem fringe_bounded (t : Nat) : fringeWidth t ≤ 2*t+1 := Nat.min_le_right ..

def Stream.ofSignal (row : Int → Bool) (t : Nat) (edge : Int) : Stream t :=
  FrontStream.CompactState.ofSignal row t (fringeWidth t) edge (fringe_bounded t)

def Stream.ofSparse (row : SparseRow p) (t : Nat) (edge : Int) : Stream t :=
  FrontStream.CompactState.ofSparse row t (fringeWidth t) edge (fringe_bounded t)

theorem Stream.ofSignal_fits (row : Int → Bool) (t : Nat) (edge : Int) :
    (ofSignal row t edge).Fits row edge :=
  FrontStream.CompactState.ofSignal_fits row t (fringeWidth t) edge _

theorem Stream.ofSparse_fits (row : SparseRow p) (t : Nat) (edge : Int) :
    (ofSparse row t edge).Fits (fun z => row.alive (residue p z)) edge :=
  FrontStream.CompactState.ofSparse_fits row t (fringeWidth t) edge _

private theorem streamCore {row : Int → Bool} {t : Nat}
    (known : FrontStream.LiveCore row t (fringeWidth t) (-(t : Int))) :
    FrontStream.LiveCore row t 8 (-(t : Int)) := by
  have bound : fringeWidth t ≤ 8 := Nat.min_le_left ..
  intro z lo hi
  exact known z (by omega) (by omega)

def Stream.observe (state : Stream t) (high : Bool) : Response :=
  state.restore.readWindow blank fun row core => readOnCore high t (-(t : Int)) row (streamCore core)

theorem Stream.observe_exact (high : Bool) {state : Stream t} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row (edge+1)) : state.observe high = Obs high t (edge-t) row := by
  unfold Stream.observe
  apply FrontStream.State.readWindow_exact (obs := Obs high) (FrontStream.CompactState.restore_fits fits)
  · intro localRow core
    exact readOnCore_exact high t (-(t : Int)) localRow (streamCore core)
  · exact translate high t row edge
  · exact agrees high t (-(t : Int))
  · intro z lo hi dark
    by_cases bound : 8 ≤ 2*t+1
    · have eq : fringeWidth t = 8 := Nat.min_eq_left bound
      rw [eq] at lo hi
      exact dark_if_hole high t (edge-t) z row (by omega) (by omega) dark
    · have eq : fringeWidth t = 2*t+1 := Nat.min_eq_right (by omega)
      rw [eq] at lo hi
      omega

theorem Stream.advance_read (high : Bool) {state : Stream t} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row edge) (blocks : List FrontStream.Block) (covers : FrontStream.Covers row edge blocks) :
    Stream.observe (state.advance blocks) high = Obs high t (edge+(FrontStream.span blocks : Int)-1-t) row := by
  have advanced := FrontStream.CompactState.advance_fits fits blocks covers
  rw [show edge+(FrontStream.span blocks : Int) = (edge+(FrontStream.span blocks : Int)-1)+1 by omega] at advanced
  exact Stream.observe_exact high advanced

/-- A block rewrite may change how the prefix is partitioned. Subsequent
reads still agree when both representations cover the same input. -/
theorem Stream.rewrite_blocks (high : Bool) {state : Stream t} {row : Int → Bool} {edge : Int}
    (fits : state.Fits row edge) (a b suffix : List FrontStream.Block)
    (sameLength : FrontStream.span a = FrontStream.span b)
    (coversA : FrontStream.Covers row edge a) (coversB : FrontStream.Covers row edge b)
    (coversSuffix : FrontStream.Covers row (edge+FrontStream.span a) suffix) :
    Stream.observe ((state.advance a).advance suffix) high =
      Stream.observe ((state.advance b).advance suffix) high := by
  have fittedA := FrontStream.CompactState.advance_fits fits a coversA
  have fittedB := FrontStream.CompactState.advance_fits fits b coversB
  rw [← sameLength] at fittedB
  exact (Stream.advance_read high fittedA suffix coversSuffix).trans
    (Stream.advance_read high fittedB suffix coversSuffix).symm

def Correct (high : Bool) (t : Nat) (encode : (Int → Bool) → Code)
    (decode : Code → (Int → Bool) → Nat → Response) : Prop :=
  ∀ past future offset, decode (encode past) future offset =
    Obs high t ((offset : Int)-t) (FrontPair.join past future)

theorem Stream.decode_correct (high : Bool) (t : Nat) :
    Correct high t (fun past => ofSignal past t 0) (fun state future offset =>
      Stream.observe (state.advanceStream future (offset+1)) high) := by
  intro past future offset
  apply Stream.observe_exact
  simpa only [Int.natCast_succ] using
    FrontStream.CompactState.advanceStream_fits past future t (fringeWidth t) (offset+1) (fringe_bounded t)

theorem streaming_lower (high : Bool) (t : Nat)
    (encode : (Int → Bool) → Code) (decode : Code → (Int → Bool) → Nat → Response)
    (correct : Correct high t encode decode) :
    ∃ embed : Fin (2*t+1) → Code, ∀ a b, embed a = embed b → a = b :=
  FrontQuad.streaming_lower (planarRule high) (ruleChoice high) t encode (fun code future i => (decode code future i).1)
    (fun past future offset => congrArg Prod.fst (correct past future offset))

/-- The stored stream has a faithful code with one finite counter and sixteen register bits. -/
theorem Stream.storage_bound (t : Nat) :
    ∃ pack : Stream t → Fin (2*t+2) × BitVec (8+8), ∀ a b, pack a = pack b → a = b := by
  have le : fringeWidth t+fringeWidth t ≤ 8+8 := by
    have w : fringeWidth t ≤ 8 := Nat.min_le_left ..
    omega
  refine ⟨fun state => (state.pack.1,BitVec.setWidth' le state.pack.2),?_⟩
  intro a b same
  change (a.pack.1,BitVec.setWidth' le a.pack.2) = (b.pack.1,BitVec.setWidth' le b.pack.2) at same
  apply FrontStream.CompactState.pack_injective
  have counter : a.pack.1 = b.pack.1 := congrArg
    (fun code : Fin (2*t+2) × BitVec 16 => code.1) same
  refine Prod.ext counter ?_
  have bits : BitVec.setWidth' le a.pack.2 = BitVec.setWidth' le b.pack.2 := congrArg Prod.snd same
  apply BitVec.eq_of_getLsbD_eq
  intro i within
  have atBit := congrArg (fun w : BitVec (8+8) => w.getLsbD i) bits
  change (BitVec.setWidth' le a.pack.2).getLsbD i = (BitVec.setWidth' le b.pack.2).getLsbD i at atBit
  simpa only [BitVec.getLsbD_setWidth' le] using atBit

/-- There is an exact continuation scheme whose code exposes the storage bound. -/
theorem Stream.packed_scheme (high : Bool) (t : Nat) :
    ∃ (encode : (Int → Bool) → Fin (2*t+2) × BitVec (fringeWidth t+fringeWidth t))
      (decode : (Fin (2*t+2) × BitVec (fringeWidth t+fringeWidth t)) → (Int → Bool) → Nat → Response),
      Correct high t encode decode := by
  refine ⟨fun past => (ofSignal past t 0).pack,
    fun code future offset => Stream.observe
      ((FrontStream.CompactState.unpack code (fringe_bounded t)).advanceStream future (offset+1)) high,?_⟩
  intro past future offset
  dsimp only
  rw [FrontStream.CompactState.unpack_pack]
  exact Stream.decode_correct high t past future offset

private theorem ageTwo_reflect (high : Bool) (x : Int) (row : Int → Bool) :
    (Obs high 2 x row).2 = (Obs high 2 x row).1.1.1.1 :=
  rowSeed_evolve_reflect (planarRule high) 0 row 2 (x,2)

/-- The fifth output at age two is the reflection of the first. -/
def decodeAgeTwo (state : Fin 6) (future : Int → Bool) (offset : Nat) : Response :=
  let quad := FrontQuad.decodeAgeTwo state future offset
  (quad,quad.1.1.1)

theorem ageTwo_exact (high : Bool) :
    Correct high 2 FrontTriple.AgeTwo.encode decodeAgeTwo := by
  intro past future offset
  unfold decodeAgeTwo
  rw [FrontQuad.ageTwo_exact (planarRule high) (ruleChoice high) past future offset]
  exact Prod.ext rfl (ageTwo_reflect high _ _).symm

theorem ageTwo_minimal (high : Bool)
    (encode : (Int → Bool) → Code) (decode : Code → (Int → Bool) → Nat → Response)
    (correct : Correct high 2 encode decode) :
    ∃ embed : Fin 6 → Code, ∀ a b, embed a = embed b → a = b :=
  FrontQuad.ageTwo_minimal (planarRule high) (ruleChoice high) encode (fun code future i => (decode code future i).1)
    (fun past future offset => congrArg Prod.fst (correct past future offset))

end CVLab.FrontFifth

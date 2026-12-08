import CVLab.FrontQuad
import CVLab.PeriodicFifthTerminal

namespace CVLab.FrontFifth

open PeriodicColumns

abbrev Response := FrontQuad.Response × Bool

def Obs (high : Bool) (t : Nat) (x : Int) (row : Int → Bool) : Response :=
  (FrontQuad.Obs (planarRule high) t x row,evolve (planarRule high) t (rowSeed 0 row) (x,-(t : Int)+4))

def blank : Response := ((((false,false),false),false),false)

private def readColumn (column : FifthColumn) : Response :=
  ((((column.front,column.second),column.third),column.fourth),column.fifth)

private theorem readColumn_exact (high : Bool) (row : Int → Bool) (t : Nat) (x : Int) :
    readColumn (fifthCone (planarRule high) row t x) = Obs high t x row := by
  simp only [readColumn,fifthCone_exact,FifthRows.column,fifth_prefix,fourth_prefix,innerReplay_pair,
    Obs,FrontQuad.Obs,FrontTriple.Obs,FrontStream.Obs]
  have rule := ruleChoice high
  rw [moving_front_seed _ rule row 0 t x,moving_trail_seed _ rule row 0 t x,
    innerReplay_exact _ rule row 0 t x,fourth_exact _ rule row 0 t x,fifth_exact _ rule row 0 t x,Int.zero_sub]

private theorem agrees (high : Bool) (t : Nat) (x : Int) (a b : Int → Bool)
    (same : ∀ z, x-(t : Int) ≤ z → z ≤ x+t → a z = b z) : Obs high t x a = Obs high t x b := by
  rw [← readColumn_exact,← readColumn_exact]
  exact congrArg readColumn (fifthCone_congr _ a b t x x (fun d lo hi => same (x+d) (by omega) (by omega)))

private theorem atDead (high : Bool) (t : Nat) (x : Int) (row : Int → Bool)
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
      apply Prod.ext (((FrontQuad.reader_exact _ (ruleChoice high)).inRun t x run inside).symm)
      change readFifthIsolated high run.lo run.hi t x = evolve (planarRule high) t
        (rowSeed 0 (FrontStream.clipped row t x)) (x,-(t : Int)+4)
      rw [← Int.zero_sub (t : Int),← fifth_exact _ (ruleChoice high),core_of_run high t x run inside]
      have settled (w : Nat) : fifthPortsSettled w ≤ t := by
        unfold fifthPortsSettled
        repeat' first | omega | split
      exact (if_pos (settled _)).symm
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

end CVLab.FrontFifth

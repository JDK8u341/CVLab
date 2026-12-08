import CVLab.FrontTriple
import CVLab.PeriodicFourthRuns

namespace CVLab.FrontQuad

open PeriodicColumns
open FrontStream (Readout State)

abbrev Response := FrontTriple.Response × Bool

def Obs (rule : Rule) (t : Nat) (x : Int) (row : Int → Bool) : Response :=
  (FrontTriple.Obs rule t x row,evolve rule t (rowSeed 0 row) (x,-(t : Int)+3))

def readRun (lo hi : Int) (t : Nat) (x : Int) : Response :=
  let first := liveInterval (lo+t) (hi-t) x
  if t = 0 then (((first,false),false),false)
  else
    let checkpoint := trailCheckpoint lo hi t
    (((first,checkpoint.trail x),checkpoint.inner x),checkpoint.fourth x)

theorem readRun_eq (lo hi : Int) (t : Nat) (x : Int) :
    readRun lo hi t x = (FrontTriple.readRun lo hi t x,readFourthRun lo hi t x) := by
  by_cases zero : t = 0 <;> simp only [readRun,FrontTriple.readRun,readFourthRun,zero,if_true,if_false]

def reader : Readout Response := ⟨(((false,false),false),false),readRun⟩

theorem reader_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    reader.Exact (Obs rule) where
  agrees t x a b h :=
    Prod.ext ((FrontTriple.reader_exact rule supported).agrees t x a b h)
      (FrontStream.planar_agree rule t x _ h)
  translate t row edge :=
    Prod.ext ((FrontTriple.reader_exact rule supported).translate t row edge)
      (FrontStream.planar_translate rule t row edge _)
  atDead t x row hole := by
    apply Prod.ext ((FrontTriple.reader_exact rule supported).atDead t x row hole)
    change evolve rule t (rowSeed 0 row) (x,-(t : Int)+3) = false
    rw [← Int.zero_sub (t : Int),← fourth_exact rule supported]
    exact fourth_dead rule supported row x hole t
  inRun t x _ run inside := by
    change Obs rule t x _ = readRun run.lo run.hi t x
    rw [readRun_eq]
    apply Prod.ext ((FrontTriple.reader_exact rule supported).inRun t x run inside)
    change evolve rule t (rowSeed 0 _) (x,-(t : Int)+3) = readFourthRun run.lo run.hi t x
    rw [← Int.zero_sub (t : Int),← fourth_exact rule supported,readFourthRun_exact rule supported]
    exact fourth_isolate rule supported _ run.lo run.hi t x run.live run.before run.after inside.1 inside.2
  runMargin t x lo hi z first last outside := by
    change readRun lo hi t x = (((false,false),false),false)
    rw [readRun_eq]
    apply Prod.ext ((FrontTriple.reader_exact rule supported).runMargin t x lo hi z first last outside)
    apply Bool.eq_false_iff.mpr
    intro lit
    have bounds := readFourthRun_margin lo hi t x lit
    omega

/-- All four reads share the existing stream state and one endpoint lookup. -/
def observe (state : State t) : Response := state.observeWith reader

theorem observe_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {state : State t} {row : Int → Bool} {edge : Int} (fits : state.Fits row (edge+1)) :
    observe state = Obs rule t (edge-t) row := State.observeWith_exact (reader_exact rule supported) fits

theorem dark_if_hole (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (t : Nat) (x z : Int) (lo : x-(t : Int)+6 ≤ z)
    (hi : z ≤ x+t-6) (hole : row z = false) : Obs rule t x row = (((false,false),false),false) :=
  (reader_exact rule supported).coreHole t x row z lo hi hole

theorem advance_read (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {state : State t} {row : Int → Bool} {edge : Int} (fits : state.Fits row edge)
    (blocks : List FrontStream.Block) (covers : FrontStream.Covers row edge blocks) :
    observe (state.advance blocks) = Obs rule t (edge+(FrontStream.span blocks : Int)-1-t) row := by
  have ready := state.advance_fits fits blocks covers
  rw [show edge+(FrontStream.span blocks : Int) = (edge+(FrontStream.span blocks : Int)-1)+1 by omega] at ready
  exact observe_exact rule supported ready

def Correct (rule : Rule) (t : Nat) (encode : (Int → Bool) → Code)
    (decode : Code → (Int → Bool) → Nat → Response) : Prop :=
  ∀ past future offset, decode (encode past) future offset =
    Obs rule t ((offset : Int)-t) (FrontPair.join past future)

theorem scheme (rule : Rule) (supported : rule = life ∨ rule = highLife) (t : Nat) :
    ∃ (encode : (Int → Bool) → State t) (decode : State t → (Int → Bool) → Nat → Response),
      Correct rule t encode decode :=
  ⟨fun past => State.ofSignal past t 0,fun state future offset =>
    observe (FrontStream.advanceStream future state (offset+1)),(reader_exact rule supported).stream t⟩

theorem streaming_lower (rule : Rule) (supported : rule = life ∨ rule = highLife) (t : Nat)
    (encode : (Int → Bool) → Code) (decode : Code → (Int → Bool) → Nat → Response)
    (correct : Correct rule t encode decode) :
    ∃ embed : Fin (2*t+1) → Code, ∀ a b, embed a = embed b → a = b :=
  FrontTriple.streaming_lower rule supported t encode (fun code future offset => (decode code future offset).1)
    (fun past future offset => congrArg Prod.fst (correct past future offset))

theorem ageTwo_reflect (rule : Rule) (row : Int → Bool) (x : Int) :
    (Obs rule 2 x row).2 = (Obs rule 2 x row).1.1.2 := by
  exact rowSeed_evolve_reflect rule 0 row 2 (x,1)

/-- At age two the fourth line is the reflection of the second one. -/
def decodeAgeTwo (state : Fin 6) (future : Int → Bool) (offset : Nat) : Response :=
  let result := FrontTriple.AgeTwo.decode state future offset
  (result,result.1.2)

theorem ageTwo_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    Correct rule 2 FrontTriple.AgeTwo.encode decodeAgeTwo := by
  intro past future offset
  let row := FrontPair.join past future
  have exact := FrontTriple.AgeTwo.exact rule supported past future offset
  change FrontTriple.AgeTwo.decode (FrontTriple.AgeTwo.encode past) future offset =
    FrontTriple.Obs rule 2 ((offset : Int)-2) row at exact
  rw [decodeAgeTwo,exact]
  exact Prod.ext rfl (ageTwo_reflect rule row _).symm

theorem ageTwo_minimal (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (encode : (Int → Bool) → Code) (decode : Code → (Int → Bool) → Nat → Response)
    (correct : Correct rule 2 encode decode) :
    ∃ embed : Fin 6 → Code, ∀ a b, embed a = embed b → a = b :=
  FrontTriple.AgeTwo.minimal rule supported encode (fun code future offset => (decode code future offset).1)
    (fun past future offset => congrArg Prod.fst (correct past future offset))

private def shortHistory : Int → Bool := liveInterval (-6) (-3)

private def shortRun (future : Int → Bool) : FrontPair.Run (FrontPair.join shortHistory future) where
  lo := -6
  hi := -3
  live x pos hi := by
    simp [FrontPair.join,shortHistory,liveInterval,show x < 0 by omega,pos,hi]
  before := rfl
  after := rfl

/-- At age three, two histories give identical three-line streams under
every joint continuation. The fourth line separates them immediately. -/
theorem ageThree_separation (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let blank : Int → Bool := fun _ => false
    (∀ (future : Int → Bool) (offset : Nat),
      FrontTriple.Obs rule 3 ((offset : Int)-3) (FrontPair.join blank future) =
      FrontTriple.Obs rule 3 ((offset : Int)-3) (FrontPair.join shortHistory future)) ∧
    (Obs rule 3 (-3) (FrontPair.join blank blank)).2 = false ∧
      (Obs rule 3 (-3) (FrontPair.join shortHistory blank)).2 = true := by
  dsimp only
  let blank : Int → Bool := fun _ => false
  have zeroRead (future : Int → Bool) (x : Int) (inside : x < 0) :
      FrontTriple.Obs rule 3 x (FrontPair.join blank future) = ((false,false),false) :=
    (FrontTriple.reader_exact rule supported).atDead 3 x _ (if_pos inside)
  have equalInRun (future : Int → Bool) :
      FrontTriple.Obs rule 3 (-3) (FrontPair.join shortHistory future) = ((false,false),false) :=
    ((FrontTriple.reader_exact rule supported).inRun 3 (-3) (shortRun future)
      (by change (-6 : Int) ≤ -3 ∧ (-3 : Int) ≤ -3; decide)).trans
      (show FrontTriple.readRun (-6) (-3) 3 (-3) = ((false,false),false) by decide +kernel)
  refine ⟨?_,congrArg Prod.snd ((reader_exact rule supported).atDead 3 (-3) (FrontPair.join blank blank) (by decide)),?_⟩
  · intro future offset
    let x : Int := (offset : Int)-3
    by_cases negative : x < 0
    · rcases (show x = -3 ∨ (-3 < x ∧ x < 0) by dsimp [x]; omega) with atRun | neighbor
      · change FrontTriple.Obs rule 3 x (FrontPair.join blank future) =
          FrontTriple.Obs rule 3 x (FrontPair.join shortHistory future)
        rw [atRun,zeroRead future (-3) (by decide),equalInRun]
      · apply (zeroRead future x negative).trans
        symm
        apply (FrontTriple.reader_exact rule supported).atDead
        change FrontPair.join shortHistory future x = false
        rw [FrontPair.join,if_pos negative]
        exact decide_eq_false (by omega)
    · let a := FrontPair.join blank future
      let b := FrontPair.join shortHistory future
      have same (z : Int) (beyond : 0 ≤ z) : a z = b z := by
        simp [a,b,FrontPair.join,show ¬ z < 0 by omega]
      have agreed := inner_right_agrees rule supported a b 0 rfl rfl same 3 x (by omega)
      change FrontTriple.Obs rule 3 x a = FrontTriple.Obs rule 3 x b
      change ((evolve rule 3 (rowSeed 0 a) (x,0-(3 : Nat)),evolve rule 3 (rowSeed 0 a) (x,0-(3 : Nat)+1)),
        evolve rule 3 (rowSeed 0 a) (x,0-(3 : Nat)+2)) =
        ((evolve rule 3 (rowSeed 0 b) (x,0-(3 : Nat)),evolve rule 3 (rowSeed 0 b) (x,0-(3 : Nat)+1)),
          evolve rule 3 (rowSeed 0 b) (x,0-(3 : Nat)+2))
      simp only [← moving_front_seed rule supported,← moving_trail_seed rule supported,← innerReplay_exact rule supported]
      exact Prod.ext (Prod.ext agreed.1 agreed.2.1) agreed.2.2
  · have read := (reader_exact rule supported).inRun 3 (-3) (shortRun blank)
      (by change (-6 : Int) ≤ -3 ∧ (-3 : Int) ≤ -3; decide)
    exact (congrArg Prod.snd read).trans
      (show (readRun (-6) (-3) 3 (-3)).2 = true by decide +kernel)

/-- For every age in this phase, five fringe columns would discard a live
fourth-line answer even for an isolated finite run. -/
theorem margin_five_fails (rule : Rule) (supported : rule = life ∨ rule = highLife) (k : Nat) :
    let t := 4*k+9
    let edge := 4*(k : Int)+4
    let row := liveInterval (1-edge) (edge-1)
    row (-(t : Int)+5) = false ∧ (Obs rule t 0 row).2 = true := by
  let t : Nat := 4*k+9
  let len : Nat := 4*k+4
  let row := liveInterval (1-(len : Int)) ((len : Int)-1)
  have cast : (len : Int) = 4*(k : Int)+4 := by dsimp [len]; omega
  have miss : row (-(t : Int)+5) = false := decide_eq_false (by dsimp [len,t]; omega)
  have terminal := fourthDistanceRead_tight_terminal k len len (by dsimp [len]; omega)
    (by dsimp [len]; omega) (by dsimp [len]; omega)
  have ask : fourthDistanceRead len len t = true := terminal.trans (decide_eq_true ⟨rfl,rfl⟩)
  have positive : 0 < len := by dsimp [len]; omega
  have read := (fourthDistanceRead_exact len len t positive positive 0).symm.trans ask
  have run : readFourthRun (1-(len : Int)) ((len : Int)-1) t 0 = true := by
    simp only [readFourthDistances,Int.zero_sub,Int.zero_add,show (len : Int) ≠ 0 by omega,or_false,if_false] at read
    rw [show 1-(len : Int) = -(len : Int)+1 by omega]
    exact read
  have replay := (readFourthRun_exact rule supported (1-(len : Int)) ((len : Int)-1) t 0).symm.trans run
  have observed := fourth_exact rule supported row 0 t 0
  rw [Int.zero_sub] at observed
  have lit : (Obs rule t 0 row).2 = true := observed.symm.trans replay
  rw [← cast]
  exact ⟨miss,lit⟩

end CVLab.FrontQuad

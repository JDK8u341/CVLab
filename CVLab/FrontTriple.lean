import CVLab.FrontStream
import CVLab.PeriodicThirdRuns
import CVLab.FiniteContextQuotient

namespace CVLab.FrontTriple

open PeriodicColumns
open FrontStream (Readout State)

abbrev Response := (Bool × Bool) × Bool

def Obs (rule : Rule) (t : Nat) (x : Int) (row : Int → Bool) : Response :=
  (FrontStream.Obs rule t x row,evolve rule t (rowSeed 0 row) (x,-(t : Int)+2))

def readRun (lo hi : Int) (t : Nat) (x : Int) : Response :=
  let first := liveInterval (lo+t) (hi-t) x
  if t = 0 then ((first,false),false)
  else
    let checkpoint := trailCheckpoint lo hi t
    ((first,checkpoint.trail x),checkpoint.inner x)

theorem readRun_eq (lo hi : Int) (t : Nat) (x : Int) :
    readRun lo hi t x =
      ((liveInterval (lo+t) (hi-t) x,PeriodicColumns.readRun lo hi t x),readInnerRun lo hi t x) := by
  by_cases zero : t = 0 <;> simp only [readRun,PeriodicColumns.readRun,readInnerRun,zero,if_true,if_false]

def reader : Readout Response := ⟨((false,false),false),readRun⟩

theorem reader_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    reader.Exact (Obs rule) where
  agrees t x a b h :=
    Prod.ext ((FrontStream.pairReadout_exact rule supported).agrees t x a b h)
      (FrontStream.planar_agree rule t x _ h)
  translate t row edge :=
    Prod.ext ((FrontStream.pairReadout_exact rule supported).translate t row edge)
      (FrontStream.planar_translate rule t row edge _)
  atDead t x row hole := by
    apply Prod.ext ((FrontStream.pairReadout_exact rule supported).atDead t x row hole)
    change evolve rule t (rowSeed 0 row) (x,-(t : Int)+2) = false
    rw [← Int.zero_sub (t : Int),← innerReplay_exact rule supported]
    exact inner_dead rule supported row x hole t
  inRun t x _ run inside := by
    change Obs rule t x _ = readRun run.lo run.hi t x
    rw [readRun_eq]
    apply Prod.ext ((FrontStream.pairReadout_exact rule supported).inRun t x run inside)
    change evolve rule t (rowSeed 0 _) (x,-(t : Int)+2) = readInnerRun run.lo run.hi t x
    rw [← Int.zero_sub (t : Int),← innerReplay_exact rule supported,readInnerRun_exact rule supported]
    exact inner_isolate rule supported _ run.lo run.hi run.live run.before run.after t x inside.1 inside.2
  runMargin t x lo hi z first last outside := by
    change readRun lo hi t x = ((false,false),false)
    rw [readRun_eq]
    apply Prod.ext (FrontStream.pairRun_margin lo hi t x z first last outside)
    apply Bool.eq_false_iff.mpr
    intro lit
    have bounds := readInnerRun_margin lo hi t x lit
    omega

/-- Observe the three lines using exactly the two-line state, one run lookup
and one shared checkpoint. -/
def observe (state : State t) : Response := state.observeWith reader

theorem observe_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {state : State t} {row : Int → Bool} {edge : Int} (fits : state.Fits row (edge+1)) :
    observe state = Obs rule t (edge-t) row :=
  State.observeWith_exact (reader_exact rule supported) fits

theorem dark_if_hole (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (t : Nat) (x z : Int) (lo : x-(t : Int)+7 ≤ z)
    (hi : z ≤ x+t-7) (hole : row z = false) : Obs rule t x row = ((false,false),false) :=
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
  FrontPair.streaming_outer_bound rule supported t encode (fun code future offset => (decode code future offset).1)
    (fun past future offset => congrArg Prod.fst (correct past future offset))

namespace AgeTwo

private def pack (a b c d : Bool) : Fin 16 :=
  ⟨a.toNat+2*b.toNat+4*c.toNat+8*d.toNat,by
    have bounded (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide
    have aa := bounded a
    have bb := bounded b
    have cc := bounded c
    have dd := bounded d
    omega⟩

private def history (row : Int → Bool) (edge : Int) : Fin 16 :=
  pack (row (edge-4)) (row (edge-3)) (row (edge-2)) (row (edge-1))

private def rawPast (state : Fin 16) (x : Int) : Bool :=
  if -4 ≤ x ∧ x < 0 then state.val.testBit (x+4).toNat else false

private def sample (state : Fin 16) (input : Bool) (x : Int) : Bool :=
  if x = 0 then input else rawPast state x

private def rawRead (state : Fin 16) (input : Fin 2) : Response :=
  let live := input == 1
  ((state == 15 && live,(state == 14 && live) || (state == 15 && !live)),
    (state == 7) || ((state == 12 || state == 13) && live) || (state == 14 && !live))

private def rawNext (state : Fin 16) (input : Fin 2) : Fin 16 :=
  ⟨state.val/2+8*input.val,by have := state.isLt; have := input.isLt; omega⟩

def machine : FiniteContextQuotient.Machine 16 2 Response := ⟨rawRead,rawNext⟩

private theorem rawCheck : ∀ (high : Bool) (s : Fin 16) (i : Fin 2),
    (let band := innerReplay (planarRule high) (sample s (i == 1)) 2
     ((band.1.1 (-2),band.1.2 (-2)),band.2 (-2))) = machine.read s i := by
  decide +kernel

private theorem pack_samples : ∀ (a b c d : Bool),
    rawPast (pack a b c d) (-4) = a ∧ rawPast (pack a b c d) (-3) = b ∧
    rawPast (pack a b c d) (-2) = c ∧ rawPast (pack a b c d) (-1) = d := by decide +kernel

private theorem shift_pack : ∀ (a b c d e : Bool),
    rawNext (pack a b c d) (FrontContinuation.label e) = pack b c d e := by decide +kernel

private theorem history_rep : ∀ s : Fin 16, history (rawPast s) 0 = s := by decide +kernel

private theorem sample_agree (row : Int → Bool) (edge z : Int) (lo : -4 ≤ z) (hi : z ≤ 0) :
    sample (history row edge) (row edge) z = row (edge+z) := by
  obtain ⟨a,b,c,d⟩ := pack_samples (row (edge-4)) (row (edge-3)) (row (edge-2)) (row (edge-1))
  rcases (show z = -4 ∨ z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 by omega) with rfl | rfl | rfl | rfl | rfl
  · simpa only [sample,show (-4 : Int) ≠ 0 by decide,if_false,history,Int.add_neg_eq_sub] using a
  · simpa only [sample,show (-3 : Int) ≠ 0 by decide,if_false,history,Int.add_neg_eq_sub] using b
  · simpa only [sample,show (-2 : Int) ≠ 0 by decide,if_false,history,Int.add_neg_eq_sub] using c
  · simpa only [sample,show (-1 : Int) ≠ 0 by decide,if_false,history,Int.add_neg_eq_sub] using d
  · simp [sample]

private theorem rawRead_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) (row : Int → Bool) (edge : Int) :
    machine.read (history row edge) (FrontContinuation.label (row edge)) = Obs rule 2 (edge-2) row := by
  let seed := sample (history row edge) (row edge)
  have code (value : Bool) : (FrontContinuation.label value == 1) = value := by cases value <;> rfl
  have raw : (((movingReplay seed 2).1 (-2),(movingReplay seed 2).2 (-2)),(innerReplay rule seed 2).2 (-2)) =
      machine.read (history row edge) (FrontContinuation.label (row edge)) := by
    rcases supported with rfl | rfl
    · simpa only [innerReplay_pair,code] using rawCheck false (history row edge) (FrontContinuation.label (row edge))
    · simpa only [innerReplay_pair,code] using rawCheck true (history row edge) (FrontContinuation.label (row edge))
  have physical : Obs rule 2 (-2) seed = machine.read (history row edge) (FrontContinuation.label (row edge)) := by
    change ((evolve rule 2 (rowSeed 0 seed) (-2,0-(2 : Nat)),
      evolve rule 2 (rowSeed 0 seed) (-2,0-(2 : Nat)+1)),
      evolve rule 2 (rowSeed 0 seed) (-2,0-(2 : Nat)+2)) = _
    rw [← moving_front_seed rule supported,← moving_trail_seed rule supported,← innerReplay_exact rule supported]
    exact raw
  have same (z : Int) (lo : (-2 : Int)-2 ≤ z) (hi : z ≤ (-2 : Int)+2) := sample_agree row edge z lo hi
  have point (y : Int) : evolve rule 2 (rowSeed 0 seed) (-2,y) = evolve rule 2 (rowSeed 0 row) (edge-2,y) :=
    (FrontStream.planar_agree rule 2 (-2) y same).trans (FrontStream.planar_translate rule 2 row edge y)
  exact physical.symm.trans (Prod.ext (Prod.ext (point _) (point _)) (point _))

def certificate : FiniteContextQuotient.Certificate machine := machine.certifyAll

theorem class_count : certificate.classes.size = 6 := by decide +kernel

theorem refinement_depth :
    ((machine.compare 1).leaders.length = 5) ∧ certificate.depth = 2 := by decide +kernel

def encode (past : Int → Bool) : Fin 6 := certificate.classes.codes[(history past 0).val]

private def advance {σ : Type} (next : σ → Fin 2 → σ) (future : Int → Bool) (s : σ) : Nat → σ
  | 0 => s
  | n+1 => next (advance next future s n) (FrontContinuation.label (future n))

private theorem raw_advance (past future : Int → Bool) (n : Nat) :
    advance machine.next future (history past 0) n = history (FrontPair.join past future) (n : Int) := by
  induction n with
  | zero =>
    simp [advance,history,FrontPair.join]
  | succ n ih =>
    rw [advance,ih]
    have point : FrontPair.join past future n = future n := if_neg (by omega)
    have changed := shift_pack ((FrontPair.join past future) (n-4)) ((FrontPair.join past future) (n-3))
      ((FrontPair.join past future) (n-2)) ((FrontPair.join past future) (n-1)) (future n)
    change rawNext (history (FrontPair.join past future) n) (FrontContinuation.label (future n)) = _
    simp only [history,Int.natCast_succ,show (n : Int)+1-4 = n-3 by omega,
      show (n : Int)+1-3 = n-2 by omega,show (n : Int)+1-2 = n-1 by omega,
      show (n : Int)+1-1 = n by omega,point]
    exact changed

private def reference (s : Fin 16) (future : Int → Bool) (offset : Nat) : Response :=
  machine.read (advance machine.next future s offset) (FrontContinuation.label (future offset))

private theorem reference_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    Correct rule 2 (fun past => history past 0) reference := by
  intro past future offset
  unfold reference
  rw [raw_advance]
  have point : FrontPair.join past future offset = future offset := if_neg (by omega)
  rw [← point,rawRead_exact rule supported]
  rfl

/-- The quotient is computed from all finite continuations of 16 local states. -/
def decode (state : Fin 6) (future : Int → Bool) (offset : Nat) : Response :=
  let compact := certificate.pack
  compact.read (advance compact.next future state offset) (FrontContinuation.label (future offset))

theorem exact (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    Correct rule 2 encode decode := by
  intro past future offset
  let s := history past 0
  let state (x : Fin 16) : Fin 6 := certificate.classes.codes[x.val]
  have lift (n : Nat) :
      advance certificate.pack.next future (state s) n = state (advance machine.next future s n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [advance,advance,ih]
      exact (certificate.pack_step _ _).2
  change certificate.pack.read (advance certificate.pack.next future (state s) offset)
    (FrontContinuation.label (future offset)) = _
  rw [lift]
  exact (certificate.pack_step _ _).1.trans (reference_exact rule supported past future offset)

private def rep (i : Fin 6) : Fin 16 := (#v[0,7,8,12,14,15] : Vector (Fin 16) 6)[i.val]

private theorem distinguish : ∀ a b : Fin 6,
    (∀ (v : Bool) (i : Fin 5), reference (rep a) (fun _ => v) i.val = reference (rep b) (fun _ => v) i.val) →
    a = b := by decide +kernel

theorem minimal (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (encoding : (Int → Bool) → Code) (decoding : Code → (Int → Bool) → Nat → Response)
    (correct : Correct rule 2 encoding decoding) :
    ∃ embed : Fin 6 → Code, ∀ a b, embed a = embed b → a = b := by
  refine ⟨fun s => encoding (rawPast (rep s)),fun a b same => distinguish a b ?_⟩
  intro v k
  have reads (s : Fin 6) : reference (rep s) (fun _ => v) k.val =
      decoding (encoding (rawPast (rep s))) (fun _ => v) k.val := by
    have replay := reference_exact rule supported (rawPast (rep s)) (fun _ => v) k.val
    have decoded := correct (rawPast (rep s)) (fun _ => v) k.val
    exact (congrArg (fun state => reference state (fun _ => v) k.val) (history_rep (rep s)).symm).trans
      (replay.trans decoded.symm)
  change encoding (rawPast (rep a)) = encoding (rawPast (rep b)) at same
  rw [reads a,reads b,same]

end AgeTwo

end CVLab.FrontTriple

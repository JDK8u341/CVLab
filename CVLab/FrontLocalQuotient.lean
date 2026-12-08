import CVLab.FrontLocalMachine

namespace CVLab.FrontLocalQuotient

open FrontLocalMachine

/-- A terminal names one state. A branch reads one position of the local history. -/
inductive Tree (slots states : Nat)
  | leaf (state : Fin states)
  | branch (slot : Fin slots) (dark live : Tree slots states)

def Tree.read (input : Fin slots → Bool) : Tree slots states → Fin states
  | .leaf state => state
  | .branch slot dark live => if input slot then live.read input else dark.read input

def Tree.packed (input : Fin slots → BitVec lanes) (accept : Fin states → Bool) :
    Tree slots states → BitVec lanes
  | .leaf state => uniform (accept state)
  | .branch slot dark live =>
    let bit := input slot
    (~~~bit &&& dark.packed input accept) ||| (bit &&& live.packed input accept)

theorem Tree.packed_read (tree : Tree slots states) (input : Fin slots → BitVec lanes)
    (accept : Fin states → Bool) (i : Nat) (inside : i < lanes) :
    (tree.packed input accept).getLsbD i = accept (tree.read (fun slot => (input slot).getLsbD i)) := by
  induction tree with
  | leaf state => exact uniform_bit _ _ inside
  | branch slot dark live ihDark ihLive =>
    simp only [Tree.packed,Tree.read,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,
      decide_eq_true inside,Bool.true_and,ihDark,ihLive]
    by_cases active : (input slot).getLsbD i = true
    · rw [if_pos active]
      simp only [active,Bool.not_true,Bool.false_and,Bool.true_and,Bool.false_or]
    · rw [if_neg active]
      simp only [Bool.eq_false_iff.mpr active,Bool.not_false,Bool.true_and,Bool.false_and,Bool.or_false]

def response (word : BitVec 5) : FrontFifth.Response :=
  ((((word.getLsbD 0,word.getLsbD 1),word.getLsbD 2),word.getLsbD 3),word.getLsbD 4)

abbrev Entry (states : Nat) := BitVec 5 × Fin states

/-- A test consults the output at one offset of its finite binary word.
    The word is stored starting at the low bit and extends by zeros. -/
structure Test where
  word : Nat
  offset : Nat

def Test.future (test : Test) (x : Int) : Bool := test.word.testBit x.toNat

structure Candidate (t states : Nat) where
  classifier : Tree (2*t) states
  table : Vector (Entry states × Entry states) states
  representatives : Vector (History t) states
  tests : List Test

def Candidate.classify (candidate : Candidate t states) (history : History t) : Fin states :=
  candidate.classifier.read (fun slot => history.getLsbD slot.val)

def Candidate.entry (candidate : Candidate t states) (state : Fin states) (input : Bool) : Entry states :=
  let row := candidate.table[state.val]
  if input then row.2 else row.1

def Candidate.encode (candidate : Candidate t states) (left : Int → Bool) : Fin states :=
  candidate.classify (capture t left 0)

def Candidate.step (candidate : Candidate t states) (state : Fin states) (input : Bool) : Fin states :=
  (candidate.entry state input).2

def Candidate.output (candidate : Candidate t states) (state : Fin states) (input : Bool) : FrontFifth.Response :=
  response (candidate.entry state input).1

private def feed (update : σ → Bool → σ) (future : Int → Bool) (s : σ) : Nat → σ
  | 0 => s
  | n+1 => update (feed update future s n) (future n)

def Candidate.decode (candidate : Candidate t states) (state : Fin states) (future : Int → Bool)
    (offset : Nat) : FrontFifth.Response :=
  candidate.output (feed candidate.step future state offset) (future offset)

def Candidate.signature (candidate : Candidate t states) (state : Fin states) : List FrontFifth.Response :=
  candidate.tests.map fun test => candidate.decode state test.future test.offset

def Candidate.realized (candidate : Candidate t states) : Bool :=
  (List.finRange states).all fun state => candidate.classify candidate.representatives[state.val] == state

def Candidate.separates (candidate : Candidate t states) : Bool :=
  decide (((List.finRange states).map candidate.signature).Nodup)

theorem Candidate.realized_exact (candidate : Candidate t states) (valid : candidate.realized = true)
    (state : Fin states) : candidate.classify candidate.representatives[state.val] = state := by
  apply beq_iff_eq.mp
  exact List.all_eq_true.mp valid state (mem_finRange state)

theorem Candidate.separates_exact (candidate : Candidate t states) (valid : candidate.separates = true)
    {a b : Fin states} (same : candidate.signature a = candidate.signature b) : a = b := by
  have h : ((List.finRange states).map candidate.signature).Nodup := of_decide_eq_true valid
  have before (a b : Fin states) (less : a.val < b.val) : candidate.signature a ≠ candidate.signature b := by
    have obs := List.pairwise_iff_getElem.mp h a.val b.val (by simp [a.isLt]) (by simp [b.isLt]) less
    simpa only [List.getElem_map,List.getElem_finRange,show ∀ v : Fin states, (⟨v.val,v.isLt⟩ : Fin states) = v from fun _ => rfl]
      using obs
  apply Fin.ext
  by_cases lt : a.val < b.val
  · exact False.elim (before a b lt same)
  · by_cases gt : b.val < a.val
    · exact False.elim (before b a gt same.symm)
    · omega

private def stateWord (s : Fin states) : BitVec 6 := BitVec.ofNat 6 s.val

private theorem stateWord_injective (room : states ≤ 64) {a b : Fin states} (same : stateWord a = stateWord b) :
    a = b := by
  have first := a.isLt
  have second := b.isLt
  apply Fin.ext
  have val := congrArg BitVec.toNat same
  simpa only [stateWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.val < 2^6),
    Nat.mod_eq_of_lt (by omega : b.val < 2^6)] using val

/-- Verify all histories in parallel. Each lane is a local observation
    window, with separate checks for the two choices of next input. -/
def Candidate.check (candidate : Candidate t states) (high five input : Bool) : Bool :=
  let packed := packedCone high t input
  let current := fun accept => Tree.packed (fun slot => source t slot.val) accept candidate.classifier
  let after := fun accept => Tree.packed (fun slot => target t input slot.val) accept candidate.classifier
  ((List.finRange 5).all fun i =>
    current (fun c => (candidate.entry c input).1.getLsbD i.val) == packedPlane five packed i.val) &&
  ((List.finRange 6).all fun i =>
    current (fun c => (stateWord (candidate.step c input)).getLsbD i.val) ==
      after (fun s => (stateWord s).getLsbD i.val))

theorem Candidate.check_exact (candidate : Candidate t states) (high five input : Bool)
    (room : states ≤ 64) (checked : candidate.check high five input = true) (s : History t) :
    candidate.output (candidate.classify s) input = rawRead high five t s input ∧
      candidate.step (candidate.classify s) input = candidate.classify (advance s input) := by
  have left (accept : Fin states → Bool) :=
    candidate.classifier.packed_read (fun slot => source t slot.val) accept s.toNat s.isLt
  have right (accept : Fin states → Bool) :=
    candidate.classifier.packed_read (fun slot => target t input slot.val) accept s.toNat s.isLt
  have src (slot : Fin (2*t)) := source_bit t slot.val slot.isLt s
  have dst (slot : Fin (2*t)) := target_bit t slot.val slot.isLt s input
  simp only [src] at left
  simp only [dst] at right
  have checks := Bool.and_eq_true_iff.mp checked
  refine ⟨plane_ext ?_,stateWord_injective room (BitVec.eq_of_getLsbD_eq ?_)⟩
  · intro i
    have eq := beq_iff_eq.mp (List.all_eq_true.mp checks.1 i (mem_finRange i))
    have bits := congrArg (fun bits : Lanes t => bits.getLsbD s.toNat) eq
    dsimp only at bits
    rw [left,packedPlane_read] at bits
    have branch : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by have := i.isLt; omega
    rcases branch with z | z | z | z | z <;>
      simpa only [z,plane,Candidate.output,response] using bits
  · intro i inside
    let bit : Fin 6 := ⟨i,inside⟩
    have eq := beq_iff_eq.mp (List.all_eq_true.mp checks.2 bit (mem_finRange bit))
    have result := congrArg (fun bits : Lanes t => bits.getLsbD s.toNat) eq
    dsimp only at result
    rw [left,right] at result
    exact result

structure Verified (candidate : Candidate t states) (high five : Bool) : Prop where
  room : states ≤ 64
  dark : candidate.check high five false = true
  live : candidate.check high five true = true
  realized : candidate.realized = true
  separates : candidate.separates = true

def Candidate.validate (candidate : Candidate t states) (high five : Bool) : Bool :=
  decide (states ≤ 64) && candidate.check high five false && candidate.check high five true &&
    candidate.realized && candidate.separates

theorem Candidate.validate_exact (candidate : Candidate t states) (high five : Bool) :
    candidate.validate high five = true ↔ Verified candidate high five := by
  simp only [Candidate.validate,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · exact fun ⟨⟨⟨⟨room,dark⟩,live⟩,realized⟩,separates⟩ => ⟨room,dark,live,realized,separates⟩
  · exact fun checked => ⟨⟨⟨⟨checked.room,checked.dark⟩,checked.live⟩,checked.realized⟩,checked.separates⟩

theorem Verified.exact {candidate : Candidate t states} {high five : Bool}
    (valid : Verified candidate high five) :
    correct high five t candidate.encode candidate.decode := by
  intro left future offset
  let row := FrontPair.join left future
  have step (s : History t) (input : Bool) :
      candidate.output (candidate.classify s) input = rawRead high five t s input ∧
        candidate.step (candidate.classify s) input = candidate.classify (advance s input) := by
    apply candidate.check_exact high five input valid.room
    cases input
    · exact valid.dark
    · exact valid.live
  have followed (n : Nat) :
      feed candidate.step future (candidate.encode left) n = candidate.classify (capture t row n) := by
    induction n with
    | zero =>
      unfold feed Candidate.encode
      congr 1
      unfold capture
      congr 1
      apply Nat.eq_of_testBit_eq
      intro i
      rw [testBit_packBits,testBit_packBits]
      split
      · rename_i inside
        change left (0-2*(t : Int)+i) = row (0-2*(t : Int)+i)
        exact (if_pos (by omega : (0 : Int)-2*(t : Int)+i < 0)).symm
      · rfl
    | succ n ih =>
      have now : row n = future n := if_neg (by omega)
      rw [feed,ih,(step _ _).2,← now,capture_advance,Int.natCast_succ]
  unfold Candidate.decode
  rw [followed,(step _ _).1,← show row offset = future offset from if_neg (by omega),rawRead_exact]

theorem Verified.minimal {candidate : Candidate t states} {high five : Bool}
    (valid : Verified candidate high five) (encode : (Int → Bool) → Code)
    (decode : Code → (Int → Bool) → Nat → FrontFifth.Response)
    (sound : correct high five t encode decode) :
    ∃ embed : Fin states → Code, ∀ a b, embed a = embed b → a = b := by
  let seed (i : Fin states) := past candidate.representatives[i.val]
  have raw (s : Fin states) : candidate.encode (seed s) = s := by
    unfold Candidate.encode seed
    rw [capture_past]
    exact candidate.realized_exact valid.realized s
  refine ⟨fun i => encode (seed i),?_⟩
  intro a b same
  apply candidate.separates_exact valid.separates
  unfold Candidate.signature
  apply List.map_congr_left
  intro test _
  have observed (s : Fin states) :
      candidate.decode s test.future test.offset = decode (encode (seed s)) test.future test.offset := by
    have same := valid.exact (seed s) test.future test.offset
    rw [raw s] at same
    exact same.trans (sound (seed s) test.future test.offset).symm
  rw [observed,observed]
  change encode (seed a) = encode (seed b) at same
  rw [same]

def Agrees (high five : Bool) (t : Nat) (a b : Int → Bool) : Prop :=
  ∀ (future : Int → Bool) (offset : Nat),
    physicalRead high five t ((offset : Int)-t) (FrontPair.join a future) =
      physicalRead high five t ((offset : Int)-t) (FrontPair.join b future)

/-- Equal codes characterize agreement for every common future. -/
theorem Verified.same_iff {candidate : Candidate t states} {high five : Bool}
    (valid : Verified candidate high five) (a b : Int → Bool) :
    candidate.encode a = candidate.encode b ↔ Agrees high five t a b := by
  constructor
  · intro same future offset
    rw [← valid.exact a future offset,← valid.exact b future offset,same]
  · intro agree
    apply candidate.separates_exact valid.separates
    unfold Candidate.signature
    apply List.map_congr_left
    intro test _
    rw [valid.exact a test.future test.offset,valid.exact b test.future test.offset]
    exact agree test.future test.offset

/-- Use one verified representative to project a five-line class onto a
    four-line class. -/
def Candidate.forgetFifth (fine : Candidate t states) (coarse : Candidate t fewer) (s : Fin states) :
    Fin fewer :=
  coarse.classify fine.representatives[s.val]

theorem Verified.forgetFifth_exact {fine : Candidate t states} {coarse : Candidate t fewer} {high : Bool}
    (fineValid : Verified fine high true) (coarseValid : Verified coarse high false)
    (seed : Int → Bool) : fine.forgetFifth coarse (fine.encode seed) = coarse.encode seed := by
  let rep := past fine.representatives[(fine.encode seed).val]
  have encodeRep (m : Nat) (machine : Candidate t m) :
      machine.encode rep = machine.classify fine.representatives[(fine.encode seed).val] := by
    change machine.classify (capture t (past fine.representatives[(fine.encode seed).val]) 0) = _
    rw [capture_past]
  have fineSame : fine.encode rep = fine.encode seed :=
    (encodeRep _ fine).trans (fine.realized_exact fineValid.realized _)
  have coarseSame := (coarseValid.same_iff rep seed).mpr (fun future offset => by
    have agreement := (fineValid.same_iff rep seed).mp fineSame future offset
    exact congrArg (project false) agreement)
  exact (encodeRep _ coarse).symm.trans coarseSame

theorem Verified.read_history {candidate : Candidate t states} {high five : Bool}
    (valid : Verified candidate high five) (s : History t) (future : Int → Bool) (offset : Nat) :
    candidate.decode (candidate.classify s) future offset =
      physicalRead high five t ((offset : Int)-t) (FrontPair.join (past s) future) := by
  have out := valid.exact (past s) future offset
  unfold Candidate.encode at out
  rwa [capture_past] at out

/-- With random access to the future, a distant query uses only its
    final history window. The initial class is used for earlier offsets. -/
def Candidate.decodeAt (candidate : Candidate t states) (state : Fin states) (future : Int → Bool)
    (offset : Nat) : FrontFifth.Response :=
  if 2*t ≤ offset then candidate.output (candidate.classify (capture t future offset)) (future offset)
  else candidate.decode state future offset

theorem Verified.decodeAt_exact {candidate : Candidate t states} {high five : Bool}
    (valid : Verified candidate high five) (state : Fin states) (future : Int → Bool) (offset : Nat) :
    candidate.decodeAt state future offset = candidate.decode state future offset := by
  unfold Candidate.decodeAt
  split
  · rename_i later
    let seed := past candidate.representatives[state.val]
    let row := FrontPair.join seed future
    have pastState : candidate.encode seed = state := by
      change candidate.classify (capture t (past candidate.representatives[state.val]) 0) = state
      rw [capture_past]
      exact candidate.realized_exact valid.realized state
    have laterState : capture t future offset = capture t row offset := by
      apply BitVec.eq_of_getLsbD_eq
      intro i inside
      rw [capture_bit _ _ _ _ inside,capture_bit _ _ _ _ inside]
      exact (if_neg (by omega : ¬ (offset : Int)-2*(t : Int)+i < 0)).symm
    have answer := valid.exact seed future offset
    rw [pastState] at answer
    have current : row offset = future offset := if_neg (by omega)
    have checked : candidate.check high five (future offset) = true := by
      cases future (offset : Int)
      · exact valid.dark
      · exact valid.live
    rw [laterState,(candidate.check_exact high five _ valid.room checked _).1,
      ← current,rawRead_exact,answer]
  · rfl

theorem Verified.history_agrees_iff {candidate : Candidate t states} {high five : Bool}
    (valid : Verified candidate high five) (a b : History t) :
    candidate.classify a = candidate.classify b ↔ Agrees high five t (past a) (past b) := by
  have exactClass := valid.same_iff (past a) (past b)
  unfold Candidate.encode at exactClass
  rwa [capture_past,capture_past] at exactClass

/-- The quotient is executable with exactly this many states, and every
    exact encoding contains an injective copy of its state set. -/
structure Minimum (high five : Bool) (t states : Nat) : Prop where
  scheme : ∃ (encode : (Int → Bool) → Fin states)
    (decode : Fin states → (Int → Bool) → Nat → FrontFifth.Response), correct high five t encode decode
  lower : ∀ {Code : Sort u} (encode : (Int → Bool) → Code)
    (decode : Code → (Int → Bool) → Nat → FrontFifth.Response),
    correct high five t encode decode → ∃ embed : Fin states → Code, ∀ a b, embed a = embed b → a = b

theorem Verified.minimum {candidate : Candidate t states} {high five : Bool}
    (valid : Verified candidate high five) : Minimum high five t states :=
  ⟨⟨candidate.encode,candidate.decode,valid.exact⟩,valid.minimal⟩

end CVLab.FrontLocalQuotient

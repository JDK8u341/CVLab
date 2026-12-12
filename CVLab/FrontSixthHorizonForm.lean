import CVLab.FrontSixthAgeTransfer
import CVLab.FrontSixthWindowReset
import CVLab.FrontSixthProfileSuffix
import CVLab.FrontSixthTailSplit

namespace CVLab.FrontSixth.History.ActionRank.Horizon

open FrontFifth.History (SegmentForm)
open FrontFifth.History.Segment (bitBlocks blockBits blockBits_length)
open FrontFifth.History.ShortTail
open FrontFifth.History.OrdinalAction (uniform_run)
open AgeTransfer (terminalRank label)

/-- A description independent of both age and rule. A tip is the
    first dead cell followed by at most six cells. A reset also has a
    dead cell before its leading live run, far enough back to erase
    the incoming history. -/
inductive Form
  | run (n : Nat)
  | tip (leading : Nat) (shape : Profile)
  | reset (leading : Nat) (shape : Profile)

def Form.last : Form → Nat
  | .run n => n
  | .tip _ shape | .reset _ shape => shape.2.val

def Form.Valid (width : Nat) : Form → Prop
  | .run n => n ≤ width ∧ (7 ≤ n ∨ n = width)
  | .tip m shape => m + 1 + shape.1.val = width
  | .reset m shape => 7 ≤ m + 1 + shape.1.val ∧ m + 1 + shape.1.val < width

/-- The final seven cells separate an open tip from a reset. The
    right-hand input contains at most seven cells, even when a split
    happens in the middle of an arbitrarily long live block. -/
def analyze (input : Input) : Form :=
  let (left,right) := splitTail 7 input
  match SegmentForm.ofBlocks right with
  | .live _ => .run (finalLive input)
  | .mixed leading tail =>
    if short : FrontStream.span tail ≤ 6 then
      let shape := profile (blockBits tail) (by rwa [blockBits_length])
      let m := finalLive left + leading
      if finalLive left = FrontStream.span left then .tip m shape else .reset m shape
    else .run 0

def Form.effect (q : BlockProgram rule v) (late : 60 ≤ v) (width : Nat)
    (code : CompactCode rule v) : Form → CompactCode rule v
  | .run n => if n = width then q.appendBlock late code true n
      else .inl ⟨min (2*v) n-7,by omega⟩
  | .tip m shape => (SegmentForm.mixed m (bitBlocks shape.bits)).runWith (q.guarded late) code
  | .reset m shape => .inr (q.catalog.index (output shape (2*v-1-m)))

/-- Reconstruct a representative of precisely the same span. It need
    not agree at cells which are invisible to the six-line interface. -/
def Form.replay (width : Nat) : Form → Input
  | .run n => [⟨false,width-n⟩,⟨true,n⟩]
  | .tip m shape => (SegmentForm.mixed m (bitBlocks shape.bits)).blocks
  | .reset m shape => ⟨false,width-(m+1+shape.1.val)⟩ ::
      (SegmentForm.mixed m (bitBlocks shape.bits)).blocks

theorem Form.replay_size (f : Form) (width : Nat) : (f.replay width).length ≤ 9 := by
  cases f with
  | run => simp [replay]
  | tip m s | reset m s =>
    simp only [replay,SegmentForm.blocks,List.length_cons,bitBlocks,List.length_map,
      List.length_reverse,Profile.bits_length]
    have := s.1.isLt
    omega

theorem span_bits (bits : List Bool) : FrontStream.span (bitBlocks bits) = bits.length := by
  suffices ∀ xs : List Bool, FrontStream.span (xs.map fun b => ⟨b,1⟩) = xs.length by
    rw [bitBlocks,this,List.length_reverse]
  intro xs
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change 1 + FrontStream.span (xs.map fun b => ⟨b,1⟩) = xs.length+1
    rw [ih,Nat.add_comm]

theorem Form.replay_span (f : Form) (ok : f.Valid width) :
    FrontStream.span (f.replay width) = width := by
  cases f with
  | run n =>
    change width-n+(n+0) = width
    simp only [Valid] at ok
    omega
  | tip m s =>
    change m+(1+FrontStream.span (bitBlocks s.bits)) = width
    rw [span_bits,s.bits_length,← Nat.add_assoc]
    exact ok
  | reset m s =>
    change width-(m+1+s.1.val)+(m+(1+FrontStream.span (bitBlocks s.bits))) = width
    rw [span_bits,s.bits_length]
    simp only [Valid] at ok
    omega

variable {q : BlockProgram rule v} {late : 60 ≤ v}

def Form.rank (after : Directory q late) (width : Nat) : Form → Fin (count q late)
  | .run n => terminalRank q late width n
  | .tip m s => after.encode (SegmentForm.mixed m (bitBlocks s.bits)).blocks
  | .reset m s => constantRank q late (.inr (q.catalog.index (output s (2*v-1-m))))

theorem Form.rank_effect (after : Directory q late) (f : Form) (width : Nat)
    (code : CompactCode rule v) :
    (after.get (f.rank after width)).run code = f.effect q late width code := by
  cases f with
  | run n =>
    rw [rank,terminalRank,effect]
    split
    · exact after.shift_exact n code
    · rw [label,after.get_exact,keyAt_constant,uniform_run]
  | tip m s =>
    rw [rank,after.encode_exact]
    rfl
  | reset m s => rw [rank,after.get_exact,keyAt_constant,uniform_run,effect]

end CVLab.FrontSixth.History.ActionRank.Horizon

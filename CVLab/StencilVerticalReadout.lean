import CVLab.StencilVerticalTrack
import CVLab.StencilVerticalCount

namespace CVLab.StencilCompletion

def packedPlane (base : Int) (word : List Row3) (input : BitVec (5*(word.length+2))) : Config :=
  layRows base (unpackRows (word.length+2) input)

theorem packedSuccess_plane (high : Bool) (word : List Row3) (input : BitVec (5*(word.length+2)))
    (base : Int) :
    packedSuccess high word input =
      (readRows high (packedPlane base word input) base word.length == word) := by
  let rows := unpackRows (word.length+2) input
  have length : rows.length = word.length+2 := unpackRows_length _ _
  revert length
  change rows.length = word.length+2 →
    (match rows with
      | a::b::fill => (playRows high (a,b) fill).1 == word
      | _ => false) = (readRows high (layRows base rows) base word.length == word)
  cases rows with
  | nil => simp
  | cons a tail =>
    cases tail with
    | nil => simp
    | cons b fill =>
      intro length
      have len : fill.length = word.length := by simpa only [List.length_cons,Nat.add_right_cancel_iff] using length
      have fits : RowFits (layRows base (a::b::fill)) base (a::b::fill) := layRows_fits _ _
      have replay := readRows_play high _ base (a,b) fill fits
      rw [len] at replay
      simp only [replay]

def overlapWord : Nat → List Row3
  | 0 => []
  | n+1 => [2,2,0] ++ overlapWord n

@[simp] theorem overlapWord_length (n : Nat) : (overlapWord n).length = 3*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [overlapWord,ih,Nat.mul_succ] <;> omega

def readWindows (high : Bool) (seed : Config) : Int → Nat → Bool
  | _, 0 => true
  | base, n+1 => (timedCode high 1 (0,base+2) seed == 258) && readWindows high seed (base+3) n

theorem readRows_windows (high : Bool) (seed : Config) (base : Int) (n : Nat) :
    (readRows high seed base (3*n) == overlapWord n) = readWindows high seed base n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    rw [show 3*(n+1) = 3*n+1+1+1 by omega,readRows_succ,readRows_succ,readRows_succ]
    simp only [overlapWord,List.cons_append,List.nil_append,List.cons_beq_cons,readWindows,observe258]
    rw [show base+1+1+1 = base+3 by omega,ih,
      show base+2-1 = base+1 by omega,show base+1+1 = base+2 by omega,
      show base+2+1 = base+3 by omega]
    simp only [Bool.and_assoc]

def stripReadout (high : Bool) (n : Nat) (input : BitVec (5*((overlapWord n).length+2))) : Bool :=
  readWindows high (packedPlane 0 (overlapWord n) input) 0 n

theorem stripReadout_transfer (high : Bool) (n : Nat) :
    stripReadout high n = packedSuccess high (overlapWord n) := by
  funext input
  rw [packedSuccess_plane high _ input 0]
  let seed := packedPlane 0 (overlapWord n) input
  change readWindows high seed 0 n =
    (readRows high seed 0 (overlapWord n).length == overlapWord n)
  exact (readRows_windows high seed 0 n).symm.trans
    (congrArg (fun count => readRows high seed 0 count == overlapWord n) (overlapWord_length n).symm)

theorem stripReadout_count (high : Bool) (n : Nat) :
    (acceptingInputs (stripReadout high n)).length = rowWordCount high (overlapWord n) := by
  rw [stripReadout_transfer,rowWordCount_exact]

end CVLab.StencilCompletion

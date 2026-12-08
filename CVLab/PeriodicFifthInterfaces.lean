import CVLab.PeriodicTrailColumns
import CVLab.PeriodicFifthRunProgram

namespace CVLab.PeriodicColumns.FifthInterfaces

open TrailColumns (Gap)

/-- A gap width includes its first dead cell. Its live interior has width one less. -/
inductive GapClass where
  | short | middle | long
  deriving DecidableEq, Repr

def classify (width : Nat) : GapClass :=
  if width < 4 then .short else if width < 6 then .middle else .long

def pulse : GapClass → GapClass → Bool
  | .middle, .long | .long, .middle => true
  | _, _ => false

theorem pulse_widths (left right : Nat) :
    pulse (classify left) (classify right) =
      (decide (4 ≤ left) && decide (4 ≤ right) && Bool.xor (decide (6 ≤ left)) (decide (6 ≤ right))) := by
  unfold classify
  by_cases leftNear : left < 4 <;> by_cases rightNear : right < 4 <;>
    by_cases leftFar : left < 6 <;> by_cases rightFar : right < 6 <;>
    simp [leftNear,rightNear,leftFar,rightFar,pulse,
      show 4 ≤ left ↔ ¬ left < 4 by omega,show 4 ≤ right ↔ ¬ right < 4 by omega,
      show 6 ≤ left ↔ ¬ left < 6 by omega,show 6 ≤ right ↔ ¬ right < 6 by omega]

/-- All three classes are necessary for an interface that can be tested with any other gap. -/
theorem pulse_context_eq (left right : GapClass) : (∀ other, pulse left other = pulse right other) ↔ left = right := by
  constructor
  · intro same
    cases left <;> cases right <;>
      first | rfl | (have unequal := same .middle; contradiction) | (have unequal := same .long; contradiction)
  · rintro rfl _
    rfl

/-- A live pulse cannot be imposed by independent permissions on the two arcs. -/
theorem pulse_not_independent : ¬∃ first second : GapClass → Bool,
    ∀ left right, pulse left right = (first left && second right) := by
  rintro ⟨first,second,agrees⟩
  have cross := (agrees .middle .long).symm
  have back := (agrees .long .middle).symm
  simp only [pulse,Bool.and_eq_true] at cross back
  have same := agrees .middle .middle
  rw [cross.1,back.2] at same
  cases same

/-- Two consecutive arcs share an actual residue, including when there is only one hole. -/
structure Seam (p : Nat) where
  incoming : Gap p
  outgoing : Gap p
  joined : incoming.stop = outgoing.start

def Seam.bit (seam : Seam p) : Bool := pulse (classify seam.incoming.width) (classify seam.outgoing.width)

private theorem livePrefix (sample : Nat → Bool) (w n : Nat) (positive : 0 < w)
    (dead : sample w = false) (live : ∀ j, 0 < j → j < w → sample j = true) :
    (List.range' 1 n).all sample = decide (n < w) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_range'_1,decide_eq_true_eq]
  constructor
  · intro all
    apply Nat.lt_of_not_ge
    intro short
    have hit := all w (by omega)
    rw [dead] at hit
    cases hit
  · intro enough j used
    exact live j (by omega) (by omega)

private def sideSample (row : Int → Bool) (x : Int) (left : Bool) (j : Nat) : Bool :=
  row (if left then x-j else x+j)

private theorem sideTests (row : Int → Bool) (x : Int) (left : Bool) (w : Nat) (positive : 0 < w)
    (dead : sideSample row x left w = false)
    (live : ∀ j, 0 < j → j < w → sideSample row x left j = true) :
    let direction : Int := if left then -1 else 1
    holeSide row x direction false = decide (4 ≤ w) ∧
      (holeSide row x direction false && holeSide row x direction true) = decide (6 ≤ w) := by
  have near := livePrefix (sideSample row x left) w 3 positive dead live
  have far := livePrefix (sideSample row x left) w 5 positive dead live
  have nearForm : holeSide row x (if left then -1 else 1) false = (List.range' 1 3).all (sideSample row x left) := by
    cases left <;> apply Bool.eq_iff_iff.mpr <;>
      simp [holeSide,rowErode,sideSample,List.range',show x+2-1 = x+1 by omega,
        show x+2+1 = x+3 by omega,show x+(-2) = x-2 by omega,
        show x-2-1 = x-3 by omega,show x-2+1 = x-1 by omega,and_assoc,and_left_comm,and_comm]
  have farForm : (holeSide row x (if left then -1 else 1) false &&
      holeSide row x (if left then -1 else 1) true) = (List.range' 1 5).all (sideSample row x left) := by
    cases left <;> apply Bool.eq_iff_iff.mpr <;>
      simp [holeSide,rowErode,sideSample,List.range',show x+2-1 = x+1 by omega,show x+2+1 = x+3 by omega,
        show x+(-2) = x-2 by omega,show x-2-1 = x-3 by omega,show x-2+1 = x-1 by omega,
        show x+4-1 = x+3 by omega,show x+4+1 = x+5 by omega,
        show x+(-4) = x-4 by omega,show x-4-1 = x-5 by omega,show x-4+1 = x-3 by omega,
        and_assoc,and_left_comm,and_comm]
  exact ⟨nearForm.trans near,farForm.trans far⟩

def sideClass (row : Int → Bool) (x : Int) (left : Bool) : GapClass :=
  let dir : Int := if left then -1 else 1
  if !holeSide row x dir false then .short else if holeSide row x dir true then .long else .middle

private theorem sideClass_ofSamples (row : Int → Bool) (x : Int) (left : Bool) (w : Nat) (positive : 0 < w)
    (dead : sideSample row x left w = false)
    (live : ∀ j, 0 < j → j < w → sideSample row x left j = true) :
    sideClass row x left = classify w := by
  let dir : Int := if left then -1 else 1
  obtain ⟨near,far⟩ := sideTests row x left w positive dead live
  change holeSide row x dir false = decide (4 ≤ w) at near
  change (holeSide row x dir false && holeSide row x dir true) = decide (6 ≤ w) at far
  by_cases close : 4 ≤ w
  · have on := near.trans (decide_eq_true close)
    rw [on,Bool.true_and] at far
    change (if !holeSide row x dir false then GapClass.short else
      if holeSide row x dir true then .long else .middle) = _
    rw [on,far]
    by_cases long : 6 ≤ w
    · simp [classify,long,Nat.not_lt.mpr close,Nat.not_lt.mpr long]
    · simp [classify,long,Nat.not_lt.mpr close,show w < 6 by omega]
  · have off := near.trans (decide_eq_false close)
    change (if !holeSide row x dir false then GapClass.short else
      if holeSide row x dir true then .long else .middle) = _
    rw [off]
    simp [classify,show w < 4 by omega]

theorem sideClass_before (gap : Gap p) (row : Row p) (x : Int) (placed : residue p x = gap.stop)
    (clear : gap.Clear row) : sideClass (fun z => row (residue p z)) x true = classify gap.width := by
  have first := gap.startpoint x placed
  apply sideClass_ofSamples _ _ _ _ gap.width_bounds.1
  · change row (residue p (x-gap.width)) = false
    rw [first]
    exact clear.1
  · intro j positive inside
    exact gap.open_live row clear (x-gap.width) (x-j) first (by omega) (by omega)

theorem sideClass_after (gap : Gap p) (row : Row p) (x : Int) (placed : residue p x = gap.start)
    (clear : gap.Clear row) : sideClass (fun z => row (residue p z)) x false = classify gap.width := by
  have last := gap.endpoint x placed
  apply sideClass_ofSamples _ _ _ _ gap.width_bounds.1
  · change row (residue p (x+gap.width)) = false
    rw [last]
    exact clear.2.1
  · intro j positive inside
    exact gap.open_live row clear x (x+j) placed (by omega) (by omega)

theorem sideClass_pulse (row : Int → Bool) (x : Int) :
    pulse (sideClass row x true) (sideClass row x false) = fifthPulse row x := by
  simp only [sideClass,if_true,if_false,Bool.false_eq_true,fifthPulse]
  generalize holeSide row x (-1) false = a
  generalize holeSide row x 1 false = b
  generalize holeSide row x (-1) true = c
  generalize holeSide row x 1 true = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem Seam.bit_exact (seam : Seam p) (row : Row p) (x : Int)
    (placed : residue p x = seam.outgoing.start)
    (incoming : seam.incoming.Clear row) (outgoing : seam.outgoing.Clear row) :
    seam.bit = fifthPulse (fun z => row (residue p z)) x := by
  have atEnd : residue p x = seam.incoming.stop := placed.trans seam.joined.symm
  rw [Seam.bit,← sideClass_before _ row x atEnd incoming,← sideClass_after _ row x placed outgoing,sideClass_pulse]

def Seam.read (seam : Seam p) (age : Nat) : Bool := if age = 5 then seam.bit else false

theorem Seam.read_equal_width (seam : Seam p) (same : seam.incoming.width = seam.outgoing.width) (age : Nat) :
    seam.read age = false := by
  have diagonal (kind : GapClass) : pulse kind kind = false := by cases kind <;> rfl
  simp [Seam.read,Seam.bit,same,diagonal]

theorem Seam.read_exact (seam : Seam p) (row : Row p) (x : Int)
    (placed : residue p x = seam.outgoing.start)
    (incoming : seam.incoming.Clear row) (outgoing : seam.outgoing.Clear row) (high : Bool) (age : Nat) :
    seam.read age = (fifthReplay (planarRule high) (fun z => row (residue p z)) age).2 x := by
  have dead : row (residue p x) = false := placed ▸ outgoing.1
  rw [fifth_hole_trace high _ _ dead,Seam.read,seam.bit_exact row x placed incoming outgoing]

/-- Compute a pulse once for use by both adjacent run programs. -/
structure PreparedSeam (seam : Seam p) where
  value : Bool
  exactValue : value = seam.bit

def Seam.prepare (seam : Seam p) : PreparedSeam seam := ⟨seam.bit,rfl⟩

/-- Two typed seams give the inputs of their shared central run. -/
structure RunWindow (p : Nat) where
  left : Seam p
  right : Seam p
  shared : left.outgoing = right.incoming

def RunWindow.width (window : RunWindow p) : Nat := window.left.outgoing.width-1

/-- The anchor is the integer lift of the hole immediately before the live run. -/
def RunWindow.program (window : RunWindow p) (anchor : Int) : FifthRunProgram :=
  ⟨anchor+1,window.width,window.left.bit,window.right.bit⟩

def RunWindow.programPrepared (window : RunWindow p) (anchor : Int)
    (left : PreparedSeam window.left) (right : PreparedSeam window.right) : FifthRunProgram :=
  ⟨anchor+1,window.width,left.value,right.value⟩

theorem RunWindow.programPrepared_exact (window : RunWindow p) (anchor : Int)
    (left : PreparedSeam window.left) (right : PreparedSeam window.right) :
    window.programPrepared anchor left right = window.program anchor := by
  simp only [programPrepared,program,left.exactValue,right.exactValue]

theorem RunWindow.program_exact (window : RunWindow p) (row : Row p) (anchor : Int)
    (placed : residue p anchor = window.left.outgoing.start)
    (before : window.left.incoming.Clear row) (center : window.left.outgoing.Clear row)
    (after : window.right.outgoing.Clear row) :
    window.program anchor = FifthRunProgram.ofSeed (fun z => row (residue p z)) (anchor+1) window.width := by
  have positive := window.left.outgoing.width_bounds.1
  have start : anchor+1-1 = anchor := by omega
  have finish : anchor+1+(window.width : Int) = anchor+window.left.outgoing.width := by
    unfold RunWindow.width
    omega
  have last := window.left.outgoing.endpoint anchor placed
  have endPlaced : residue p (anchor+window.left.outgoing.width) = window.right.outgoing.start := by
    rw [last,window.shared,window.right.joined]
  simp only [RunWindow.program,FifthRunProgram.ofSeed,start,finish]
  rw [window.left.bit_exact row _ placed before center,
    window.right.bit_exact row _ endPlaced (window.shared ▸ center) after]

theorem RunWindow.read_exact (window : RunWindow p) (row : Row p) (anchor : Int)
    (placed : residue p anchor = window.left.outgoing.start)
    (before : window.left.incoming.Clear row) (center : window.left.outgoing.Clear row)
    (after : window.right.outgoing.Clear row) (high : Bool) (age : Nat) (i : Fin window.width) :
    (window.program anchor).read high age i = (fifthReplay (planarRule high) (fun z => row (residue p z)) age).2
      (anchor+1+i.val) := by
  have positive := window.left.outgoing.width_bounds.1
  have finish : anchor+1+(window.width : Int) = anchor+window.left.outgoing.width := by
    unfold RunWindow.width
    omega
  let seed := fun z => row (residue p z)
  have same := window.program_exact row anchor placed before center after
  have leftPulse : window.left.bit = fifthPulse seed (anchor+1-1) := congrArg FifthRunProgram.leftPulse same
  have rightPulse : window.right.bit = fifthPulse seed (anchor+1+window.width) := congrArg FifthRunProgram.rightPulse same
  change (FifthRunProgram.mk (anchor+1) window.width window.left.bit window.right.bit).read high age i = _
  rw [leftPulse,rightPulse]
  apply FifthRunProgram.read_exact
  · intro z low high
    rw [finish] at high
    exact window.left.outgoing.open_live row center anchor z placed (by omega) high
  · change row (residue p (anchor+1-1)) = false
    rw [show anchor+1-1 = anchor by omega,placed]
    exact center.1
  · change row (residue p (anchor+1+window.width)) = false
    rw [finish,window.left.outgoing.endpoint anchor placed]
    exact center.2.1

end CVLab.PeriodicColumns.FifthInterfaces

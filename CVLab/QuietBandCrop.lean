import CVLab.FiniteBoard
import CVLab.InterleavedRowGrammar

namespace CVLab

abbrev QuietBandParents (height : Nat) := Fin (height+1) → Int → Bool
abbrev QuietBandColumn (height : Nat) := Fin (2^(height+1))
abbrev QuietBandLabel (height : Nat) := Fin (2^height)

def quietBandColumn {height : Nat} (rows : QuietBandParents height) (x : Int) : QuietBandColumn height :=
  ⟨tabulate (fun i => rows i x),packBits_bound _ _⟩

@[simp] theorem quietBandColumn_bit {height : Nat} (rows : QuietBandParents height)
    (x : Int) (i : Fin (height+1)) : (quietBandColumn rows x).val.testBit i.val = rows i x :=
  congrFun (tabulate_observation (fun j => rows j x)) i

@[simp] theorem quietBandColumn_read {height : Nat} (columns : Int → QuietBandColumn height) (x : Int) :
    quietBandColumn (fun i y => (columns y).val.testBit i.val) x = columns x := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases bound : i < height+1
  · exact quietBandColumn_bit _ x ⟨i,bound⟩
  · have power : 2^(height+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (quietBandColumn _ x).isLt power),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (columns x).isLt power)]

def quietBandTriple {height : Nat} (a b c : QuietBandColumn height) : Bool :=
  (a.val &&& b.val &&& c.val) == 0

theorem quietBandTriple_iff {height : Nat} (a b c : QuietBandColumn height) :
    quietBandTriple a b c = true ↔ ∀ i : Fin (height+1),
      rowLiveTriple (a.val.testBit i.val) (b.val.testBit i.val) (c.val.testBit i.val) = false := by
  simp only [quietBandTriple,beq_iff_eq]
  constructor
  · intro same i
    have each := congrArg (fun n : Nat => n.testBit i.val) same
    simpa [Nat.testBit_and,rowLiveTriple] using each
  · intro eq
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.zero_testBit]
    by_cases inside : i < height+1
    · exact eq ⟨i,inside⟩
    · have far : 2^(height+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      simp [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt far)]

def quietBandPairCount {height : Nat} (a b c : QuietBandColumn height) (i : Nat) : Nat :=
  let atColumn := fun s : QuietBandColumn height => bit (s.val.testBit i)+bit (s.val.testBit (i+1))
  atColumn a + atColumn b + atColumn c

def quietBandEdge {height : Nat} (a b c : QuietBandColumn height) (label : QuietBandLabel height) : Bool :=
  quietBandTriple a b c &&
    (List.finRange height).all fun i => (quietBandPairCount a b c i.val == 3) == label.val.testBit i.val

def quietBandSlots {height : Nat} (rows : QuietBandParents height) (i : Int) : Int → Bool :=
  if h : 0 ≤ i ∧ i ≤ (height : Int) then rows ⟨i.toNat,by omega⟩ else fun _ => false

@[simp] theorem quietBandSlots_at {height : Nat} (rows : QuietBandParents height) (i : Fin (height+1)) :
    quietBandSlots rows i.val = rows i := by
  unfold quietBandSlots
  rw [dif_pos (by have := i.isLt; omega)]
  exact congrArg rows (Fin.ext (Int.toNat_ofNat i.val))

def quietBandConfig {height : Nat} (rows : QuietBandParents height) : Config :=
  interleavedRows (quietBandSlots rows)

def QuietBandParentsQuiet {height : Nat} (rows : QuietBandParents height) : Prop :=
  ∀ i x, rowLiveTriple (rows i (x-1)) (rows i x) (rows i (x+1)) = false

theorem quietBandParentsQuiet_iff_even_dead {height : Nat}
    (rule : Rule) (supported : rule = life ∨ rule = highLife) (rows : QuietBandParents height) :
    QuietBandParentsQuiet rows ↔ ∀ i x : Int, step rule (quietBandConfig rows) (x,2*i) = false := by
  have same (i x : Int) :
      step rule (quietBandConfig rows) (x,2*i) =
        rowLiveTriple (quietBandSlots rows i (x-1)) (quietBandSlots rows i x) (quietBandSlots rows i (x+1)) := by
    have here := interleavedRow_local_step rule (quietBandSlots rows) i x 0 (by decide)
    simp only [Int.add_zero] at here
    rw [quietBandConfig,here,separatedRows_lower_step,(rowTriple_dynamics rule supported ..).1]
  constructor
  · intro all i x
    rw [same]
    by_cases inside : 0 ≤ i ∧ i ≤ (height : Int)
    · simpa only [quietBandSlots,dif_pos inside] using all ⟨i.toNat,by omega⟩ x
    · simp [quietBandSlots,inside,rowLiveTriple]
  · intro all i x
    have here := all (i.val : Int) x
    rwa [same,quietBandSlots_at rows i] at here

theorem quietBand_birth (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b c d e f : Bool)
    (lower : rowLiveTriple a b c = false) (upper : rowLiveTriple d e f = false) :
    rule false (bit a+bit d+(bit b+bit e)+(bit c+bit f)) =
      (bit a+bit d+(bit b+bit e)+(bit c+bit f) == 3) := by
  rcases supported with rfl | rfl
  <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f
  <;> simp [rowLiveTriple] at lower upper <;> decide

theorem quietBandEdge_iff {height : Nat} (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (rows : QuietBandParents height) (x : Int) (label : QuietBandLabel height) :
    quietBandEdge (quietBandColumn rows (x-1)) (quietBandColumn rows x) (quietBandColumn rows (x+1)) label = true ↔
      (∀ i, rowLiveTriple (rows i (x-1)) (rows i x) (rows i (x+1)) = false) ∧
      (∀ i : Fin height, step rule (quietBandConfig rows) (x,2*(i.val : Int)+1) = label.val.testBit i.val) := by
  let a := quietBandColumn rows (x-1)
  let b := quietBandColumn rows x
  let c := quietBandColumn rows (x+1)
  have quiet : quietBandTriple a b c = true ↔
      ∀ i, rowLiveTriple (rows i (x-1)) (rows i x) (rows i (x+1)) = false := by
    rw [quietBandTriple_iff]
    simp only [a,b,c,quietBandColumn_bit]
  have reads (clean : quietBandTriple a b c = true) (i : Fin height) :
      step rule (quietBandConfig rows) (x,2*(i.val : Int)+1) = (quietBandPairCount a b c i.val == 3) := by
    let low : Fin (height+1) := i.castSucc
    let up : Fin (height+1) := i.succ
    have lo : quietBandSlots rows (i.val : Int) = rows low := quietBandSlots_at rows low
    have hi : quietBandSlots rows ((i.val : Int)+1) = rows up := by
      have coord : ((up.val : Nat) : Int) = (i.val : Int)+1 := by rfl
      rw [← coord,quietBandSlots_at]
    rw [quietBandConfig,interleavedRow_local_step rule _ _ _ 1 (by decide),separatedRows_middle_step,lo,hi]
    have value (y : Int) : bit (rows low y)+bit (rows up y) =
        bit ((quietBandColumn rows y).val.testBit i.val)+bit ((quietBandColumn rows y).val.testBit (i.val+1)) :=
      by rw [← quietBandColumn_bit rows y low,← quietBandColumn_bit rows y up]; rfl
    simp only [quietBandPairCount,a,b,c,← value]
    exact quietBand_birth rule supported _ _ _ _ _ _ (quiet.mp clean low) (quiet.mp clean up)
  change (quietBandTriple a b c && _) = true ↔ _
  simp only [Bool.and_eq_true_iff,List.all_eq_true,mem_finRange,true_implies,beq_iff_eq]
  constructor
  · rintro ⟨clear,labelled⟩
    exact ⟨quiet.mp clear,fun i => (reads clear i).trans (labelled i)⟩
  · rintro ⟨clear,labelled⟩
    have verified := quiet.mpr clear
    exact ⟨verified,fun i => (reads verified i).symm.trans (labelled i)⟩

def QuietBandCrop {height : Nat} (rule : Rule) (word : List (QuietBandLabel height))
    (rows : QuietBandParents height) : Prop :=
  QuietBandParentsQuiet rows ∧ ∀ (j : Fin word.length) (i : Fin height),
    step rule (quietBandConfig rows) (j.val,2*(i.val : Int)+1) = word[j.val].val.testBit i.val

def QuietBandAccepts {height : Nat} (word : List (QuietBandLabel height)) : Prop :=
  ∃ finish, finish ∈ windowRun quietBandEdge (windowPairs (2^(height+1))) word

theorem quietBandAccepts_of_crop {height : Nat} (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (word : List (QuietBandLabel height)) (rows : QuietBandParents height) (crop : QuietBandCrop rule word rows) :
    QuietBandAccepts word := by
  have law (j : Fin word.length) : quietBandEdge (quietBandColumn rows ((j.val : Int)-1))
      (quietBandColumn rows j.val) (quietBandColumn rows ((j.val : Int)+1)) word[j.val] = true :=
    (quietBandEdge_iff rule supported rows _ _).mpr ⟨fun i => crop.1 i _,crop.2 j⟩
  obtain ⟨suffix,finish,path⟩ := windowPath_of_columns quietBandEdge (quietBandColumn rows) 0 word
    (by simpa only [Int.zero_add] using law)
  exact ⟨finish,path.end_mem _ (windowPairs_complete _)⟩

/-- The typed crop alphabet tracks every shared output, for any number of rows.
    A path synthesizes common finite parent slots for both planar rules. -/
theorem quietBandAccepts_realizes {height : Nat} (word : List (QuietBandLabel height)) (accepted : QuietBandAccepts word) :
    ∃ rows : QuietBandParents height,
      (∀ i x, x < -1 ∨ (word.length : Int) < x → rows i x = false) ∧
      ∀ rule : Rule, (rule = life ∨ rule = highLife) → QuietBandCrop rule word rows := by
  obtain ⟨finish,present⟩ := accepted
  obtain ⟨columns,clipped,path⟩ := windowRun_finite_columns quietBandEdge 0 0 word finish present
  let rows : QuietBandParents height := fun i x => (columns x).val.testBit i.val
  refine ⟨rows,?_,?_⟩
  · intro i x out
    change (columns x).val.testBit i.val = false
    rw [clipped x out]
    simp
  · intro rule supported
    constructor
    · intro i x
      apply (quietBandTriple_iff (columns (x-1)) (columns x) (columns (x+1))).mp ?_ i
      by_cases inside : 0 ≤ x ∧ x < (word.length : Int)
      · let j : Fin word.length := ⟨x.toNat,by omega⟩
        have atColumn : (j.val : Int) = x := Int.toNat_of_nonneg inside.1
        have verified := path j
        rw [atColumn] at verified
        exact (Bool.and_eq_true_iff.mp verified).1
      · by_cases left : x < 0
        · simp [quietBandTriple,clipped (x-1) (by omega)]
        · simp [quietBandTriple,clipped (x+1) (by omega)]
    · intro j
      apply ((quietBandEdge_iff rule supported rows j.val word[j.val]).mp ?_).2
      simpa only [rows,quietBandColumn_read] using path j

theorem quietBandCrop_iff_window {height : Nat} (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (word : List (QuietBandLabel height)) :
    (∃ rows, QuietBandCrop rule word rows) ↔ QuietBandAccepts word := by
  constructor
  · rintro ⟨rows,crop⟩
    exact quietBandAccepts_of_crop rule supported word rows crop
  · intro accepted
    obtain ⟨rows,_,verified⟩ := quietBandAccepts_realizes word accepted
    exact ⟨rows,verified rule supported⟩

end CVLab

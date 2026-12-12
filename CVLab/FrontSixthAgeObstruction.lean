import CVLab.FrontSixthAllAges

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Obstruction

open FrontFifth.History (phaseOf baseAge ShortCode)
open FrontFifth.History.ShortTail (Profile output)

/-- Three out of four late ages admit a pair distinguished only there.
    The phase-one pair uses HighLife. The other two use Life. -/
def center (b : Nat) (i : Fin 3) : Nat := 61 + 4*b + i.val

def signalRule (i : Fin 3) : Bool := decide (i.val = 0)

def shape (i : Fin 3) : Profile :=
  let h : Fin 7 := if i.val = 0 then 4 else 5
  ⟨h,⟨0,Nat.zero_lt_succ _⟩⟩

private theorem shape_bounds (i : Fin 3) : 4 ≤ (shape i).1.val ∧ (shape i).1.val ≤ 5 := by
  revert i
  decide

private def phase (i : Fin 3) (r : Fin 6) : Fin 4 :=
  ⟨(i.val+r.val)%4,Nat.mod_lt _ (by decide)⟩

private def replay (rule : Bool) (p : Fin 4) (c : ShortCode) : Signature :=
  packedKey p (replayWidth rule p) c

private theorem replay_eq (rule : Bool) (p : Fin 4) (c : ShortCode) :
    replay rule p c = key rule (baseAge p) c :=
  packedKey_exact rule p _ (fun _ => rfl) c

/- Only a six-age window around the center needs physical replay.
    Its local time r=1 is the center. -/
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem window (i : Fin 3) (r : Fin 6) (rule : Bool) :
    (r.val ≠ 1 ∨ rule ≠ signalRule i) →
    key rule (baseAge (phase i r)) (output (shape i) (5+2*r.val)) =
      key rule (baseAge (phase i r)) (output (shape i) (3+2*r.val)) := by
  rw [← replay_eq,← replay_eq,← beq_iff_eq]
  revert i r rule
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem atCenter (i : Fin 3) :
    (key (signalRule i) (baseAge (phase i 1)) (output (shape i) 7)).2[0].2 = false ∧
    (key (signalRule i) (baseAge (phase i 1)) (output (shape i) 5)).2[0].2 = true := by
  rw [← replay_eq,← replay_eq]
  revert i
  decide +kernel

private theorem phase_window (b : Nat) (i : Fin 3) (r : Fin 6) :
    phaseOf (center b i - 1 + r.val) = phase i r := by
  apply Fin.ext
  change (center b i-1+r.val-28)%4 = (i.val+r.val)%4
  unfold center
  omega

private theorem before_window (i : Fin 3) (x : Nat) (small : x ≤ 4) :
    output (shape i) x = output (shape i) 0 := by
  have eq : x - (shape i).1.val = 0 := Nat.sub_eq_zero_of_le (Nat.le_trans small (shape_bounds i).1)
  simp only [output,dif_pos (by omega : x < 15),dif_pos (by decide : 0 < 15),eq,Nat.zero_sub]

private theorem outside (b : Nat) (i : Fin 3) (v : Nat) (rule : Bool)
    (miss : v ≠ center b i ∨ rule ≠ signalRule i) :
    key rule (baseAge (phaseOf v)) (output (shape i) (2*v-1-(2*center b i-8))) =
      key rule (baseAge (phaseOf v)) (output (shape i) (2*v-1-(2*center b i-6))) := by
  have old : 61 ≤ center b i := by unfold center; omega
  by_cases early : v < center b i - 1
  · rw [before_window i _ (by omega),before_window i (2*v-1-(2*center b i-6)) (by omega)]
  by_cases late : center b i + 5 ≤ v
  · rw [output_cap (shape i) (2*v-1-(2*center b i-8)) (2*v-1-(2*center b i-6)) (by omega)]
  let r : Fin 6 := ⟨v-(center b i-1), by omega⟩
  have time : v = center b i-1+r.val := by dsimp only [r]; omega
  have other : r.val ≠ 1 ∨ rule ≠ signalRule i := by
    rcases miss with age | high
    · exact .inl (by omega)
    · exact .inr high
  rw [show 2*v-1-(2*center b i-8) = 5+2*r.val by omega,
    show 2*v-1-(2*center b i-6) = 3+2*r.val by omega,
    time,phase_window]
  exact window i r rule other

private def testForm (b : Nat) (i : Fin 3) (on : Bool) : Form :=
  .reset (2*center b i - if on then 6 else 8) (shape i)

private theorem fits (b : Nat) (i : Fin 3) (space : 2*center b i < width) (on : Bool) :
    (testForm b i on).Valid width := by
  have := shape_bounds i
  have : 61 ≤ center b i := by unfold center; omega
  simp only [testForm,Form.Valid]
  split <;> omega

/-- The two inputs have the same physical width and differ by a shift
    of two cells at the left endpoint of a single live run. -/
def specimen (b : Nat) (i : Fin 3) (space : 2*center b i < width) (on : Bool) : Word :=
  let f := testForm b i on
  let ok := fits b i space on
  ⟨width,⟨number f,number_bound _ ok⟩,by rw [unpack_number _ ok]; exact ok⟩

private theorem apply_specimen (b : Nat) (i : Fin 3) (space : 2*center b i < width)
    (on : Bool) (q : BlockProgram rule v) (late : 60 ≤ v) (code : CompactCode rule v) :
    (specimen b i space on).apply q late code =
      .inr (q.catalog.index (output (shape i) (2*v-1-(2*center b i-if on then 6 else 8)))) := by
  have form : (specimen b i space on).form = testForm b i on :=
    unpack_number _ (fits b i space on)
  rw [Word.apply,form]
  rfl

theorem blind (b : Nat) (i : Fin 3) (space : 2*center b i < width)
    (q : BlockProgram rule v) (late : 60 ≤ v) (miss : v ≠ center b i ∨ rule ≠ signalRule i)
    (code : CompactCode rule v) :
    (specimen b i space false).apply q late code = (specimen b i space true).apply q late code := by
  rw [apply_specimen,apply_specimen]
  apply congrArg Sum.inr
  apply q.catalog.entry_injective
  rw [q.catalog.entry_index,q.catalog.entry_index]
  exact outside b i v rule miss

private theorem firstBit (q : BlockProgram rule v) (late : 60 ≤ v) (i : Fin 3)
    (n : Nat) (future : Int → Bool) :
    (q.catalog.decode late (.inr (q.catalog.index (output (shape i) n))) future 0).2 =
      (key rule (baseAge (phaseOf v)) (output (shape i) n)).2[0].2 := by
  change (q.catalog.decode late (q.catalog.compress (.inr (output (shape i) n))) future 0).2 = _
  rw [q.catalog.decode_compress,← key_reduce rule (t := v) (by omega),
    key_at rule v _ 0 (by change 0 < 7-0; decide)]
  rfl

/-- At the sole distinguishing rule and age the sixth line at the
    cut recovers the chosen flag, for every external past and future. -/
theorem visible (b : Nat) (i : Fin 3) (space : 2*center b i < width)
    (q : BlockProgram (signalRule i) (center b i)) (late : 60 ≤ center b i)
    (past future : Int → Bool) (on : Bool) :
    ((specimen b i space on).decode q late past future 0).2 = on := by
  have atPhase : phaseOf (center b i) = phase i 1 := by
    simpa only [show center b i-1+(1 : Fin 6).val = center b i by
      change center b i-1+1 = _
      omega] using phase_window b i 1
  rw [Word.decode,apply_specimen,firstBit,atPhase]
  cases on with
  | false =>
    rw [show 2*center b i-1-(2*center b i-if false then 6 else 8) = 7 by
      change 2*center b i-1-(2*center b i-8) = 7
      omega]
    exact (atCenter i).1
  | true =>
    rw [show 2*center b i-1-(2*center b i-if true then 6 else 8) = 5 by
      change 2*center b i-1-(2*center b i-6) = 5
      omega]
    exact (atCenter i).2

/-- A list is chosen once from the width. At each listed age the
    observer may inspect the complete six-line action under both rules,
    including every prior history, continuation and relative offset. -/
def Determines (width : Nat) (tests : List Nat) : Prop :=
  ∀ a b : Word, a.width = width → b.width = width →
    (∀ v ∈ tests, ∀ rule (q : BlockProgram rule v) (late : 60 ≤ v) past future offset,
      a.decode q late past future offset = b.decode q late past future offset) →
    a.Eqv b

/-- Every center that fits the width is individually indispensable. -/
theorem required (complete : Determines width tests)
    (b : Nat) (i : Fin 3) (space : 2*center b i < width) : center b i ∈ tests := by
  apply Classical.byContradiction
  intro skipped
  have same : (specimen b i space false).Eqv (specimen b i space true) := by
    apply complete _ _ rfl rfl
    intro v member rule q late past future offset
    have away : v ≠ center b i := by rintro rfl; exact skipped member
    rw [Word.decode,Word.decode,blind b i space q late (.inl away)]
  have late : 60 ≤ center b i := by unfold center; omega
  let q := BlockProgram.prepare (t := center b i)
    (Compiled.prepare (signalRule i) (phaseOf (center b i)))
  let blank : Int → Bool := fun _ => false
  have eq := ((Word.eqv_iff _ _).mp same).2 _ _ q late blank blank 0
  have bit := congrArg Prod.snd eq
  rw [visible,visible] at bit
  exact (by decide : false ≠ true) bit

/-- A nonadaptive test therefore needs linearly many distinct ages,
    even if each observation returns the full functions for both rules. -/
theorem lower (complete : Determines width tests) (room : 8*g+120 ≤ width) :
    3*g ≤ tests.length := by
  let time := fun j : Fin (3*g) => center (j.val/3) ⟨j.val%3,Nat.mod_lt _ (by decide)⟩
  have unique : ((List.finRange (3*g)).map time).Nodup := by
    apply List.pairwise_map.mpr
    apply (finRange_distinct _).imp
    intro i j ne eq
    apply ne
    apply Fin.ext
    change time i = time j at eq
    simp only [time,center] at eq
    omega
  have members : ∀ v ∈ (List.finRange (3*g)).map time, v ∈ tests := by
    intro v member
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
    apply required complete
    simp only [center]
    omega
  simpa only [List.length_map,List.length_finRange] using
    nodup_length_of_subset _ _ unique members

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Obstruction

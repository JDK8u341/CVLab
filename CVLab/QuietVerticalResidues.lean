import CVLab.QuietVerticalSignatures

namespace CVLab

theorem quietVerticalRaw_read {width : Nat} (parent : QuietVerticalParent width) (i : Nat) :
    quietVerticalRead parent ((i : Int)-1) = parent.val.testBit i := by
  simp only [quietVerticalRead,Int.sub_add_cancel,middleValue,readBits_nat]

theorem quietVerticalSignature_raw {width : Nat} (parent : QuietVerticalParent width) (i : Nat) :
    quietVerticalSignature parent i =
      bit (parent.val.testBit i) + bit (parent.val.testBit (i+1)) + bit (parent.val.testBit (i+2)) := by
  have middle : quietVerticalRead parent i = parent.val.testBit (i+1) := by
    simpa only [Int.natCast_succ,Int.add_sub_cancel] using quietVerticalRaw_read parent (i+1)
  have last : quietVerticalRead parent ((i : Int)+1) = parent.val.testBit (i+2) := by
    have align : ((i+2 : Nat) : Int)-1 = (i : Int)+1 := by omega
    simpa only [align] using quietVerticalRaw_read parent (i+2)
  rw [quietVerticalSignature,quietVerticalRaw_read,middle,last]

theorem quietVerticalQuiet_iff_bound {width : Nat} (parent : QuietVerticalParent width) :
    quietVerticalQuiet parent = true ↔ ∀ i : Fin width, quietVerticalSignature parent i.val ≤ 2 := by
  simp only [quietVerticalQuiet, List.all_eq_true,mem_finRange,true_implies,Bool.not_eq_true']
  have sums : ∀ a b c : Bool, rowLiveTriple a b c = false ↔ bit a + bit b + bit c ≤ 2 := by decide
  exact forall_congr' (fun i => sums _ _ _)

private def rawDifference {width : Nat} (a b : QuietVerticalParent width) (i : Nat) : Int :=
  (bit (a.val.testBit i) : Int) - bit (b.val.testBit i)

private theorem rawDifference_zero_iff {width : Nat} (a b : QuietVerticalParent width) (i : Nat) :
    rawDifference a b i = 0 ↔ a.val.testBit i = b.val.testBit i := by
  unfold rawDifference
  cases a.val.testBit i <;> cases b.val.testBit i <;> decide

private theorem rawDifference_positive_iff {width : Nat} (a b : QuietVerticalParent width) (i : Nat) :
    rawDifference a b i = 1 ↔ a.val.testBit i = true ∧ b.val.testBit i = false := by
  unfold rawDifference
  cases a.val.testBit i <;> cases b.val.testBit i <;> decide

private theorem rawDifference_negative_iff {width : Nat} (a b : QuietVerticalParent width) (i : Nat) :
    rawDifference a b i = -1 ↔ a.val.testBit i = false ∧ b.val.testBit i = true := by
  unfold rawDifference
  cases a.val.testBit i <;> cases b.val.testBit i <;> decide

private theorem rawDifference_bound {width : Nat} (a b : QuietVerticalParent width) (i : Nat) :
    -1 ≤ rawDifference a b i ∧ rawDifference a b i ≤ 1 := by
  unfold rawDifference
  cases a.val.testBit i <;> cases b.val.testBit i <;> decide

private theorem rawDifference_sum {width : Nat} (a b : QuietVerticalParent width) (i : Nat) :
    rawDifference a b i + rawDifference a b (i+1) + rawDifference a b (i+2) = 0 ↔
      quietVerticalSignature a i = quietVerticalSignature b i := by
  simp only [rawDifference,quietVerticalSignature_raw]
  omega

private theorem rawDifference_period {width : Nat} (a b : QuietVerticalParent width)
    (same : ∀ x : Fin width, quietVerticalSignature a x.val = quietVerticalSignature b x.val)
    (i : Nat) (inside : i < width+2) : rawDifference a b i = rawDifference a b (i%3) := by
  induction i using Nat.strongRecOn with
  | ind index ih =>
    by_cases low : index < 3
    · rw [Nat.mod_eq_of_lt low]
    · let prev := index-3
      have prior : rawDifference a b prev = rawDifference a b (prev%3) := ih prev (by dsimp [prev]; omega) (by dsimp [prev]; omega)
      have now := (rawDifference_sum a b prev).mpr (same ⟨prev,by dsimp [prev]; omega⟩)
      have next := (rawDifference_sum a b (prev+1)).mpr (same ⟨prev+1,by dsimp [prev]; omega⟩)
      rw [show prev+1+1 = prev+2 by omega,show prev+1+2 = index by dsimp [prev]; omega] at next
      have period : rawDifference a b index = rawDifference a b prev := by omega
      rw [period,prior,show prev%3 = index%3 by dsimp [prev]; omega]

/-- A raw residue is uniform if every parent cell in that residue class
    contains the stated bit. Raw index zero is the left guard cell. -/
def QuietVerticalUniform {width : Nat} (parent : QuietVerticalParent width)
    (residue : Nat) (value : Bool) : Prop :=
  ∀ i < width+2, i%3 = residue → parent.val.testBit i = value

theorem quietVerticalSignature_collision {width : Nat} (positive : 0 < width)
    (a b : QuietVerticalParent width) (different : a ≠ b)
    (same : ∀ x : Fin width, quietVerticalSignature a x.val = quietVerticalSignature b x.val) :
    ∃ r s : Fin 3, r ≠ s ∧
      QuietVerticalUniform a r.val true ∧ QuietVerticalUniform b r.val false ∧
      QuietVerticalUniform a s.val false ∧ QuietVerticalUniform b s.val true ∧
      ∀ i < width+2, i%3 ≠ r.val → i%3 ≠ s.val → a.val.testBit i = b.val.testBit i := by
  let difference := rawDifference a b
  have zeroSum : difference 0 + difference 1 + difference 2 = 0 :=
    (rawDifference_sum a b 0).mpr (same ⟨0,positive⟩)
  have nonzero : ¬ (difference 0 = 0 ∧ difference 1 = 0 ∧ difference 2 = 0) := by
    intro all
    apply different
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases inside : i < width+2
    · apply (rawDifference_zero_iff a b i).mp
      rw [rawDifference_period a b same i inside]
      have cases : i%3 = 0 ∨ i%3 = 1 ∨ i%3 = 2 := by omega
      rcases cases with k | k | k <;> rw [k] <;> first | exact all.1 | exact all.2.1 | exact all.2.2
    · have bound := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (Nat.le_of_not_gt inside)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt bound),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt bound)]
  have rises : ∃ r : Fin 3, difference r.val = 1 := by
    apply Classical.byContradiction
    intro none
    have top (i : Fin 3) : difference i.val ≤ 0 := by
      have facts := (rawDifference_bound a b i.val).2
      have other : difference i.val ≠ 1 := fun h => none ⟨i,h⟩
      change difference i.val ≤ 1 at facts
      omega
    apply nonzero
    have a := top 0
    have b := top 1
    have c := top 2
    change difference 0 ≤ 0 at a
    change difference 1 ≤ 0 at b
    change difference 2 ≤ 0 at c
    omega
  have falls : ∃ s : Fin 3, difference s.val = -1 := by
    apply Classical.byContradiction
    intro none
    have bottom (i : Fin 3) : 0 ≤ difference i.val := by
      have facts := (rawDifference_bound a b i.val).1
      have other : difference i.val ≠ -1 := fun h => none ⟨i,h⟩
      change -1 ≤ difference i.val at facts
      omega
    apply nonzero
    have a := bottom 0
    have b := bottom 1
    have c := bottom 2
    change 0 ≤ difference 0 at a
    change 0 ≤ difference 1 at b
    change 0 ≤ difference 2 at c
    omega
  obtain ⟨r,increase⟩ := rises
  obtain ⟨s,decrease⟩ := falls
  have unequal : r ≠ s := by rintro rfl; omega
  have rBits (i : Nat) (inside : i < width+2) (here : i%3 = r.val) :
      a.val.testBit i = true ∧ b.val.testBit i = false := by
    apply (rawDifference_positive_iff a b i).mp
    rwa [rawDifference_period a b same i inside,here]
  have sBits (i : Nat) (inside : i < width+2) (here : i%3 = s.val) :
      a.val.testBit i = false ∧ b.val.testBit i = true := by
    apply (rawDifference_negative_iff a b i).mp
    rwa [rawDifference_period a b same i inside,here]
  refine ⟨r,s,unequal,fun i h k => (rBits i h k).1,fun i h k => (rBits i h k).2,
    fun i h k => (sBits i h k).1,fun i h k => (sBits i h k).2,?_⟩
  intro i inside rAbsent sAbsent
  apply (rawDifference_zero_iff a b i).mp
  rw [rawDifference_period a b same i inside]
  change difference (i%3) = 0
  have rBound := r.isLt
  have sBound := s.isLt
  have remainders :
      (r.val = 0 ∧ s.val = 1 ∧ i%3 = 2) ∨ (r.val = 0 ∧ s.val = 2 ∧ i%3 = 1) ∨
      (r.val = 1 ∧ s.val = 0 ∧ i%3 = 2) ∨ (r.val = 1 ∧ s.val = 2 ∧ i%3 = 0) ∨
      (r.val = 2 ∧ s.val = 0 ∧ i%3 = 1) ∨ (r.val = 2 ∧ s.val = 1 ∧ i%3 = 0) := by
    have ne : r.val ≠ s.val := fun eq => unequal (Fin.ext eq)
    omega
  rcases remainders with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;>
    rw [a] at increase <;> rw [b] at decrease <;> rw [c] <;> omega

def QuietVerticalCanonical {width : Nat} (parent : QuietVerticalParent width) : Prop :=
  ¬ ∃ r s : Fin 3, r.val < s.val ∧ QuietVerticalUniform parent r.val true ∧ QuietVerticalUniform parent s.val false

theorem quietVerticalCanonical_injective {width : Nat} (positive : 0 < width)
    (a b : QuietVerticalParent width) (aCanon : QuietVerticalCanonical a) (bCanon : QuietVerticalCanonical b)
    (same : ∀ x : Fin width, quietVerticalSignature a x.val = quietVerticalSignature b x.val) : a = b := by
  apply Classical.byContradiction
  intro different
  obtain ⟨r,s,unequal,ar,br,as₀,bs,_⟩ := quietVerticalSignature_collision positive a b different same
  rcases Nat.lt_or_gt_of_ne (fun h => unequal (Fin.ext h)) with before | after
  · exact aCanon ⟨r,s,before,ar,as₀⟩
  · exact bCanon ⟨s,r,after,bs,br⟩

private def quietVerticalExchange {width : Nat} (parent : QuietVerticalParent width) (r s : Fin 3) :
    QuietVerticalParent width :=
  ⟨packBits (fun i => if i%3 = r.val then false else if i%3 = s.val then true else parent.val.testBit i)
      0 (width+2),packBits_bound _ _⟩

private theorem quietVerticalExchange_bit {width : Nat} (parent : QuietVerticalParent width) (r s : Fin 3)
    (i : Nat) (fits : i < width+2) :
    (quietVerticalExchange parent r s).val.testBit i =
      if i%3 = r.val then false else if i%3 = s.val then true else parent.val.testBit i := by
  simp [quietVerticalExchange,testBit_packBits,fits]

private def residueDelta (r s : Fin 3) (residue : Nat) : Int :=
  if residue = r.val then 1 else if residue = s.val then -1 else 0

private theorem three_residue_sum (f : Nat → Int) (i : Nat) :
    f (i%3) + f ((i+1)%3) + f ((i+2)%3) = f 0 + f 1 + f 2 := by
  have shape : (i%3 = 0 ∧ (i+1)%3 = 1 ∧ (i+2)%3 = 2) ∨
      (i%3 = 1 ∧ (i+1)%3 = 2 ∧ (i+2)%3 = 0) ∨
      (i%3 = 2 ∧ (i+1)%3 = 0 ∧ (i+2)%3 = 1) := by omega
  rcases shape with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> rw [a,b,c] <;> omega

private theorem quietVerticalExchange_signature {width : Nat} (parent : QuietVerticalParent width)
    (r s : Fin 3) (before : r.val < s.val)
    (one : QuietVerticalUniform parent r.val true) (zero : QuietVerticalUniform parent s.val false) :
    ∀ x : Fin width, quietVerticalSignature parent x.val =
      quietVerticalSignature (quietVerticalExchange parent r s) x.val := by
  have unequal : r.val ≠ s.val := Nat.ne_of_lt before
  have atBit (i : Nat) (inside : i < width+2) :
      rawDifference parent (quietVerticalExchange parent r s) i = residueDelta r s (i%3) := by
    unfold rawDifference residueDelta
    rw [quietVerticalExchange_bit parent r s i inside]
    by_cases first : i%3 = r.val
    · simp [first,one i inside first,bit]
    · by_cases second : i%3 = s.val
      · simp [first,second,Ne.symm unequal,zero i inside second,bit]
      · simp [first,second]
  intro x
  apply (rawDifference_sum _ _ _).mp
  have bound := x.isLt
  rw [atBit x.val (by omega),atBit (x.val+1) (by omega),atBit (x.val+2) (by omega),three_residue_sum]
  exact (by decide : ∀ (a b : Fin 3), a.val ≠ b.val →
    residueDelta a b 0 + residueDelta a b 1 + residueDelta a b 2 = 0) r s unequal

private def quietVerticalResidueKey {width : Nat} (parent : QuietVerticalParent width) : Nat :=
  4*bit (parent.val.testBit 0) + 2*bit (parent.val.testBit 1) + bit (parent.val.testBit 2)

private theorem quietVerticalExchange_decreases {width : Nat} (positive : 0 < width)
    (parent : QuietVerticalParent width) (r s : Fin 3) (inverted : r.val < s.val)
    (one : QuietVerticalUniform parent r.val true) (zero : QuietVerticalUniform parent s.val false) :
    quietVerticalResidueKey (quietVerticalExchange parent r s) < quietVerticalResidueKey parent := by
  have rBound := r.isLt
  have sBound := s.isLt
  have indexed : (r.val = 0 ∧ s.val = 1) ∨ (r.val = 0 ∧ s.val = 2) ∨ (r.val = 1 ∧ s.val = 2) := by omega
  have atOne : parent.val.testBit r.val = true :=
    one r.val (by omega) (Nat.mod_eq_of_lt rBound)
  have atZero : parent.val.testBit s.val = false :=
    zero s.val (by omega) (Nat.mod_eq_of_lt sBound)
  unfold quietVerticalResidueKey
  rw [quietVerticalExchange_bit parent r s 0 (by omega),
    quietVerticalExchange_bit parent r s 1 (by omega),quietVerticalExchange_bit parent r s 2 (by omega)]
  rcases indexed with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;>
    rw [a] at atOne <;> rw [b] at atZero <;>
    simp [a,b,atOne,atZero,bit] <;> omega

theorem quietVerticalCanonical_exists {width : Nat} (positive : 0 < width)
    (parent : QuietVerticalParent width) (quiet : quietVerticalQuiet parent = true) :
    ∃ canon : QuietVerticalParent width, QuietVerticalCanonical canon ∧ quietVerticalQuiet canon = true ∧
      ∀ x : Fin width, quietVerticalSignature parent x.val = quietVerticalSignature canon x.val := by
  generalize key : quietVerticalResidueKey parent = k
  induction k using Nat.strongRecOn generalizing parent with
  | ind k ih =>
    by_cases clean : QuietVerticalCanonical parent
    · exact ⟨parent,clean,quiet,fun _ => rfl⟩
    · have inverted : ∃ r s : Fin 3, r.val < s.val ∧
          QuietVerticalUniform parent r.val true ∧ QuietVerticalUniform parent s.val false :=
        Classical.not_not.mp clean
      obtain ⟨r,s,before,one,zero⟩ := inverted
      let next := quietVerticalExchange parent r s
      have same := quietVerticalExchange_signature parent r s before one zero
      have nextQuiet : quietVerticalQuiet next = true := by
        apply (quietVerticalQuiet_iff_bound next).mpr
        intro x
        rw [← same x]
        exact (quietVerticalQuiet_iff_bound parent).mp quiet x
      have advances := quietVerticalExchange_decreases positive parent r s before one zero
      rw [key] at advances
      obtain ⟨canon,canonical,quietCanon,fromNext⟩ := ih _ advances _ nextQuiet rfl
      exact ⟨canon,canonical,quietCanon,fun x => (same x).trans (fromNext x)⟩

def quietVerticalUniformCheck {width : Nat} (parent : QuietVerticalParent width)
    (residue : Nat) (value : Bool) : Bool :=
  (List.range (width+2)).all fun i => if i%3 = residue then parent.val.testBit i == value else true

theorem quietVerticalUniformCheck_iff {width : Nat} (parent : QuietVerticalParent width)
    (residue : Nat) (value : Bool) :
    quietVerticalUniformCheck parent residue value = true ↔ QuietVerticalUniform parent residue value := by
  simp only [quietVerticalUniformCheck,QuietVerticalUniform,List.all_eq_true,List.mem_range]
  constructor
  · intro checks i inside valid
    exact beq_iff_eq.mp (by simpa only [if_pos valid] using checks i inside)
  · intro checks i inside
    split
    · rename_i exactResidue
      exact beq_iff_eq.mpr (checks i inside exactResidue)
    · rfl

def quietVerticalInversionCheck {width : Nat} (parent : QuietVerticalParent width) : Bool :=
  (List.finRange 3).any fun r => (List.finRange 3).any fun s =>
    decide (r.val < s.val) && quietVerticalUniformCheck parent r.val true && quietVerticalUniformCheck parent s.val false

theorem quietVerticalInversionCheck_iff {width : Nat} (parent : QuietVerticalParent width) :
    quietVerticalInversionCheck parent = true ↔
      ∃ r s : Fin 3, r.val < s.val ∧ QuietVerticalUniform parent r.val true ∧ QuietVerticalUniform parent s.val false := by
  simp only [quietVerticalInversionCheck,List.any_eq_true,mem_finRange,true_and,Bool.and_eq_true_iff,
    decide_eq_true_eq,quietVerticalUniformCheck_iff,and_assoc]

theorem quietVerticalInversionCheck_canonical {width : Nat} (parent : QuietVerticalParent width) :
    quietVerticalInversionCheck parent = false ↔ QuietVerticalCanonical parent := by
  rw [Bool.eq_false_iff]
  exact not_congr (quietVerticalInversionCheck_iff parent)

end CVLab

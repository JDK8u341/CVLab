import CVLab.QuietVerticalSignatureCount

namespace CVLab

def quietRawRows (length : Nat) : List Nat :=
  (List.range (2^length)).filter fun mask =>
    (List.range (length-2)).all fun i =>
      !(rowLiveTriple (mask.testBit i) (mask.testBit (i+1)) (mask.testBit (i+2)))

private def RawQuiet (length mask : Nat) : Prop :=
  ∀ i, i+2 < length → rowLiveTriple (mask.testBit i) (mask.testBit (i+1)) (mask.testBit (i+2)) = false

private theorem quietRawRows_mem (length mask : Nat) :
    mask ∈ quietRawRows length ↔ mask < 2^length ∧ RawQuiet length mask := by
  simp only [quietRawRows,List.mem_filter,List.mem_range,List.all_eq_true,Bool.not_eq_true',RawQuiet]
  constructor <;> rintro ⟨bound,clean⟩ <;> exact ⟨bound,fun i h => clean i (by omega)⟩

private theorem quietRawRows_nodup (length : Nat) : (quietRawRows length).Nodup :=
  (List.nodup_range).filter _

private def prependMask (length headBits mask : Nat) : Nat := (mask <<< length) ||| headBits

private theorem prependMask_low {length headBits mask i : Nat} (within : i < length) :
    (prependMask length headBits mask).testBit i = headBits.testBit i := by
  simp [prependMask,Nat.testBit_or,Nat.testBit_shiftLeft,show ¬length ≤ i by omega]

private theorem prependMask_high {length headBits mask : Nat} (bound : headBits < 2^length) (i : Nat) :
    (prependMask length headBits mask).testBit (i+length) = mask.testBit i := by
  have outside := Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : length ≤ i+length))
  simp [prependMask,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow outside]

private theorem prependMask_shift {length headBits mask : Nat} (bound : headBits < 2^length) :
    prependMask length headBits mask >>> length = mask := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight]
  simpa only [Nat.add_comm] using prependMask_high (mask := mask) bound i

private theorem prependMask_small {length code mask n : Nat} (low : code < 2^length) :
    prependMask length code mask < 2^(n+length) ↔ mask < 2^n := by
  constructor
  · intro bound
    have digits : prependMask length code mask / (2^length) < 2^n :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rwa [← Nat.pow_add])
    rw [← Nat.shiftRight_eq_div_pow,prependMask_shift low] at digits
    exact digits
  · intro bound
    apply Nat.or_lt_two_pow
    · rw [Nat.shiftLeft_eq,Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right bound (Nat.two_pow_pos _)
    · exact Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) (by omega))

private theorem prependMask_quiet {length code mask n : Nat}
    (positive : 0 < length) (short : length ≤ 3) (low : code < 2^length)
    (guard : code.testBit (length-1) = false) :
    RawQuiet (n+length) (prependMask length code mask) ↔ RawQuiet n mask := by
  have high (j : Nat) (late : length ≤ j) : (prependMask length code mask).testBit j = mask.testBit (j-length) := by
    have exactIndex : j-length+length = j := by omega
    simpa only [exactIndex] using prependMask_high (mask := mask) low (j-length)
  have border : (prependMask length code mask).testBit (length-1) = false :=
    (prependMask_low (by omega)).trans guard
  constructor
  · intro quiet i inside
    obtain checked := quiet (i+length) (by omega)
    rw [prependMask_high low i,show i+length+1 = (i+1)+length by omega,
      prependMask_high low (i+1),show i+length+2 = (i+2)+length by omega,prependMask_high low (i+2)] at checked
    exact checked
  · intro quiet i inside
    by_cases late : length ≤ i
    · rw [high i late,high (i+1) (by omega),high (i+2) (by omega)]
      simpa only [show i-length+1 = i+1-length by omega,show i-length+2 = i+2-length by omega] using
        quiet (i-length) (by omega)
    · have crossing : i = length-1 ∨ i+1 = length-1 ∨ i+2 = length-1 := by omega
      rcases crossing with first | second | third
      · simp [first,border,rowLiveTriple]
      · simp [second,border,rowLiveTriple]
      · simp [third,border,rowLiveTriple]

private theorem prependMask_parts (mask length : Nat) :
    prependMask length (mask % 2^length) (mask >>> length) = mask := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases low : i < length
  · rw [prependMask_low low]
    simp [Nat.testBit_mod_two_pow,low]
  · have align : i-length+length = i := by omega
    have read := prependMask_high (mask := mask >>> length) (Nat.mod_lt mask (Nat.two_pow_pos length)) (i-length)
    simpa only [align,Nat.testBit_shiftRight,Nat.add_comm length (i-length)] using read

private theorem raw_bits_prefix (mask : Nat) (quiet : rowLiveTriple (mask.testBit 0) (mask.testBit 1) (mask.testBit 2) = false) :
    mask % 2 = 0 ∨ mask % 4 = 1 ∨ mask % 8 = 3 := by
  let low : Fin 8 := ⟨mask%8,Nat.mod_lt _ (by decide)⟩
  have read (i : Nat) (inside : i < 3) : low.val.testBit i = mask.testBit i := by
    change (mask % 2^3).testBit i = _
    rw [Nat.testBit_mod_two_pow,decide_eq_true inside,Bool.true_and]
  have lowQuiet : rowLiveTriple (low.val.testBit 0) (low.val.testBit 1) (low.val.testBit 2) = false := by
    rwa [read 0 (by decide),read 1 (by decide),read 2 (by decide)]
  have exhaustive := (by decide : ∀ x : Fin 8, rowLiveTriple (x.val.testBit 0) (x.val.testBit 1) (x.val.testBit 2) = false →
    x.val%2 = 0 ∨ x.val%4 = 1 ∨ x.val = 3) low lowQuiet
  change (mask%8)%2 = 0 ∨ (mask%8)%4 = 1 ∨ mask%8 = 3 at exhaustive
  omega

private def prependRows (length code tail : Nat) : List Nat :=
  (quietRawRows tail).map (prependMask length code)

private theorem prependRows_mem {length code tail : Nat}
    (positive : 0 < length) (short : length ≤ 3) (low : code < 2^length)
    (guard : code.testBit (length-1) = false) {mask : Nat} :
    mask ∈ prependRows length code tail ↔ mask ∈ quietRawRows (tail+length) ∧ mask % 2^length = code := by
  have tailCheck (raw : Nat) : prependMask length code raw ∈ quietRawRows (tail+length) ↔ raw ∈ quietRawRows tail := by
    rw [quietRawRows_mem,quietRawRows_mem,prependMask_small low,prependMask_quiet positive short low guard]
  have codeRead (raw : Nat) : prependMask length code raw % 2^length = code := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases inside : i < length
    · simp [inside,prependMask_low inside]
    · have power := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (Nat.le_of_not_gt inside)
      simp [inside,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le low power)]
  constructor
  · intro present
    obtain ⟨raw,quiet,rfl⟩ := List.mem_map.mp present
    exact ⟨(tailCheck raw).mpr quiet,codeRead raw⟩
  · rintro ⟨quiet,codeIs⟩
    have same : prependMask length code (mask >>> length) = mask := by
      rw [← codeIs,prependMask_parts]
    have check : prependMask length code (mask >>> length) ∈ quietRawRows (tail+length) := by rwa [same]
    exact List.mem_map.mpr ⟨mask >>> length,(tailCheck (mask >>> length)).mp check,same⟩

private theorem prependRows_nodup {length code : Nat} (tail : Nat) (low : code < 2^length) :
    (prependRows length code tail).Nodup := by
  apply List.pairwise_map.mpr
  apply (quietRawRows_nodup tail).imp
  intro a b different same
  apply different
  have shifted := congrArg (fun raw : Nat => raw >>> length) same
  simpa only [prependMask_shift low] using shifted

/-- The legal raw words split at their first dead bit, within the first
    three positions. -/
theorem quietRawRows_recurrence (n : Nat) :
    (quietRawRows (n+3)).length =
      (quietRawRows (n+2)).length + (quietRawRows (n+1)).length + (quietRawRows n).length := by
  let zero := prependRows 1 0 (n+2)
  let one := prependRows 2 1 (n+1)
  let two := prependRows 3 3 n
  let choices := zero ++ one ++ two
  have first {mask : Nat} : mask ∈ zero ↔ mask ∈ quietRawRows (n+3) ∧ mask % 2 = 0 :=
    prependRows_mem (by decide) (by decide) (by decide) (by decide)
  have second {mask : Nat} : mask ∈ one ↔ mask ∈ quietRawRows (n+3) ∧ mask % 4 = 1 :=
    prependRows_mem (by decide) (by decide) (by decide) (by decide)
  have third {mask : Nat} : mask ∈ two ↔ mask ∈ quietRawRows (n+3) ∧ mask % 8 = 3 :=
    prependRows_mem (by decide) (by decide) (by decide) (by decide)
  have members (mask : Nat) : mask ∈ quietRawRows (n+3) ↔ mask ∈ choices := by
    constructor
    · intro present
      have clean := (quietRawRows_mem _ _).mp present
      rcases raw_bits_prefix mask (clean.2 0 (by omega)) with a | b | c
      · exact List.mem_append_left _ (List.mem_append_left _ (first.mpr ⟨present,a⟩))
      · exact List.mem_append_left _ (List.mem_append_right _ (second.mpr ⟨present,b⟩))
      · exact List.mem_append_right _ (third.mpr ⟨present,c⟩)
    · intro present
      rcases List.mem_append.mp present with earlier | last
      · rcases List.mem_append.mp earlier with earlier | later
        · exact (first.mp earlier).1
        · exact (second.mp later).1
      · exact (third.mp last).1
  have unique : choices.Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨prependRows_nodup _ (by decide),prependRows_nodup _ (by decide),?_⟩,
      prependRows_nodup _ (by decide),?_⟩
    · intro a fromLeft b fromRight same
      subst b
      have x := (first.mp fromLeft).2
      have y := (second.mp fromRight).2
      omega
    · intro a fromLeft b fromRight same
      subst b
      have z := (third.mp fromRight).2
      rcases List.mem_append.mp fromLeft with earlier | later
      · have x := (first.mp earlier).2
        omega
      · have y := (second.mp later).2
        omega
  have cardinal : (quietRawRows (n+3)).length = choices.length :=
    Nat.le_antisymm (nodup_length_of_subset _ _ (quietRawRows_nodup _) (fun mask => (members mask).mp))
      (nodup_length_of_subset _ _ unique (fun mask => (members mask).mpr))
  simpa only [choices,zero,one,two,prependRows,List.length_append,List.length_map] using cardinal

theorem quietRawRows_initial :
    (quietRawRows 0).length = 1 ∧ (quietRawRows 1).length = 2 ∧ (quietRawRows 2).length = 4 := by
  decide +kernel

theorem quietVerticalLegalParents_count (width : Nat) :
    (quietVerticalLegalParents width).length = (quietRawRows (width+2)).length := by
  let entries := (quietVerticalLegalParents width).map Fin.val
  have same (parent : QuietVerticalParent width) :
      quietVerticalQuiet parent = true ↔ RawQuiet (width+2) parent.val := by
    rw [quietVerticalQuiet_iff_bound]
    have triple : ∀ a b c : Bool, (bit a + bit b + bit c ≤ 2) ↔ rowLiveTriple a b c = false := by decide
    constructor
    · intro safe i fits
      have check := safe ⟨i,by omega⟩
      change quietVerticalSignature parent (i : Int) ≤ 2 at check
      rw [quietVerticalSignature_raw] at check
      exact (triple _ _ _).mp check
    · intro raw i
      rw [quietVerticalSignature_raw]
      exact (triple _ _ _).mpr (raw i.val (by have := i.isLt; omega))
  have members (mask : Nat) : mask ∈ entries ↔ mask ∈ quietRawRows (width+2) := by
    rw [quietRawRows_mem]
    constructor
    · intro listed
      obtain ⟨parent,present,rfl⟩ := List.mem_map.mp listed
      exact ⟨parent.isLt,(same parent).mp (List.mem_filter.mp present).2⟩
    · rintro ⟨range,check⟩
      let p : QuietVerticalParent width := ⟨mask,range⟩
      exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨mem_finRange p,(same p).mpr check⟩,rfl⟩
  have unique : entries.Nodup := by
    apply List.pairwise_map.mpr
    apply ((finRange_distinct _).filter quietVerticalQuiet).imp
    intro a b different equal
    exact different (Fin.ext equal)
  have count : entries.length = (quietRawRows (width+2)).length :=
    Nat.le_antisymm (nodup_length_of_subset _ _ unique (fun p => (members p).mp))
      (nodup_length_of_subset _ _ (quietRawRows_nodup _) (fun p => (members p).mpr))
  simpa only [entries,List.length_map] using count

/-- Three consecutive counts can be advanced with two integer additions. -/
def quietRawCountWindow (n : Nat) : Nat × Nat × Nat :=
  Nat.rec (1,2,4) (fun _ counts => (counts.2.1,counts.2.2,counts.2.2+counts.2.1+counts.1)) n

theorem quietRawCountWindow_exact (n : Nat) :
    quietRawCountWindow n =
      ((quietRawRows n).length,(quietRawRows (n+1)).length,(quietRawRows (n+2)).length) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    let previous := quietRawCountWindow n
    change (previous.2.1,previous.2.2,previous.2.2+previous.2.1+previous.1) =
      ((quietRawRows (n+1)).length,(quietRawRows (n+2)).length,(quietRawRows (n+3)).length)
    dsimp only [previous]
    rw [ih,quietRawRows_recurrence n]

def quietVerticalSignatureCountValue (width : Nat) : Nat :=
  (quietRawCountWindow width).2.2 -
    (2^(quietVerticalResidueCount width 0) + 2^(quietVerticalResidueCount width 1) +
      2^(quietVerticalResidueCount width 2) - 2)

theorem quietVerticalSignatureCountValue_exact (width : Nat) (positive : 0 < width) :
    quietVerticalSignatureCountValue width = (quietVerticalSignatures width).length := by
  rw [quietVerticalSignatureCountValue,quietRawCountWindow_exact,
    quietVerticalSignatures_count width positive,quietVerticalLegalParents_count width]

end CVLab

import CVLab.ColumnSeamLanes

namespace CVLab.CausalColumnSeam

open UniformRows.PackedParity (inputWord inputWord_bit)

private def countLow (a b c : Nat) : Nat := a ^^^ b ^^^ c

private def countHigh (a b c : Nat) : Nat := (a &&& b) ||| ((a ^^^ b) &&& c)

private def countMasks (delay : Nat) : List Nat :=
  let dim := 2*delay+3
  (List.finRange (1+2*delay)).flatMap fun j =>
    let a := inputWord dim j.val
    let b := inputWord dim (j.val+1)
    let c := inputWord dim (j.val+2)
    [countLow a b c,countHigh a b c]

private theorem port_bound (delay : Nat) (p : Port 1 delay) : p.toNat < 2^(2*delay+3) := by
  rw [show 2*delay+3 = 1+2*delay+2 by omega]
  exact p.isLt

private theorem mask_count (delay : Nat) (p : Port 1 delay) (j : Fin (1+2*delay)) :
    let x := inputWord (2*delay+3) j.val
    let y := inputWord (2*delay+3) (j.val+1)
    let z := inputWord (2*delay+3) (j.val+2)
    ContiguousSeam.signature p j =
      bit ((countLow x y z).testBit p.toNat) + 2*bit ((countHigh x y z).testBit p.toNat) := by
  have truth : ∀ a b c : Bool,
      tripleCount a b c = bit (Bool.xor (Bool.xor a b) c) +
        2*bit ((a && b) || (Bool.xor a b && c)) := by decide +kernel
  have slot := j.isLt
  have d₀ : j.val < 2*delay+3 := by omega
  have d₁ : j.val+1 < 2*delay+3 := by omega
  have d₂ : j.val+2 < 2*delay+3 := by omega
  simp only [countLow,countHigh,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,
    inputWord_bit _ _ _ d₀ (port_bound delay p),inputWord_bit _ _ _ d₁ (port_bound delay p),
    inputWord_bit _ _ _ d₂ (port_bound delay p)]
  exact truth _ _ _

private theorem mask_members (delay : Nat) (j : Fin (1+2*delay)) :
    let x := inputWord (2*delay+3) j.val
    let y := inputWord (2*delay+3) (j.val+1)
    let z := inputWord (2*delay+3) (j.val+2)
    countLow x y z ∈ countMasks delay ∧ countHigh x y z ∈ countMasks delay :=
  ⟨List.mem_flatMap.mpr ⟨j,mem_finRange j,List.mem_cons_self⟩,
    List.mem_flatMap.mpr ⟨j,mem_finRange j,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

private theorem signature_of_masks (delay : Nat) (a b : Port 1 delay)
    (same : ∀ m ∈ countMasks delay, m.testBit a.toNat = m.testBit b.toNat)
    (j : Fin (1+2*delay)) : ContiguousSeam.signature a j = ContiguousSeam.signature b j := by
  rw [mask_count delay a j,mask_count delay b j,same _ (mask_members delay j).1,same _ (mask_members delay j).2]

private theorem masks_of_signature (delay : Nat) (a b : Port 1 delay)
    (same : ∀ j, ContiguousSeam.signature a j = ContiguousSeam.signature b j) :
    ∀ m ∈ countMasks delay, m.testBit a.toNat = m.testBit b.toNat := by
  intro m listed
  obtain ⟨j,_,one⟩ := List.mem_flatMap.mp listed
  have eq := same j
  rw [mask_count delay a j,mask_count delay b j] at eq
  have bit_pair : ∀ u v x y : Bool,
      bit u+2*bit v = bit x+2*bit y → u = x ∧ v = y := by decide +kernel
  have sameBits := bit_pair _ _ _ _ eq
  rcases List.mem_cons.mp one with rfl | rest
  · exact sameBits.1
  · have eq := List.mem_singleton.mp rest
    rw [eq]
    exact sameBits.2

private def homogeneous (masks : List Nat) (active : Nat) : Bool :=
  masks.all fun mask => let covered := active &&& mask; covered == 0 || covered == active

private theorem homogeneous_sound (masks : List Nat) (active a b : Nat)
    (yes : homogeneous masks active = true)
    (left : active.testBit a = true) (right : active.testBit b = true) :
    ∀ m ∈ masks, m.testBit a = m.testBit b := by
  intro m found
  have split := List.all_eq_true.mp yes m found
  rcases Bool.or_eq_true_iff.mp split with zero | full
  · have bits (i : Nat) (seen : active.testBit i = true) : m.testBit i = false := by
      simpa only [Nat.testBit_and,seen,Bool.true_and,Nat.zero_testBit] using
        congrArg (fun s : Nat => s.testBit i) (beq_iff_eq.mp zero)
    exact (bits a left).trans (bits b right).symm
  · have bits (i : Nat) (seen : active.testBit i = true) : m.testBit i = true := by
      simpa only [Nat.testBit_and,seen,Bool.true_and] using
        congrArg (fun s : Nat => s.testBit i) (beq_iff_eq.mp full)
    exact (bits a left).trans (bits b right).symm

/-- Split a set of seam assignments along the probe responses until
    each resulting group has a constant vector of local counts. -/
private def checkPartitions (masks : List Nat) : List Nat → Nat → Bool
  | [], active => homogeneous masks active
  | test::remaining, active =>
    if homogeneous masks active then true
    else
      let live := active &&& test
      let dead := active ^^^ live
      checkPartitions masks remaining live && checkPartitions masks remaining dead

private theorem partitions_sound (masks probes : List Nat) (active a b : Nat)
    (checked : checkPartitions masks probes active = true)
    (left : active.testBit a = true) (right : active.testBit b = true)
    (same : ∀ test ∈ probes, test.testBit a = test.testBit b) :
    ∀ m ∈ masks, m.testBit a = m.testBit b := by
  induction probes generalizing active with
  | nil => exact homogeneous_sound masks active a b checked left right
  | cons test tail ih =>
    unfold checkPartitions at checked
    split at checked
    · rename_i yes
      exact homogeneous_sound masks active a b yes left right
    · obtain ⟨live,dead⟩ := Bool.and_eq_true_iff.mp checked
      have sameTest := same test List.mem_cons_self
      have rest : ∀ t ∈ tail, Nat.testBit t a = Nat.testBit t b :=
        fun t seen => same t (List.mem_cons_of_mem _ seen)
      cases signal : test.testBit a
      · have other := sameTest.symm.trans signal
        apply ih _ dead
        · simp [Nat.testBit_xor,Nat.testBit_and,left,signal]
        · simp [Nat.testBit_xor,Nat.testBit_and,right,other]
        · exact rest
      · have other := sameTest.symm.trans signal
        apply ih _ live
        · simp [Nat.testBit_and,left,signal]
        · simp [Nat.testBit_and,right,other]
        · exact rest

def allAssignments (delay : Nat) : Nat := 2^(2^(2*delay+3))-1

private theorem all_lanes (delay : Nat) (p : Port 1 delay) :
    (allAssignments delay).testBit p.toNat = true := by
  rw [allAssignments,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact port_bound delay p

/-- The response partition is checked independently of the local replays. -/
def checkResponses (delay : Nat) (responses : List Nat) : Bool :=
  checkPartitions (countMasks delay) responses (allAssignments delay)

private theorem homogeneous_zero (masks : List Nat) : homogeneous masks 0 = true := by
  apply List.all_eq_true.mpr
  intro mask _
  simp

private theorem partitions_zero (masks probes : List Nat) :
    checkPartitions masks probes 0 = true := by
  cases probes <;> simp [checkPartitions,homogeneous_zero]

/-- The nonempty regions induced by a fixed prefix of the available response masks. -/
def responseRegions : List Nat → Nat → List Nat
  | [], active => [active]
  | test::remaining, active =>
    let live := active &&& test
    let dead := active ^^^ live
    if live = 0 then responseRegions remaining dead
    else if dead = 0 then responseRegions remaining live
    else responseRegions remaining live ++ responseRegions remaining dead

def checkRegions (delay : Nat) (later regions : List Nat) : Bool :=
  regions.all (checkPartitions (countMasks delay) later)

theorem checkRegions_append (delay : Nat) (later left right : List Nat) :
    checkRegions delay later (left++right) =
      (checkRegions delay later left && checkRegions delay later right) :=
  List.all_append

private theorem partitions_append (masks first later : List Nat) (active : Nat)
    (checked : (responseRegions first active).all (checkPartitions masks later) = true) :
    checkPartitions masks (first++later) active = true := by
  induction first generalizing active with
  | nil => simpa [responseRegions] using checked
  | cons test tail ih =>
    simp only [List.cons_append,checkPartitions]
    split
    · rfl
    · apply Bool.and_eq_true_iff.mpr
      let live := active &&& test
      let dead := active ^^^ live
      change checkPartitions masks (tail++later) live = true ∧
        checkPartitions masks (tail++later) dead = true
      change (if live = 0 then responseRegions tail dead
        else if dead = 0 then responseRegions tail live
        else responseRegions tail live ++ responseRegions tail dead).all (checkPartitions masks later) = true at checked
      by_cases l : live = 0
      · rw [if_pos l] at checked
        exact ⟨by rw [l,partitions_zero],ih dead checked⟩
      by_cases d : dead = 0
      · rw [if_neg l,if_pos d] at checked
        exact ⟨ih live checked,by rw [d,partitions_zero]⟩
      rw [if_neg l,if_neg d,List.all_append,Bool.and_eq_true_iff] at checked
      exact ⟨ih live checked.1,ih dead checked.2⟩

/-- A long probe check can be verified independently inside each region
    induced by the prefix responses, then assembled without re-evaluation. -/
theorem checkResponses_of_regions (delay : Nat) (first later regions : List Nat)
    (exact : responseRegions first (allAssignments delay) = regions)
    (checked : checkRegions delay later regions = true) :
    checkResponses delay (first++later) = true := by
  apply partitions_append
  rw [exact]
  exact checked

def checkProbes (delay : Nat) (high : Bool) (patterns : List Nat) : Bool :=
  checkResponses delay (patterns.map (sampleLanes delay high))

theorem row_separation_of_probes (delay : Nat) (high : Bool) (patterns : List Nat)
    (checked : checkProbes delay high patterns = true)
    (a b : Port 1 delay)
    (same : ∀ probe, readout (probeRule high) delay (signal (height := 1) (delay := delay) a) probe 0 =
      readout (probeRule high) delay (signal (height := 1) (delay := delay) b) probe 0) :
    ∀ j, ContiguousSeam.signature a j = ContiguousSeam.signature b j := by
  apply signature_of_masks delay a b
  apply partitions_sound _ _ _ _ _ checked (all_lanes delay a) (all_lanes delay b)
  intro test member
  obtain ⟨pattern,_,rfl⟩ := List.mem_map.mp member
  rw [sampleLanes_exact,sampleLanes_exact]
  exact same (sampleProbeAt delay 0 pattern)

theorem code_iff_of_probes (delay : Nat) (high : Bool) (patterns : List Nat)
    (checked : checkProbes delay high patterns = true)
    {height : Nat} (positive : 0 < height) {Code : Type} (encode : Port height delay → Code) :
    ExactCutCode (bankAccepts (probeRule high) delay) (bankAccepts (probeRule high) delay) encode ↔
      ∀ a b, encode a = encode b → ∀ i, ContiguousSeam.signature a i = ContiguousSeam.signature b i :=
  exact_of_row_separation _ _ (row_separation_of_probes delay high patterns checked) positive encode

theorem bits_lower_of_probes (delay : Nat) (high : Bool) (patterns : List Nat)
    (checked : checkProbes delay high patterns = true) (height bits : Nat)
    (positive : 0 < height) (enough : 2 ≤ height+2*delay) (encode : Port height delay → Fin (2^bits))
    (exact : ExactCutCode (bankAccepts (probeRule high) delay) (bankAccepts (probeRule high) delay) encode) :
    height+2*delay+2 ≤ bits := by
  have rule : probeRule high = life ∨ probeRule high = highLife := by
    cases high
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact ContiguousSeam.contiguous_bits_lower _ rule _ _ enough encode
    ((ContiguousSeam.exact_code_iff _ rule _).mpr ((code_iff_of_probes delay high patterns checked positive encode).mp exact))

def checkColumnBits (delay column : Nat) (high : Bool) (patterns : List Nat) : Bool :=
  let dim := 2*delay+3
  let masks := (List.finRange dim).map fun i => inputWord dim i.val
  checkPartitions masks (patterns.map (sampleLanesAt delay column high)) (allAssignments delay)

theorem column_bits_of_probes (delay column : Nat) (high : Bool) (patterns : List Nat)
    (checked : checkColumnBits delay column high patterns = true)
    (a b : Port 1 delay)
    (same : ∀ mask ∈ patterns,
      columnReadout (probeRule high) delay column (signal (height := 1) (delay := delay) a)
        (sampleProbeAt delay column mask) 0 =
      columnReadout (probeRule high) delay column (signal (height := 1) (delay := delay) b)
        (sampleProbeAt delay column mask) 0) : a = b := by
  have agree := partitions_sound _ _ _ _ _ checked (all_lanes delay a) (all_lanes delay b) (by
    intro sample listed
    obtain ⟨mask,present,rfl⟩ := List.mem_map.mp listed
    rw [sampleLanesAt_exact,sampleLanesAt_exact]
    exact same mask present)
  apply BitVec.eq_of_getLsbD_eq
  intro i fits
  have iFits : i < 2*delay+3 := by omega
  let j : Fin (2*delay+3) := ⟨i,iFits⟩
  have member : inputWord (2*delay+3) i ∈ (List.finRange (2*delay+3)).map (fun n => inputWord (2*delay+3) n.val) :=
    List.mem_map.mpr ⟨j,mem_finRange j,rfl⟩
  have eq := agree _ member
  rw [inputWord_bit _ _ _ iFits (port_bound delay a),inputWord_bit _ _ _ iFits (port_bound delay b)] at eq
  exact eq

def checkCountsSufficeFor (delay column : Nat) (high : Bool) (patterns : List Nat) : Bool :=
  checkPartitions (patterns.map (sampleLanesAt delay column high)) (countMasks delay) (allAssignments delay)

theorem counts_suffice_for_probes (delay column : Nat) (high : Bool) (patterns : List Nat)
    (checked : checkCountsSufficeFor delay column high patterns = true)
    (a b : Port 1 delay) (same : ∀ j, ContiguousSeam.signature a j = ContiguousSeam.signature b j)
    (mask : Nat) (listed : mask ∈ patterns) :
    columnReadout (probeRule high) delay column (signal (height := 1) (delay := delay) a)
      (sampleProbeAt delay column mask) 0 =
    columnReadout (probeRule high) delay column (signal (height := 1) (delay := delay) b)
      (sampleProbeAt delay column mask) 0 := by
  rw [← sampleLanesAt_exact,← sampleLanesAt_exact]
  exact partitions_sound _ _ _ _ _ checked (all_lanes delay a) (all_lanes delay b)
    (masks_of_signature delay a b same) _ (List.mem_map.mpr ⟨mask,listed,rfl⟩)

end CVLab.CausalColumnSeam

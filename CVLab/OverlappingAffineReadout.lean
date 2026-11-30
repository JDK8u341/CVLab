import CVLab.IndependentAffineReadout

namespace CVLab

/-- Keep a single copy of the shared coordinates. The low factor uses the
    shared coordinates at its top and the high factor uses them at its bottom. -/
def overlapReadouts {low high : Nat} (shared : Nat) (f : BitVec low → Bool) (g : BitVec high → Bool)
    (input : BitVec (low+(high-shared))) : Bool :=
  f (input.extractLsb' 0 low) && g (input.extractLsb' (low-shared) high)

theorem extract_nested {width : Nat} (input : BitVec width) (start middle offset length : Nat)
    (within : offset+length ≤ middle) :
    (input.extractLsb' start middle).extractLsb' offset length = input.extractLsb' (start+offset) length := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have inside : offset+i < middle := by omega
  simp only [BitVec.getLsbD_extractLsb',bound,inside,decide_true,Bool.true_and,Nat.add_assoc]

theorem extract_whole {width : Nat} (input : BitVec width) :
    input.extractLsb' 0 width = input := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp only [BitVec.getLsbD_extractLsb',bound,decide_true,Bool.true_and,Nat.zero_add]

def spliceBits {low high : Nat} (shared : Nat) (a : BitVec low) (b : BitVec high) :
    BitVec (low+(high-shared)) :=
  ((b.extractLsb' shared (high-shared)) ++ a).cast (Nat.add_comm _ _)

theorem spliceBits_reads {low high shared : Nat} (lower : shared ≤ low) (upper : shared ≤ high)
    (a : BitVec low) (b : BitVec high)
    (compatible : a.extractLsb' (low-shared) shared = b.extractLsb' 0 shared) :
    (spliceBits shared a b).extractLsb' 0 low = a ∧
      (spliceBits shared a b).extractLsb' (low-shared) high = b := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i inside
    simp only [spliceBits,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,BitVec.getLsbD_cast,
      inside,decide_true,Bool.true_and,Nat.zero_add,if_true]
  · apply BitVec.eq_of_getLsbD_eq
    intro i inside
    simp only [spliceBits,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,BitVec.getLsbD_cast,
      inside,decide_true,Bool.true_and]
    by_cases overlap : i < shared
    · have near : low-shared+i < low := by omega
      rw [if_pos near]
      have bit := congrArg (fun x : BitVec shared => x.getLsbD i) compatible
      simpa only [BitVec.getLsbD_extractLsb',overlap,decide_true,Bool.true_and,Nat.zero_add] using bit
    · have beyond : ¬ low-shared+i < low := by omega
      have highBit : low-shared+i-low < high-shared := by omega
      rw [if_neg beyond]
      simp only [BitVec.getLsbD_extractLsb',highBit,decide_true,Bool.true_and,
        show shared+(low-shared+i-low) = i by omega]

theorem overlapping_extracts_surj {low high shared : Nat} (lower : shared ≤ low) (upper : shared ≤ high)
    (a : BitVec low) (b : BitVec high)
    (compatible : a.extractLsb' (low-shared) shared = b.extractLsb' 0 shared) :
    ∃ input : BitVec (low+(high-shared)), input.extractLsb' 0 low = a ∧
      input.extractLsb' (low-shared) high = b :=
  ⟨spliceBits shared a b,spliceBits_reads lower upper a b compatible⟩

theorem overlapping_extracts_inj {low high shared : Nat} (lower : shared ≤ low) (upper : shared ≤ high)
    (a b : BitVec (low+(high-shared)))
    (lo : a.extractLsb' 0 low = b.extractLsb' 0 low)
    (hi : a.extractLsb' (low-shared) high = b.extractLsb' (low-shared) high) :
    a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i covered
  by_cases lowBit : i < low
  · have same := congrArg (fun x : BitVec low => x.getLsbD i) lo
    simpa only [BitVec.getLsbD_extractLsb',lowBit,decide_true,Bool.true_and,Nat.zero_add] using same
  · have offset : i-(low-shared) < high := by omega
    have index : (low-shared)+(i-(low-shared)) = i := by omega
    have same := congrArg (fun x : BitVec high => x.getLsbD (i-(low-shared))) hi
    simpa only [BitVec.getLsbD_extractLsb',offset,decide_true,Bool.true_and,index] using same

theorem period_projects {n m : Nat} (whole : BitVec n → Bool) (part : BitVec m → Bool)
    (project : BitVec n → BitVec m)
    (linearity : ∀ a b, project (a ^^^ b) = project a ^^^ project b)
    (extension : ∀ p, part p = true ↔ ∃ x, whole x = true ∧ project x = p)
    (delta : BitVec n) (period : ∀ x, whole (x ^^^ delta) = whole x) :
    ∀ p, part (p ^^^ project delta) = part p := by
  have move (p : BitVec m) (accepted : part p = true) : part (p ^^^ project delta) = true := by
    obtain ⟨x,actual,reads⟩ := (extension p).mp accepted
    apply (extension _).mpr
    exact ⟨x ^^^ delta,(period x).trans actual,by rw [linearity,reads]⟩
  intro p
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun accepted => ?_,move p⟩
  simpa only [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero] using move (p ^^^ project delta) accepted

theorem lowReadout_extends {low high shared : Nat} (lower : shared ≤ low) (upper : shared ≤ high)
    (f : BitVec low → Bool) (g : BitVec high → Bool)
    (highTotal : ∀ port : BitVec shared, ∃ b, g b = true ∧ b.extractLsb' 0 shared = port)
    (a : BitVec low) :
    f a = true ↔ ∃ input, overlapReadouts shared f g input = true ∧ input.extractLsb' 0 low = a := by
  constructor
  · intro accepted
    obtain ⟨b,hb,agrees⟩ := highTotal (a.extractLsb' (low-shared) shared)
    obtain ⟨input,readsLow,readsHigh⟩ := overlapping_extracts_surj lower upper a b agrees.symm
    exact ⟨input,by simp only [overlapReadouts,readsLow,readsHigh,accepted,hb,Bool.and_self],readsLow⟩
  · rintro ⟨input,accepted,rfl⟩
    exact (Bool.and_eq_true_iff.mp accepted).1

theorem highReadout_extends {low high shared : Nat} (lower : shared ≤ low) (upper : shared ≤ high)
    (f : BitVec low → Bool) (g : BitVec high → Bool)
    (lowTotal : ∀ port : BitVec shared, ∃ a, f a = true ∧ a.extractLsb' (low-shared) shared = port)
    (b : BitVec high) :
    g b = true ↔ ∃ input, overlapReadouts shared f g input = true ∧ input.extractLsb' (low-shared) high = b := by
  constructor
  · intro accepted
    obtain ⟨a,ha,agrees⟩ := lowTotal (b.extractLsb' 0 shared)
    obtain ⟨input,readsLow,readsHigh⟩ := overlapping_extracts_surj lower upper a b agrees
    exact ⟨input,by simp only [overlapReadouts,readsLow,readsHigh,ha,accepted,Bool.and_self],readsHigh⟩
  · rintro ⟨input,accepted,rfl⟩
    exact (Bool.and_eq_true_iff.mp accepted).2

/-- Complete interfaces transmit every local accepting assignment. An XOR
    period of the combined readout therefore projects to periods of both
    factors, including across a nonempty common interface. -/
theorem no_period_overlappingReadouts {low high shared : Nat} (lower : shared ≤ low) (upper : shared ≤ high)
    (f : BitVec low → Bool) (g : BitVec high → Bool) (rf : NoXorPeriod f) (rg : NoXorPeriod g)
    (lowTotal : ∀ port : BitVec shared, ∃ a, f a = true ∧ a.extractLsb' (low-shared) shared = port)
    (highTotal : ∀ port : BitVec shared, ∃ b, g b = true ∧ b.extractLsb' 0 shared = port) :
    NoXorPeriod (overlapReadouts shared f g) := by
  intro delta unchanged
  have lowZero := rf (delta.extractLsb' 0 low)
    (period_projects (overlapReadouts shared f g) f (fun x => x.extractLsb' 0 low)
      (fun _ _ => BitVec.extractLsb'_xor) (lowReadout_extends lower upper f g highTotal) delta unchanged)
  have highZero := rg (delta.extractLsb' (low-shared) high)
    (period_projects (overlapReadouts shared f g) g (fun x => x.extractLsb' (low-shared) high)
      (fun _ _ => BitVec.extractLsb'_xor) (highReadout_extends lower upper f g lowTotal) delta unchanged)
  apply overlapping_extracts_inj lower upper delta (0#(low+(high-shared)))
  · rw [BitVec.extractLsb'_zero]
    exact lowZero
  · rw [BitVec.extractLsb'_zero]
    exact highZero

theorem affineReadoutWidth_iff {width : Nat} (accepts : BitVec width → Bool)
    (rigid : NoXorPeriod accepts) (summary : Nat) :
    (∃ encode : BitVec width → BitVec summary, ∃ decode : BitVec summary → Bool,
      (∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0) ∧
      (∀ input, decode (encode input) = accepts input)) ↔ width ≤ summary := by
  constructor
  · rintro ⟨encode,decode,affine,reads⟩
    exact no_period_affine_readout_lower _ rigid encode affine decode reads
  · intro enough
    refine ⟨fun input => input.setWidth summary,fun bits => accepts (bits.setWidth width),?_,?_⟩
    · intro a b
      apply BitVec.eq_of_getLsbD_eq
      intro i inside
      simp [BitVec.getLsbD_setWidth,BitVec.getLsbD_xor]
    · intro bits
      have roundTrip : (bits.setWidth summary).setWidth width = bits := by
        apply BitVec.eq_of_getLsbD_eq
        intro i inside
        have inSummary : i < summary := Nat.lt_of_lt_of_le inside enough
        simp only [BitVec.getLsbD_setWidth,inside,inSummary,decide_true,Bool.true_and]
      exact congrArg accepts roundTrip

structure CompleteEnds {width : Nat} (size : Nat) (readout : BitVec width → Bool) : Prop where
  low : ∀ port : BitVec size, ∃ input, readout input = true ∧ input.extractLsb' 0 size = port
  high : ∀ port : BitVec size, ∃ input, readout input = true ∧ input.extractLsb' (width-size) size = port

theorem CompleteEnds.lowPort {width size shared : Nat} {readout : BitVec width → Bool}
    (ends : CompleteEnds size readout) (small : shared ≤ size)
    (port : BitVec shared) : ∃ input, readout input = true ∧ input.extractLsb' 0 shared = port := by
  let padded := ((0#(size-shared)) ++ port).cast (by omega : size-shared+shared = size)
  obtain ⟨input,good,readPort⟩ := ends.low padded
  refine ⟨input,good,?_⟩
  have agree := congrArg (fun x : BitVec size => x.extractLsb' 0 shared) readPort
  dsimp only at agree
  rw [extract_nested input 0 size 0 shared (by omega),Nat.zero_add] at agree
  rw [agree]
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  simp only [padded,BitVec.getLsbD_extractLsb',BitVec.getLsbD_cast,BitVec.getLsbD_append,
    inside,decide_true,Bool.true_and,Nat.zero_add,if_true]

theorem CompleteEnds.highPort {width size shared : Nat} {readout : BitVec width → Bool}
    (ends : CompleteEnds size readout) (small : shared ≤ size) (fits : size ≤ width)
    (port : BitVec shared) : ∃ input, readout input = true ∧ input.extractLsb' (width-shared) shared = port := by
  let padded := (port ++ (0#(size-shared))).cast (by omega : shared+(size-shared) = size)
  obtain ⟨input,good,readPort⟩ := ends.high padded
  refine ⟨input,good,?_⟩
  have agree := congrArg (fun x : BitVec size => x.extractLsb' (size-shared) shared) readPort
  dsimp only at agree
  rw [extract_nested input (width-size) size (size-shared) shared (by omega),
    show width-size+(size-shared) = width-shared by omega] at agree
  rw [agree]
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  simp only [padded,BitVec.getLsbD_extractLsb',BitVec.getLsbD_cast,BitVec.getLsbD_append,
    inside,decide_true,Bool.true_and,show ¬ size-shared+i < size-shared by omega,
    if_false,Nat.add_sub_cancel_left]

theorem overlappingReadouts_completeEnds {low high size shared : Nat}
    (lower : size ≤ low) (upper : size ≤ high) (small : shared ≤ size)
    (f : BitVec low → Bool) (g : BitVec high → Bool)
    (left : CompleteEnds size f) (right : CompleteEnds size g) :
    CompleteEnds size (overlapReadouts shared f g) := by
  have lowFit : shared ≤ low := Nat.le_trans small lower
  have highFit : shared ≤ high := Nat.le_trans small upper
  constructor
  · intro port
    obtain ⟨a,good,readPort⟩ := left.low port
    obtain ⟨input,allGood,reads⟩ :=
      (lowReadout_extends lowFit highFit f g (right.lowPort small) a).mp good
    refine ⟨input,allGood,?_⟩
    have extracted := congrArg (fun x : BitVec low => x.extractLsb' 0 size) reads
    dsimp only at extracted
    rwa [extract_nested input 0 low 0 size (by omega),Nat.zero_add,readPort] at extracted
  · intro port
    obtain ⟨b,good,readPort⟩ := right.high port
    obtain ⟨input,allGood,reads⟩ :=
      (highReadout_extends lowFit highFit f g (left.highPort small lower) b).mp good
    refine ⟨input,allGood,?_⟩
    have extracted := congrArg (fun x : BitVec high => x.extractLsb' (high-size) size) reads
    dsimp only at extracted
    rwa [extract_nested input (low-shared) high (high-size) size (by omega),readPort,
      show low-shared+(high-size) = low+(high-shared)-size by omega] at extracted

end CVLab

import CVLab.PeriodicLifeBandResidue
import CVLab.ResidueRangeCounts

namespace CVLab.PeriodicColumns

/-- The selected modulus is a shared runtime parameter, with its
binary depth checked at construction. -/
structure LifeResidueScale (depth : Nat) where
  bits : Nat
  modulus : Nat
  power : modulus = 2^bits
  covered : bits ≤ depth

def LifeResidueScale.atBits (bits : Nat) (covered : bits ≤ depth) : LifeResidueScale depth :=
  ⟨bits,2^bits,rfl,covered⟩

/-- One coordinate ordering followed by stable binary partitions. Every
modulus through the prepared depth uses the same root array and trie. -/
structure LifeSharedResidueIndex (depth : Nat) (edges : List Int) where
  regular : LifeEndpointIndex edges
  residues : ResidueRangeCounts.Trie
  valid : residues.Valid depth regular.entries.toList

def LifeSharedResidueIndex.prepare (depth : Nat) (edges : List Int) : LifeSharedResidueIndex depth edges :=
  let regular := LifeEndpointIndex.prepare edges
  ⟨regular,ResidueRangeCounts.Trie.build depth regular.entries.toList,
    ResidueRangeCounts.Trie.build_valid depth regular.entries.toList⟩

theorem LifeSharedResidueIndex.size (index : LifeSharedResidueIndex depth edges) :
    index.regular.entries.size = edges.length := by
  simpa using index.regular.perm.length_eq

theorem LifeSharedResidueIndex.rankBlocks_bound (index : LifeSharedResidueIndex depth edges) :
    index.residues.rankBlocks ≤ (depth*edges.length)/32+index.residues.splitCount := by
  simpa only [Array.length_toList,index.size] using ResidueRangeCounts.Trie.rankBlocks_bound index.valid

private theorem coordinate_window (regular : LifeEndpointIndex edges) (lo hi : Int) (ordered : lo ≤ hi) :
    let keys := regular.entries.toList
    let first := (regular.rank lo).index
    let last := (regular.rank hi).index
    first ≤ last ∧ last ≤ keys.length ∧
      ResidueRangeCounts.window keys first last = keys.filter (fun e => decide (lo < e ∧ e ≤ hi)) := by
  let keys := regular.entries.toList
  let first := (regular.rank lo).index
  let last := (regular.rank hi).index
  let low := fun e : Int => decide (e ≤ lo)
  let high := fun e : Int => decide (e ≤ hi)
  have lower := regular.rank_partition lo
  have upper := regular.rank_partition hi
  change first ≤ regular.entries.size ∧ keys.filter low = keys.take first ∧
    keys.filter (fun e => !(low e)) = keys.drop first at lower
  change last ≤ regular.entries.size ∧ keys.filter high = keys.take last ∧
    keys.filter (fun e => !(high e)) = keys.drop last at upper
  have prefixLength : (keys.take first).countP high = first := by
    rw [List.countP_eq_length_filter]
    have all : (keys.take first).filter high = keys.take first := by
      apply List.filter_eq_self.mpr
      intro e present
      rw [← lower.2.1] at present
      have below := decide_eq_true_eq.mp (List.mem_filter.mp present).2
      exact decide_eq_true (show e ≤ hi by omega)
    rw [all,List.length_take_of_le (by simpa [keys] using lower.1)]
  have inOrder : first ≤ last := by
    have part := (List.take_prefix first keys).countP_le (p := high)
    rw [prefixLength,List.countP_eq_length_filter,upper.2.1,
      List.length_take_of_le (by simpa [keys] using upper.1)] at part
    exact part
  refine ⟨inOrder,by simpa [keys] using upper.1,?_⟩
  change (keys.take last).drop first = keys.filter (fun e => decide (lo < e ∧ e ≤ hi))
  rw [← upper.2.1,← prefixLength,ResidueRangeCounts.filter_drop,← lower.2.2,List.filter_filter]
  apply List.filter_congr
  intro e _
  apply Bool.eq_iff_iff.mpr
  simp only [low,high,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  omega

/-- A quotient interval in one residue, with coordinate comparisons
plus packed rank lookups returned as the measured work. -/
def LifeSharedResidueIndex.readRange (index : LifeSharedResidueIndex depth edges)
    (scale : LifeResidueScale depth) (r lo hi : Int) : Bool × Nat :=
  let first := index.regular.rank (lo*scale.modulus-1)
  let last := index.regular.rank ((hi+1)*scale.modulus-1)
  let count := index.residues.query scale.bits first.index last.index r
  (decide (count.1%2 = 1),first.comparisons+last.comparisons+count.2)

def LifeResidueScale.quotients (scale : LifeResidueScale depth) (edges : List Int) (r : Int) : List Int :=
  (edges.filter (fun e => decide (e%scale.modulus = r%scale.modulus))).map (·/scale.modulus)

theorem LifeSharedResidueIndex.readRange_exact (index : LifeSharedResidueIndex depth edges)
    (scale : LifeResidueScale depth) (r lo hi : Int) (ordered : lo ≤ hi) :
    (index.readRange scale r lo hi).1 =
      decide ((scale.quotients edges r).countP (fun q => decide (lo ≤ q ∧ q ≤ hi))%2 = 1) := by
  let p : Int := scale.modulus
  have positive : 0 < p := by
    change (0 : Int) < (scale.modulus : Int)
    rw [scale.power]
    exact_mod_cast Nat.two_pow_pos scale.bits
  let a := lo*p-1
  let b := (hi+1)*p-1
  have span : a ≤ b := by
    dsimp only [a,b]
    have mul := Int.mul_le_mul_of_nonneg_right (show lo ≤ hi+1 by omega) (Int.le_of_lt positive)
    omega
  obtain ⟨orderRank,within,windowExact⟩ := coordinate_window index.regular a b span
  have count := ResidueRangeCounts.Trie.query_exact index.valid scale.bits _ _ r scale.covered orderRank within
  change decide ((index.residues.query scale.bits (index.regular.rank a).index
    (index.regular.rank b).index r).1%2 = 1) = _
  rw [count,windowExact,LifeResidueScale.quotients,List.countP_map,List.countP_filter,List.countP_filter]
  apply congrArg (fun n : Nat => decide (n%2 = 1))
  have sameCount (select : Int → Bool) : index.regular.entries.toList.countP select = edges.countP select := by
    simp only [List.countP_eq_length_filter]
    exact (index.regular.perm.filter select).length_eq
  rw [sameCount]
  apply List.countP_congr
  intro e _
  simp only [Function.comp_apply,Bool.and_eq_true,decide_eq_true_eq]
  have congruent : e%(2^scale.bits : Nat) = r%(2^scale.bits : Nat) ↔ e%p = r%p := by
    simp [p,scale.power]
  have atLeast : lo ≤ e/p ↔ lo*p ≤ e := Int.le_ediv_iff_mul_le positive
  have atMost : e/p ≤ hi ↔ e < (hi+1)*p := by
    simpa only [Int.add_mul,Int.one_mul] using (Int.ediv_le_iff_le_mul (x := e) (y := hi) positive)
  change (_ ∧ a < e ∧ e ≤ b) ↔ ((lo ≤ e/p ∧ e/p ≤ hi) ∧ e%p = r%p)
  rw [congruent,atLeast,atMost]
  dsimp only [a,b]
  omega

theorem LifeSharedResidueIndex.readRange_work (index : LifeSharedResidueIndex depth edges)
    (scale : LifeResidueScale depth) (r lo hi : Int) :
    (index.readRange scale r lo hi).2 ≤ 2*(edges.length.log2+1)+2*scale.bits := by
  have lower := index.regular.rank_comparisons (lo*scale.modulus-1)
  have upper := index.regular.rank_comparisons ((hi+1)*scale.modulus-1)
  have count := index.residues.query_reads scale.bits (index.regular.rank (lo*scale.modulus-1)).index
    (index.regular.rank ((hi+1)*scale.modulus-1)).index r
  rw [index.size] at lower upper
  simp only [readRange]
  omega

def LifeSharedResidueIndex.query (index : LifeSharedResidueIndex depth edges)
    (scale : LifeResidueScale depth) (plan : LifeMaskPlan) (j : Int) : Bool × Nat :=
  plan.queryWith (index.readRange scale j) (j/scale.modulus)

theorem LifeSharedResidueIndex.query_work (index : LifeSharedResidueIndex depth edges)
    (scale : LifeResidueScale depth) (plan : LifeMaskPlan) (j : Int) :
    (index.query scale plan j).2 ≤ plan.rangeCalls*(2*(edges.length.log2+1)+2*scale.bits) :=
  plan.queryWith_comparisons _ _ (index.readRange_work scale j) _

theorem LifeSharedResidueIndex.query_exact (index : LifeSharedResidueIndex depth edges)
    (scale : LifeResidueScale depth) (mask : Nat) (multiple : mask%scale.modulus = 0) (j : Int) :
    (index.query scale (LifeMaskPlan.compile (mask/scale.modulus)) j).1 =
      decide (edges.countP (fun e => readLifeBlock mask (j-e))%2 = 1) := by
  unfold query
  rw [LifeMaskPlan.queryWith_exact _ _ (index.readRange_exact scale _)]
  apply congrArg (fun n : Nat => decide (n%2 = 1))
  rw [LifeResidueScale.quotients,List.countP_map,List.countP_filter]
  apply List.countP_congr
  intro e _
  simp only [Function.comp_apply]
  rw [scale.power] at multiple
  rw [scale.power,readLifeBlock_quotients scale.bits mask multiple,Bool.and_comm]

private def zeroSuffix : Nat → Nat → Nat
  | 0, _ => 0
  | depth+1, mask =>
    if mask ≠ 0 ∧ mask%2 = 0 then zeroSuffix depth (mask/2)+1 else 0

private theorem zeroSuffix_bound (depth mask : Nat) : zeroSuffix depth mask ≤ depth := by
  induction depth generalizing mask with
  | zero => exact Nat.le_refl _
  | succ depth ih =>
    rw [zeroSuffix]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.zero_le _

private theorem zeroSuffix_multiple (depth mask : Nat) : mask%2^(zeroSuffix depth mask) = 0 := by
  induction depth generalizing mask with
  | zero => simp [zeroSuffix,Nat.mod_one]
  | succ depth ih =>
    rw [zeroSuffix]
    split
    · rename_i even
      obtain ⟨higher,quotient⟩ := Nat.dvd_of_mod_eq_zero (ih (mask/2))
      apply Nat.mod_eq_zero_of_dvd
      refine ⟨higher,?_⟩
      calc
        mask = (mask/2)*2 := by have split := Nat.div_add_mod mask 2; omega
        _ = (2^(zeroSuffix depth (mask/2))*higher)*2 := congrArg (·*2) quotient
        _ = 2^(zeroSuffix depth (mask/2)+1)*higher := by rw [Nat.pow_succ]; ac_rfl
    · simp [Nat.mod_one]

/-- Each clock either uses the verified ordinary reader or a quotient
plan compiled for one of the supported depths of the common index. -/
inductive SharedResidueClock (depth : Nat) : Nat → Type where
  | ordinary (clock : LifeBandClock q) : SharedResidueClock depth q
  | strided (mask : Nat) (scale : LifeResidueScale depth) (multiple : mask%scale.modulus = 0)
      (plan : LifeMaskPlan) (compiled : plan = LifeMaskPlan.compile (mask/scale.modulus)) :
      SharedResidueClock depth (mask+1)

def SharedResidueClock.prepare (depth : Nat) (index : LifeSharedResidueIndex depth edges) :
    (q : Nat) → SharedResidueClock depth q
  | 0 => .ordinary .initial
  | mask+1 =>
    let bits := zeroSuffix depth mask
    if bits = 0 then .ordinary (LifeBandClock.prepare index.regular (mask+1)) else
      let scale := LifeResidueScale.atBits bits (zeroSuffix_bound depth mask)
      let plan := LifeMaskPlan.compile (mask/scale.modulus)
      let count := index.regular.entries.size
      if plan.rangeCalls*(2*(count.log2+1)+2*bits) ≤ count then
        .strided mask scale (zeroSuffix_multiple depth mask) plan rfl
      else .ordinary (LifeBandClock.prepare index.regular (mask+1))

def SharedResidueClock.query (seed : LifeBandSeed) (index : LifeSharedResidueIndex depth seed.edges) :
    {q : Nat} → SharedResidueClock depth q → Int → Bool × Nat
  | _, .ordinary clock, j => clock.query seed index.regular j
  | _, .strided _ scale _ plan _, j => index.query scale plan j

theorem SharedResidueClock.query_exact (seed : LifeBandSeed) (index : LifeSharedResidueIndex depth seed.edges)
    (clock : SharedResidueClock depth q) (j : Int) : (clock.query seed index j).1 = seed.read q j := by
  cases clock with
  | ordinary clock => exact clock.query_exact seed index.regular j
  | strided mask scale multiple plan compiled =>
    simp only [query,compiled,index.query_exact scale mask multiple,seed.read_count,Nat.succ_ne_zero,
      if_false,Bool.false_xor,readLifeTransition]

theorem SharedResidueClock.prepared_work (seed : LifeBandSeed) (index : LifeSharedResidueIndex depth seed.edges)
    (q : Nat) (j : Int) : ((prepare depth index q).query seed index j).2 ≤
      if q = 0 then seed.edges.length.log2+1 else seed.edges.length := by
  have old := LifeBandClock.prepared_work seed index.regular q j
  rw [index.size] at old
  cases q with
  | zero => exact old
  | succ mask =>
    simp only [prepare,index.size,Nat.succ_ne_zero,if_false] at old ⊢
    split
    · exact old
    · split
      · rename_i budget
        exact Nat.le_trans (index.query_work _ _ j) budget
      · exact old

/-- Clock snapshots share the coordinate ordering and all low-bit
levels. Advancing only prepares the next clock. -/
structure SharedResidueLifeBandProgram (depth : Nat) where
  seed : LifeBandSeed
  index : LifeSharedResidueIndex depth seed.edges
  age : Nat
  clock : SharedResidueClock depth (age/2)

def SharedResidueLifeBandProgram.prepare (depth : Nat) (program : LifeBandProgram) :
    SharedResidueLifeBandProgram depth :=
  let index := LifeSharedResidueIndex.prepare depth program.seed.edges
  ⟨program.seed,index,program.age,SharedResidueClock.prepare depth index (program.age/2)⟩

def SharedResidueLifeBandProgram.advance (program : SharedResidueLifeBandProgram depth)
    (time : Nat) : SharedResidueLifeBandProgram depth :=
  let age := program.age+time
  ⟨program.seed,program.index,age,SharedResidueClock.prepare depth program.index (age/2)⟩

def SharedResidueLifeBandProgram.readBlock (program : SharedResidueLifeBandProgram depth) (j : Int) : Bool × Nat :=
  program.clock.query program.seed program.index j

def SharedResidueLifeBandProgram.decode (program : SharedResidueLifeBandProgram depth) : Config :=
  uniformBlockPlane program.age (program.age%2 == 1) (fun j => (program.readBlock j).1)

theorem SharedResidueLifeBandProgram.decode_exact (program : SharedResidueLifeBandProgram depth) :
    program.decode = (LifeBandProgram.mk program.seed program.age).decode := by
  simp only [decode,readBlock,LifeBandProgram.decode,SharedResidueClock.query_exact]

theorem SharedResidueLifeBandProgram.prepare_exact (depth : Nat) (program : LifeBandProgram) :
    (prepare depth program).decode = program.decode := by
  rw [decode_exact]
  rfl

theorem SharedResidueLifeBandProgram.advance_exact (program : SharedResidueLifeBandProgram depth) (time : Nat) :
    (program.advance time).decode = evolve life time program.decode := by
  rw [decode_exact,decode_exact program]
  exact LifeBandProgram.advance_exact ⟨program.seed,program.age⟩ time

end CVLab.PeriodicColumns

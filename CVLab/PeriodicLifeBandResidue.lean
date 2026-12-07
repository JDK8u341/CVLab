import CVLab.PeriodicLifeBandIndex

namespace CVLab.PeriodicColumns

private def residueKey (modulus : Nat) (x : Int) : Int × Int := (x%modulus,x/modulus)

private def residueLE (a b : Int × Int) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))

private theorem residueLE_trans (a b c : Int × Int) :
    residueLE a b = true → residueLE b c = true → residueLE a c = true := by
  simp only [residueLE,decide_eq_true_eq]
  omega

private theorem residueLE_total (a b : Int × Int) : (residueLE a b || residueLE b a) = true := by
  simp only [residueLE,Bool.or_eq_true,decide_eq_true_eq]
  omega

/-- One key per actual endpoint. The lexicographic ordering turns a
range in a chosen residue into a single interval of the sorted array. -/
structure LifeResidueIndex (bits : Nat) (edges : List Int) where
  modulus : Nat
  power : modulus = 2^bits
  keys : MonotoneSearch.SortedRanks residueLE (edges.map (residueKey modulus))

def LifeResidueIndex.prepare (bits : Nat) (edges : List Int) : LifeResidueIndex bits edges :=
  let modulus := 2^bits
  ⟨modulus,rfl,MonotoneSearch.SortedRanks.prepare residueLE (edges.map (residueKey modulus))
    residueLE_trans residueLE_total⟩

theorem LifeResidueIndex.size (index : LifeResidueIndex bits edges) : index.keys.entries.size = edges.length := by
  simpa using index.keys.perm.length_eq

def LifeResidueIndex.readRange (index : LifeResidueIndex bits edges) (r lo hi : Int) : Bool × Nat :=
  index.keys.oddBetween (r,lo-1) (r,hi)

/-- Mathematical view of one class. Queries use the sorted index
directly and do not allocate this filtered list. -/
def LifeResidueIndex.quotients (index : LifeResidueIndex bits edges) (r : Int) : List Int :=
  (edges.filter (fun e => decide (e%index.modulus = r))).map (·/index.modulus)

theorem LifeResidueIndex.readRange_exact (index : LifeResidueIndex bits edges) (r lo hi : Int)
    (ordered : lo ≤ hi) : (index.readRange r lo hi).1 =
      decide ((index.quotients r).countP (fun e => decide (lo ≤ e ∧ e ≤ hi))%2 = 1) := by
  rw [readRange,index.keys.oddBetween_exact _ _ (by simp [residueLE]; omega)]
  apply congrArg (fun n : Nat => decide (n%2 = 1))
  rw [quotients,List.countP_map,List.countP_map,List.countP_filter]
  apply List.countP_congr
  intro e _
  simp only [Function.comp_apply,residueKey,residueLE,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq]
  omega

theorem LifeResidueIndex.readRange_comparisons (index : LifeResidueIndex bits edges) (r lo hi : Int) :
    (index.readRange r lo hi).2 ≤ 2*(edges.length.log2+1) := by
  simpa only [readRange,index.size] using index.keys.oddBetween_comparisons (r,lo-1) (r,hi)

private theorem submask_divide (x mask bits : Nat) (multiple : mask%2^bits = 0) :
    x &&& mask = x ↔ x%2^bits = 0 ∧ (x/2^bits &&& mask/2^bits = x/2^bits) := by
  have residue := Nat.and_mod_two_pow (a := x) (b := mask) (n := bits)
  have quotient := Nat.and_div_two_pow (a := x) (b := mask) (n := bits)
  rw [multiple,Nat.and_zero] at residue
  constructor
  · intro same
    rw [same] at residue quotient
    exact ⟨residue,quotient.symm⟩
  · rintro ⟨low,high⟩
    exact (Nat.div_add_mod (x &&& mask) (2^bits)).symm.trans (by
      rw [residue,quotient,high,← low,Nat.div_add_mod])

private theorem readLifeBlock_divide (bits mask : Nat) (multiple : mask%2^bits = 0) (d : Int) :
    readLifeBlock mask d =
      (decide (d%(2^bits : Nat) = 0) && readLifeBlock (mask/2^bits) (d/(2^bits : Nat))) := by
  let p := 2^bits
  have positive : 0 < (p : Int) := by exact_mod_cast Nat.two_pow_pos bits
  change readLifeBlock mask d = (decide (d%(p : Int) = 0) && readLifeBlock (mask/p) (d/p))
  apply Bool.eq_iff_iff.mpr
  by_cases nonnegative : 0 ≤ d
  · have quotientNonnegative := Int.ediv_nonneg nonnegative (Int.le_of_lt positive)
    have residue := Int.ofNat_emod d.toNat p
    have quotient := Int.ofNat_ediv d.toNat p
    rw [Int.toNat_of_nonneg nonnegative] at residue quotient
    have castRem : d%(p : Int) = 0 ↔ d.toNat%p = 0 := by omega
    have castQuot : (d/(p : Int)).toNat = d.toNat/p := by omega
    simp only [readLifeBlock,if_pos nonnegative,if_pos quotientNonnegative,Bool.and_eq_true,
      decide_eq_true_eq,castRem,castQuot]
    exact submask_divide d.toNat mask bits multiple
  · have negative : d/(p : Int) < 0 :=
      Int.ediv_lt_of_lt_mul positive (by simp; omega)
    simp [readLifeBlock,nonnegative,show ¬ 0 ≤ d/(p : Int) by omega]

/-- A mask with zero low bits only reads endpoints from the output's
own residue. Its upper bits act on the quotient coordinates. -/
theorem readLifeBlock_quotients (bits mask : Nat) (multiple : mask%2^bits = 0) (j e : Int) :
    readLifeBlock mask (j-e) = (decide (e%(2^bits : Nat) = j%(2^bits : Nat)) &&
      readLifeBlock (mask/2^bits) (j/(2^bits : Nat)-e/(2^bits : Nat))) := by
  rw [readLifeBlock_divide bits mask multiple]
  let p : Int := (2^bits : Nat)
  have positive : 0 < p := by
    change (0 : Int) < ((2^bits : Nat) : Int)
    exact_mod_cast Nat.two_pow_pos bits
  have residue : (j-e)%p = 0 ↔ e%p = j%p :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.symm.trans ⟨Eq.symm,Eq.symm⟩
  change (decide ((j-e)%p = 0) && readLifeBlock _ ((j-e)/p)) =
    (decide (e%p = j%p) && readLifeBlock _ (j/p-e/p))
  by_cases same : e%p = j%p
  · have quot : (j-e)/p = j/p-e/p := by
      apply Int.ediv_eq_of_eq_mul_right (Int.ne_of_gt positive)
      rw [Int.mul_sub]
      have eSplit := Int.emod_add_ediv e p
      have jSplit := Int.emod_add_ediv j p
      omega
    rw [quot,decide_eq_true (residue.mpr same),decide_eq_true same]
  · have different : (j-e)%p ≠ 0 := fun zero => same (residue.mp zero)
    simp only [decide_eq_false different,decide_eq_false same,Bool.false_and]

def LifeResidueIndex.query (index : LifeResidueIndex bits edges) (plan : LifeMaskPlan) (j : Int) : Bool × Nat :=
  plan.queryWith (index.readRange (j%index.modulus)) (j/index.modulus)

theorem LifeResidueIndex.query_comparisons (index : LifeResidueIndex bits edges) (plan : LifeMaskPlan) (j : Int) :
    (index.query plan j).2 ≤ plan.rangeCalls*(2*(edges.length.log2+1)) :=
  plan.queryWith_comparisons _ _ (index.readRange_comparisons _) _

theorem LifeResidueIndex.query_exact (index : LifeResidueIndex bits edges) (mask : Nat)
    (multiple : mask%index.modulus = 0) (j : Int) :
    (index.query (LifeMaskPlan.compile (mask/index.modulus)) j).1 =
      decide (edges.countP (fun e => readLifeBlock mask (j-e))%2 = 1) := by
  unfold query
  rw [LifeMaskPlan.queryWith_exact _ _ (index.readRange_exact _)]
  apply congrArg (fun n : Nat => decide (n%2 = 1))
  rw [quotients,List.countP_map,List.countP_filter]
  apply List.countP_congr
  intro e _
  simp only [Function.comp_apply]
  rw [index.power] at multiple
  rw [index.power,readLifeBlock_quotients bits mask multiple,Bool.and_comm]

/-- The quotient plan is certified against an exact clock and modulus. -/
inductive LifeResidueClock (modulus : Nat) : Nat → Type where
  | ordinary (clock : LifeBandClock q) : LifeResidueClock modulus q
  | strided (mask : Nat) (multiple : mask%modulus = 0) (plan : LifeMaskPlan)
      (compiled : plan = LifeMaskPlan.compile (mask/modulus)) : LifeResidueClock modulus (mask+1)

def LifeResidueClock.prepare (regular : LifeEndpointIndex edges) (index : LifeResidueIndex bits edges) :
    (q : Nat) → LifeResidueClock index.modulus q
  | 0 => .ordinary .initial
  | mask+1 =>
    if multiple : mask%index.modulus = 0 then
      let plan := LifeMaskPlan.compile (mask/index.modulus)
      let count := index.keys.entries.size
      if plan.rangeCalls*(2*(count.log2+1)) ≤ count then
        .strided mask multiple plan rfl
      else .ordinary (LifeBandClock.prepare regular (mask+1))
    else .ordinary (LifeBandClock.prepare regular (mask+1))

def LifeResidueClock.query (seed : LifeBandSeed) (regular : LifeEndpointIndex seed.edges)
    (index : LifeResidueIndex bits seed.edges) :
    {q : Nat} → LifeResidueClock index.modulus q → Int → Bool × Nat
  | _, .ordinary clock, j => clock.query seed regular j
  | _, .strided _ _ plan _, j => index.query plan j

theorem LifeResidueClock.query_exact (seed : LifeBandSeed) (regular : LifeEndpointIndex seed.edges)
    (index : LifeResidueIndex bits seed.edges) (clock : LifeResidueClock index.modulus q) (j : Int) :
    (clock.query seed regular index j).1 = seed.read q j := by
  cases clock with
  | ordinary clock => exact clock.query_exact seed regular j
  | strided mask multiple plan compiled =>
    simp only [query,compiled,index.query_exact mask multiple,seed.read_count,Nat.succ_ne_zero,if_false,
      Bool.false_xor,readLifeTransition]

theorem LifeResidueClock.prepared_work (seed : LifeBandSeed) (regular : LifeEndpointIndex seed.edges)
    (index : LifeResidueIndex bits seed.edges) (q : Nat) (j : Int) :
    ((prepare regular index q).query seed regular index j).2 ≤
      if q = 0 then seed.edges.length.log2+1 else seed.edges.length := by
  have size : regular.entries.size = seed.edges.length := by simpa using regular.perm.length_eq
  have old := LifeBandClock.prepared_work seed regular q j
  rw [size] at old
  cases q with
  | zero => exact old
  | succ mask =>
    simp only [prepare,index.size,Nat.succ_ne_zero,if_false] at old ⊢
    split
    · split
      · rename_i budget
        exact Nat.le_trans (index.query_comparisons _ j) budget
      · exact old
    · exact old

private theorem LifeMaskPlan.compile_interval (mask : Nat) (flat : mask+1 = 2^(mask+1).log2) :
    LifeMaskPlan.compile mask = .range mask := by
  rw [LifeMaskPlan.compile,if_pos flat]

theorem LifeResidueClock.prepared_interval_work (seed : LifeBandSeed) (regular : LifeEndpointIndex seed.edges)
    (index : LifeResidueIndex bits seed.edges) (mask : Nat) (multiple : mask%index.modulus = 0)
    (flat : mask/index.modulus+1 = 2^(mask/index.modulus+1).log2)
    (budget : 2*(seed.edges.length.log2+1) ≤ seed.edges.length) (j : Int) :
    ((prepare regular index (mask+1)).query seed regular index j).2 ≤ 2*(seed.edges.length.log2+1) := by
  rw [prepare,dif_pos multiple]
  simp only [index.size]
  have chosen : (LifeMaskPlan.compile (mask/index.modulus)).rangeCalls *
      (2*(seed.edges.length.log2+1)) ≤ seed.edges.length := by
    simpa only [LifeMaskPlan.compile_interval _ flat,LifeMaskPlan.rangeCalls,Nat.one_mul] using budget
  rw [if_pos chosen,query]
  simpa only [LifeMaskPlan.compile_interval _ flat,LifeMaskPlan.rangeCalls,Nat.one_mul] using
    index.query_comparisons (LifeMaskPlan.compile (mask/index.modulus)) j

/-- For a two-residue index, clocks `2^(k+1)-1` need at most two rank
searches when the comparison budget selects the index. -/
theorem LifeResidueClock.prepared_powerMinusOne_work (seed : LifeBandSeed)
    (regular : LifeEndpointIndex seed.edges) (index : LifeResidueIndex 1 seed.edges) (k : Nat)
    (budget : 2*(seed.edges.length.log2+1) ≤ seed.edges.length) (j : Int) :
    ((prepare regular index (2^(k+1)-1)).query seed regular index j).2 ≤
      2*(seed.edges.length.log2+1) := by
  have time : 2^(k+1)-1 = (2^k-1)*2+1 := by
    have positive := Nat.two_pow_pos k
    rw [Nat.pow_succ,Nat.mul_two,Nat.mul_two]
    omega
  rw [time]
  apply prepared_interval_work _ _ _ _ _ _ budget
  · simpa only [index.power,Nat.pow_one] using Nat.mul_mod_left (2^k-1) 2
  · rw [index.power,Nat.pow_one,Nat.mul_div_cancel _ (by decide : 0 < 2),
      Nat.sub_add_cancel (Nat.two_pow_pos k),Nat.log2_two_pow]

/-- One prepared modulus, shared by all snapshots, with the ordinary
coordinate index as the fallback for other clocks. -/
structure ResidueLifeBandProgram (bits : Nat) where
  seed : LifeBandSeed
  regular : LifeEndpointIndex seed.edges
  residues : LifeResidueIndex bits seed.edges
  age : Nat
  clock : LifeResidueClock residues.modulus (age/2)

def ResidueLifeBandProgram.prepare (bits : Nat) (program : LifeBandProgram) : ResidueLifeBandProgram bits :=
  let regular := LifeEndpointIndex.prepare program.seed.edges
  let residues := LifeResidueIndex.prepare bits program.seed.edges
  ⟨program.seed,regular,residues,program.age,LifeResidueClock.prepare regular residues (program.age/2)⟩

def ResidueLifeBandProgram.advance (program : ResidueLifeBandProgram bits) (time : Nat) :
    ResidueLifeBandProgram bits :=
  let age := program.age+time
  ⟨program.seed,program.regular,program.residues,age,
    LifeResidueClock.prepare program.regular program.residues (age/2)⟩

def ResidueLifeBandProgram.readBlock (program : ResidueLifeBandProgram bits) (j : Int) : Bool × Nat :=
  program.clock.query program.seed program.regular program.residues j

def ResidueLifeBandProgram.decode (program : ResidueLifeBandProgram bits) : Config :=
  uniformBlockPlane program.age (program.age%2 == 1) (fun j => (program.readBlock j).1)

theorem ResidueLifeBandProgram.decode_exact (program : ResidueLifeBandProgram bits) :
    program.decode = (LifeBandProgram.mk program.seed program.age).decode := by
  simp only [decode,readBlock,LifeBandProgram.decode,LifeResidueClock.query_exact]

theorem ResidueLifeBandProgram.prepare_exact (bits : Nat) (program : LifeBandProgram) :
    (prepare bits program).decode = program.decode := by
  rw [decode_exact]
  rfl

theorem ResidueLifeBandProgram.advance_exact (program : ResidueLifeBandProgram bits) (time : Nat) :
    (program.advance time).decode = evolve life time program.decode := by
  rw [decode_exact,decode_exact program]
  exact LifeBandProgram.advance_exact ⟨program.seed,program.age⟩ time

end CVLab.PeriodicColumns

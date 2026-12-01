import CVLab.HighLifeRowDegree
import CVLab.RectangularCausalCut

namespace CVLab.UniformRows

private def put (row : Signal) (position : Int) (value : Bool) : Signal :=
  fun y => if y = position then value else row y

private theorem clear_on_core (a b : Signal) (edge : Int) (age : Nat)
    (agree : ∀ y, edge-2*(age : Int) ≤ y → y ≤ edge-2 → a y = b y) :
    rightClear a edge age = rightClear b edge age := by
  induction age with
  | zero => rfl
  | succ k ih =>
    have previous := ih (fun y left right => agree y (by omega) right)
    have blocker := replay_local true k a b (edge-((k+2 : Nat) : Int))
      (fun y left right => agree y (by omega) (by omega))
    simp only [rightClear,previous,blocker]

/-- Two of the four potentially highest-degree coefficients are mirror
    images. For that mixed choice, taking differences at the remaining two
    outer slots gives a characteristic filter times the opposite child's
    difference. Fix the two omitted slots at zero in the core row. -/
theorem high_cross_difference (core : Signal) (k : Nat) :
    let left := -(k : Int)
    let right := ((k+1 : Nat) : Int)
    let output := fun a b => replay true (k+1) (put (put core left a) right b) 0
    Bool.xor (Bool.xor (output false false) (output false true))
      (Bool.xor (output true false) (output true true)) =
        (rightClear core right k &&
          Bool.xor (replay true k (put core left false) (-1))
            (replay true k (put core left true) (-1))) := by
  let left : Int := -(k : Int)
  let right : Int := ((k+1 : Nat) : Int)
  let row (x y : Bool) := put (put core left x) right y
  let child (x : Bool) := replay true k (put core left x) (-1)
  let filter := rightClear core right k
  have side (x : Bool) :
      Bool.xor (replay true (k+1) (row x false) 0) (replay true (k+1) (row x true) 0) =
        (filter && !child x) := by
    have stable (y : Int) (before : y < right) : row x false y = row x true y := by
      simp only [row,put,if_neg (show y ≠ right by omega)]
    have difference := high_right_cofactor_exact (row x false) (row x true) right stable (k+1)
    have hit : right-((k+1 : Nat) : Int) = 0 := by simp [right]
    have changed : Bool.xor (row x false right) (row x true right) = true := by simp [row,put]
    rw [hit,changed] at difference
    have stopped : rightClear (row x false) right k = rightClear core right k := by
      apply clear_on_core
      intro y lo hi
      have notRight : y ≠ right := by omega
      have notLeft : y ≠ left := by dsimp [right,left] at *; omega
      simp only [row,put,if_neg notRight,if_neg notLeft]
    have opposite : replay true k (row x false) (right-((k+2 : Nat) : Int)) = child x := by
      have y : right-((k+2 : Nat) : Int) = -1 := by dsimp [right]; omega
      rw [y]
      apply replay_local true k
      intro z low high
      have notRight : z ≠ right := by dsimp [right]; omega
      simp only [row,put,if_neg notRight]
    simp only [rightClear,stopped,opposite,Bool.true_and] at difference
    exact difference
  change Bool.xor
      (Bool.xor (replay true (k+1) (row false false) 0) (replay true (k+1) (row false true) 0))
      (Bool.xor (replay true (k+1) (row true false) 0) (replay true (k+1) (row true true) 0)) =
    (filter && Bool.xor (child false) (child true))
  rw [side false,side true]
  cases filter <;> cases child false <;> cases child true <;> decide

/-- Pack one spatial row per word and shrink its valid range at every
    step. This is used by the characteristic search over local cores. -/
def replayBits : Nat → Nat → Nat
  | 0, w => w
  | age+1, w =>
    let before := replayBits age w
    (before >>> 1) ^^^ (before ||| (before >>> 2))

private def spatRow (base : Int) (bits : Nat) : Signal :=
  fun y => bits.testBit (y-base).toNat

theorem replayBits_sound (age : Nat) (bits : Nat) (base : Int) (i : Nat) :
    (replayBits age bits).testBit i = replay true age (spatRow base bits) (base+(i : Int)+(age : Int)) := by
  induction age generalizing i with
  | zero =>
    have index : (base+(i : Int)+(0 : Nat)-(base : Int)).toNat = i := by
      simp [show base+(i : Int)-base = (i : Int) by omega]
    exact congrArg bits.testBit index.symm
  | succ t ih =>
    have ruleOr (a b c : Bool) : law true a b c = Bool.xor b (a || c) := by
      cases a <;> cases b <;> cases c <;> decide +kernel
    simp only [replayBits,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,ih,replay,tick,ruleOr]
    rw [show base+(i : Int)+((t+1 : Nat) : Int)-1 = base+(i : Int)+(t : Int) by omega,
      show base+(i : Int)+((t+1 : Nat) : Int) = base+((1+i : Nat) : Int)+(t : Int) by omega,
      show base+((1+i : Nat) : Int)+(t : Int)+1 = base+((2+i : Nat) : Int)+(t : Int) by omega]

def prefixClear : Nat → Nat → Bool
  | 0, w => !w.testBit 0
  | depth+1, w => prefixClear depth (w >>> 2) && !(replayBits (depth+1) w).testBit 0

private def coreBase (edge : Int) (radius : Nat) : Int := edge-2*(radius : Int)-2

theorem prefixClear_exact (edge : Int) (radius bits : Nat) :
    prefixClear radius bits = rightClear (spatRow (coreBase edge radius) bits) edge (radius+1) := by
  induction radius generalizing bits with
  | zero =>
    have zero : (edge-((0+2 : Nat) : Int)-coreBase edge 0).toNat = 0 := by simp [coreBase]
    simp only [prefixClear,rightClear,replay,Bool.true_and,spatRow,zero]
  | succ r ih =>
    have inPast : rightClear (spatRow (coreBase edge r) (bits >>> 2)) edge (r+1) =
        rightClear (spatRow (coreBase edge (r+1)) bits) edge (r+1) := by
      apply clear_on_core
      intro y low high
      simp only [spatRow,Nat.testBit_shiftRight]
      congr 1
      dsimp [coreBase] at *
      omega
    have target : coreBase edge (r+1)+(0 : Nat)+(r+1 : Nat) = edge-((r+1+2 : Nat) : Int) := by
      dsimp [coreBase]
      omega
    have now := replayBits_sound (r+1) bits (coreBase edge (r+1)) 0
    rw [target] at now
    rw [prefixClear,ih,inPast,now]
    rfl

def clearWords : Nat → List Nat
  | 0 => [0]
  | r+1 => (clearWords r).flatMap fun suffix =>
    ((List.range 4).map fun low => suffix*4+low).filter fun word => !(replayBits (r+1) word).testBit 0

/-- A new blocker reads the two added sites and the already checked suffix.
    Enumerating accepted prefixes is complete for the finite core. -/
theorem clearWords_exact (r w : Nat) :
    w ∈ clearWords r ↔ w < 2^(2*r+1) ∧ prefixClear r w = true := by
  induction r generalizing w with
  | zero =>
    simp only [clearWords,List.mem_singleton,prefixClear,Nat.testBit_zero,Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega
  | succ r ih =>
    have shape : 2^(2*(r+1)+1) = 2^(2*r+1)*4 := by
      rw [show 2*(r+1)+1 = (2*r+1)+2 by omega,Nat.pow_add]
    have scale (i lo : Nat) (small : lo < 4) : (i*4+lo) >>> 2 = i := by
      rw [Nat.shiftRight_eq_div_pow]
      omega
    have split : w >>> 2 = w/4 := by rw [Nat.shiftRight_eq_div_pow]
    simp only [clearWords,List.mem_flatMap,List.mem_filter,List.mem_map,List.mem_range,
      prefixClear,Bool.and_eq_true,Bool.not_eq_true',shape]
    constructor
    · rintro ⟨suffix,listed,⟨low,below,rfl⟩,check⟩
      obtain ⟨fits,valid⟩ := (ih suffix).mp listed
      exact ⟨by omega,(scale suffix low below).symm ▸ valid,check⟩
    · rintro ⟨fits,valid,check⟩
      refine ⟨w/4,(ih _).mpr ⟨by omega,split ▸ valid⟩,⟨w%4,by omega,by omega⟩,check⟩

theorem clearWords_distinct (r : Nat) : (clearWords r).Nodup := by
  induction r with
  | zero => simp [clearWords]
  | succ r ih =>
    rw [clearWords]
    apply RectangularCausalCut.flatten_distinct
    · intro suffix _
      apply List.Pairwise.filter
      apply List.pairwise_map.mpr
      exact List.nodup_range.imp (fun different same => different (by omega))
    · apply ih.imp
      intro a b separate w listedA listedB
      obtain ⟨loA,inA,eqA⟩ := List.mem_map.mp (List.mem_filter.mp listedA).1
      obtain ⟨loB,inB,eqB⟩ := List.mem_map.mp (List.mem_filter.mp listedB).1
      have fitsA := List.mem_range.mp inA
      have fitsB := List.mem_range.mp inB
      exact separate (by omega)

def crossCoreParity (radius : Nat) : Bool :=
  (clearWords radius).foldl (fun odd word =>
    let child := word*4
    Bool.xor odd (Bool.xor ((replayBits (radius+1) child).testBit 0)
      ((replayBits (radius+1) (child+2)).testBit 0))) false

private def coreRow (radius word : Nat) : Signal :=
  fun y => if -(radius : Int) ≤ y ∧ y ≤ (radius : Int) then word.testBit (y+(radius : Int)).toNat else false

def crossDifference (radius word : Nat) : Bool :=
  let left := -((radius+1 : Nat) : Int)
  let right := ((radius+2 : Nat) : Int)
  let f := fun a b => replay true (radius+2) (put (put (coreRow radius word) left a) right b) 0
  Bool.xor (Bool.xor (f false false) (f false true)) (Bool.xor (f true false) (f true true))

private theorem child_word (radius word : Nat) (bit : Bool) :
    (replayBits (radius+1) (word*4+(if bit then 2 else 0))).testBit 0 =
      replay true (radius+1) (put (coreRow radius word) (-((radius+1 : Nat) : Int)) bit) (-1) := by
  let base : Int := -(radius : Int)-2
  rw [replayBits_sound (radius+1) _ base 0,show base+(0 : Nat)+(radius+1 : Nat) = -1 by dsimp [base]; omega]
  apply replay_local true (radius+1)
  intro y lo hi
  have above : base ≤ y := by dsimp [base]; omega
  have cast := Int.toNat_of_nonneg (show 0 ≤ y-base by omega)
  by_cases left : y = base
  · subst y
    have away : base ≠ -((radius+1 : Nat) : Int) := by dsimp [base]; omega
    have before : ¬ (-(radius : Int) ≤ base ∧ base ≤ (radius : Int)) := by dsimp [base]; omega
    have packed : (word*4+(if bit then 2 else 0)).testBit 0 = false := by
      rw [Nat.testBit_zero]
      cases bit <;> simp <;> omega
    simp only [spatRow,show base-base = 0 by omega,Int.toNat_zero,put,if_neg away,coreRow,if_neg before,packed]
  · by_cases penultimate : y = -((radius+1 : Nat) : Int)
    · have index : (y-base).toNat = 1 := by dsimp [base] at *; omega
      have sample := Nat.testBit_two_pow_mul_add word (show (if bit then 2 else 0) < 2^2 by cases bit <;> decide) 1
      change (4*word+(if bit then 2 else 0)).testBit 1 = _ at sample
      rw [Nat.mul_comm 4 word] at sample
      simp only [spatRow,index,put,if_pos penultimate]
      cases bit <;> simpa using sample
    · have inCore : -(radius : Int) ≤ y ∧ y ≤ (radius : Int) := by dsimp [base] at *; omega
      have newIndex : 2 ≤ (y-base).toNat := by dsimp [base] at *; omega
      have oldIndex : (y-base).toNat-2 = (y+(radius : Int)).toNat := by dsimp [base] at *; omega
      have sample := Nat.testBit_two_pow_mul_add word (show (if bit then 2 else 0) < 2^2 by cases bit <;> decide)
        (y-base).toNat
      change (4*word+(if bit then 2 else 0)).testBit (y-base).toNat = _ at sample
      rw [Nat.mul_comm 4 word,if_neg (by omega : ¬ (y-base).toNat < 2),oldIndex] at sample
      simpa only [spatRow,put,if_neg penultimate,coreRow,if_pos inCore] using sample

private theorem cross_word (r word : Nat) :
    crossDifference r word = (prefixClear r word && Bool.xor
      ((replayBits (r+1) (word*4)).testBit 0) ((replayBits (r+1) (word*4+2)).testBit 0)) := by
  have size : coreBase ((r+2 : Nat) : Int) r = -(r : Int) := by simp only [coreBase]; omega
  have verified := prefixClear_exact ((r+2 : Nat) : Int) r word
  rw [size] at verified
  have same : rightClear (coreRow r word) ((r+2 : Nat) : Int) (r+1) =
      rightClear (spatRow (-(r : Int)) word) ((r+2 : Nat) : Int) (r+1) := by
    apply clear_on_core
    intro y lo hi
    have inside : -(r : Int) ≤ y ∧ y ≤ (r : Int) := by omega
    simp only [coreRow,if_pos inside,spatRow,show y-(-(r : Int)) = y+(r : Int) by omega]
  have transition := high_cross_difference (coreRow r word) (r+1)
  dsimp only at transition
  have f := child_word r word false
  have t := child_word r word true
  simp only [if_false,Bool.false_eq_true,Nat.add_zero,if_true] at f t
  simpa only [crossDifference,same,← verified,← f,← t] using transition

private theorem count_unique (words : List Nat) (distinct : words.Nodup) (w : Nat) :
    words.count w = if w ∈ words then 1 else 0 := by
  induction words with
  | nil => simp
  | cons a tail ih =>
    obtain ⟨away,rest⟩ := List.nodup_cons.mp distinct
    by_cases eq : a = w
    · subst a
      rw [List.count_cons_self,List.count_eq_zero.mpr away]
      simp
    · simp [List.count_cons_of_ne eq,ih rest,eq,Ne.symm eq]

/-- The pruned coefficient checker computes the XOR of the real mixed
    differences on the entire finite core. Omitted words contribute zero. -/
theorem crossCoreParity_exact (r : Nat) :
    crossCoreParity r = (List.range (2^(2*r+1))).foldl
      (fun odd word => Bool.xor odd (crossDifference r word)) false := by
  let candidates := List.range (2^(2*r+1))
  let legal := candidates.filter (prefixClear r)
  have same (w : Nat) : w ∈ clearWords r ↔ w ∈ legal := by
    rw [clearWords_exact]
    simp only [legal,candidates,List.mem_filter,List.mem_range]
  have permutation : (clearWords r).Perm legal := by
    apply List.perm_iff_count.mpr
    intro w
    rw [count_unique _ (clearWords_distinct r),count_unique legal (List.nodup_range.filter _)]
    by_cases kept : w ∈ clearWords r
    · exact (if_pos kept).trans (if_pos ((same w).mp kept)).symm
    · exact (if_neg kept).trans (if_neg (fun here => kept ((same w).mpr here))).symm
  unfold crossCoreParity
  rw [permutation.foldl_eq' (fun a _ b _ c => by
    let pa := Bool.xor ((replayBits (r+1) (a*4)).testBit 0) ((replayBits (r+1) (a*4+2)).testBit 0)
    let pb := Bool.xor ((replayBits (r+1) (b*4)).testBit 0) ((replayBits (r+1) (b*4+2)).testBit 0)
    exact (Bool.xor_assoc c pa pb).trans
      ((congrArg (Bool.xor c) (Bool.xor_comm pa pb)).trans (Bool.xor_assoc c pb pa).symm)) false]
  change legal.foldl _ false = candidates.foldl _ false
  unfold legal
  rw [List.foldl_filter]
  congr 1
  funext odd word
  rw [cross_word]
  cases ready : prefixClear r word <;> simp [ready]

end CVLab.UniformRows

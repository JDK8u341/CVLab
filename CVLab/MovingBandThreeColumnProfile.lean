import CVLab.MovingBandClampedHalf
import CVLab.FiniteBoard

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand
namespace ThreeColumnSeam

def halfSeed (below : Bool) (bits : Fin 512) : MovingBand 2 :=
  fun y col =>
    let radius := if below then -y else y
    if 1 ≤ radius ∧ radius ≤ 3 then bits.val.testBit (3*(radius-1).toNat+col.val)
    else false

def sampleHalf (donor : MovingBand 2) (below : Bool) : Fin 512 :=
  let values := fun i : Nat =>
    let row : Int := (i/3 : Nat)+1
    donor.read (i%3) (if below then -row else row)
  ⟨packBits values 0 9,packBits_bound _ 9⟩

private theorem sampleHalf_read (donor : MovingBand 2) (below : Bool) (y : Int)
    (side : IsHalf below 0 y) (lo : -3 ≤ y) (hi : y ≤ 3) (x : Nat) :
    (halfSeed below (sampleHalf donor below)).read x y = donor.read x y := by
  by_cases fit : x < 3
  · rw [read,dif_pos fit]
    let radius : Int := if below then -y else y
    have near : 1 ≤ radius ∧ radius ≤ 3 := by
      cases below <;> simp [radius,IsHalf] at * <;> omega
    let addr : Nat := 3*(radius-1).toNat+x
    have address : addr < 9 := by dsimp [addr]; omega
    have col : addr%3 = x := by dsimp [addr]; omega
    have row : ((addr/3 : Nat) : Int)+1 = radius := by dsimp [addr]; omega
    change (if 1 ≤ radius ∧ radius ≤ 3 then (sampleHalf donor below).val.testBit addr else false) = _
    rw [if_pos near]
    unfold sampleHalf
    simp only [testBit_packBits,Fin.val_mk,Nat.zero_le,Nat.zero_add,true_and,if_pos address,col,row]
    cases below <;> simp [radius]
  · simp [read,fit]

theorem sampleHalf_forced (rule : Rule) (donor : MovingBand 2) (below : Bool)
    (t : Nat) (earlier : t < 3) (x : Nat) :
    let row : Int := if below then -1 else 1
    (forcedHalf rule (halfSeed below (sampleHalf donor below)) below 0 t).read x row =
    (forcedHalf rule donor below 0 t).read x row := by
  dsimp only
  apply forcedHalf_local
  intro y left right side col
  apply sampleHalf_read donor below y side
  · cases below <;> simp [IsHalf] at * <;> omega
  · cases below <;> simp [IsHalf] at * <;> omega

private def tabulateProfile (reads : Nat → Nat → Nat) : List Nat :=
  (List.range 3).flatMap fun t => (List.range 3).map fun x => reads t x

private abbrev RowBits := Bool × Bool × Bool

private def rowOf (f : Nat → Bool) : RowBits := (f 0,f 1,f 2)

private def rowBit (row : RowBits) : Nat → Bool
  | 0 => row.1
  | 1 => row.2.1
  | 2 => row.2.2
  | _ => false

private def darkRow : RowBits := (false,false,false)

private theorem darkRow_bits (x : Nat) : rowBit darkRow x = false := by
  cases x with
  | zero => rfl
  | succ x =>
    cases x with
    | zero => rfl
    | succ x => cases x <;> rfl

private theorem rowOf_exact (f : Nat → Bool) (outside : ∀ x, 3 ≤ x → f x = false) (x : Nat) :
    rowBit (rowOf f) x = f x := by
  cases x with
  | zero => rfl
  | succ x =>
    cases x with
    | zero => rfl
    | succ x =>
      cases x with
      | zero => rfl
      | succ x => exact (outside (x+3) (by omega)).symm

private def stepRow (rule : Rule) (lower center upper : RowBits) : RowBits :=
  rowOf fun x => rule (rowBit center (x+1))
    (tripleCount (rowBit lower x) (rowBit center x) (rowBit upper x)+
      (bit (rowBit lower (x+1))+bit (rowBit upper (x+1)))+
      tripleCount (rowBit lower (x+2)) (rowBit center (x+2)) (rowBit upper (x+2)))

private theorem stepRow_reflect (rule : Rule) (lower center upper : RowBits) :
    stepRow rule lower center upper = stepRow rule upper center lower := by
  unfold stepRow
  congr 1
  funext x
  simp only [tripleCount]
  ac_rfl

private theorem stepRow_exact (rule : Rule) (band : MovingBand 2) (y : Int) (lower center upper : RowBits)
    (a : ∀ x, rowBit lower x = band.read x (y-1))
    (b : ∀ x, rowBit center x = band.read x y)
    (c : ∀ x, rowBit upper x = band.read x (y+1)) (x : Nat) :
    rowBit (stepRow rule lower center upper) x = (band.advance rule).read x y := by
  have row : stepRow rule lower center upper = rowOf (fun x => (band.advance rule).read x y) := by
    unfold stepRow rowOf
    simp only [a,b,c,MovingBand.read,dif_pos (by decide : 0 < 3),dif_pos (by decide : 1 < 3),
      dif_pos (by decide : 2 < 3)]
    rfl
  rw [row,rowOf_exact]
  intro j out
  exact dif_neg (by omega)

private def seedRow (word : Nat) (offset : Nat) : RowBits :=
  rowOf fun x => word.testBit (offset+x)

private theorem seedRow_exact (below : Bool) (word : Fin 512) (radius : Nat)
    (positive : 1 ≤ radius) (small : radius ≤ 3) (x : Nat) :
    rowBit (seedRow word.val (3*(radius-1))) x =
      (forcedHalf life (halfSeed below word) below 0 0).read x
        (if below then -(radius : Int) else (radius : Int)) := by
  let y : Int := if below then -(radius : Int) else (radius : Int)
  have side : IsHalf below 0 y := by cases below <;> simp [IsHalf,y] <;> omega
  change _ = (forcedHalf life (halfSeed below word) below 0 0).read x y
  rw [forcedHalf]
  have known : (clampHalf (halfSeed below word) below 0).read x y = (halfSeed below word).read x y := by
    by_cases fit : x < 3 <;> simp [read,clampHalf,fit,side]
  rw [known]
  cases x with
  | zero => cases below <;> simp [seedRow,rowOf,rowBit,halfSeed,read,y,positive,small] <;> omega
  | succ x =>
    cases x with
    | zero => cases below <;> simp [seedRow,rowOf,rowBit,halfSeed,read,y,positive,small] <;> omega
    | succ x =>
      cases x with
      | zero => cases below <;> simp [seedRow,rowOf,rowBit,halfSeed,read,y,positive,small] <;> omega
      | succ x => simp only [rowBit,read,dif_neg (show ¬ x+1+1+1 < 3 by omega)]

private def radial (below : Bool) (r : Int) : Int := if below then -r else r

private theorem stepHalfRow (rule : Rule) (below : Bool) (seed : MovingBand 2) (t : Nat)
    (r : Int) (positive : 0 < r) (low mid high : RowBits)
    (a : ∀ x, rowBit low x = (forcedHalf rule seed below 0 t).read x (radial below (r-1)))
    (b : ∀ x, rowBit mid x = (forcedHalf rule seed below 0 t).read x (radial below r))
    (c : ∀ x, rowBit high x = (forcedHalf rule seed below 0 t).read x (radial below (r+1))) (x : Nat) :
    rowBit (stepRow rule low mid high) x = (forcedHalf rule seed below 0 (t+1)).read x (radial below r) := by
  have side : IsHalf below 0 (radial below r) := by cases below <;> simp [IsHalf,radial,positive]
  rw [forcedHalf]
  have ok : (clampHalf ((forcedHalf rule seed below 0 t).advance rule) below 0).read x (radial below r) =
      ((forcedHalf rule seed below 0 t).advance rule).read x (radial below r) := by
    by_cases inside : x < 3 <;> simp [read,clampHalf,inside,side]
  rw [ok]
  cases below with
  | false => exact stepRow_exact rule _ _ low mid high a b c x
  | true =>
    rw [stepRow_reflect]
    apply stepRow_exact rule _ _ high mid low _ b _ x
    · simpa only [radial,if_true,show -(r+1) = -r-1 by omega] using c
    · simpa only [radial,if_true,show -(r-1) = -r+1 by omega] using a

private theorem halfSeamDark (rule : Rule) (seed : MovingBand 2) (below : Bool) (t x : Nat) :
    (forcedHalf rule seed below 0 t).read x 0 = false := by
  have outside : ¬ IsHalf below 0 0 := by cases below <;> decide
  cases t <;> simp only [forcedHalf,clampHalf,read,if_neg outside,dite_eq_ite,ite_self]

private def counts (row : RowBits) : List Nat :=
  (List.range 3).map fun x => tripleCount (rowBit row x) (rowBit row (x+1)) (rowBit row (x+2))

private def fastProfile (rule : Rule) (word : Fin 512) : List Nat :=
  let adjacent := seedRow word.val 0
  let second := seedRow word.val 3
  let third := seedRow word.val 6
  let next := stepRow rule darkRow adjacent second
  let nextSecond := stepRow rule adjacent second third
  counts adjacent ++ counts next ++ counts (stepRow rule darkRow next nextSecond)

def halfProfile (rule : Rule) (_below : Bool) (bits : Fin 512) : List Nat := fastProfile rule bits

private theorem halfProfile_exact (rule : Rule) (below : Bool) (bits : Fin 512) :
    halfProfile rule below bits =
      tabulateProfile (fun t x =>
        (forcedHalf rule (halfSeed below bits) below 0 t).contribution (if below then -1 else 1) x) := by
  let band := halfSeed below bits
  have ring (r : Nat) (lo : 1 ≤ r) (hi : r ≤ 3) (x : Nat) :
      rowBit (seedRow bits.val (3*(r-1))) x = (forcedHalf rule band below 0 0).read x (radial below r) :=
    seedRow_exact below bits r lo hi x
  have zero (t x : Nat) : rowBit darkRow x = (forcedHalf rule band below 0 t).read x (radial below 0) := by
    have angle : radial below 0 = 0 := by cases below <;> rfl
    rw [angle,halfSeamDark,darkRow_bits]
  let next := stepRow rule darkRow (seedRow bits.val 0) (seedRow bits.val 3)
  let nextSecond := stepRow rule (seedRow bits.val 0) (seedRow bits.val 3) (seedRow bits.val 6)
  have first (x : Nat) : rowBit next x = (forcedHalf rule band below 0 1).read x (radial below 1) :=
    stepHalfRow rule below band 0 1 (by decide) _ _ _ (zero 0) (ring 1 (by decide) (by decide))
      (ring 2 (by decide) (by decide)) x
  have farther (x : Nat) : rowBit nextSecond x = (forcedHalf rule band below 0 1).read x (radial below 2) :=
    stepHalfRow rule below band 0 2 (by decide) _ _ _ (ring 1 (by decide) (by decide))
      (ring 2 (by decide) (by decide)) (ring 3 (by decide) (by decide)) x
  have second (x : Nat) : rowBit (stepRow rule darkRow next nextSecond) x =
      (forcedHalf rule band below 0 2).read x (radial below 1) :=
    stepHalfRow rule below band 1 1 (by decide) _ _ _ (zero 1) first farther x
  have ringOne (x : Nat) : rowBit (seedRow bits.val 0) x = (forcedHalf rule band below 0 0).read x (radial below 1) :=
    ring 1 (by decide) (by decide) x
  have axis : radial below 1 = if below then -1 else 1 := by cases below <;> rfl
  rw [← axis]
  change counts (seedRow bits.val 0) ++ counts next ++ counts (stepRow rule darkRow next nextSecond) = _
  unfold counts tabulateProfile
  simp only [ringOne,first,second,contribution]
  rfl

def compatible (rule : Rule) (a b : List Nat) : Bool :=
  (a.zip b).all fun (l,r) => !(rule false (l+r))

private theorem tabulate_congr (a b : Nat → Nat → Nat)
    (same : ∀ t, t < 3 → ∀ x, x < 3 → a t x = b t x) :
    tabulateProfile a = tabulateProfile b := by
  unfold tabulateProfile
  have rows := List.map_congr_left (l := List.range 3)
    (f := fun t => (List.range 3).map (a t)) (g := fun t => (List.range 3).map (b t))
    (fun t present => List.map_congr_left (fun x mem =>
      same t (List.mem_range.mp present) x (List.mem_range.mp mem)))
  simpa only [List.flatMap] using congrArg List.flatten rows

private theorem compatible_tabulate (rule : Rule) (a b : Nat → Nat → Nat) :
    compatible rule (tabulateProfile a) (tabulateProfile b) = true ↔
      ∀ t, t < 3 → ∀ x, x < 3 → rule false (a t x+b t x) = false := by
  have zipMap {α : Type} (f g : α → Nat) (values : List α) :
      (values.map f).zip (values.map g) = values.map fun x => (f x,g x) := by
    induction values with
    | nil => rfl
    | cons head tail prior => simp [List.zip,prior]
  have zipFlat (f g : Nat → Nat → Nat) (times : List Nat) :
      (times.flatMap fun t => (List.range 3).map (f t)).zip
        (times.flatMap fun t => (List.range 3).map (g t)) =
      times.flatMap fun t => (List.range 3).map fun x => (f t x,g t x) := by
    induction times with
    | nil => rfl
    | cons t ts prior =>
      simp only [List.flatMap_cons]
      rw [List.zip_append (by simp),zipMap,prior]
  unfold compatible tabulateProfile
  rw [zipFlat]
  simp only [List.all_eq_true,List.mem_flatMap,List.mem_map,List.mem_range,
    Prod.mk.injEq,Bool.not_eq_true']
  constructor
  · intro checked t early x col
    exact checked (a t x,b t x) ⟨t,early,x,col,rfl⟩
  · rintro checked pair ⟨t,early,x,col,rfl⟩
    exact checked t early x col

theorem compatible_comm (rule : Rule) (a b : List Nat) :
    compatible rule a b = compatible rule b a := by
  induction a generalizing b with
  | nil => simp [compatible]
  | cons x xs prior =>
    cases b with
    | nil => simp [compatible]
    | cons y ys =>
      simp only [compatible,List.zip_cons_cons,List.all_cons,Nat.add_comm x y]
      exact congrArg (!rule false (y+x) && ·) (prior ys)

theorem halfProfile_of_quiet (rule : Rule) (band : MovingBand 2) (below : Bool)
    (quiet : band.PermanentlyQuiet rule 0) :
    halfProfile rule below (sampleHalf band below) =
      tabulateProfile (fun t x => (band.run rule t).contribution (if below then -1 else 1) x) := by
  rw [halfProfile_exact]
  apply tabulate_congr
  intro t earlier x _
  unfold contribution
  have side : IsHalf below 0 (if below then -1 else 1) := by cases below <;> decide
  have agree (col : Nat) :
      (forcedHalf rule (halfSeed below (sampleHalf band below)) below 0 t).read col (if below then -1 else 1) =
        (band.run rule t).read col (if below then -1 else 1) :=
    (sampleHalf_forced rule band below t earlier col).trans
      (forcedHalf_eq rule band below 0 t (fun u _ => quiet u) _ side col)
  simp only [agree]

private theorem compatible_contributions (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : MovingBand 2) (okA : a.checkSeparator rule 0 = true) (okB : b.checkSeparator rule 0 = true) :
    checkPair rule 0 a b =
      compatible rule (halfProfile rule true (sampleHalf a true)) (halfProfile rule false (sampleHalf b false)) := by
  rw [halfProfile_of_quiet rule a true ((checkSeparator_exact rule supported a 0).mp okA),
    halfProfile_of_quiet rule b false ((checkSeparator_exact rule supported b 0).mp okB)]
  apply Bool.eq_iff_iff.mpr
  rw [checkPair_iff_contributions rule supported,compatible_tabulate]
  simp only [okA,okB,true_and,separatorHorizon,if_true,Bool.false_eq_true,if_false]
  constructor
  · intro holds t early x col
    exact holds t early ⟨x,col⟩
  · intro holds t early x
    exact holds t early x.val x.isLt

theorem lookupCompatibility (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b : MovingBand 2) :
    checkPair rule 0 a b =
      (a.checkSeparator rule 0 && b.checkSeparator rule 0 &&
        compatible rule (halfProfile rule true (sampleHalf a true))
          (halfProfile rule false (sampleHalf b false))) := by
  by_cases okA : a.checkSeparator rule 0 = true
  · by_cases okB : b.checkSeparator rule 0 = true
    · simpa only [okA,okB,Bool.true_and] using compatible_contributions rule supported a b okA okB
    · have no : b.checkSeparator rule 0 = false := Bool.eq_false_iff.mpr okB
      simp [checkPair,no]
  · have no : a.checkSeparator rule 0 = false := Bool.eq_false_iff.mpr okA
    simp [checkPair,no]

structure PairSeed where
  lower : Fin 512
  upper : Fin 512
  deriving Repr, DecidableEq

def PairSeed.donor (witness : PairSeed) : MovingBand 2 :=
  clippedPair (halfSeed true witness.lower) (halfSeed false witness.upper) 0

def PairSeed.isQuiet (rule : Rule) (witness : PairSeed) : Bool :=
  compatible rule (halfProfile rule true witness.lower) (halfProfile rule false witness.upper)

theorem PairSeed.quiet_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) (witness : PairSeed) :
    witness.isQuiet rule = true ↔ witness.donor.checkSeparator rule 0 = true := by
  rw [checkSeparator_exact rule supported,PairSeed.donor,clippedPair_exact rule supported]
  unfold PairSeed.isQuiet
  rw [halfProfile_exact,halfProfile_exact,compatible_tabulate]
  simp only [separatorHorizon,if_true,Bool.false_eq_true,if_false]
  constructor
  · intro tested t early x
    exact tested t early x.val x.isLt
  · intro tested t early x within
    exact tested t early ⟨x,within⟩

theorem PairSeed.sample_donor (witness : PairSeed) (below : Bool) :
    sampleHalf witness.donor below = if below then witness.lower else witness.upper := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases within : i < 9
  · let radius : Int := (i/3 : Nat)+1
    let row := if below then -radius else radius
    have radiusFits : 1 ≤ radius ∧ radius ≤ 3 := by dsimp [radius]; omega
    have proper : IsHalf below 0 row := by cases below <;> simp [IsHalf,row,radius] <;> omega
    have bit : (sampleHalf witness.donor below).val.testBit i = witness.donor.read (i%3) row := by
      simp [sampleHalf,testBit_packBits,within,row,radius]
    rw [bit,PairSeed.donor,initial_pair_half _ _ below 0 row proper]
    have fits : i%3 < 3 := Nat.mod_lt _ (by decide)
    have address : 3*(radius-1).toNat+i%3 = i := by dsimp [radius]; omega
    have index : 3*(radius.toNat-1)+i%3 = i := by omega
    cases below <;> simp [halfSeed,read,fits,row,radiusFits,index,address]
  · have off (b : Fin 512) : b.val.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 ≤ i by omega) : 512 ≤ 2^i))
    exact (off _).trans (off _).symm

end ThreeColumnSeam
end CVLab.CausalColumnSeam.ExteriorCut.MovingBand

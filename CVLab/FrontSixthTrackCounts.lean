import CVLab.FrontSixthTracks

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

private def flashes := tracks.drop 3

private def endpoint : Track → Nat
  | .flash h _ a => h.val+a
  | _ => 0

private theorem endpoints : ∀ s ∈ flashes, 109 ≤ endpoint s ∧ endpoint s ≤ 125 := by
  decide +kernel

private theorem flash_size (width : Nat) (s : Track) (mem : s ∈ flashes) :
    size width s = (width+6-endpoint s)/8 := by
  have lo := (endpoints s mem).1
  cases s <;> simp only [endpoint,size] at lo ⊢ <;> omega

private theorem split_count (width : Nat) :
    count width = size width .run + (size width .tip +
      (size width .dark + (flashes.map (size width)).sum)) := by
  have head : tracks = .run :: .tip :: .dark :: flashes := rfl
  rw [count,head]
  simp only [List.map_cons,List.sum_cons]

private theorem flash_step {width : Nat} (large : 119 ≤ width)
    (xs : List Track) (onlyFlash : ∀ s ∈ xs, s ∈ flashes) :
    (xs.map (size (width+8))).sum = (xs.map (size width)).sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    have mem := onlyFlash s List.mem_cons_self
    have := (endpoints s mem).2
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,
      ih (fun x h => onlyFlash x (List.mem_cons_of_mem _ h)),flash_size _ s mem,flash_size _ s mem]
    omega

/-- Each of the 122 flash tracks grows by one and the live track by
    eight. The other two tracks are already full. -/
theorem count_add_eight {width : Nat} (large : 119 ≤ width) :
    count (width+8) = count width+130 := by
  have n : flashes.length = 122 := by rw [flashes,List.length_drop,tracks_length]
  rw [split_count,split_count,flash_step large flashes (fun _ h => h),n]
  simp only [size,Nat.min_eq_right (by omega : 7 ≤ width),Nat.min_eq_right (by omega : 7 ≤ width+8),
    if_pos (by omega : 8 ≤ width),if_pos (by omega : 8 ≤ width+8)]
  omega

/-- The first flash track appears at width 111. -/
theorem count_small {width : Nat} (small : width < 111) :
    count width = if width < 8 then 1+width*(width+1)/2 else width+29 := by
  have empty : flashes.map (size width) = List.replicate flashes.length 0 := by
    apply List.map_eq_replicate_iff.mpr
    intro s mem
    have := (endpoints s mem).1
    rw [flash_size _ s mem]
    omega
  rw [split_count,empty,List.sum_replicate_nat,Nat.mul_zero]
  by_cases narrow : width < 8
  · simp only [size,if_pos narrow,Nat.min_eq_left (by omega : width ≤ 7),
      if_neg (by omega : ¬ 8 ≤ width)]
    omega
  · simp only [size,if_neg narrow,Nat.min_eq_right (by omega : 7 ≤ width),
      if_pos (by omega : 8 ≤ width)]
    omega

/-- The transient interval 111..118 and the first complete period
    119..126. Each entry is checked against the original track sum. -/
private def values : Vector Nat 16 :=
  #v[141,144,149,156,165,176,183,193,207,218,234,250,265,285,302,317]

private theorem lookup (i : Fin 16) : count (111+i.val) = values[i.val] := by
  revert i
  decide +kernel

theorem count_periods (width : Nat) (large : 119 ≤ width) (n : Nat) :
    count (width+8*n) = count width + 130*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,count_add_eight (by omega),ih,Nat.mul_succ,Nat.add_assoc]

/-- One table access for any width at least 111. The argument and
    result may be arbitrary-precision integers. -/
def countFast (width : Nat) : Nat :=
  if width < 8 then 1+width*(width+1)/2
  else if width < 111 then width+29
  else
    let n := (width-119)/8
    values[width-111-8*n]'(by unfold n; omega) + 130*n

theorem countFast_exact (width : Nat) : countFast width = count width := by
  by_cases small : width < 111
  · rw [count_small small,countFast]
    by_cases narrow : width < 8
    · rw [if_pos narrow,if_pos narrow]
    · rw [if_neg narrow,if_pos small,if_neg narrow]
  rw [countFast,if_neg (by omega),if_neg small]
  let n := (width-119)/8
  let i : Fin 16 := ⟨width-111-8*n,by unfold n; omega⟩
  change values[i.val] + 130*n = _
  rw [← lookup i]
  have position : width = 111+i.val + 8*n := by dsimp [i,n]; omega
  by_cases late : 119 ≤ width
  · exact (count_periods (111+i.val) (by omega) n).symm.trans (congrArg count position.symm)
  · have zero : n = 0 := by unfold n; omega
    rw [zero,Nat.mul_zero,Nat.add_zero]
    rw [zero,Nat.mul_zero,Nat.add_zero] at position
    exact congrArg count position.symm

/-- Sharp parallel bounds. Both endpoints recur every eight widths,
    starting at widths 119 and 123 respectively. -/
theorem count_bounds {width : Nat} (large : 119 ≤ width) :
    8*count width+13814 ≤ 130*width ∧ 130*width ≤ 8*count width+13870 := by
  have table : ∀ i : Fin 16, 8 ≤ i.val →
      8*values[i.val]+13814 ≤ 130*(111+i.val) ∧
        130*(111+i.val) ≤ 8*values[i.val]+13870 := by decide +kernel
  let n := (width-119)/8
  let i : Fin 16 := ⟨width-111-8*n,by unfold n; omega⟩
  have position : width = 111+i.val + 8*n := by dsimp [i,n]; omega
  have bound := table i (by omega)
  rw [← countFast_exact,countFast,if_neg (by omega),if_neg (by omega)]
  change 8*(values[i.val]+130*n)+13814 ≤ 130*width ∧
    130*width ≤ 8*(values[i.val]+130*n)+13870
  omega

theorem count_bounds_sharp (n : Nat) :
    8*count (119+8*n)+13814 = 130*(119+8*n) ∧
    130*(123+8*n) = 8*count (123+8*n)+13870 := by
  have first : count 119 = 207 := by rw [← countFast_exact]; decide +kernel
  have last : count 123 = 265 := by rw [← countFast_exact]; decide +kernel
  rw [count_periods 119 (by decide),count_periods 123 (by decide),first,last]
  omega

theorem count_add_eight_iff (width : Nat) :
    count (width+8) = count width+130 ↔ 119 ≤ width := by
  refine ⟨fun eq => ?_, count_add_eight⟩
  apply Nat.le_of_not_lt
  intro short
  have transient : ∀ w : Fin 119, countFast (w.val+8) < countFast w.val+130 := by decide +kernel
  have small := transient ⟨width,short⟩
  simp only [countFast_exact,eq] at small
  omega

theorem count_increases (width : Nat) : count width < count (width+1) := by
  by_cases short : width < 119
  · have transient : ∀ w : Fin 119, countFast w.val < countFast (w.val+1) := by decide +kernel
    simpa only [countFast_exact] using transient ⟨width,short⟩
  · have lower := (count_bounds (show 119 ≤ width+1 by omega)).2
    have upper := (count_bounds (show 119 ≤ width by omega)).1
    omega

theorem count_118 : count (118+8) = count 118+124 := by
  rw [← countFast_exact,← countFast_exact]
  decide +kernel

theorem count_8704 : count 8704 = 139708 := by
  rw [← countFast_exact]
  decide +kernel

theorem count_8704_bits (w : Nat) : count 8704 ≤ 2^w ↔ 18 ≤ w := by
  rw [count_8704]
  constructor
  · intro fits
    apply Nat.le_of_not_lt
    intro small
    have upper : 2^w ≤ (131072 : Nat) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ 17 by omega)
    omega
  · intro enough
    exact Nat.le_trans (by decide : 139708 ≤ 2^18)
      (Nat.pow_le_pow_right (by decide : 0 < 2) enough)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

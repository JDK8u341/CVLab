import CVLab.AdaptiveExteriorBand

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand

private theorem birthOfTwo (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b : Bool) :
    rule false (bit a+bit b) = false := by
  rcases supported with rfl | rfl <;> cases a <;> cases b <;> decide

private theorem quietOf (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    rule false 0 = false := by rcases supported with rfl | rfl <;> decide

private theorem birthOfTriple (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b c : Bool) :
    rule false (tripleCount a b c) = (a && b && c) := by
  rcases supported with rfl | rfl <;> cases a <;> cases b <;> cases c <;> decide

/-- Each two columns toward the ray allow one extra row on either side. -/
def InWedge (band : MovingBand width) (lo hi : Int) : Prop :=
  ∀ x : Nat, ∀ y : Int, band.read x y = true →
    2*(lo-y)+(x : Int) ≤ (width : Int) ∧ 2*(y-hi)+(x : Int) ≤ (width : Int)

theorem InWedge.advance {band : MovingBand width} {lo hi : Int} (fits : band.InWedge lo hi)
    (rule : Rule) (supported : rule = life ∨ rule = highLife) : (band.advance rule).InWedge lo hi := by
  intro x y alive
  by_cases inBand : x < width+1
  · rw [read,dif_pos inBand] at alive
    change rule (band.read (x+1) y)
      (verticalCount (band.read x) y + sideCount (band.read (x+1)) y + verticalCount (band.read (x+2)) y) = true at alive
    have below (j : Nat) (z : Int) (out : (width : Int) < 2*(lo-z)+(j : Int)) : band.read j z = false := by
      cases bitAt : band.read j z
      · rfl
      · have bound := (fits j z bitAt).1
        omega
    have above (j : Nat) (z : Int) (out : (width : Int) < 2*(z-hi)+(j : Int)) : band.read j z = false := by
      cases bitAt : band.read j z
      · rfl
      · have bound := (fits j z bitAt).2
        omega
    constructor
    · apply Int.le_of_not_gt
      intro out
      have now (j : Nat) (later : x ≤ j) : band.read j y = false := below j y (by omega)
      have prev (j : Nat) (later : x ≤ j) : band.read j (y-1) = false := below j (y-1) (by omega)
      have corner := below (x+2) (y+1) (by omega)
      simp only [verticalCount,sideCount,now x (by omega),now (x+1) (by omega),now (x+2) (by omega),
        prev x (by omega),prev (x+1) (by omega),prev (x+2) (by omega),corner] at alive
      have none (a b : Bool) :
          rule false (tripleCount false false a + (bit false+bit b) + tripleCount false false false) = false := by
        simpa only [tripleCount, show bit false = 0 from rfl,Nat.zero_add,Nat.add_zero] using birthOfTwo rule supported a b
      rw [none] at alive
      contradiction
    · apply Int.le_of_not_gt
      intro out
      have now (j : Nat) (later : x ≤ j) : band.read j y = false := above j y (by omega)
      have next (j : Nat) (later : x ≤ j) : band.read j (y+1) = false := above j (y+1) (by omega)
      have corner := above (x+2) (y-1) (by omega)
      simp only [verticalCount,sideCount,now x (by omega),now (x+1) (by omega),now (x+2) (by omega),
        next x (by omega),next (x+1) (by omega),next (x+2) (by omega),corner] at alive
      have none (a b : Bool) :
          rule false (tripleCount a false false + (bit b+bit false) + tripleCount false false false) = false := by
        simpa only [tripleCount, show bit false = 0 from rfl,Nat.zero_add,Nat.add_zero] using birthOfTwo rule supported a b
      rw [none] at alive
      contradiction
  · rw [read,dif_neg inBand] at alive
    contradiction

theorem InWedge.run {band : MovingBand width} {lo hi : Int} (fits : band.InWedge lo hi)
    (rule : Rule) (supported : rule = life ∨ rule = highLife) (time : Nat) : (band.run rule time).InWedge lo hi := by
  induction time with
  | zero => exact fits
  | succ t prior => exact prior.advance rule supported

theorem last_advance (band : MovingBand width) (rule : Rule) (supported : rule = life ∨ rule = highLife) (y : Int) :
    band.advance rule y (Fin.last width) =
      (band (y-1) (Fin.last width) && band y (Fin.last width) && band (y+1) (Fin.last width)) := by
  change rule (band.read (width+1) y) (verticalCount (band.read width) y +
    sideCount (band.read (width+1)) y + verticalCount (band.read (width+2)) y) = _
  have reads : band.read width = fun j => band j (Fin.last width) := by
    funext j
    rw [read,dif_pos (by omega)]
    rfl
  have outside (n : Nat) (far : width < n) : band.read n = fun _ => false := by
    funext j
    rw [read,dif_neg (by omega)]
  rw [reads,outside (width+1) (by omega),outside (width+2) (by omega)]
  change rule false (tripleCount (band (y-1) (Fin.last width)) (band y (Fin.last width))
      (band (y+1) (Fin.last width)) + 0 + 0) = _
  simp only [Nat.add_zero,birthOfTriple rule supported]

theorem last_live_iff (band : MovingBand width) (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (t : Nat) (y : Int) :
    band.run rule t y (Fin.last width) = true ↔
      ∀ z, y-(t : Int) ≤ z → z ≤ y+(t : Int) → band z (Fin.last width) = true := by
  induction t generalizing y with
  | zero =>
    simp only [run,Int.natCast_zero,Int.sub_zero,Int.add_zero]
    constructor
    · intro lit z low high
      have here : z = y := by omega
      simpa only [here] using lit
    · exact fun all => all y (Int.le_refl _) (Int.le_refl _)
  | succ t prior =>
    rw [run,last_advance _ rule supported,Bool.and_eq_true,Bool.and_eq_true,prior,prior,prior]
    constructor
    · rintro ⟨⟨before,atRow⟩,after⟩ z low high
      by_cases left : z < y-(t : Int)
      · exact before z (by omega) (by omega)
      by_cases right : y+(t : Int) < z
      · exact after z (by omega) (by omega)
      · exact atRow z (by omega) (by omega)
    · intro all
      exact ⟨⟨fun z low high => all z (by omega) (by omega),fun z low high => all z (by omega) (by omega)⟩,
        fun z low high => all z (by omega) (by omega)⟩

/-- All live cells lie in a single interval of the given row length. -/
def InRows (band : MovingBand width) (origin : Int) (height : Nat) : Prop :=
  ∀ y (x : Fin (width+1)), y < origin ∨ origin+(height : Int) ≤ y → band y x = false

theorem InRows.wedge {band : MovingBand width} {origin : Int} {height : Nat}
    (rows : band.InRows origin height) :
    band.InWedge origin (origin+(height : Int)-1) := by
  intro x y alive
  by_cases inside : x < width+1
  · rw [read,dif_pos inside] at alive
    by_cases out : y < origin ∨ origin+(height : Int) ≤ y
    · rw [rows y ⟨x,inside⟩ out] at alive
      contradiction
    · constructor <;> omega
  · rw [read,dif_neg inside] at alive
    contradiction

theorem InWedge.rows {band : MovingBand width} {origin : Int} {height : Nat}
    (fits : band.InWedge origin (origin+(height : Int)-1)) :
    band.InRows (origin-((width/2 : Nat) : Int)) (height+2*(width/2)) := by
  intro y x out
  cases bitAt : band y x
  · rfl
  · have alive : band.read x.val y = true := by rw [read,dif_pos x.isLt]; exact bitAt
    have within := fits x.val y alive
    have half : ((width/2 : Nat) : Int) = (width : Int)/2 := by omega
    omega

def columnBudget (height : Nat → Nat) (x : Nat) : Nat := (height x+1)/2

def peelBudget (height : Nat → Nat) : Nat → Nat
  | 0 => columnBudget height 0
  | width+1 => columnBudget height (width+1)+peelBudget height width

private theorem last_by_height (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand width) (bottom : Int) (height delay : Nat) (fits : height ≤ 2*delay)
    (support : ∀ y, y < bottom ∨ bottom+(height : Int) ≤ y → band y (Fin.last width) = false) (p : Int) :
    band.run rule delay p (Fin.last width) = false := by
  cases state : band.run rule delay p (Fin.last width)
  · rfl
  · have reads := (last_live_iff band rule supported delay p).mp state
    have first : bottom ≤ p-(delay : Int) := by
      apply Int.le_of_not_gt
      intro out
      have mark := reads (p-(delay : Int)) (Int.le_refl _) (by omega)
      rw [support _ (.inl out)] at mark
      contradiction
    have last : p+(delay : Int) < bottom+(height : Int) := by
      apply Int.lt_of_not_ge
      intro out
      have mark := reads (p+(delay : Int)) (by omega) (Int.le_refl _)
      rw [support _ (.inr out)] at mark
      contradiction
    omega

theorem peel_by_column (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand width) (origin : Nat → Int) (height : Nat → Nat)
    (stays : ∀ t y (x : Fin (width+1)), y < origin x.val ∨ origin x.val+(height x.val : Int) ≤ y →
      band.run rule t y x = false) :
    ∀ y x, band.run rule (peelBudget height width) y x = false := by
  have quiet := quietOf rule supported
  induction width with
  | zero =>
    intro y x
    have last : x = Fin.last 0 := Fin.ext (by have := x.isLt; omega)
    rw [last,peelBudget]
    apply last_by_height rule supported band (origin 0) (height 0) (columnBudget height 0)
    · unfold columnBudget
      omega
    · exact fun q out => stays 0 q (Fin.last 0) out
  | succ width prior =>
    let stop := columnBudget height (width+1)
    let after := band.run rule stop
    let fits : width ≤ width+1 := Nat.le_succ _
    let narrow : MovingBand width := after.trimRight fits
    have dropped (y : Int) (x : Fin (width+1+1)) (past : width < x.val) : after y x = false := by
      have last : x = Fin.last (width+1) := Fin.ext (by have := x.isLt; simp only [Fin.val_last]; omega)
      rw [last]
      apply last_by_height rule supported band (origin (width+1)) (height (width+1)) stop
      · unfold stop columnBudget
        omega
      · exact fun q out => stays 0 q (Fin.last (width+1)) out
    have restart (t : Nat) : band.run rule (stop+t) = (narrow.run rule t).padRight fits := by
      rw [run_add,trim_certificate rule quiet after fits dropped t]
    have narrower (t : Nat) (y : Int) (x : Fin (width+1))
        (out : y < origin x.val ∨ origin x.val+(height x.val : Int) ≤ y) : narrow.run rule t y x = false := by
      let col : Fin (width+1+1) := x.castLE (by omega)
      have old := stays (stop+t) y col out
      rw [restart] at old
      change (narrow.run rule t).read x.val y = false at old
      rwa [read,dif_pos x.isLt] at old
    intro y x
    change band.run rule (stop+peelBudget height width) y x = false
    rw [restart]
    change (narrow.run rule (peelBudget height width)).read x.val y = false
    by_cases inside : x.val < width+1
    · rw [read,dif_pos inside]
      exact prior narrow narrower y ⟨x.val,inside⟩
    · rw [read,dif_neg inside]

private theorem finite_band_extinct_by_column (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand width) (origin : Int) (height : Nat) (fits : band.InRows origin height) :
    ∀ y x, band.run rule (peelBudget (fun j => height+2*((width-j)/2)) width) y x = false := by
  apply peel_by_column rule supported band (fun j => origin-(((width-j)/2 : Nat) : Int))
      (fun j => height+2*((width-j)/2))
  intro t y x out
  cases bitAt : band.run rule t y x
  · rfl
  · have alive : (band.run rule t).read x.val y = true := by rw [read,dif_pos x.isLt]; exact bitAt
    have wedge := (fits.wedge.run rule supported t) x.val y alive
    have col := x.isLt
    omega

private theorem peelBudget_shift (height : Nat → Nat) (width : Nat) :
    peelBudget height (width+1) = columnBudget height 0 + peelBudget (fun j => height (j+1)) width := by
  induction width with
  | zero => simp [peelBudget,columnBudget,Nat.add_comm]
  | succ width prior =>
    rw [peelBudget,prior,peelBudget]
    exact Nat.add_left_comm _ _ _

/-- Number of generations sufficient to peel columns using their
    individual vertical envelopes. -/
def wedgeBudget (width height : Nat) : Nat :=
  peelBudget (fun j => height+2*((width-j)/2)) width

theorem wedgeBudget_step (width height : Nat) :
    wedgeBudget (width+1) height = (height+1)/2+(width+1)/2+wedgeBudget width height := by
  rw [wedgeBudget,peelBudget_shift]
  have first : columnBudget (fun j => height+2*((width+1-j)/2)) 0 = (height+1)/2+(width+1)/2 := by
    unfold columnBudget
    simp only [Nat.sub_zero]
    omega
  have remaining : (fun j => height+2*((width+1-(j+1))/2)) =
      (fun j => height+2*((width-j)/2)) := by
    funext j
    rw [Nat.succ_sub_succ_eq_sub]
  rw [first,remaining,wedgeBudget]

private theorem halfProduct_step (width : Nat) :
    ((width+1)/2)*((width+2)/2) = (width/2)*((width+1)/2)+(width+1)/2 := by
  let k := width/2
  rcases (show width = 2*k ∨ width = 2*k+1 by dsimp [k]; omega) with even | odd
  · have a : width/2 = k := rfl
    have b : (width+1)/2 = k := by omega
    have c : (width+2)/2 = k+1 := by omega
    rw [b,c,a,Nat.mul_succ]
  · have a : width/2 = k := rfl
    have b : (width+1)/2 = k+1 := by omega
    have c : (width+2)/2 = k+1 := by omega
    rw [b,c,a,Nat.succ_mul]

theorem wedgeBudget_formula (width height : Nat) :
    wedgeBudget width height = (width+1)*((height+1)/2)+(width/2)*((width+1)/2) := by
  induction width with
  | zero => simp [wedgeBudget,peelBudget,columnBudget]
  | succ width prior =>
    rw [wedgeBudget_step,prior,halfProduct_step]
    have widened : (width+1+1)*((height+1)/2) =
        (width+1)*((height+1)/2)+(height+1)/2 := by rw [Nat.add_mul,Nat.one_mul]
    rw [widened]
    ac_rfl

private def zeroBand (width : Nat) : MovingBand width := fun _ _ => false

private theorem zero_run (rule : Rule) (quiet : rule false 0 = false) (time : Nat) :
    (zeroBand width).run rule time = zeroBand width := by
  induction time with
  | zero => rfl
  | succ time prior =>
    rw [run,prior]
    funext y x
    have readEmpty (j : Nat) : (zeroBand width).read j = fun _ => false := by funext z; simp [read,zeroBand]
    change rule ((zeroBand width).read (x.val+1) y)
      (verticalCount ((zeroBand width).read x.val) y +
        sideCount ((zeroBand width).read (x.val+1)) y +
        verticalCount ((zeroBand width).read (x.val+2)) y) = false
    rw [readEmpty,readEmpty,readEmpty]
    exact quiet

theorem wedgeBudget_le_uniform (width height : Nat) :
    wedgeBudget width height ≤ (width+1)*((height+1)/2+width/2) := by
  rw [wedgeBudget_formula,Nat.mul_add]
  apply Nat.add_le_add_left
  rw [Nat.mul_comm (width+1) (width/2)]
  have half : (width+1)/2 ≤ width+1 := Nat.div_le_self _ _
  exact Nat.mul_le_mul_left _ half

/-- The finite band stays empty from the sum of its column budgets. -/
theorem finite_band_extinct_by_wedge (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand width) (origin : Int) (height : Nat) (fits : band.InRows origin height)
    (time : Nat) (after : wedgeBudget width height ≤ time) :
    ∀ y x, band.run rule time y x = false := by
  let t := wedgeBudget width height
  have vanished : band.run rule t = zeroBand width :=
    funext fun y => funext (finite_band_extinct_by_column rule supported band origin height fits y)
  rw [show time = t+(time-t) by dsimp [t]; omega,run_add,vanished,zero_run rule (quietOf rule supported)]
  exact fun _ _ => rfl

theorem finite_band_extinct_from (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand width) (origin : Int) (height : Nat) (fits : band.InRows origin height)
    (time : Nat) (after : (width+1)*((height+1)/2+width/2) ≤ time) :
    ∀ y x, band.run rule time y x = false :=
  finite_band_extinct_by_wedge rule supported band origin height fits time
    (Nat.le_trans (wedgeBudget_le_uniform width height) after)

theorem finite_band_extinct (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand width) (origin : Int) (height : Nat) (fits : band.InRows origin height) :
    ∀ y x, band.run rule ((width+1)*((height+1)/2+width/2)) y x = false :=
  finite_band_extinct_from rule supported band origin height fits _ (Nat.le_refl _)

/-- The bound concerns the full plane to the east of the moving ray.
    The plane west of the initial cut can contain arbitrary cells. -/
theorem physical_extinct_by_wedge {width : Nat} (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (grid : Config) (column origin : Int) (height : Nat)
    (east : ∀ p, column+(width : Int) < p.1 → grid p = false)
    (rows : (project (width := width) grid column).InRows origin height)
    (time : Nat) (after : wedgeBudget width height ≤ time) (x : Nat) (y : Int) :
    evolve rule time grid (column+(time : Int)+(x : Int),y) = false := by
  rw [← run_project_exact rule (quietOf rule supported) grid column east time x y]
  by_cases inside : x < width+1
  · rw [read,dif_pos inside]
    exact finite_band_extinct_by_wedge rule supported _ origin height rows time after y ⟨x,inside⟩
  · rw [read,dif_neg inside]

theorem physical_extinct_from {width : Nat} (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (grid : Config) (column origin : Int) (height : Nat)
    (east : ∀ p, column+(width : Int) < p.1 → grid p = false)
    (rows : (project (width := width) grid column).InRows origin height)
    (time : Nat) (after : (width+1)*((height+1)/2+width/2) ≤ time) (x : Nat) (y : Int) :
    evolve rule time grid (column+(time : Int)+(x : Int),y) = false :=
  physical_extinct_by_wedge rule supported grid column origin height east rows time
    (Nat.le_trans (wedgeBudget_le_uniform width height) after) x y

/-- A full finite row reaches the top edge allowed by the wedge. -/
def filledRow (width : Nat) : MovingBand width := fun y _ => y == 0

private theorem filledRow_far (rule : Rule) (quiet : rule false 0 = false) (width time x : Nat) (y : Int)
    (past : (time : Int) < y) : ((filledRow width).run rule time).read x y = false := by
  induction time generalizing x y with
  | zero =>
    by_cases inside : x < width+1
    · rw [read,dif_pos inside,run,filledRow]
      simp [show y ≠ 0 by omega]
    · rw [read,dif_neg inside]
  | succ time prior =>
    by_cases inside : x < width+1
    · rw [read,dif_pos inside,run]
      let previous := (filledRow width).run rule time
      change rule (previous.read (x+1) y)
        (verticalCount (previous.read x) y + sideCount (previous.read (x+1)) y +
          verticalCount (previous.read (x+2)) y) = false
      have gone (col : Nat) (row : Int) (bound : (time : Int) < row) : previous.read col row = false :=
        prior col row bound
      have low : (time : Int) < y-1 := by omega
      have mid : (time : Int) < y := by omega
      have high : (time : Int) < y+1 := by omega
      simp only [verticalCount,sideCount,gone _ _ low,gone _ _ mid,gone _ _ high]
      exact quiet
    · rw [read,dif_neg inside]

theorem filledRow_tip (rule : Rule) (supported : rule = life ∨ rule = highLife) (width time x : Nat) :
    ((filledRow width).run rule time).read x (time : Int) = true ↔ x+2*time ≤ width := by
  induction time generalizing x with
  | zero =>
    by_cases inside : x < width+1
    · rw [read,dif_pos inside,run,filledRow]
      simp only [Int.natCast_zero,beq_self_eq_true,true_iff]
      omega
    · rw [read,dif_neg inside]
      simp only [Bool.false_eq_true,false_iff]
      omega
  | succ time prior =>
    by_cases inside : x < width+1
    · rw [read,dif_pos inside,run]
      let previous := (filledRow width).run rule time
      let z : Int := ((time+1 : Nat) : Int)
      change rule (previous.read (x+1) z)
        (verticalCount (previous.read x) z + sideCount (previous.read (x+1)) z +
          verticalCount (previous.read (x+2)) z) = true ↔ _
      have off (col : Nat) : previous.read col z = false := filledRow_far rule (quietOf rule supported) width time col z (by dsimp [z]; omega)
      have upper (col : Nat) : previous.read col (z+1) = false := by
        exact filledRow_far rule (quietOf rule supported) width time col (z+1) (by dsimp [z]; omega)
      have lower : z-1 = (time : Int) := by dsimp [z]; omega
      simp only [verticalCount,sideCount,off,upper,lower]
      have reduce (a b c : Bool) :
          rule false (tripleCount a false false + (bit b+bit false) + tripleCount c false false) =
            (a && b && c) := by
        simpa only [tripleCount, show bit false = 0 from rfl,Nat.add_zero,Nat.zero_add,Nat.add_assoc]
          using birthOfTriple rule supported a b c
      change rule false (tripleCount (previous.read x (time : Int)) false false +
        (bit (previous.read (x+1) (time : Int))+bit false) +
        tripleCount (previous.read (x+2) (time : Int)) false false) = true ↔ _
      rw [reduce,Bool.and_eq_true,Bool.and_eq_true]
      change (((filledRow width).run rule time).read x (time : Int) = true ∧
        ((filledRow width).run rule time).read (x+1) (time : Int) = true) ∧
        ((filledRow width).run rule time).read (x+2) (time : Int) = true ↔ _
      rw [prior,prior,prior]
      omega
    · rw [read,dif_neg inside]
      simp only [Bool.false_eq_true,false_iff]
      omega

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand

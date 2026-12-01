import CVLab.MovingBandSeamProfiles

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand

/-- Read agreement on the exact rectangular support of one point update. -/
theorem advance_read_congr_box (rule : Rule) (a b : MovingBand width) (x : Nat) (y : Int)
    (same : ∀ c, x ≤ c → c ≤ x+2 → ∀ r, y-1 ≤ r → r ≤ y+1 → a.read c r = b.read c r) :
    (a.advance rule).read x y = (b.advance rule).read x y := by
  by_cases inside : x < width+1
  · simp only [read,dif_pos inside]
    change rule (a.read (x+1) y)
      (verticalCount (a.read x) y + sideCount (a.read (x+1)) y + verticalCount (a.read (x+2)) y) =
      rule (b.read (x+1) y)
        (verticalCount (b.read x) y + sideCount (b.read (x+1)) y + verticalCount (b.read (x+2)) y)
    have inColumns (r : Int) (low : y-1 ≤ r) (high : r ≤ y+1) :
        a.read x r = b.read x r ∧ a.read (x+1) r = b.read (x+1) r ∧
          a.read (x+2) r = b.read (x+2) r :=
      ⟨same x (by omega) (by omega) r low high,
       same (x+1) (by omega) (by omega) r low high,
       same (x+2) (by omega) (by omega) r low high⟩
    obtain ⟨left₀,mid₀,right₀⟩ := inColumns (y-1) (by omega) (by omega)
    obtain ⟨left₁,mid₁,right₁⟩ := inColumns y (by omega) (by omega)
    obtain ⟨left₂,mid₂,right₂⟩ := inColumns (y+1) (by omega) (by omega)
    simp only [verticalCount,sideCount,left₀,mid₀,right₀,left₁,mid₁,right₁,left₂,mid₂,right₂]
  · simp only [read,dif_neg inside]

theorem run_read_congr_box (rule : Rule) (a b : MovingBand width) (time x : Nat) (y : Int)
    (same : ∀ c, x ≤ c → c ≤ x+2*time → ∀ r, y-(time : Int) ≤ r → r ≤ y+(time : Int) →
      a.read c r = b.read c r) : (a.run rule time).read x y = (b.run rule time).read x y := by
  induction time generalizing x y with
  | zero => exact same x (by omega) (by omega) y (by omega) (by omega)
  | succ time before =>
    rw [run,run]
    apply advance_read_congr_box
    intro c xLow xHigh r yLow yHigh
    apply before
    intro i lower upper j bot top
    exact same i (by omega) (by omega) j (by omega) (by omega)

def union (a b : MovingBand width) : MovingBand width := fun y x => a y x || b y x

theorem union_read (a b : MovingBand width) (x : Nat) (y : Int) :
    (a.union b).read x y = (a.read x y || b.read x y) := by
  by_cases inside : x < width+1 <;> simp [read,union,inside]

def BlankColumns (band : MovingBand width) (x : Nat) : Prop :=
  ∀ col, x ≤ col → col ≤ x+2 → ∀ y, band.read col y = false

private theorem blank_advance (rule : Rule) (quiet : rule false 0 = false)
    (band : MovingBand width) (x : Nat) (blank : band.BlankColumns x) (y : Int) :
    (band.advance rule).read x y = false := by
  by_cases inside : x < width+1
  · rw [read,dif_pos inside]
    change rule (band.read (x+1) y)
      (verticalCount (band.read x) y + sideCount (band.read (x+1)) y + verticalCount (band.read (x+2)) y) = false
    simp only [verticalCount,sideCount,blank x (by omega) (by omega),blank (x+1) (by omega) (by omega),
      blank (x+2) (by omega) (by omega)]
    exact quiet
  · exact dif_neg inside

theorem advance_union_separated (rule : Rule) (quiet : rule false 0 = false) (a b : MovingBand width)
    (separated : ∀ x, a.BlankColumns x ∨ b.BlankColumns x) :
    (a.union b).advance rule = (a.advance rule).union (b.advance rule) := by
  funext y x
  have law : ((a.union b).advance rule).read x.val y =
      ((a.advance rule).union (b.advance rule)).read x.val y := by
    rw [union_read]
    rcases separated x.val with left|right
    · have same : ((a.union b).advance rule).read x.val y = (b.advance rule).read x.val y := by
        apply advance_read_congr_box
        intro col lo hi row _ _
        rw [union_read,left col lo hi row,Bool.false_or]
      rw [same,blank_advance rule quiet a x.val left y,Bool.false_or]
    · have same : ((a.union b).advance rule).read x.val y = (a.advance rule).read x.val y := by
        apply advance_read_congr_box
        intro col lo hi row _ _
        rw [union_read,right col lo hi row,Bool.or_false]
      rw [same,blank_advance rule quiet b x.val right y,Bool.or_false]
  simpa only [read,dif_pos x.isLt] using law

/-- One may superpose donor evolutions for the entire interval certified
    to have no horizontal interaction. -/
theorem run_union_separated (rule : Rule) (quiet : rule false 0 = false) (a b : MovingBand width)
    (time : Nat)
    (separated : ∀ t, t < time → ∀ x, (a.run rule t).BlankColumns x ∨ (b.run rule t).BlankColumns x) :
    (a.union b).run rule time = (a.run rule time).union (b.run rule time) := by
  induction time with
  | zero => rfl
  | succ t prior =>
    rw [run,run,run,prior (fun k h => separated k (Nat.lt_trans h (Nat.lt_succ_self t)))]
    exact advance_union_separated rule quiet _ _ (separated t (Nat.lt_succ_self t))


theorem empty_runs (rule : Rule) (quiet : rule false 0 = false) (width : Nat) (t : Nat) :
    run rule (fun (_ : Int) (_ : Fin (width+1)) => false) t = fun _ _ => false := by
  induction t with
  | zero => rfl
  | succ t prior =>
    rw [run,prior]
    funext y x
    have blank : BlankColumns (width := width) (fun _ _ => false) x.val := fun c _ _ row => by simp [read]
    have dark := blank_advance rule quiet _ x.val blank y
    simpa only [read,dif_pos x.isLt] using dark

/-- An initial empty gap of two columns per step ensures that two
    horizontally separated donors evolve independently for that long. -/
theorem run_union_gap (rule : Rule) (quiet : rule false 0 = false) (a b : MovingBand width)
    (west east time : Nat) (gap : west+2*time < east)
    (left : ∀ col, west < col → ∀ row, a.read col row = false)
    (right : ∀ col, col < east → ∀ row, b.read col row = false) :
    (a.union b).run rule time = (a.run rule time).union (b.run rule time) := by
  let empty : MovingBand width := fun _ _ => false
  have dark (t x : Nat) (y : Int) : (empty.run rule t).read x y = false := by
    rw [empty_runs rule quiet width t]
    simp [read]
  apply run_union_separated rule quiet
  intro t early x
  by_cases after : west < x
  · apply Or.inl
    intro col lower upper y
    rw [← dark t col y]
    apply run_read_congr_box
    intro c min max row low high
    rw [left c (by omega) row]
    simp [empty,read]
  · apply Or.inr
    intro col lower upper y
    rw [← dark t col y]
    apply run_read_congr_box
    intro c min max row low high
    rw [right c (by omega) row]
    simp [empty,read]


/-- The eastern part may continue after the western part has vanished.
    Only the finite time before extinction needs an isolation gap. -/
theorem run_union_of_left_dies (rule : Rule) (quiet : rule false 0 = false) (a b : MovingBand width)
    (west east extinction : Nat) (gap : west+2*extinction < east)
    (left : ∀ col, west < col → ∀ row, a.read col row = false)
    (right : ∀ col, col < east → ∀ row, b.read col row = false)
    (dead : a.run rule extinction = fun _ _ => false) (time : Nat) :
    (a.union b).run rule time = (a.run rule time).union (b.run rule time) := by
  by_cases early : time ≤ extinction
  · exact run_union_gap rule quiet a b west east time (by omega) left right
  · have stage := run_union_gap rule quiet a b west east extinction gap left right
    have remainder : time = extinction+(time-extinction) := by omega
    rw [remainder,run_add,stage,dead]
    have leftBlank (c : MovingBand width) : union (fun _ _ => false) c = c := by
      funext y x
      simp [union]
    rw [leftBlank,run_add,run_add,dead,empty_runs rule quiet width,leftBlank]

def WestOf (band : MovingBand width) (column : Nat) : Prop :=
  ∀ x, column < x → ∀ y, band.read x y = false

def EastOf (band : MovingBand width) (column : Nat) : Prop :=
  ∀ x, x < column → ∀ y, band.read x y = false

theorem WestOf.stitch {a b : MovingBand width} {column : Nat}
    (leftA : a.WestOf column) (leftB : b.WestOf column) (cut : Int) :
    (stitch cut a b).WestOf column := by
  intro x west y
  rw [stitch_read,leftA x west,leftB x west]
  simp

theorem EastOf.stitch {a b : MovingBand width} {column : Nat}
    (rightA : a.EastOf column) (rightB : b.EastOf column) (cut : Int) :
    (stitch cut a b).EastOf column := by
  intro x east y
  rw [stitch_read,rightA x east,rightB x east]
  simp

theorem stitch_union (cut : Int) (a b c d : MovingBand width) :
    stitch cut (a.union c) (b.union d) = (stitch cut a b).union (stitch cut c d) := by
  funext y x
  by_cases side : y ≤ cut <;> simp [stitch,union,side]

theorem stitch_empty_upper (cut : Int) (a : MovingBand width)
    (above : ∀ y, cut < y → ∀ x, a.read x y = false) :
    stitch cut a (fun _ _ => false) = a := by
  funext y x
  by_cases side : y ≤ cut
  · exact if_pos side
  · simpa only [stitch,if_neg side,read,dif_pos x.isLt] using (above y (by omega) x.val).symm

theorem empty_quiet (width : Nat) (rule : Rule) (quiet : rule false 0 = false) (cut : Int) :
    PermanentlyQuiet rule (fun (_ : Int) (_ : Fin (width+1)) => false) cut := by
  intro t x
  rw [empty_runs rule quiet width t]
  simp [read]

theorem quiet_of_one_step_death (rule : Rule) (quiet : rule false 0 = false)
    (a : MovingBand width) (cut : Int) (initial : a.QuietRow cut)
    (dead : a.advance rule = fun _ _ => false) : a.PermanentlyQuiet rule cut := by
  intro t x
  cases t with
  | zero => exact initial x
  | succ t =>
    rw [show t+1 = 1+t by omega,run_add]
    change ((a.advance rule).run rule t).read x cut = false
    rw [dead]
    exact empty_quiet width rule quiet cut t x

private theorem quiet_union_of_left_dies (rule : Rule) (quiet : rule false 0 = false)
    (a b : MovingBand width) (west east : Nat) (gap : west+2 < east)
    (left : a.WestOf west) (right : b.EastOf east)
    (dead : a.advance rule = fun _ _ => false) (cut : Int) :
    (a.union b).PermanentlyQuiet rule cut ↔
      a.PermanentlyQuiet rule cut ∧ b.PermanentlyQuiet rule cut := by
  have reads (t x : Nat) :
      ((a.union b).run rule t).read x cut =
        ((a.run rule t).read x cut || (b.run rule t).read x cut) := by
    rw [run_union_of_left_dies rule quiet a b west east 1 (by omega) left right dead,union_read]
  constructor
  · intro both
    exact ⟨fun t x => (Bool.or_eq_false_iff.mp ((reads t x).symm.trans (both t x))).1,
      fun t x => (Bool.or_eq_false_iff.mp ((reads t x).symm.trans (both t x))).2⟩
  · rintro ⟨qa,qb⟩ t x
    rw [reads,qa t x,qb t x]
    rfl

theorem checkPair_eq_true_of_parts (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (cut : Int) (lower upper : MovingBand width)
    (ql : lower.PermanentlyQuiet rule cut) (qu : upper.PermanentlyQuiet rule cut) :
    checkPair rule cut lower upper = true ↔ (stitch cut lower upper).PermanentlyQuiet rule cut := by
  unfold checkPair
  rw [(checkSeparator_exact rule supported lower cut).mpr ql,
    (checkSeparator_exact rule supported upper cut).mpr qu]
  exact checkSeparator_exact rule supported _ _

theorem checkPair_empty_upper (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (cut : Int) (a : MovingBand width) (qa : a.PermanentlyQuiet rule cut)
    (above : ∀ y, cut < y → ∀ x, a.read x y = false) :
    checkPair rule cut a (fun _ _ => false) = true := by
  have zero : rule false 0 = false := by rcases supported with rfl|rfl <;> decide
  apply (checkPair_eq_true_of_parts rule supported cut a _ qa (empty_quiet _ _ zero _)).mpr
  rwa [stitch_empty_upper cut a above]

/-- Two guarded horizontal blocks can be checked independently at the same
    seam. A failed western check is visible before the isolated western
    halves would die, and a successful check lets the western join die too. -/
theorem checkPair_union_gap (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (cut : Int) (a b c d : MovingBand width) (west east : Nat) (gap : west+2 < east)
    (la : a.WestOf west) (lb : b.WestOf west) (rc : c.EastOf east) (rd : d.EastOf east)
    (deadA : a.advance rule = fun _ _ => false) (deadB : b.advance rule = fun _ _ => false)
    (qa : a.QuietRow cut) (qb : b.QuietRow cut)
    (qc : c.PermanentlyQuiet rule cut) (qd : d.PermanentlyQuiet rule cut) :
    checkPair rule cut (a.union c) (b.union d) = (checkPair rule cut a b && checkPair rule cut c d) := by
  have zero : rule false 0 = false := by rcases supported with rfl|rfl <;> decide
  have quietA := quiet_of_one_step_death rule zero a cut qa deadA
  have quietB := quiet_of_one_step_death rule zero b cut qb deadB
  have quietAC := (quiet_union_of_left_dies rule zero a c west east gap la rc deadA cut).mpr ⟨quietA,qc⟩
  have quietBD := (quiet_union_of_left_dies rule zero b d west east gap lb rd deadB cut).mpr ⟨quietB,qd⟩
  let left := stitch cut a b
  let right := stitch cut c d
  have ls : left.WestOf west := la.stitch lb cut
  have rs : right.EastOf east := rc.stitch rd cut
  have dead (next : (left.advance rule).QuietRow cut) : left.advance rule = fun _ _ => false := by
    rw [advance_stitch_if_quiet rule cut a b qa qb (quietA 1) (fun x => by
      simpa only [read,dif_pos x.isLt] using next x.val),deadA,deadB]
    funext y x
    simp [stitch]
  apply Bool.eq_iff_iff.mpr
  rw [checkPair_eq_true_of_parts rule supported cut _ _ quietAC quietBD,
    Bool.and_eq_true,checkPair_eq_true_of_parts rule supported cut a b quietA quietB,
    checkPair_eq_true_of_parts rule supported cut c d qc qd,stitch_union]
  change (left.union right).PermanentlyQuiet rule cut ↔
    left.PermanentlyQuiet rule cut ∧ right.PermanentlyQuiet rule cut
  constructor
  · intro joined
    have onFirst (x : Nat) : (left.advance rule).read x cut = false := by
      have first := joined 1 x
      rw [run_union_gap rule zero left right west east 1 (by omega) ls rs,union_read] at first
      exact (Bool.or_eq_false_iff.mp first).1
    exact (quiet_union_of_left_dies rule zero left right west east gap ls rs
      (dead onFirst) cut).mp joined
  · rintro ⟨lq,rq⟩
    exact (quiet_union_of_left_dies rule zero left right west east gap ls rs
      (dead (lq 1)) cut).mpr ⟨lq,rq⟩

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand

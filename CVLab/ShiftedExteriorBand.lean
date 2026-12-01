import CVLab.AdaptiveExteriorBand

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand

/-- Initial agreement on and east of a column. -/
def AgreeEast (left right : Config) (column : Int) : Prop :=
  ∀ p, column ≤ p.1 → left p = right p

def EastSufficient (rule : Rule) (time : Nat) (input output : Int) : Prop :=
  ∀ left right, AgreeEast left right input → AgreeEast (evolve rule time left) (evolve rule time right) output

theorem eastSufficient_of_cone (rule : Rule) (time : Nat) (input output : Int)
    (boundary : input ≤ output-(time : Int)) : EastSufficient rule time input output := by
  intro left right same p next
  apply evolve_local
  intro q within
  exact same q (by omega)

private def edgeLine (time : Nat) (hole : Option Int) (y : Int) : Bool :=
  decide (-(time : Int) ≤ y ∧ y ≤ (time : Int)) && !(hole == some y)

def edgeSeed (edge : Int) (time : Nat) (hole : Option Int) : Config :=
  shift (edge,0) (columnOnly (edgeLine time hole))

theorem edgeSeed_front (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (edge : Int) (time : Nat) (hole : Option Int) :
    evolve rule time (edgeSeed edge time hole) (edge+(time : Int),0) = true ↔
      ∀ j, -(time : Int) ≤ j → j ≤ (time : Int) → edgeLine time hole j = true := by
  unfold edgeSeed
  rw [evolve_shift]
  change evolve rule time (columnOnly (edgeLine time hole)) (sub (edge+(time : Int),0) (edge,0)) = true ↔ _
  have whereRead : sub (edge+(time : Int),0) (edge,0) = ((time : Int),0) := by
    apply Prod.ext <;> simp only [sub,Prod.fst,Prod.snd] <;> omega
  rw [whereRead,blank_frontier_exact rule supported]
  simp only [Int.zero_sub,Int.zero_add]

private theorem edgeSeed_live (rule : Rule) (supported : rule = life ∨ rule = highLife) (edge : Int) (time : Nat) :
    evolve rule time (edgeSeed edge time none) (edge+(time : Int),0) = true := by
  apply (edgeSeed_front rule supported edge time none).mpr
  intro j lo hi
  simp [edgeLine,lo,hi]

private theorem edgeSeed_missing (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (edge : Int) (time : Nat) (y : Int) (inside : -(time : Int) ≤ y ∧ y ≤ (time : Int)) :
    evolve rule time (edgeSeed edge time (some y)) (edge+(time : Int),0) = false := by
  cases reading : evolve rule time (edgeSeed edge time (some y)) (edge+(time : Int),0)
  · rfl
  · have all := (edgeSeed_front rule supported edge time (some y)).mp reading
    have never := all y inside.1 inside.2
    simp [edgeLine] at never

theorem edgeSeed_changes_one (edge : Int) (time : Nat) (y : Int)
    (inside : -(time : Int) ≤ y ∧ y ≤ (time : Int)) (p : Point) :
    edgeSeed edge time none p ≠ edgeSeed edge time (some y) p ↔ p = (edge,y) := by
  rcases p with ⟨x,j⟩
  by_cases col : x = edge
  · subst x
    by_cases row : j = y
    · subst j
      simp [edgeSeed,shift,sub,columnOnly,edgeLine,inside.1,inside.2]
    · simp [edgeSeed,shift,sub,columnOnly,edgeLine,row,Ne.symm row]
  · have notHere : x-edge ≠ 0 := by omega
    simp [edgeSeed,shift,sub,columnOnly,notHere,col]

theorem edgeSeed_point_flip (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (edge : Int) (time : Nat) (hole : Int) (inside : -(time : Int) ≤ hole ∧ hole ≤ (time : Int)) :
    evolve rule time (edgeSeed edge time none) (edge+(time : Int),0) = true ∧
      evolve rule time (edgeSeed edge time (some hole)) (edge+(time : Int),0) = false :=
  ⟨edgeSeed_live rule supported edge time,edgeSeed_missing rule supported edge time hole inside⟩

/-- The boundary at the left side of the cone is necessary even for
    finite inputs in one column. -/
theorem eastSufficient_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (time : Nat) (input output : Int) :
    EastSufficient rule time input output ↔ input ≤ output-(time : Int) := by
  constructor
  · intro exact
    apply Int.le_of_not_gt
    intro later
    let edge := output-(time : Int)
    have same : AgreeEast (edgeSeed edge time none) (edgeSeed edge time (some 0)) input := by
      intro p after
      apply Classical.byContradiction
      intro unlike
      have only := (edgeSeed_changes_one edge time 0 (by omega) p).mp unlike
      rw [only] at after
      change input ≤ edge at after
      change edge < input at later
      omega
    have aligns : edge+(time : Int) = output := by dsimp [edge]; omega
    have joined := exact _ _ same (edge+(time : Int),0) (by rw [aligns]; exact Int.le_refl _)
    rw [edgeSeed_live rule supported,edgeSeed_missing rule supported edge time 0 (by omega)] at joined
    contradiction
  · exact eastSufficient_of_cone rule time input output

/-- A finite-width evaluation at a prescribed slower output column.
    The extra input columns are precisely the time minus the shift. -/
theorem slower_band_exact {width : Nat} (rule : Rule) (quiet : rule false 0 = false)
    (grid : Config) (column : Int) (time shift : Nat) (speed : shift ≤ time)
    (blank : ∀ p, column+(width : Int) < p.1 → grid p = false) (x : Nat) (y : Int) :
    ((project (width := width+(time-shift)) grid (column-((time-shift : Nat) : Int))).run rule time).read x y =
      evolve rule time grid (column+(shift : Int)+(x : Int),y) := by
  have left : column-((time-shift : Nat) : Int)+(time : Int) = column+(shift : Int) := by omega
  have bound : ∀ p, column-((time-shift : Nat) : Int)+((width+(time-shift) : Nat) : Int) < p.1 →
      grid p = false := by
    intro p outside
    apply blank
    omega
  rw [run_project_exact rule quiet _ _ bound,left]

/-- Evaluate a finite observation at a prescribed horizon and output
    shift by using the minimal western geometric input boundary. -/
def observeShifted (rule : Rule) (width height time shift : Nat)
    (grid : Config) (column origin : Int) : CompactRaster (width+(time-shift)) height :=
  let input := project (width := width+(time-shift)) grid (column-((time-shift : Nat) : Int))
  let data := sample input (height+2*time) (origin-(time : Int))
  (adaptiveTrace rule height time data).layer (Fin.last time)

theorem observeShifted_exact (rule : Rule) (quiet : rule false 0 = false)
    (width height time shift : Nat) (speed : shift ≤ time) (grid : Config) (column origin : Int)
    (blank : ∀ p, column+(width : Int) < p.1 → grid p = false)
    (x : Fin (width+(time-shift)+1)) (y : Fin height) :
    (observeShifted rule width height time shift grid column origin).expand[y.val][x.val] =
      evolve rule time grid (column+(shift : Int)+(x.val : Int),origin+(y.val : Int)) := by
  rw [observeShifted,adaptiveLayer_exact rule quiet,layer_trace_sample,Int.sub_add_cancel]
  simp only [sample,Vector.getElem_ofFn,Fin.val_last]
  have reads := slower_band_exact rule quiet grid column time shift speed blank x.val (origin+(y.val : Int))
  simpa only [read,dif_pos x.isLt] using reads

theorem rational_halo_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (column : Int) (p q n halo : Nat) (speed : p ≤ q) :
    EastSufficient rule (q*n) (column-(halo : Int)) (column+((p*n : Nat) : Int)) ↔
      (q-p)*n ≤ halo := by
  rw [eastSufficient_iff rule supported]
  have monotone : p*n ≤ q*n := Nat.mul_le_mul_right n speed
  have diff : (q-p)*n = q*n-p*n := Nat.sub_mul q p n
  omega

theorem no_constant_west_halo (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (column : Int) (p q halo : Nat) (slower : p < q) :
    ∃ horizon : Nat,
      ¬ EastSufficient rule (q*horizon) (column-(halo : Int)) (column+((p*horizon : Nat) : Int)) := by
  refine ⟨halo+1,?_⟩
  rw [rational_halo_iff rule supported column p q (halo+1) halo (Nat.le_of_lt slower)]
  have positive : 1 ≤ q-p := by omega
  have grows : 1*(halo+1) ≤ (q-p)*(halo+1) := Nat.mul_le_mul_right _ positive
  omega

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand

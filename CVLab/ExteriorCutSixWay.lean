import CVLab.ExteriorCutPinned
import CVLab.PackedExteriorCut

namespace CVLab.CausalColumnSeam.ExteriorCut

def sixTime (stage : Fin 6) : Fin 7 := ⟨stage.val+1,by have fit := stage.isLt; omega⟩

def sixQuery (stage : Fin 6) : QuietProbe.Observation 8 :=
  if stage.val < 3 then ⟨0,0,stage == 1,by decide,by decide⟩
  else if stage = 3 then ⟨1,0,false,by decide,by decide⟩ else ⟨5,0,stage == 4,by decide,by decide⟩

def sixPinned : PinnedBank 6 5 8 :=
  ⟨⟨sixTime,fun stage => [sixQuery stage]⟩,
    fun y => if -6 ≤ y then (1041039 : Nat).testBit (y+6).toNat else false,
    fun i => (#v[3,3,2,2,3,3,0,3,1,0,2,2] : Vector (Row 2) 12).get i⟩

private theorem six_delay_zero (stage : Fin 6) : (sixQuery stage).delay = 0 := by
  unfold sixQuery
  split
  · rfl
  · split <;> rfl

private def sixCheck (high : Bool) (rows : Int → Row 2) (stage : Fin 6) : Bool :=
  pointCheck high (sixTime stage).val sixPinned.line rows (sixQuery stage).center (sixQuery stage).live

private theorem sixCheck_exact (high : Bool) (rows : Int → Row 2) (stage : Fin 6) :
    sixCheck high rows stage = true ↔ sixPinned.holds high rows stage := by
  change sixCheck high rows stage = true ↔ ∀ q ∈ [sixQuery stage], physical q high (sixTime stage).val 0 sixPinned.line rows
  simpa only [List.mem_singleton,forall_eq,Int.zero_add,sixCheck] using
    pointCheck_exact (sixQuery stage) (six_delay_zero stage) high (sixTime stage).val 0 sixPinned.line rows

private def rows5 (a b c d e : Row 2) (i : Fin 5) : Row 2 :=
  (#v[a,b,c,d,e] : Vector (Row 2) 5).get i

private def fillSix (a b c d e : Row 2) : Int → Row 2 := sixPinned.withSuffix 3 (rows5 a b c d e)

private theorem rows5_eta (f : Fin 5 → Row 2) : rows5 (f 0) (f 1) (f 2) (f 3) (f 4) = f := by
  funext i
  have fits := i.isLt
  have kind : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
  rcases kind with h|h|h|h|h
  · rw [show i = 0 from Fin.ext h]; rfl
  · rw [show i = 1 from Fin.ext h]; rfl
  · rw [show i = 2 from Fin.ext h]; rfl
  · rw [show i = 3 from Fin.ext h]; rfl
  · rw [show i = 4 from Fin.ext h]; rfl

private theorem fillSix_same (rows : Int → Row 2) (pinned : sixPinned.pinned rows) (j : Int)
    (lo : -3 ≤ j) (hi : j ≤ 11) : fillSix (rows (-3)) (rows (-2)) (rows (-1)) (rows 0) (rows 1) j = rows j := by
  have representative := sixPinned.withSuffix_agrees 3 rows pinned j (by omega) (by omega)
  have eta := rows5_eta (fun i => rows ((i.val : Int)+3-6))
  change rows5 (rows (-3)) (rows (-2)) (rows (-1)) (rows 0) (rows 1) =
    (fun i => rows ((i.val : Int)+3-6)) at eta
  unfold fillSix
  rw [eta]
  exact representative

private theorem window_bounds : ∀ stage : Fin 6,
    -3 ≤ ((sixQuery stage).center : Int)-((sixTime stage).val : Int) ∧
    ((sixQuery stage).center : Int)+((sixTime stage).val : Int) ≤ 11 := by decide +kernel

private theorem sixCheck_congr (high : Bool) (rows other : Int → Row 2) (stage : Fin 6)
    (same : ∀ j : Int, -3 ≤ j → j ≤ 11 → rows j = other j) : sixCheck high rows stage = sixCheck high other stage := by
  apply pointCheck_congr
  intro j lo hi
  have bound := window_bounds stage
  exact same j (by omega) (by omega)

private theorem outer_read_only_last (high : Bool) (a b c d e : Row 2) (stage : Fin 6)
    (outer : stage = 0 ∨ stage = 4 ∨ stage = 5) :
    sixCheck high (fillSix a b c d e) stage = sixCheck high (fillSix 0 0 c d e) stage := by
  apply pointCheck_congr
  intro j lo hi
  have lower : -1 ≤ j := by
    rcases outer with h|h|h <;> subst stage
    · change -1 ≤ j at lo; exact lo
    · change 0 ≤ j at lo; omega
    · change -1 ≤ j at lo; exact lo
  unfold fillSix PinnedBank.withSuffix
  apply sixPinned.fill_congr
  intro k atPosition
  have kFits := k.isLt
  have past : 3 ≤ k.val := by omega
  simp only [dif_pos past]
  have kind : k.val-3 = 2 ∨ k.val-3 = 3 ∨ k.val-3 = 4 := by omega
  rcases kind with h|h|h
  · have eq : (⟨k.val-3,by omega⟩ : Fin 5) = 2 := Fin.ext h
    rw [eq]
    rfl
  · have eq : (⟨k.val-3,by omega⟩ : Fin 5) = 3 := Fin.ext h
    rw [eq]
    rfl
  · have eq : (⟨k.val-3,by omega⟩ : Fin 5) = 4 := Fin.ext h
    rw [eq]
    rfl

private def allowed : List (Row 2 × Row 2 × Row 2) := [(0,0,2),(1,1,3),(2,1,3),(3,0,3),(3,1,2),(3,1,3)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem outer_choices : ∀ (high : Bool) (c d e : Row 2),
    sixCheck high (fillSix 0 0 c d e) 0 = true →
    sixCheck high (fillSix 0 0 c d e) 4 = true →
    sixCheck high (fillSix 0 0 c d e) 5 = true →
    (c,d,e) ∈ allowed := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem middle_refusal : ∀ (high : Bool) (a b c d e : Row 2), (c,d,e) ∈ allowed →
    ¬ (sixCheck high (fillSix a b c d e) 1 = true ∧ sixCheck high (fillSix a b c d e) 2 = true ∧ sixCheck high (fillSix a b c d e) 3 = true) := by
  intro high a b c d e
  have fits := c.isLt
  have kind : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 := by omega
  rcases kind with h|h|h|h
  · rw [show c = 0 from Fin.ext h]; revert high a b d e; decide +kernel
  · rw [show c = 1 from Fin.ext h]; revert high a b d e; decide +kernel
  · rw [show c = 2 from Fin.ext h]; revert high a b d e; decide +kernel
  · rw [show c = 3 from Fin.ext h]; revert high a b d e; decide +kernel

private def witness (drop : Fin 6) : Fin 5 → Row 2 :=
  (#v[rows5 0 0 0 3 2,rows5 0 0 0 0 2,rows5 2 2 3 0 3,rows5 0 0 3 1 2,rows5 0 3 0 1 0,
    rows5 0 0 1 3 3] : Vector (Fin 5 → Row 2) 6).get drop

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem same_witnesses : ∀ (high : Bool) (drop stage : Fin 6), stage ≠ drop →
    sixCheck high (sixPinned.withSuffix 3 (witness drop)) stage = true := by decide +kernel

private theorem six_impossible (high : Bool) :
    ¬ (∃ rows, sixPinned.pinned rows ∧ ∀ stage, sixPinned.holds high rows stage) := by
  rintro ⟨rows,pinned,all⟩
  let a := rows (-3)
  let b := rows (-2)
  let c := rows (-1)
  let d := rows 0
  let e := rows 1
  have valid (stage : Fin 6) : sixCheck high (fillSix a b c d e) stage = true := by
    rw [sixCheck_congr high _ rows stage (fillSix_same rows pinned)]
    exact (sixCheck_exact high rows stage).mpr (all stage)
  have outer (stage : Fin 6) (placed : stage = 0 ∨ stage = 4 ∨ stage = 5) : sixCheck high (fillSix 0 0 c d e) stage = true := by
    rw [← outer_read_only_last high a b c d e stage placed]
    exact valid stage
  have stays := outer_choices high c d e (outer 0 (by decide)) (outer 4 (by decide)) (outer 5 (by decide))
  exact middle_refusal high a b c d e stays ⟨valid 1,valid 2,valid 3⟩

/-- All five-slot subfamilies can be realized at one fixed twelve-row
    boundary. The full six-slot family is impossible in both rules. -/
theorem six_way_obstruction (high : Bool) :
    (∀ drop : Fin 6, ∃ rows, sixPinned.pinned rows ∧ ∀ stage, stage ≠ drop → sixPinned.holds high rows stage) ∧
    ¬ (∃ rows, sixPinned.pinned rows ∧ ∀ stage, sixPinned.holds high rows stage) := by
  refine ⟨?_,six_impossible high⟩
  intro drop
  let rows := sixPinned.withSuffix 3 (witness drop)
  exact ⟨rows,sixPinned.withSuffix_pinned 3 _,fun stage keep =>
    (sixCheck_exact high rows stage).mp (same_witnesses high drop stage keep)⟩

end CVLab.CausalColumnSeam.ExteriorCut

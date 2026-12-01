import Std

namespace CVLab.IntervalCells

/-- One cell in an arrangement of vertical, horizontal and diagonal cuts.
Each coordinate has an inclusive integer interval. -/
structure Cell where
  loMin : Int
  loMax : Int
  hiMin : Int
  hiMax : Int
  spanMin : Int
  spanMax : Int

def Allows (c : Cell) (lo hi : Int) : Prop :=
  c.loMin ≤ lo ∧ lo ≤ c.loMax ∧
  c.hiMin ≤ hi ∧ hi ≤ c.hiMax ∧
  c.spanMin ≤ hi-lo ∧ hi-lo ≤ c.spanMax

def earliest (c : Cell) : Option (Int × Int) :=
  let hi := max c.hiMin (c.loMin+c.spanMin)
  let lo := max c.loMin (hi-c.spanMax)
  if c.loMin ≤ c.loMax ∧ c.spanMin ≤ c.spanMax ∧ hi ≤ min c.hiMax (c.loMax+c.spanMax)
  then some (lo,hi)
  else none

theorem earliest_sound (c : Cell) (lo hi : Int) (result : earliest c = some (lo,hi)) :
    Allows c lo hi ∧ ∀ otherLo otherHi, Allows c otherLo otherHi → hi ≤ otherHi := by
  have ⟨a,b,d,e,f,g⟩ := c
  unfold earliest at result
  dsimp only at result
  split at result
  · rename_i good
    have addresses := Prod.mk.inj (Option.some.inj result)
    obtain ⟨low,top⟩ := addresses
    subst lo
    subst hi
    simp only [Int.le_min] at good
    obtain ⟨lowGood,spanGood,hiGood,widthGood⟩ := good
    constructor
    · unfold Allows
      dsimp only
      change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
      omega
    · intro otherLo otherHi allowed
      unfold Allows at allowed
      dsimp only at allowed
      omega
  · contradiction

theorem earliest_complete (c : Cell) (lo hi : Int) (possible : Allows c lo hi) :
    (earliest c).isSome = true := by
  unfold earliest
  dsimp only
  unfold Allows at possible
  rcases possible with ⟨a,b,d,e,f,g⟩
  have good : c.loMin ≤ c.loMax ∧ c.spanMin ≤ c.spanMax ∧
      max c.hiMin (c.loMin+c.spanMin) ≤ min c.hiMax (c.loMax+c.spanMax) := by
    rw [Int.le_min]
    omega
  rw [if_pos good]
  rfl

def withGuard (c : Cell) (last : Int) : Cell :=
  { c with loMin := max c.loMin (last+2) }

theorem withGuard_exact (c : Cell) (last lo hi : Int) :
    Allows (withGuard c last) lo hi ↔ Allows c lo hi ∧ last+2 ≤ lo := by
  simp only [Allows,withGuard]
  omega


structure Axis where
  low : Int
  high : Int

def Axis.contains (axis : Axis) (v : Int) : Prop :=
  axis.low ≤ v ∧ v ≤ axis.high
instance (axis : Axis) (v : Int) : Decidable (axis.contains v) :=
  inferInstanceAs (Decidable (axis.low ≤ v ∧ v ≤ axis.high))

private def thresholds (cuts : List Int) : List Int :=
  cuts.flatMap fun cut => [cut,cut+1]

private theorem threshold_mem (cuts : List Int) (z : Int) (listed : z ∈ cuts) :
    z ∈ thresholds cuts ∧ z+1 ∈ thresholds cuts :=
  ⟨List.mem_flatMap.mpr ⟨z,listed,by simp⟩,List.mem_flatMap.mpr ⟨z,listed,by simp⟩⟩

private def endBefore (start : Int) : List Int → Int → Int
  | [], limit => limit
  | cut::rest, limit => endBefore start rest (if start < cut then min limit (cut-1) else limit)

private theorem endBefore_le (start limit : Int) (cuts : List Int) :
    endBefore start cuts limit ≤ limit := by
  induction cuts generalizing limit with
  | nil => exact Int.le_refl _
  | cons cut rest prior =>
    unfold endBefore
    split
    · exact Int.le_trans (prior _) (Int.min_le_left ..)
    · exact prior _

private theorem endBefore_bound (start limit : Int) (cuts : List Int) (cut : Int) (present : cut ∈ cuts)
    (above : start < cut) : endBefore start cuts limit < cut := by
  induction cuts generalizing limit with
  | nil => simp at present
  | cons first rest prior =>
    rcases List.mem_cons.mp present with rfl|tail
    · rw [endBefore,if_pos above]
      have a := endBefore_le start (min limit (cut-1)) rest
      have b := Int.min_le_right limit (cut-1)
      omega
    · exact prior _ tail

private theorem endBefore_keeps (start limit : Int) (cuts : List Int) (target : Int)
    (fit : target ≤ limit) (fixed : ∀ cut ∈ cuts, start < cut → target < cut) :
    target ≤ endBefore start cuts limit := by
  induction cuts generalizing limit with
  | nil => exact fit
  | cons cut rest prior =>
    apply prior
    · unfold endBefore at *
      split
      · rename_i other
        have bound := fixed cut List.mem_cons_self other
        rw [Int.le_min]
        exact ⟨fit,by omega⟩
      · exact fit
    · exact fun z present => fixed z (List.mem_cons_of_mem _ present)

private def scanStart (x : Int) : List Int → Int → Int
  | [], low => low
  | cut::rest, low => scanStart x rest (if cut ≤ x then max low cut else low)

private theorem scanStart_preserves (cuts : List Int) (x low : Int) (inside : low ≤ x) :
    low ≤ scanStart x cuts low ∧ scanStart x cuts low ≤ x := by
  induction cuts generalizing low with
  | nil => exact ⟨Int.le_refl _,inside⟩
  | cons cut rest prior =>
    unfold scanStart
    split
    · rename_i good
      have bounds := prior (max low cut) (by omega)
      exact ⟨by omega,bounds.2⟩
    · exact prior low inside

private theorem scanStart_member (cuts : List Int) (x low : Int) :
    scanStart x cuts low ∈ low::cuts := by
  induction cuts generalizing low with
  | nil => simp [scanStart]
  | cons cut rest prior =>
    unfold scanStart
    split
    · by_cases order : low ≤ cut
      · rw [Int.max_eq_right order]
        exact List.mem_cons_of_mem _ (prior cut)
      · rw [Int.max_eq_left (by omega)]
        rcases List.mem_cons.mp (prior low) with eq|tail
        · exact List.mem_cons.mpr (.inl eq)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)
    · rcases List.mem_cons.mp (prior low) with eq|tail
      · exact List.mem_cons.mpr (.inl eq)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)

private theorem scanStart_floor (cuts : List Int) (x low z : Int) (within : low ≤ x)
    (listed : z ∈ cuts) (fits : z ≤ x) :
    z ≤ scanStart x cuts low := by
  induction cuts generalizing low with
  | nil => simp at listed
  | cons head rest prior =>
    rcases List.mem_cons.mp listed with rfl|tail
    · rw [scanStart,if_pos fits]
      have bound := scanStart_preserves rest x (max low z) (by omega)
      omega
    · unfold scanStart
      split
      · apply prior _ (by omega) tail
      · exact prior low within tail

/-- One interval per candidate start. Sorting and enumerating every coordinate
    between cuts are unnecessary. Duplicate cuts can yield duplicate intervals. -/
def partition (box : Axis) (cuts : List Int) : List Axis :=
  ((box.low :: thresholds cuts).filter (fun z => decide (box.contains z))).map fun z =>
    ⟨z,endBefore z (thresholds cuts) box.high⟩

private theorem thresholds_size (cuts : List Int) : (thresholds cuts).length = 2*cuts.length := by
  induction cuts with
  | nil => rfl
  | cons head rest prior =>
    change ([head,head+1] ++ thresholds rest).length = _
    simp only [List.length_append,List.length_cons,List.length_nil,prior]
    omega

theorem partition_size (box : Axis) (cuts : List Int) :
    (partition box cuts).length ≤ 2*cuts.length+1 := by
  unfold partition
  rw [List.length_map]
  have bound := List.length_filter_le (p := fun z => decide (box.contains z)) (box.low::thresholds cuts)
  rw [List.length_cons,thresholds_size] at bound
  exact bound

theorem partition_complete (box : Axis) (cuts : List Int) (x : Int) (fits : box.contains x) :
    ∃ axis ∈ partition box cuts, axis.contains x := by
  let low := scanStart x (thresholds cuts) box.low
  let hi := endBefore low (thresholds cuts) box.high
  have bounds := scanStart_preserves (thresholds cuts) x box.low fits.1
  have listed := scanStart_member (thresholds cuts) x box.low
  refine ⟨⟨low,hi⟩,List.mem_map.mpr ⟨low,List.mem_filter.mpr
    ⟨listed,decide_eq_true ⟨bounds.1,Int.le_trans bounds.2 fits.2⟩⟩,rfl⟩,bounds.2,?_⟩
  apply endBefore_keeps _ _ _ _ fits.2
  intro cut selected above
  apply Int.lt_of_not_ge
  intro atMost
  have bound := scanStart_floor (thresholds cuts) x box.low cut fits.1 selected atMost
  exact (Int.not_le_of_gt above) bound

theorem partition_sound (box : Axis) (cuts : List Int) (axis : Axis)
    (listed : axis ∈ partition box cuts) (x : Int) (inside : axis.contains x) :
    box.contains x ∧ ∀ cut ∈ cuts, (x ≤ cut ↔ axis.low ≤ cut) ∧ (cut ≤ x ↔ cut ≤ axis.low) := by
  obtain ⟨low,known,rfl⟩ := List.mem_map.mp listed
  have src : box.contains low := of_decide_eq_true (List.mem_filter.mp known).2
  have highest := endBefore_le low box.high (thresholds cuts)
  refine ⟨⟨Int.le_trans src.1 inside.1,Int.le_trans inside.2 highest⟩,?_⟩
  dsimp [Axis.contains] at inside ⊢
  intro cut selected
  have pair := threshold_mem cuts cut selected
  constructor
  · constructor
    · exact fun atMost => Int.le_trans inside.1 atMost
    · intro atMost
      have before := endBefore_bound low box.high (thresholds cuts) (cut+1) pair.2 (by omega)
      have h := inside.2
      omega
  · constructor
    · intro after
      by_cases good : cut ≤ low
      · exact good
      · have before := endBefore_bound low box.high (thresholds cuts) cut pair.1 (by omega)
        have h := inside.2
        omega
    · exact fun lower => Int.le_trans lower inside.1

end CVLab.IntervalCells

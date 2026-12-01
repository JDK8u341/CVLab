import CVLab.MovingExteriorBand

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand

def padRight (band : MovingBand narrow) (_fits : narrow ≤ width) : MovingBand width :=
  fun y x => band.read x.val y

theorem read_padRight (band : MovingBand narrow) (fits : narrow ≤ width) (x : Nat) (y : Int) :
    (band.padRight fits).read x y = band.read x y := by
  by_cases inside : x < width+1
  · rw [read,dif_pos inside]
    rfl
  · rw [read,dif_neg inside,read,dif_neg (by omega)]

theorem padRight_advance (rule : Rule) (quiet : rule false 0 = false)
    (band : MovingBand narrow) (fits : narrow ≤ width) :
    (band.padRight fits).advance rule = (band.advance rule).padRight fits := by
  funext y x
  have reads : (band.padRight fits).read = band.read := funext fun a => funext (read_padRight band fits a)
  rw [advance,reads]
  change _ = (band.advance rule).read x.val y
  by_cases keep : x.val < narrow+1
  · rw [read,dif_pos keep]
    rfl
  · have away (i : Nat) (beyond : narrow+1 ≤ i) : band.read i = fun _ => false := by
      funext j
      exact dif_neg (Nat.not_lt_of_ge beyond)
    have discard : (band.advance rule).read x.val y = false := dif_neg keep
    change rule (band.read (x.val+1) y) (verticalCount (band.read x.val) y +
      sideCount (band.read (x.val+1)) y + verticalCount (band.read (x.val+2)) y) =
      (band.advance rule).read x.val y
    rw [away x.val (by omega),away (x.val+1) (by omega),away (x.val+2) (by omega),discard]
    exact quiet

theorem padRight_run (rule : Rule) (quiet : rule false 0 = false)
    (band : MovingBand narrow) (fits : narrow ≤ width) (time : Nat) :
    (band.padRight fits).run rule time = (band.run rule time).padRight fits := by
  induction time with
  | zero => rfl
  | succ t previous => rw [run,run,previous,padRight_advance rule quiet]

def trimRight (band : MovingBand width) (fits : narrow ≤ width) : MovingBand narrow :=
  fun y x => band y ⟨x.val,by have := x.isLt; omega⟩

theorem pad_trim (band : MovingBand width) (fits : narrow ≤ width)
    (clear : ∀ y (x : Fin (width+1)), narrow < x.val → band y x = false) :
    (band.trimRight fits).padRight fits = band := by
  funext y x
  by_cases keep : x.val < narrow+1
  · simp [padRight,read,trimRight,keep]
  · simpa [padRight,read,keep] using (clear y x (by omega)).symm

theorem trim_certificate (rule : Rule) (quiet : rule false 0 = false) (band : MovingBand width)
    (fits : narrow ≤ width) (clear : ∀ y (x : Fin (width+1)), narrow < x.val → band y x = false) (time : Nat) :
    ((band.trimRight fits).run rule time).padRight fits = band.run rule time := by
  rw [← padRight_run rule quiet,pad_trim band fits clear]


private def restore (data : Raster width height) : MovingBand width :=
  fun y x => if fit : 0 ≤ y ∧ y.toNat < height then data[y.toNat]'(fit.2) |>.get x else false

private theorem sample_restore (data : Raster width height) : (restore data).sample height 0 = data := by
  apply Vector.ext
  intro y inY
  apply Vector.ext
  intro x inX
  simp [sample,restore,inY]
  rfl

def padRow (row : Vector Bool (narrow+1)) (_fits : narrow ≤ width) : Vector Bool (width+1) :=
  .ofFn fun x => if allowed : x.val < narrow+1 then row[x.val] else false

def padRaster (data : Raster narrow height) (fits : narrow ≤ width) : Raster width height :=
  .ofFn fun y => padRow data[y.val] fits

private theorem padRaster_sample (band : MovingBand narrow) (fits : narrow ≤ width)
    (height : Nat) (origin : Int) :
    padRaster (band.sample height origin) fits = (band.padRight fits).sample height origin := by
  apply Vector.ext
  intro y yFits
  apply Vector.ext
  intro x xFits
  by_cases term : x < narrow+1 <;> simp [padRaster,padRow,sample,padRight,read,term]

theorem shrink_padRaster (rule : Rule) (quiet : rule false 0 = false) {height : Nat}
    (data : Raster narrow (height+2)) (fits : narrow ≤ width) :
    shrink rule (padRaster data fits) = padRaster (shrink rule data) fits := by
  rw [← sample_restore data,padRaster_sample,shrink_sample,padRight_advance rule quiet,← padRaster_sample,
    ← shrink_sample]

def trimRaster (data : Raster width height) (fits : narrow ≤ width) : Raster narrow height :=
  if same : width = narrow then same ▸ data
  else .ofFn fun y => .ofFn fun x => data[y.val][x.val]'(by have := x.isLt; omega)

theorem trimRaster_get (data : Raster width height) (fits : narrow ≤ width)
    (y : Fin height) (x : Fin (narrow+1)) :
    (trimRaster data fits)[y.val][x.val] = data[y.val][x.val]'(by have := x.isLt; omega) := by
  by_cases same : width = narrow
  · subst width
    simp [trimRaster]
  · simp only [trimRaster,dif_neg same,Vector.getElem_ofFn]

theorem pad_trim_raster (data : Raster width height) (fits : narrow ≤ width)
    (clear : ∀ (y : Fin height) (x : Fin (width+1)), narrow < x.val → data[y.val][x.val] = false) :
    padRaster (trimRaster data fits) fits = data := by
  apply Vector.ext
  intro y yFits
  apply Vector.ext
  intro x xFits
  by_cases term : x < narrow+1
  · simp only [padRaster,padRow,Vector.getElem_ofFn,dif_pos term]
    exact trimRaster_get data fits ⟨y,yFits⟩ ⟨x,term⟩
  · simp only [padRaster,padRow,Vector.getElem_ofFn,dif_neg term]
    exact (clear ⟨y,yFits⟩ ⟨x,xFits⟩ (show narrow < x by omega)).symm


theorem layer_padRaster (rule : Rule) (quiet : rule false 0 = false) {height depth : Nat}
    (data : Raster narrow (height+2*depth)) (fits : narrow ≤ width) (t : Fin (depth+1)) :
    layer (trace rule height depth (padRaster data fits)) t =
      padRaster (layer (trace rule height depth data) t) fits := by
  rw [← sample_restore data,padRaster_sample,layer_trace_sample,layer_trace_sample,
    padRight_run rule quiet,← padRaster_sample]

theorem layer_trim_certificate (rule : Rule) (quiet : rule false 0 = false) {height depth : Nat}
    (data : Raster width (height+2*depth)) (fits : narrow ≤ width)
    (clear : ∀ (y : Fin (height+2*depth)) (x : Fin (width+1)),
      narrow < x.val → data[y.val][x.val] = false) (t : Fin (depth+1)) :
    padRaster (layer (trace rule height depth (trimRaster data fits)) t) fits =
      layer (trace rule height depth data) t := by
  rw [← layer_padRaster rule quiet,pad_trim_raster data fits clear]


private def occupied (data : Raster width height) (x : Fin (width+1)) : Bool :=
  data.any fun row => row[x.val]

private theorem occupied_exact (data : Raster width height) (x : Fin (width+1)) :
    occupied data x = true ↔ ∃ y : Fin height, data[y.val][x.val] = true := by
  rw [occupied,Vector.any_eq_true]
  constructor
  · rintro ⟨y,fit,alive⟩
    exact ⟨⟨y,fit⟩,alive⟩
  · rintro ⟨y,alive⟩
    exact ⟨y.val,y.isLt,alive⟩

private def searchWidth (data : Raster width height) : (cap : Nat) → cap ≤ width → Nat
  | 0, _ => 0
  | cap+1, within =>
    if occupied data ⟨cap+1,by omega⟩ then cap+1 else searchWidth data cap (by omega)

private theorem searchWidth_atMost (data : Raster width height) (cap : Nat) (fits : cap ≤ width) :
    searchWidth data cap fits ≤ cap := by
  induction cap with
  | zero => exact Nat.le_refl _
  | succ cap prior =>
    rw [searchWidth]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (prior (by omega)) (Nat.le_succ _)

private theorem searchWidth_spec (data : Raster width height) (cap : Nat) (fits : cap ≤ width) (candidate : Nat) :
    searchWidth data cap fits ≤ candidate ↔
      ∀ (y : Fin height) (x : Fin (width+1)), candidate < x.val → x.val ≤ cap → data[y.val][x.val] = false := by
  induction cap with
  | zero =>
    constructor
    · intro _ _ x after below
      omega
    · intro _
      exact Nat.zero_le _
  | succ cap prior =>
    let edge : Fin (width+1) := ⟨cap+1,by omega⟩
    by_cases live : occupied data edge = true
    · rw [searchWidth,if_pos live]
      constructor
      · intro wide _ _ after before
        omega
      · intro blank
        apply Nat.le_of_not_gt
        intro tooThin
        obtain ⟨y,there⟩ := (occupied_exact data edge).mp live
        have gone := blank y edge tooThin (Nat.le_refl _)
        rw [there] at gone
        contradiction
    · rw [searchWidth,if_neg live,prior]
      constructor
      · intro old y x after before
        by_cases inside : x.val ≤ cap
        · exact old y x after inside
        · have atEdge : x = edge := Fin.ext (by dsimp [edge]; omega)
          subst x
          cases bit : data[y.val][edge.val]
          · rfl
          · exact False.elim (live ((occupied_exact data edge).mpr ⟨y,bit⟩))
      · intro blank y x after inside
        exact blank y x after (by omega)

/-- The last occupied exterior column of the entire finite working raster.
    Width zero still retains the ray itself. -/
def neededWidth (data : Raster width height) : Nat :=
  searchWidth data width (Nat.le_refl _)

theorem neededWidth_le (data : Raster width height) : neededWidth data ≤ width :=
  searchWidth_atMost data width (Nat.le_refl _)

/-- A smaller width is valid exactly when the discarded part of this
    entire raster is empty, including both vertical halos. -/
theorem neededWidth_spec (data : Raster width height) (candidate : Nat) :
    neededWidth data ≤ candidate ↔
      ∀ (y : Fin height) (x : Fin (width+1)), candidate < x.val → data[y.val][x.val] = false := by
  apply (searchWidth_spec data width (Nat.le_refl _) candidate).trans
  constructor
  · intro all y x after
    exact all y x after (by have := x.isLt; omega)
  · exact fun all y x after _ => all y x after

theorem neededWidth_padRaster (data : Raster narrow height) (fits : narrow ≤ width) :
    neededWidth (padRaster data fits) = neededWidth data := by
  apply Nat.le_antisymm
  · apply (neededWidth_spec _ _).mpr
    intro y x beyond
    by_cases inside : x.val < narrow+1
    · simp only [padRaster,padRow,Vector.getElem_ofFn,dif_pos inside]
      exact (neededWidth_spec data _).mp (Nat.le_refl _) y ⟨x.val,inside⟩ beyond
    · simp only [padRaster,padRow,Vector.getElem_ofFn,dif_neg inside]
  · apply (neededWidth_spec _ _).mpr
    intro y x beyond
    let col : Fin (width+1) := ⟨x.val,by have := x.isLt; omega⟩
    have blank := (neededWidth_spec (padRaster data fits) _).mp (Nat.le_refl _) y col beyond
    simpa only [padRaster,padRow,Vector.getElem_ofFn,dif_pos x.isLt,col] using blank

/-- A slice with an explicit actual width and an upper bound shared with
    adjacent slices. Expansion inserts zeros only to the right. -/
structure CompactRaster (bound height : Nat) where
  width : Nat
  fits : width ≤ bound
  cells : Raster width height

def CompactRaster.expand (raster : CompactRaster bound height) : Raster bound height :=
  padRaster raster.cells raster.fits

def CompactRaster.widen (raster : CompactRaster bound height) (fits : bound ≤ wider) :
    CompactRaster wider height :=
  ⟨raster.width,Nat.le_trans raster.fits fits,raster.cells⟩

def compact (data : Raster width height) : CompactRaster width height :=
  let width := neededWidth data
  ⟨width,neededWidth_le data,trimRaster data (neededWidth_le data)⟩

theorem compact_expand (data : Raster width height) : (compact data).expand = data := by
  exact pad_trim_raster data (neededWidth_le data) ((neededWidth_spec data _).mp (Nat.le_refl _))

/-- Among all exact decodings by padding a contiguous prefix with
    zeros, the constructed width is minimal. -/
theorem compact_minimal (data : Raster width height) (alternative : CompactRaster width height)
    (exact : alternative.expand = data) : (compact data).width ≤ alternative.width := by
  change neededWidth data ≤ _
  rw [← exact]
  unfold CompactRaster.expand
  rw [neededWidth_padRaster]
  exact neededWidth_le _

theorem padRaster_same (data : Raster width height) : padRaster data (Nat.le_refl _) = data := by
  apply Vector.ext
  intro y yFits
  apply Vector.ext
  intro x xFits
  simp only [padRaster,padRow,Vector.getElem_ofFn,dif_pos xFits]

theorem padRaster_assoc (data : Raster narrow height) (first : narrow ≤ width) (last : width ≤ wider) :
    padRaster (padRaster data first) last = padRaster data (Nat.le_trans first last) := by
  apply Vector.ext
  intro y yFits
  apply Vector.ext
  intro x xFits
  by_cases small : x < narrow+1
  · simp only [padRaster,padRow,Vector.getElem_ofFn,dif_pos small,dif_pos (show x < width+1 by omega)]
  · by_cases middle : x < width+1 <;> simp [padRaster,padRow,small,middle]

def CompactRaster.tighten (raster : CompactRaster bound height) : CompactRaster bound height :=
  (compact raster.cells).widen raster.fits

theorem CompactRaster.tighten_expand (raster : CompactRaster bound height) :
    raster.tighten.expand = raster.expand := by
  change padRaster (compact raster.cells).cells (Nat.le_trans (compact raster.cells).fits raster.fits) = _
  rw [← padRaster_assoc]
  change padRaster (compact raster.cells).expand raster.fits = _
  rw [compact_expand]
  rfl

theorem CompactRaster.tighten_width (raster : CompactRaster bound height) :
    raster.tighten.width = neededWidth raster.expand := by
  change neededWidth raster.cells = neededWidth (padRaster raster.cells raster.fits)
  rw [neededWidth_padRaster]

def CompactRaster.advance (rule : Rule) (raster : CompactRaster bound (height+2)) : CompactRaster bound height :=
  ⟨raster.width,raster.fits,shrink rule raster.cells⟩

theorem CompactRaster.advance_expand (rule : Rule) (quiet : rule false 0 = false)
    (raster : CompactRaster bound (height+2)) :
    (raster.advance rule).expand = shrink rule raster.expand := by
  exact (shrink_padRaster rule quiet raster.cells raster.fits).symm

def CompactRaster.middle (height halo : Nat) (raster : CompactRaster bound (height+2*halo)) :
    CompactRaster bound height :=
  ⟨raster.width,raster.fits,center height halo raster.cells⟩

theorem CompactRaster.middle_expand (height halo : Nat) (raster : CompactRaster bound (height+2*halo)) :
    (raster.middle height halo).expand = center height halo raster.expand := by
  apply Vector.ext
  intro y inside
  simp only [CompactRaster.middle,CompactRaster.expand,center,padRaster,Vector.getElem_ofFn]

structure AdaptiveTrace (bound height depth : Nat) where
  frames : Vector (CompactRaster bound height) (depth+1)
  updates : Nat

def AdaptiveTrace.layer (trace : AdaptiveTrace bound height depth) (t : Fin (depth+1)) :
    CompactRaster bound height :=
  trace.frames[depth-t.val]

private def adaptiveFrom (rule : Rule) (height : Nat) :
    (depth : Nat) → CompactRaster bound (height+2*depth) → AdaptiveTrace bound height depth
  | 0, data => ⟨#v[data.tighten],0⟩
  | depth+1, data =>
    let narrow := data.tighten
    let middle := narrow.middle height (depth+1)
    let work := (narrow.width+1)*(height+2*depth)
    let rest := adaptiveFrom rule height depth (narrow.advance rule)
    ⟨rest.frames.push middle,work+rest.updates⟩

/-- At each step test the actual finite working raster, discard its
    empty exterior columns, and continue with the remaining subband. -/
def adaptiveTrace (rule : Rule) (height depth : Nat) (data : Raster width (height+2*depth)) :
    AdaptiveTrace width height depth :=
  adaptiveFrom rule height depth ⟨width,Nat.le_refl _,data⟩

private theorem adaptiveFrom_exact (rule : Rule) (quiet : rule false 0 = false) (height depth : Nat)
    (data : CompactRaster bound (height+2*depth)) :
    (adaptiveFrom rule height depth data).frames.map CompactRaster.expand = trace rule height depth data.expand := by
  induction depth with
  | zero => simp [adaptiveFrom,trace,CompactRaster.tighten_expand]
  | succ depth prior =>
    simp only [adaptiveFrom,trace,Vector.map_push,prior,CompactRaster.advance_expand rule quiet,
      CompactRaster.middle_expand,CompactRaster.tighten_expand]

theorem adaptiveTrace_exact (rule : Rule) (quiet : rule false 0 = false) (height depth : Nat)
    (data : Raster width (height+2*depth)) :
    (adaptiveTrace rule height depth data).frames.map CompactRaster.expand = trace rule height depth data := by
  rw [adaptiveTrace,adaptiveFrom_exact rule quiet,CompactRaster.expand,padRaster_same]

theorem adaptiveLayer_exact (rule : Rule) (quiet : rule false 0 = false) (height depth : Nat)
    (data : Raster width (height+2*depth)) (t : Fin (depth+1)) :
    ((adaptiveTrace rule height depth data).layer t).expand = layer (trace rule height depth data) t := by
  rw [← adaptiveTrace_exact rule quiet]
  simp only [AdaptiveTrace.layer,layer,Vector.getElem_map]

private theorem traceUpdates_mono (fits : small ≤ large) (height depth : Nat) :
    traceUpdates small height depth ≤ traceUpdates large height depth := by
  induction depth with
  | zero => exact Nat.le_refl _
  | succ d prior => exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) prior

private theorem adaptiveFrom_updates_le (rule : Rule) (height depth : Nat)
    (data : CompactRaster bound (height+2*depth)) :
    (adaptiveFrom rule height depth data).updates ≤ traceUpdates data.width height depth := by
  induction depth with
  | zero => exact Nat.le_refl _
  | succ depth prior =>
    have thinner : data.tighten.width ≤ data.width := neededWidth_le _
    rw [adaptiveFrom,traceUpdates]
    apply Nat.add_le_add (Nat.mul_le_mul_right _ (by omega : data.tighten.width+1 ≤ data.width+1))
    have next := prior (data.tighten.advance rule)
    change (adaptiveFrom rule height depth (data.tighten.advance rule)).updates ≤
      traceUpdates data.tighten.width height depth at next
    exact Nat.le_trans next (traceUpdates_mono thinner height depth)

theorem adaptiveTrace_updates_le (rule : Rule) (height depth : Nat)
    (data : Raster width (height+2*depth)) :
    (adaptiveTrace rule height depth data).updates ≤ traceUpdates width height depth :=
  adaptiveFrom_updates_le rule height depth ⟨width,Nat.le_refl _,data⟩

private theorem adaptive_start (rule : Rule) (height depth : Nat)
    (data : CompactRaster bound (height+2*(depth+1))) :
    (adaptiveFrom rule height (depth+1) data).layer 0 = data.tighten.middle height (depth+1) := by
  simp only [AdaptiveTrace.layer,adaptiveFrom,Fin.val_zero,Nat.sub_zero,Vector.getElem_push_eq]

private theorem adaptive_next (rule : Rule) (height depth : Nat)
    (data : CompactRaster bound (height+2*(depth+1))) (t : Fin (depth+1)) :
    (adaptiveFrom rule height (depth+1) data).layer t.succ =
      (adaptiveFrom rule height depth (data.tighten.advance rule)).layer t := by
  have atRow : depth+1-(t.val+1) = depth-t.val := by omega
  simp only [AdaptiveTrace.layer,adaptiveFrom,Fin.val_succ,atRow,
    Vector.getElem_push_lt (by omega : depth-t.val < depth+1)]

private theorem adaptiveFrom_updates_sum (rule : Rule) (height depth : Nat)
    (data : CompactRaster bound (height+2*depth)) :
    (adaptiveFrom rule height depth data).updates =
      ((List.finRange depth).map fun t =>
        (((adaptiveFrom rule height depth data).layer t.castSucc).width+1)*(height+2*(depth-(t.val+1)))).sum := by
  induction depth with
  | zero => rfl
  | succ depth prior =>
    let next := data.tighten.advance rule
    have recurrence : (adaptiveFrom rule height (depth+1) data).updates =
        (data.tighten.width+1)*(height+2*depth)+(adaptiveFrom rule height depth next).updates := rfl
    rw [recurrence,List.finRange_succ,List.map_cons,List.map_map,List.sum_cons,prior]
    simp only [Fin.castSucc_zero,adaptive_start,Fin.val_zero,Nat.zero_add,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,
      CompactRaster.middle,Function.comp_apply]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro time _
    simp only [Function.comp_apply,← Fin.succ_castSucc,adaptive_next,Fin.val_succ]
    rfl

theorem adaptiveTrace_updates_sum (rule : Rule) (height depth : Nat)
    (data : Raster width (height+2*depth)) :
    (adaptiveTrace rule height depth data).updates =
      ((List.finRange depth).map fun t =>
        (((adaptiveTrace rule height depth data).layer t.castSucc).width+1)*(height+2*(depth-(t.val+1)))).sum :=
  adaptiveFrom_updates_sum rule height depth ⟨width,Nat.le_refl _,data⟩

private theorem adaptiveFrom_width_le (rule : Rule) (height depth : Nat)
    (data : CompactRaster bound (height+2*depth)) (t : Fin (depth+1)) :
    ((adaptiveFrom rule height depth data).layer t).width ≤ data.width := by
  induction depth with
  | zero =>
    have none : t = 0 := Fin.ext (by have := t.isLt; omega)
    subst t
    exact neededWidth_le _
  | succ depth prior =>
    cases t using Fin.cases with
    | zero => rw [adaptive_start]; exact neededWidth_le _
    | succ t =>
      rw [adaptive_next]
      exact Nat.le_trans (prior _ t) (neededWidth_le data.cells)

private theorem adaptiveFrom_width_monotone (rule : Rule) (height depth : Nat)
    (data : CompactRaster bound (height+2*depth)) (early late : Fin (depth+1)) (ordered : early.val ≤ late.val) :
    ((adaptiveFrom rule height depth data).layer late).width ≤
      ((adaptiveFrom rule height depth data).layer early).width := by
  induction depth with
  | zero =>
    have same : early = late := Fin.ext (by have := early.isLt; have := late.isLt; omega)
    rw [same]
    exact Nat.le_refl _
  | succ depth prior =>
    cases early using Fin.cases with
    | zero =>
      cases late using Fin.cases with
      | zero => exact Nat.le_refl _
      | succ t =>
        rw [adaptive_start,adaptive_next]
        exact adaptiveFrom_width_le rule height depth (data.tighten.advance rule) t
    | succ a =>
      cases late using Fin.cases with
      | zero => simp [Fin.val_succ] at ordered
      | succ b =>
        rw [adaptive_next,adaptive_next]
        exact prior _ a b (by simpa only [Fin.val_succ,Nat.add_le_add_iff_right] using ordered)

theorem adaptiveTrace_width_monotone (rule : Rule) (height depth : Nat)
    (data : Raster width (height+2*depth)) (early late : Fin (depth+1)) (ordered : early.val ≤ late.val) :
    ((adaptiveTrace rule height depth data).layer late).width ≤
      ((adaptiveTrace rule height depth data).layer early).width :=
  adaptiveFrom_width_monotone rule height depth ⟨width,Nat.le_refl _,data⟩ early late ordered

theorem adaptiveTrace_updates_lt (rule : Rule) (height depth : Nat)
    (data : Raster width (height+2*(depth+1))) (trims : neededWidth data < width)
    (positive : 0 < height+2*depth) :
    (adaptiveTrace rule height (depth+1) data).updates < traceUpdates width height (depth+1) := by
  let start : CompactRaster width (height+2*(depth+1)) := ⟨width,Nat.le_refl _,data⟩
  have rest := adaptiveFrom_updates_le rule height depth (start.tighten.advance rule)
  have thinner : start.tighten.width < width := trims
  have tails : traceUpdates start.tighten.width height depth ≤ traceUpdates width height depth :=
    traceUpdates_mono (Nat.le_of_lt thinner) height depth
  change (start.tighten.width+1)*(height+2*depth) +
    (adaptiveFrom rule height depth (start.tighten.advance rule)).updates <
      (width+1)*(height+2*depth)+traceUpdates width height depth
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) positive) (Nat.le_trans rest tails)

private theorem adaptiveFrom_minimal (rule : Rule) (quiet : rule false 0 = false) (height depth : Nat)
    (data : CompactRaster bound (height+2*depth)) (band : MovingBand bound) (origin : Int)
    (same : data.expand = sample band (height+2*depth) origin) (t : Fin (depth+1)) :
    ((adaptiveFrom rule height depth data).layer t).width =
      neededWidth (sample (band.run rule t.val) (height+2*(depth-t.val)) (origin+(t.val : Int))) := by
  induction depth generalizing origin band with
  | zero =>
    have none : t = 0 := Fin.ext (by have := t.isLt; omega)
    subst t
    change data.tighten.width = neededWidth (sample band (height+2*0) (origin+0))
    rw [CompactRaster.tighten_width,same,Int.add_zero]
  | succ depth prior =>
    cases t using Fin.cases with
    | zero =>
      rw [adaptive_start]
      change data.tighten.width = _
      simp only [CompactRaster.tighten_width,Fin.val_zero,Nat.sub_zero,run,Int.natCast_zero,Int.add_zero,same]
    | succ t =>
      rw [adaptive_next,prior (data.tighten.advance rule) (band.advance rule) (origin+1)]
      · have when : t.succ.val = 1+t.val := by simp [Nat.add_comm]
        have len : depth+1-t.succ.val = depth-t.val := by simp only [Fin.val_succ]; omega
        rw [len,when,run_add]
        have address : origin+1+(t.val : Int) = origin+((1+t.val : Nat) : Int) := by omega
        rw [address]
        rfl
      · rw [CompactRaster.advance_expand rule quiet,CompactRaster.tighten_expand,same]
        exact shrink_sample rule band (height+2*depth) origin

theorem adaptiveSample_minimal (rule : Rule) (quiet : rule false 0 = false) (height depth : Nat)
    (band : MovingBand width) (origin : Int) (t : Fin (depth+1)) :
    ((adaptiveTrace rule height depth (sample band (height+2*depth) origin)).layer t).width =
      neededWidth (sample (band.run rule t.val) (height+2*(depth-t.val)) (origin+(t.val : Int))) :=
  adaptiveFrom_minimal rule quiet height depth ⟨width,Nat.le_refl _,_⟩ band origin (padRaster_same _) t

def adaptiveWindow (rule : Rule) (depth : Nat) (line : Fin (1+2*depth) → Bool)
    (rows : Fin (1+2*depth) → Row width) : AdaptiveTrace width 1 depth :=
  adaptiveTrace rule 1 depth (.ofFn fun y => .ofFn fun x => initialBit (line y) (rows y) x.val)

theorem adaptiveWindow_exact (rule : Rule) (quiet : rule false 0 = false) (depth : Nat)
    (line : Fin (1+2*depth) → Bool) (rows : Fin (1+2*depth) → Row width) (phase : Fin (depth+1)) :
    ((adaptiveWindow rule depth line rows).layer phase).expand =
      layer (windowTrace rule depth line rows) phase :=
  adaptiveLayer_exact rule quiet 1 depth _ phase

def CompactRaster.front (raster : CompactRaster bound height) (y : Fin height) : Bool :=
  raster.cells[y.val].get 0

def CompactRaster.isClear (raster : CompactRaster bound height) (y : Fin height) : Bool :=
  cleared raster.cells[y.val]

theorem CompactRaster.front_expand (raster : CompactRaster bound height) (y : Fin height) :
    raster.front y = raster.expand[y.val].get 0 := by
  unfold CompactRaster.front CompactRaster.expand
  rw [padRaster,Vector.getElem_ofFn]
  change _ = (padRow raster.cells[y.val] raster.fits)[0]
  simp only [padRow,Vector.getElem_ofFn,Fin.val_mk,dif_pos (by omega : 0 < raster.width+1)]
  rfl

theorem cleared_padRow (row : Vector Bool (narrow+1)) (fits : narrow ≤ width) :
    cleared (padRow row fits) = cleared row := by
  apply Bool.eq_iff_iff.mpr
  simp only [cleared,List.all_eq_true,mem_finRange,true_implies,Bool.not_eq_true']
  constructor
  · intro all k
    have checked := all (k.castLE fits)
    change (padRow row fits)[k.val+1] = false at checked
    have good : k.val+1 < narrow+1 := by have := k.isLt; omega
    simpa only [padRow,Vector.getElem_ofFn,dif_pos good] using checked
  · intro all k
    change (padRow row fits)[k.val+1] = false
    by_cases inside : k.val < narrow
    · have checked := all (k.castLT inside)
      have good : k.val+1 < narrow+1 := by omega
      simpa only [padRow,Vector.getElem_ofFn,dif_pos good] using checked
    · have out : ¬ k.val+1 < narrow+1 := by omega
      simp only [padRow,Vector.getElem_ofFn,dif_neg out]

theorem CompactRaster.clear_expand (raster : CompactRaster bound height) (y : Fin height) :
    raster.isClear y = cleared raster.expand[y.val] := by
  simp only [CompactRaster.isClear,CompactRaster.expand,padRaster,Vector.getElem_ofFn,cleared_padRow]

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand

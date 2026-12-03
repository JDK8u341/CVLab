import CVLab.ThresholdEndpointSignatures

namespace CVLab.ThresholdSeamClosure.Fiber

open EndpointSignatures (Legal portName)
open IndependentChainConditionalBudget (Port)
open IndependentGliderQueries (Thresholds)
open HighLifeRowBlocks.Clause (Chain.bits)

variable {m : Nat} {widths : Fin m → Nat}

abbrev Observation (widths : Fin m → Nat) := Port widths × Bool

def Matches (observations : List (Observation widths)) (t : Thresholds widths) : Prop :=
  ∀ item ∈ observations, MarkerInterface.bit t (portName item.1) = item.2

structure Bounds (widths : Fin m → Nat) where
  spans : Vector (Nat × Nat) m
  bounded : ∀ i, (spans.get i).2 ≤ widths i

def Bounds.lower (bounds : Bounds widths) (i : Fin m) : Nat := (bounds.spans.get i).1

def Bounds.upper (bounds : Bounds widths) (i : Fin m) : Nat := (bounds.spans.get i).2

def Bounds.ofFn (lower upper : Fin m → Nat) (bounded : ∀ i, upper i ≤ widths i) : Bounds widths :=
  ⟨Vector.ofFn (fun i => (lower i,upper i)),fun i => by simpa [Vector.get,Vector.getElem_ofFn] using bounded i⟩

@[simp] theorem Bounds.lower_ofFn (lower upper : Fin m → Nat) (bounded : ∀ i, upper i ≤ widths i) (i : Fin m) :
    (Bounds.ofFn lower upper bounded).lower i = lower i := by simp [Bounds.lower,Bounds.ofFn,Vector.get,Vector.getElem_ofFn]

@[simp] theorem Bounds.upper_ofFn (lower upper : Fin m → Nat) (bounded : ∀ i, upper i ≤ widths i) (i : Fin m) :
    (Bounds.ofFn lower upper bounded).upper i = upper i := by simp [Bounds.upper,Bounds.ofFn,Vector.get,Vector.getElem_ofFn]

def Bounds.Contains (bounds : Bounds widths) (t : Thresholds widths) : Prop :=
  ∀ i, bounds.lower i ≤ (t i).val ∧ (t i).val ≤ bounds.upper i

def Bounds.unrestricted (widths : Fin m → Nat) : Bounds widths := Bounds.ofFn (fun _ => 0) widths (fun _ => Nat.le_refl _)

def Bounds.observe (bounds : Bounds widths) (item : Observation widths) : Bounds widths :=
  let ⟨port,answer⟩ := item
  let lo := lowerAfter bounds.lower port.1 port.2 answer port.1
  let hi := upperAfter bounds.upper port.1 port.2 answer port.1
  ⟨bounds.spans.set port.1.val (lo,hi) port.1.isLt, fun i => by
    by_cases same : i = port.1
    · subst i
      change ((bounds.spans.set port.1.val (lo,hi) port.1.isLt)[port.1.val]).2 ≤ widths port.1
      rw [Vector.getElem_set_self]
      dsimp only [hi]
      unfold upperAfter
      split
      · exact Nat.le_trans (Nat.min_le_left ..) (bounds.bounded port.1)
      · exact bounds.bounded port.1
    · have different : port.1.val ≠ i.val := fun eq => same (Fin.ext eq.symm)
      change ((bounds.spans.set port.1.val (lo,hi) port.1.isLt)[i.val]).2 ≤ widths i
      rw [Vector.getElem_set_ne port.1.isLt i.isLt different]
      exact bounds.bounded i⟩

private theorem observe_low_high (bounds : Bounds widths) (item : Observation widths) (i : Fin m) :
    (bounds.observe item).lower i = lowerAfter bounds.lower item.1.1 item.1.2 item.2 i ∧
      (bounds.observe item).upper i = upperAfter bounds.upper item.1.1 item.1.2 item.2 i := by
  obtain ⟨port,answer⟩ := item
  by_cases same : i = port.1
  · subst i
    simp [Bounds.observe,Bounds.lower,Bounds.upper,Vector.get]
  · have different : port.1.val ≠ i.val := fun eq => same (Fin.ext eq.symm)
    simp [Bounds.observe,Bounds.lower,Bounds.upper,Vector.get,different,lowerAfter,upperAfter,same]

theorem Bounds.observe_exact (bounds : Bounds widths) (item : Observation widths) (t : Thresholds widths) :
    (bounds.observe item).Contains t ↔ bounds.Contains t ∧ MarkerInterface.bit t (portName item.1) = item.2 := by
  unfold Bounds.Contains
  simp only [(observe_low_high bounds item _).1,(observe_low_high bounds item _).2]
  exact marker_bounds t bounds.lower bounds.upper item.1.1 item.1.2 item.2

def collect (bounds : Bounds widths) (observations : List (Observation widths)) : Bounds widths :=
  observations.foldl Bounds.observe bounds

theorem collect_exact (bounds : Bounds widths) (observations : List (Observation widths)) (t : Thresholds widths) :
    (collect bounds observations).Contains t ↔ bounds.Contains t ∧ Matches observations t := by
  induction observations generalizing bounds with
  | nil => simp [collect,Matches]
  | cons item rest ih =>
    rw [show collect bounds (item::rest) = collect (bounds.observe item) rest from rfl,ih,Bounds.observe_exact]
    simp [Matches,and_assoc]

theorem matches_append (first extra : List (Observation widths)) (t : Thresholds widths) :
    Matches (first++extra) t ↔ Matches first t ∧ Matches extra t := by
  simp [Matches,List.mem_append,or_imp,forall_and]

def observationsBounds (observations : List (Observation widths)) : Bounds widths :=
  collect (Bounds.unrestricted widths) observations

theorem observationsBounds_exact (observations : List (Observation widths)) (t : Thresholds widths) :
    (observationsBounds observations).Contains t ↔ Matches observations t := by
  rw [observationsBounds,collect_exact]
  simp [Bounds.Contains,Bounds.unrestricted,Nat.le_of_lt_succ]

private def reflectPort (i : Fin m) (slot : Fin (widths i)) : Fin (widths i) :=
  ⟨widths i - slot.val - 1,by have := slot.isLt; omega⟩

private def dual (e : Seam widths) : Seam widths :=
  ⟨e.dst,reflectPort e.dst e.target,e.src,reflectPort e.src e.trigger⟩

private def mirror (t : Thresholds widths) : Thresholds widths :=
  fun i => ⟨widths i-(t i).val,by omega⟩

private theorem mirror_involutive (t : Thresholds widths) : mirror (mirror t) = t := by
  funext i
  apply Fin.ext
  change widths i - (widths i - (t i).val) = (t i).val
  have bound := (t i).isLt
  omega

private theorem dual_fits (e : Seam widths) (t : Thresholds widths) :
    (dual e).fits (fun i => (mirror t i).val) ↔ e.fits (fun i => (t i).val) := by
  unfold dual Seam.fits
  change (widths e.dst - (t e.dst).val ≤ widths e.dst - e.target.val - 1 →
    widths e.src - (t e.src).val ≤ widths e.src - e.trigger.val - 1) ↔
    ((t e.src).val ≤ e.trigger.val → (t e.dst).val ≤ e.target.val)
  have src := (t e.src).isLt
  have dst := (t e.dst).isLt
  have trigger := e.trigger.isLt
  have target := e.target.isLt
  omega

private theorem dual_legal (seams : List (Seam widths)) (t : Thresholds widths) :
    Legal (seams.map dual) (mirror t) ↔ Legal seams t := by
  constructor
  · intro legal e used
    exact (dual_fits e t).mp (legal _ (List.mem_map_of_mem used))
  · intro legal e used
    obtain ⟨old,listed,rfl⟩ := List.mem_map.mp used
    exact (dual_fits old t).mpr (legal _ listed)

private theorem mirror_bounds (bounds : Bounds widths) (t : Thresholds widths) :
    bounds.Contains t ↔
      ∀ i, widths i-bounds.upper i ≤ (mirror t i).val ∧
        (mirror t i).val ≤ widths i-bounds.lower i ∧ bounds.lower i ≤ widths i := by
  unfold Bounds.Contains
  constructor
  · intro inside i
    obtain ⟨low,high⟩ := inside i
    have within := (t i).isLt
    have valid := bounds.bounded i
    change widths i - bounds.upper i ≤ widths i - (t i).val ∧
      widths i - (t i).val ≤ widths i - bounds.lower i ∧ bounds.lower i ≤ widths i
    omega
  · intro inside i
    have boundsAt := inside i
    change widths i - bounds.upper i ≤ widths i - (t i).val ∧
      widths i - (t i).val ≤ widths i - bounds.lower i ∧ bounds.lower i ≤ widths i at boundsAt
    have within := (t i).isLt
    have valid := bounds.bounded i
    omega

structure Extrema (widths : Fin m → Nat) where
  least : Thresholds widths
  greatest : Thresholds widths

private def fromClose (seams : List (Seam widths)) (hi : Fin m → Nat) (bounded : ∀ i, hi i ≤ widths i) : Thresholds widths :=
  let closed := close seams hi
  fun i => ⟨closed.get i,Nat.lt_succ_of_le
    (Nat.le_trans ((close_greatest seams hi).1 i) (bounded i))⟩

def extremes (seams : List (Seam widths)) (bounds : Bounds widths) : Extrema widths :=
  ⟨mirror (fromClose (seams.map dual) (fun i => widths i-bounds.lower i) (fun _ => Nat.sub_le _ _)),
    fromClose seams bounds.upper bounds.bounded⟩

def Fits (seams : List (Seam widths)) (bounds : Bounds widths) (t : Thresholds widths) : Prop :=
  Legal seams t ∧ bounds.Contains t

theorem greatest_legal (seams : List (Seam widths)) (bounds : Bounds widths) :
    Legal seams (extremes seams bounds).greatest :=
  (close_greatest seams bounds.upper).2.1

theorem greatest_upper (seams : List (Seam widths)) (bounds : Bounds widths) (i : Fin m) :
    ((extremes seams bounds).greatest i).val ≤ bounds.upper i :=
  (close_greatest seams bounds.upper).1 i

theorem greatest_ge (seams : List (Seam widths)) (bounds : Bounds widths)
    {t : Thresholds widths} (fits : Fits seams bounds t) (i : Fin m) :
    (t i).val ≤ ((extremes seams bounds).greatest i).val :=
  (close_greatest seams bounds.upper).2.2 _ (fun j => (fits.2 j).2) fits.1 i

/-- Return one completion of a bounded request, rejecting contradictory observations. -/
def complete (seams : List (Seam widths)) (bounds : Bounds widths) : Option (Thresholds widths) :=
  let candidate := fromClose seams bounds.upper bounds.bounded
  if (List.finRange m).all (fun i => bounds.lower i ≤ (candidate i).val) then some candidate else none

theorem complete_fits (seams : List (Seam widths)) (bounds : Bounds widths)
    {t : Thresholds widths} (found : complete seams bounds = some t) : Fits seams bounds t := by
  unfold complete at found
  dsimp only at found
  split at found
  · rename_i check
    obtain rfl := Option.some.inj found
    exact ⟨greatest_legal seams bounds,fun i => ⟨of_decide_eq_true (List.all_eq_true.mp check i (mem_finRange i)),
      greatest_upper seams bounds i⟩⟩
  · contradiction

theorem complete_some (seams : List (Seam widths)) (bounds : Bounds widths)
    {t : Thresholds widths} (fits : Fits seams bounds t) :
    complete seams bounds = some (extremes seams bounds).greatest := by
  have check : (List.finRange m).all (fun i => bounds.lower i ≤ ((extremes seams bounds).greatest i).val) = true :=
    List.all_eq_true.mpr (fun i _ => decide_eq_true
      (Nat.le_trans (fits.2 i).1 (greatest_ge seams bounds fits i)))
  unfold complete
  dsimp only
  change (if (List.finRange m).all (fun i => bounds.lower i ≤ ((extremes seams bounds).greatest i).val)
    then some (extremes seams bounds).greatest else none) = _
  rw [if_pos check]

theorem extremes_exact (seams : List (Seam widths)) (bounds : Bounds widths) {seed : Thresholds widths}
    (fits : Fits seams bounds seed) :
    let ends := extremes seams bounds
    Fits seams bounds ends.least ∧ Fits seams bounds ends.greatest ∧
      ∀ t, Fits seams bounds t → ∀ i, (ends.least i).val ≤ (t i).val ∧ (t i).val ≤ (ends.greatest i).val := by
  let upper := fun i => widths i - bounds.lower i
  let reflected := fromClose (seams.map dual) upper (fun _ => Nat.sub_le _ _)
  have legalMirror : Legal (seams.map dual) reflected := (close_greatest (seams.map dual) upper).2.1
  have leastLegal : Legal seams (mirror reflected) := by
    apply (dual_legal seams _).mp
    rwa [mirror_involutive]
  have leastLe (t : Thresholds widths) (fits : Fits seams bounds t) (i : Fin m) :
      (mirror reflected i).val ≤ (t i).val := by
    have above := (close_greatest (seams.map dual) upper).2.2
      (fun i => (mirror t i).val) (fun j => ((mirror_bounds bounds t).mp fits.2 j).2.1)
      ((dual_legal seams t).mpr fits.1) i
    change widths i - (t i).val ≤ (reflected i).val at above
    change widths i - (reflected i).val ≤ (t i).val
    have within := (t i).isLt
    omega
  have leastLo (i : Fin m) : bounds.lower i ≤ (mirror reflected i).val := by
    have below : (reflected i).val ≤ widths i - bounds.lower i := (close_greatest (seams.map dual) upper).1 i
    have cap := (fits.2 i).1
    have width := (seed i).isLt
    change bounds.lower i ≤ widths i - (reflected i).val
    omega
  exact ⟨⟨leastLegal,fun i => ⟨leastLo i,Nat.le_trans (leastLe seed fits i) (fits.2 i).2⟩⟩,
    ⟨greatest_legal seams bounds,fun i => ⟨Nat.le_trans (fits.2 i).1 (greatest_ge seams bounds fits i),
      greatest_upper seams bounds i⟩⟩,
    fun t good i => ⟨leastLe t good i,greatest_ge seams bounds good i⟩⟩

def prepareBox (seams : List (Seam widths)) (box : Bounds widths) : Option (Extrema widths) :=
  (complete seams box).map fun greatest => ⟨mirror (fromClose (seams.map dual) (fun i => widths i-box.lower i)
    (fun _ => Nat.sub_le _ _)),greatest⟩

theorem prepareBox_some (seams : List (Seam widths)) (box : Bounds widths) :
    (prepareBox seams box).isSome = true ↔ ∃ t, Fits seams box t := by
  constructor
  · intro accepted
    have live : (complete seams box).isSome = true := by simpa [prepareBox] using accepted
    obtain ⟨t,found⟩ := Option.isSome_iff_exists.mp live
    exact ⟨t,complete_fits seams box found⟩
  · rintro ⟨t,fits⟩
    simp [prepareBox,complete_some seams _ fits]

theorem prepareBox_exact (seams : List (Seam widths)) (box : Bounds widths)
    {ends : Extrema widths} (found : prepareBox seams box = some ends) :
    Fits seams box ends.least ∧ Fits seams box ends.greatest ∧
      ∀ t, Fits seams box t → ∀ i, (ends.least i).val ≤ (t i).val ∧ (t i).val ≤ (ends.greatest i).val := by
  have live : (prepareBox seams box).isSome = true := by simp [found]
  obtain ⟨t,fits⟩ := (prepareBox_some seams box).mp live
  have same : extremes seams box = ends := by simpa [prepareBox,complete_some seams _ fits] using found
  subst ends
  exact extremes_exact seams box fits

/-- Validate the joint first answer and return the two feasible extremal completions. -/
def prepare (seams : List (Seam widths)) (observations : List (Observation widths)) : Option (Extrema widths) :=
  prepareBox seams (observationsBounds observations)

theorem prepare_some (seams : List (Seam widths)) (observations : List (Observation widths)) :
    (prepare seams observations).isSome = true ↔ ∃ t, Legal seams t ∧ Matches observations t := by
  simp only [prepare,prepareBox_some,Fits,observationsBounds_exact]

theorem prepare_exact (seams : List (Seam widths)) (observations : List (Observation widths))
    {ends : Extrema widths} (found : prepare seams observations = some ends) :
    (Legal seams ends.least ∧ Matches observations ends.least) ∧
    (Legal seams ends.greatest ∧ Matches observations ends.greatest) ∧
      ∀ t, Legal seams t → Matches observations t →
        ∀ i, (ends.least i).val ≤ (t i).val ∧ (t i).val ≤ (ends.greatest i).val := by
  simpa only [Fits,observationsBounds_exact,and_imp] using
    prepareBox_exact seams (observationsBounds observations) found

end CVLab.ThresholdSeamClosure.Fiber

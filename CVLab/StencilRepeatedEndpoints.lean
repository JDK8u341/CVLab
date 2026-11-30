import CVLab.StencilAnchorMasks
import CVLab.StencilStackPorts

namespace CVLab.StencilCompletion

def pinnedStart (bottom : Row5) : SeamSet :=
  Vector.ofFn fun a => if a = bottom then ~~~(0#32) else 0

theorem pinnedStart_has (bottom a b : Row5) : seamHas (pinnedStart bottom) (a,b) = true ↔ a = bottom := by
  change OddSupport.readBits (pinnedStart bottom)[a.val] b = true ↔ _
  simp only [pinnedStart,Vector.getElem_ofFn]
  by_cases same : a = bottom
  · rw [if_pos same]
    refine ⟨fun _ => same,fun _ => ?_⟩
    have yes := fullSeamSet_has (a,b)
    change OddSupport.readBits fullSeamSet[a.val] b = true at yes
    simpa only [fullSeamSet,Vector.getElem_replicate] using yes
  · simp [same,OddSupport.readBits]

theorem forwardRows_pinned (edges : EdgeTable) (bottom : Row5) :
    forwardRows edges (pinnedStart bottom) = edges.get bottom := by
  apply Vector.ext
  intro i inside
  apply BitVec.eq_of_getLsbD_eq
  intro j bound
  let a : Row5 := ⟨i,inside⟩
  let b : Row5 := ⟨j,bound⟩
  change seamHas (forwardRows edges (pinnedStart bottom)) (a,b) = edgeHas edges bottom a b
  apply Bool.eq_iff_iff.mpr
  simp only [forwardRows_has,pinnedStart_has,exists_eq_left]

def advanceMarkedWindow (zero two : EdgeTable) (start : SeamSet) : SeamSet :=
  forwardRows zero (forwardRows two (forwardRows two start))

theorem advanceMarkedWindow_exact (high : Bool) (zero two : EdgeTable) (start : SeamSet) :
    advanceMarkedWindow zero two start = blockForward (completeTables high zero two) start := by
  simp [advanceMarkedWindow,blockForward,verticalBlock,scanForward,completeTables]

private theorem scanForward_mono (tables : Row3 → EdgeTable) (word : List Row3) {a b : SeamSet}
    (contains : ∀ seam, seamHas a seam = true → seamHas b seam = true) :
    ∀ seam, seamHas (scanForward tables a word) seam = true → seamHas (scanForward tables b word) seam = true := by
  induction word generalizing a b with
  | nil => exact contains
  | cons label rest ih =>
    apply ih
    rintro ⟨mid,top⟩ present
    obtain ⟨low,seen,allowed⟩ := (forwardRows_has _ _ _ _).mp present
    exact (forwardRows_has _ _ _ _).mpr ⟨low,contains (low,mid) seen,allowed⟩

set_option maxHeartbeats 1000000 in
/-- A common reachable set that regenerates itself and includes every
    top row suffices for simultaneous endpoint completion at every longer length. -/
theorem repeatedEndpoints_of_core (high : Bool) (zero two : EdgeTable)
    (zeroGood : ∀ a b c, edgeHas zero a b c = (middleRow high a b c == 0))
    (twoGood : ∀ a b c, edgeHas two a b c = (middleRow high a b c == 2))
    (core : SeamSet)
    (entered : ∀ bottom, checkSeamSubset core
      (advanceMarkedWindow zero two (advanceMarkedWindow zero two (pinnedStart bottom))) = true)
    (continues : checkSeamSubset core (advanceMarkedWindow zero two core) = true)
    (endRows : forwardRows freeRowEdges core = fullSeamSet)
    (extra : Nat) (bottom top : Row5) :
    ∃ lower upper, Nonempty (RowFragment high (bottom,lower) (upper,top) (overlapWord (extra+2))) := by
  let tables := completeTables high zero two
  have reached (n : Nat) (seam : RowSeam) (inside : seamHas core seam = true) :
      seamHas (scanForward tables (pinnedStart bottom) (overlapWord (n+2))) seam = true := by
    induction n generalizing seam with
    | zero =>
      have good := checkSeamSubset_sound (entered bottom) seam.1 seam.2 inside
      change seamHas (scanForward tables (pinnedStart bottom) (verticalBlock ++ verticalBlock)) seam = true
      rw [scanForward_append]
      change seamHas (blockForward tables (blockForward tables (pinnedStart bottom))) seam = true
      rw [← advanceMarkedWindow_exact high,← advanceMarkedWindow_exact high]
      exact good
    | succ n ih =>
      rw [show n+1+2 = (n+2)+1 by omega,overlapWord_append]
      rw [scanForward_append]
      apply scanForward_mono tables (overlapWord 1) (fun s inCore => ih s inCore) seam
      have good := checkSeamSubset_sound continues seam.1 seam.2 inside
      change seamHas (blockForward tables core) seam = true
      rw [← advanceMarkedWindow_exact high]
      exact good
  obtain ⟨upper, inCore⟩ := (looseSeam_forward core).mp endRows top
  obtain ⟨⟨first,lower⟩,pinned,found⟩ :=
    (scanForward_path high tables (completeTables_valid high zero two zeroGood twoGood) _ _ (upper,top)).mp
      (reached extra (upper,top) inCore)
  have same := (pinnedStart_has bottom first lower).mp pinned
  subst first
  exact ⟨lower,upper,found⟩

end CVLab.StencilCompletion

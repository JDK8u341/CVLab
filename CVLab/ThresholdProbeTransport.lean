import CVLab.ThresholdSingleProbeProfile

namespace CVLab.ThresholdSeamClosure.ProbeTransport

open EndpointSignatures
open Fiber (Matches)
open Projection (Range)
open IndependentGliderQueries (Thresholds)

variable {m : Nat} {widths : Fin m → Nat} {seams : List (Seam widths)}

/-- Moving a threshold within one piece preserves every fixed read outside that piece. -/
private theorem keeps_outer (lane : Fin m) {r : Range} (observations : List (Fiber.Observation widths))
    (outside : ∀ o ∈ observations, o.1.1 = lane → ¬ EndpointSignatures.Range.Internal r o.1.2.val)
    (t : Thresholds widths) (next : Fin (widths lane+1))
    (before : r.Has (t lane).val) (after : r.Has next.val) (matched : Matches observations t) :
    Matches observations (setThreshold t lane next) := by
  intro o listed
  have agreement : MarkerInterface.bit (setThreshold t lane next) (portName o.1) =
      MarkerInterface.bit t (portName o.1) := by
    by_cases spot : o.1.1 = lane
    · let k := o.1.2.val
      have far := outside _ listed spot
      change ¬ (r.lo ≤ k ∧ k+1 < r.hi) at far
      unfold MarkerInterface.bit
      change decide ((setThreshold t lane next o.1.1).val ≤ k) =
        decide ((t o.1.1).val ≤ k)
      rw [spot,set_at]
      have ⟨_,_⟩ := before
      have ⟨_,_⟩ := after
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    · unfold MarkerInterface.bit
      change decide ((setThreshold t lane next o.1.1).val ≤ o.1.2.val) =
        decide ((t o.1.1).val ≤ o.1.2.val)
      rw [set_other _ _ _ _ spot]
  exact agreement.trans (matched o listed)

/-- Relocate a probe within one feasible piece while preserving other lanes and all fixed answers. -/
theorem move (lane : Fin m) {r : Range} (valid : r ∈ supported seams [] lane)
    (observations : List (Fiber.Observation widths))
    (outside : ∀ o ∈ observations, o.1.1 = lane → ¬ EndpointSignatures.Range.Internal r o.1.2.val)
    {x y : Nat} (source : EndpointSignatures.Range.Internal r x) (target : EndpointSignatures.Range.Internal r y)
    (answer : Bool) (t : Thresholds widths) (legal : Legal seams t) (matched : Matches observations t)
    (oldRead : MarkerInterface.bit t (lane,x) = answer) :
    ∃ u, Legal seams u ∧ Matches observations u ∧ MarkerInterface.bit u (lane,y) = answer ∧
      ∀ i, i ≠ lane → u i = t i := by
  by_cases good : MarkerInterface.bit t (lane,y) = answer
  · exact ⟨t,legal,matched,good,fun _ _ => rfl⟩
  have oldIn : r.Has (t lane).val := by
    obtain ⟨xLow,xHigh⟩ := source
    obtain ⟨yLow,yHigh⟩ := target
    cases answer with
    | false =>
      have above : ¬ (t lane).val ≤ x := of_decide_eq_false oldRead
      have below : (t lane).val ≤ y := by
        by_cases test : (t lane).val ≤ y
        · exact test
        · exact False.elim (good (decide_eq_false test))
      exact ⟨by omega,by omega⟩
    | true =>
      have below : (t lane).val ≤ x := of_decide_eq_true oldRead
      have above : ¬ (t lane).val ≤ y := fun h => good (decide_eq_true h)
      exact ⟨by omega,by omega⟩
  let seat := if answer then y else y+1
  have inPiece : r.Has seat := by
    have ⟨_,_⟩ := target
    cases answer <;> simp [seat,Range.Has] <;> omega
  let next : Fin (widths lane+1) := ⟨seat,Nat.lt_of_lt_of_le inPiece.2 (supported_range seams [] valid).2⟩
  let u := setThreshold t lane next
  refine ⟨u,(moveWithin seams [] lane (supported_piece seams [] valid) t next oldIn inPiece legal).1,
    keeps_outer lane observations outside t next oldIn inPiece matched,?_,fun i other => set_other _ _ _ _ other⟩
  unfold MarkerInterface.bit
  change decide ((setThreshold t lane next lane).val ≤ y) = answer
  rw [set_at]
  cases answer <;> simp [next,seat]

/-- Joint feasibility keeps the exact shared first transcript when one marker moves. -/
theorem feasibility (lane : Fin m) {r : Range} (valid : r ∈ supported seams [] lane)
    (observations : List (Fiber.Observation widths))
    (outside : ∀ o ∈ observations, o.1.1 = lane → ¬ EndpointSignatures.Range.Internal r o.1.2.val)
    {x y : Nat} (source : EndpointSignatures.Range.Internal r x) (target : EndpointSignatures.Range.Internal r y)
    (answer : Bool) :
    (∃ t, Legal seams t ∧ Matches observations t ∧ MarkerInterface.bit t (lane,x) = answer) ↔
      ∃ t, Legal seams t ∧ Matches observations t ∧ MarkerInterface.bit t (lane,y) = answer := by
  constructor
  · rintro ⟨t,legal,matched,read⟩
    obtain ⟨u,good,fits,marked,_⟩ := move lane valid observations outside source target answer t legal matched read
    exact ⟨u,good,fits,marked⟩
  · rintro ⟨t,legal,matched,read⟩
    obtain ⟨u,good,fits,marked,_⟩ := move lane valid observations outside target source answer t legal matched read
    exact ⟨u,good,fits,marked⟩

theorem matches_cons (p : IndependentChainConditionalBudget.Port widths) (answer : Bool)
    (observations : List (Fiber.Observation widths)) (t : Thresholds widths) :
    Matches ((p,answer)::observations) t ↔ MarkerInterface.bit t (portName p) = answer ∧ Matches observations t := by
  simp [Matches,List.mem_cons,forall_eq_or_imp]

/-- Transport keeps both coordinate extrema on every other lane of the legal fiber. -/
theorem extrema_other (g : Fiber.Geometry seams) (lane : Fin m) {r : Range} (valid : r ∈ supported seams [] lane)
    (observations : List (Fiber.Observation widths))
    (outside : ∀ o ∈ observations, o.1.1 = lane → ¬ EndpointSignatures.Range.Internal r o.1.2.val)
    {x y : Nat} (source : EndpointSignatures.Range.Internal r x) (target : EndpointSignatures.Range.Internal r y)
    (answer : Bool) {a b : Fiber.Plan seams}
    (compiledA : g.compile ((SingleProbe.interiorPort lane r valid x source,answer)::observations) = some a)
    (compiledB : g.compile ((SingleProbe.interiorPort lane r valid y target,answer)::observations) = some b)
    (i : Fin m) (other : i ≠ lane) :
    a.ends.least i = b.ends.least i ∧ a.ends.greatest i = b.ends.greatest i := by
  let p := SingleProbe.interiorPort lane r valid x source
  let q := SingleProbe.interiorPort lane r valid y target
  have ⟨loA,hiA,boundA⟩ := Fiber.prepare_exact seams _ (g.compile_exact _ compiledA).1
  have ⟨loB,hiB,boundB⟩ := Fiber.prepare_exact seams _ (g.compile_exact _ compiledB).1
  have carry (t : Thresholds widths) (legal : Legal seams t)
      (seen : Matches ((p,answer)::observations) t) :
      ∃ u, Legal seams u ∧ Matches ((q,answer)::observations) u ∧ u i = t i := by
    obtain ⟨read,rest⟩ := (matches_cons ..).mp seen
    obtain ⟨u,good,fits,read,kept⟩ := move lane valid observations outside source target answer t legal rest read
    exact ⟨u,good,(matches_cons ..).mpr ⟨read,fits⟩,kept i other⟩
  have back (t : Thresholds widths) (legal : Legal seams t)
      (seen : Matches ((q,answer)::observations) t) :
      ∃ u, Legal seams u ∧ Matches ((p,answer)::observations) u ∧ u i = t i := by
    obtain ⟨read,rest⟩ := (matches_cons ..).mp seen
    obtain ⟨u,good,fits,read,kept⟩ := move lane valid observations outside target source answer t legal rest read
    exact ⟨u,good,(matches_cons ..).mpr ⟨read,fits⟩,kept i other⟩
  obtain ⟨f,goodF,seenF,atF⟩ := carry _ loA.1 loA.2
  obtain ⟨h,goodH,seenH,atH⟩ := back _ loB.1 loB.2
  obtain ⟨k,goodK,seenK,atK⟩ := carry _ hiA.1 hiA.2
  obtain ⟨l,goodL,seenL,atL⟩ := back _ hiB.1 hiB.2
  have loA' := (boundA h goodH seenH i).1
  have loB' := (boundB f goodF seenF i).1
  have hiA' := (boundA l goodL seenL i).2
  have hiB' := (boundB k goodK seenK i).2
  rw [atH] at loA'
  rw [atF] at loB'
  rw [atL] at hiA'
  rw [atK] at hiB'
  exact ⟨Fin.ext (Nat.le_antisymm loA' loB'),Fin.ext (Nat.le_antisymm hiB' hiA')⟩

/-- If the base fiber does not meet the piece, every interior probe gives the same partition. -/
theorem compile_disjoint (g : Fiber.Geometry seams) (lane : Fin m) {r : Range}
    (observations : List (Fiber.Observation widths))
    (avoid : ∀ t, Legal seams t → Matches observations t → ¬ r.Has (t lane).val)
    (valid : r ∈ supported seams [] lane) {x y : Nat}
    (source : EndpointSignatures.Range.Internal r x) (target : EndpointSignatures.Range.Internal r y)
    (answer : Bool) :
    g.compile ((SingleProbe.interiorPort lane r valid x source,answer)::observations) =
      g.compile ((SingleProbe.interiorPort lane r valid y target,answer)::observations) := by
  apply g.compile_congr
  intro t legal
  simp only [matches_cons]
  by_cases matched : Matches observations t
  · have sameBit : MarkerInterface.bit t (lane,x) = MarkerInterface.bit t (lane,y) := by
      apply Bool.eq_iff_iff.mpr
      simp only [MarkerInterface.bit,decide_eq_true_eq]
      have outside := avoid t legal matched
      obtain ⟨_,_⟩ := source
      obtain ⟨_,_⟩ := target
      unfold Range.Has at outside
      omega
    exact ⟨fun good => ⟨sameBit.symm.trans good.1,good.2⟩,fun good => ⟨sameBit.trans good.1,good.2⟩⟩
  · simp [matched]

theorem witness_at (lane : Fin m) {r : Range} (valid : r ∈ supported seams [] lane)
    (observations : List (Fiber.Observation widths))
    (outside : ∀ o ∈ observations, o.1.1 = lane → ¬ EndpointSignatures.Range.Internal r o.1.2.val)
    (room : ∃ t, Legal seams t ∧ Matches observations t ∧ r.Has (t lane).val)
    (value : Nat) (inside : r.Has value) :
    ∃ t, Legal seams t ∧ Matches observations t ∧ (t lane).val = value := by
  obtain ⟨t,legal,matched,oldIn⟩ := room
  let next : Fin (widths lane+1) := ⟨value,Nat.lt_of_lt_of_le inside.2 (supported_range seams [] valid).2⟩
  let u := setThreshold t lane next
  refine ⟨u,(moveWithin seams [] lane (supported_piece seams [] valid) t next oldIn inside legal).1,
    keeps_outer lane observations outside t next oldIn inside matched,?_⟩
  change (setThreshold t lane next lane).val = value
  rw [set_at]

/-- With a witness in the piece, adding an internal true read cuts only the upper extremum. -/
theorem extrema_true (g : Fiber.Geometry seams) (lane : Fin m) {r : Range} (valid : r ∈ supported seams [] lane)
    (observations : List (Fiber.Observation widths))
    (outside : ∀ o ∈ observations, o.1.1 = lane → ¬ EndpointSignatures.Range.Internal r o.1.2.val)
    (room : ∃ t, Legal seams t ∧ Matches observations t ∧ r.Has (t lane).val)
    {x : Nat} (atX : EndpointSignatures.Range.Internal r x) {initial narrowed : Fiber.Plan seams}
    (base : g.compile observations = some initial)
    (compiled : g.compile ((SingleProbe.interiorPort lane r valid x atX,true)::observations) = some narrowed) :
    narrowed.ends.least = initial.ends.least ∧ (narrowed.ends.greatest lane).val = x := by
  have ⟨baseLo,_,baseBounds⟩ := Fiber.prepare_exact seams _ (g.compile_exact _ base).1
  have ⟨low,high,bounds⟩ := Fiber.prepare_exact seams _ (g.compile_exact _ compiled).1
  obtain ⟨t,legal,matched,value⟩ := witness_at lane valid observations outside room x
    ⟨atX.1,Nat.lt_of_succ_lt atX.2⟩
  have on : MarkerInterface.bit t (lane,x) = true :=
    decide_eq_true (by change (t lane).val ≤ x; rw [value]; exact Nat.le_refl _)
  have still : MarkerInterface.bit initial.ends.least (lane,x) = true := decide_eq_true (by
    change (initial.ends.least lane).val ≤ x
    rw [← value]
    exact (baseBounds t legal matched lane).1)
  constructor
  · funext i
    apply Fin.ext
    exact Nat.le_antisymm (bounds _ baseLo.1 ((matches_cons ..).mpr ⟨still,baseLo.2⟩) i).1
      (baseBounds _ low.1 ((matches_cons ..).mp low.2).2 i).1
  · have under := of_decide_eq_true ((matches_cons ..).mp high.2).1
    have over := (bounds t legal ((matches_cons ..).mpr ⟨on,matched⟩) lane).2
    rw [value] at over
    exact Nat.le_antisymm under over

/-- With a witness in the piece, adding an internal false read cuts only the lower extremum. -/
theorem extrema_false (g : Fiber.Geometry seams) (lane : Fin m) {r : Range} (valid : r ∈ supported seams [] lane)
    (observations : List (Fiber.Observation widths))
    (outside : ∀ o ∈ observations, o.1.1 = lane → ¬ EndpointSignatures.Range.Internal r o.1.2.val)
    (room : ∃ t, Legal seams t ∧ Matches observations t ∧ r.Has (t lane).val)
    {x : Nat} (atX : EndpointSignatures.Range.Internal r x) {initial narrowed : Fiber.Plan seams}
    (base : g.compile observations = some initial)
    (compiled : g.compile ((SingleProbe.interiorPort lane r valid x atX,false)::observations) = some narrowed) :
    narrowed.ends.greatest = initial.ends.greatest ∧ (narrowed.ends.least lane).val = x+1 := by
  have ⟨_,baseHi,baseBounds⟩ := Fiber.prepare_exact seams _ (g.compile_exact _ base).1
  have ⟨low,high,bounds⟩ := Fiber.prepare_exact seams _ (g.compile_exact _ compiled).1
  obtain ⟨t,legal,matched,value⟩ := witness_at lane valid observations outside room (x+1)
    ⟨Nat.le_trans atX.1 (Nat.le_succ _),atX.2⟩
  have off : MarkerInterface.bit t (lane,x) = false :=
    decide_eq_false (by change ¬ (t lane).val ≤ x; rw [value]; exact Nat.not_succ_le_self _)
  have still : MarkerInterface.bit initial.ends.greatest (lane,x) = false := decide_eq_false (by
    change ¬ (initial.ends.greatest lane).val ≤ x
    have enough := (baseBounds t legal matched lane).2
    omega)
  constructor
  · funext i
    apply Fin.ext
    exact Nat.le_antisymm (baseBounds _ high.1 ((matches_cons ..).mp high.2).2 i).2
      (bounds _ baseHi.1 ((matches_cons ..).mpr ⟨still,baseHi.2⟩) i).2
  · have over : x+1 ≤ (narrowed.ends.least lane).val :=
      Nat.lt_of_not_ge (of_decide_eq_false ((matches_cons ..).mp low.2).1)
    have under := (bounds t legal ((matches_cons ..).mpr ⟨off,matched⟩) lane).1
    rw [value] at under
    exact Nat.le_antisymm under over

theorem true_count_difference (g : Fiber.Geometry seams) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) (observations : List (Fiber.Observation widths))
    (outside : ∀ o ∈ observations, o.1.1 = lane → ¬ EndpointSignatures.Range.Internal r o.1.2.val)
    (room : ∃ t, Legal seams t ∧ Matches observations t ∧ r.Has (t lane).val)
    {x y : Nat} (atX : EndpointSignatures.Range.Internal r x) (atY : EndpointSignatures.Range.Internal r y)
    (order : x ≤ y) {initial a b : Fiber.Plan seams} (base : g.compile observations = some initial)
    (compiledA : g.compile ((SingleProbe.interiorPort lane r valid x atX,true)::observations) = some a)
    (compiledB : g.compile ((SingleProbe.interiorPort lane r valid y atY,true)::observations) = some b) :
    Fiber.count b.runs = Fiber.count a.runs + (y-x) := by
  have ⟨loA,hiA⟩ := extrema_true g lane valid observations outside room atX base compiledA
  have ⟨loB,hiB⟩ := extrema_true g lane valid observations outside room atY base compiledB
  have ⟨t,legal,matched,value⟩ := witness_at lane valid observations outside room x
    ⟨atX.1,Nat.lt_of_succ_lt atX.2⟩
  have low : (initial.ends.least lane).val ≤ x := by
    rw [← value]
    exact ((Fiber.prepare_exact _ _ (g.compile_exact _ base).1).2.2 t legal matched lane).1
  have separated (name : MarkerInterface.Name m) :
      Fiber.free b.ends name = (Fiber.free a.ends name || SingleProbe.inRun lane x y name) := by
    by_cases same : name.1 = lane
    · unfold Fiber.free SingleProbe.inRun
      rw [same,loA,loB,hiA,hiB]
      apply Bool.eq_iff_iff.mpr
      simp only [true_and,Bool.or_eq_true,decide_eq_true_eq]
      omega
    · obtain ⟨l,h⟩ := extrema_other g lane valid observations outside atX atY true compiledA compiledB name.1 same
      simp [Fiber.free,SingleProbe.inRun,same,l,h]
  have disjoint (name : MarkerInterface.Name m) :
      (Fiber.free a.ends name && SingleProbe.inRun lane x y name) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨used,added⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨same,lo,_⟩ := of_decide_eq_true added
    have hi := (of_decide_eq_true used).2
    rw [same,hiA] at hi
    omega
  rw [← Fiber.length_expand,← Fiber.length_expand,
    (g.compile_exact _ compiledA).2.1,(g.compile_exact _ compiledB).2.1,
    SingleProbe.split_filter _ _ _ _ separated disjoint,
    SingleProbe.span_count seams lane valid x y atX.1 (Nat.lt_of_succ_lt atY.2)]

theorem false_count_difference (g : Fiber.Geometry seams) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) (observations : List (Fiber.Observation widths))
    (outside : ∀ o ∈ observations, o.1.1 = lane → ¬ EndpointSignatures.Range.Internal r o.1.2.val)
    (room : ∃ t, Legal seams t ∧ Matches observations t ∧ r.Has (t lane).val)
    {x y : Nat} (atX : EndpointSignatures.Range.Internal r x) (atY : EndpointSignatures.Range.Internal r y)
    (order : x ≤ y) {initial a b : Fiber.Plan seams} (base : g.compile observations = some initial)
    (compiledA : g.compile ((SingleProbe.interiorPort lane r valid x atX,false)::observations) = some a)
    (compiledB : g.compile ((SingleProbe.interiorPort lane r valid y atY,false)::observations) = some b) :
    Fiber.count a.runs = Fiber.count b.runs + (y-x) := by
  have ⟨hiA,loA⟩ := extrema_false g lane valid observations outside room atX base compiledA
  have ⟨hiB,loB⟩ := extrema_false g lane valid observations outside room atY base compiledB
  obtain ⟨t,legal,matched,value⟩ := witness_at lane valid observations outside room (y+1)
    ⟨Nat.le_trans atY.1 (Nat.le_succ _),atY.2⟩
  have high : y+1 ≤ (initial.ends.greatest lane).val := by
    rw [← value]
    exact ((Fiber.prepare_exact _ _ (g.compile_exact _ base).1).2.2 t legal matched lane).2
  have separated (name : MarkerInterface.Name m) :
      Fiber.free a.ends name = (Fiber.free b.ends name || SingleProbe.inRun lane (x+1) (y+1) name) := by
    by_cases same : name.1 = lane
    · unfold Fiber.free SingleProbe.inRun
      rw [same,loA,loB,hiA,hiB]
      apply Bool.eq_iff_iff.mpr
      simp only [true_and,Bool.or_eq_true,decide_eq_true_eq]
      omega
    · obtain ⟨l,h⟩ := extrema_other g lane valid observations outside atX atY false compiledA compiledB name.1 same
      simp [Fiber.free,SingleProbe.inRun,same,l,h]
  have disjoint (name : MarkerInterface.Name m) :
      (Fiber.free b.ends name && SingleProbe.inRun lane (x+1) (y+1) name) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨used,added⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨same,_,hi⟩ := of_decide_eq_true added
    have lo := (of_decide_eq_true used).1
    rw [same,loB] at lo
    omega
  rw [← Fiber.length_expand,← Fiber.length_expand,
    (g.compile_exact _ compiledA).2.1,(g.compile_exact _ compiledB).2.1,
    SingleProbe.split_filter _ _ _ _ separated disjoint,
    SingleProbe.span_count seams lane valid (x+1) (y+1) (Nat.le_trans atX.1 (Nat.le_succ _)) atY.2,
    Nat.add_sub_add_right]

/-- Moving one probe does not change whether the conditioned fiber meets a disjoint piece. -/
theorem support_move (lane other : Fin m) {r piece : Range} (valid : r ∈ supported seams [] lane)
    (separate : other = lane → ∀ k, r.Has k → ¬ piece.Has k)
    (observations : List (Fiber.Observation widths))
    (outside : ∀ o ∈ observations, o.1.1 = lane → ¬ EndpointSignatures.Range.Internal r o.1.2.val)
    {x y : Nat} (atX : EndpointSignatures.Range.Internal r x) (atY : EndpointSignatures.Range.Internal r y)
    (answer : Bool) :
    (∃ t, Legal seams t ∧ Matches observations t ∧ MarkerInterface.bit t (lane,x) = answer ∧ piece.Has (t other).val) ↔
      ∃ t, Legal seams t ∧ Matches observations t ∧ MarkerInterface.bit t (lane,y) = answer ∧ piece.Has (t other).val := by
  have carry (a b : Nat) (source : EndpointSignatures.Range.Internal r a) (target : EndpointSignatures.Range.Internal r b)
      (t : Thresholds widths) (legal : Legal seams t) (matched : Matches observations t)
      (read : MarkerInterface.bit t (lane,a) = answer) (inside : piece.Has (t other).val) :
      ∃ u, Legal seams u ∧ Matches observations u ∧ MarkerInterface.bit u (lane,b) = answer ∧ piece.Has (u other).val := by
    by_cases own : other = lane
    · subst other
      have notIn : ¬ r.Has (t lane).val := fun h => separate rfl _ h inside
      have bitSame : MarkerInterface.bit t (lane,b) = MarkerInterface.bit t (lane,a) := by
        apply Bool.eq_iff_iff.mpr
        simp only [MarkerInterface.bit,decide_eq_true_eq]
        obtain ⟨_,_⟩ := source
        obtain ⟨_,_⟩ := target
        unfold Range.Has at notIn
        omega
      exact ⟨t,legal,matched,bitSame.trans read,inside⟩
    · obtain ⟨u,good,fits,new,held⟩ := move lane valid observations outside source target answer t legal matched read
      exact ⟨u,good,fits,new,by rwa [held other own]⟩
  exact ⟨fun ⟨t,legal,matched,read,inR⟩ => carry x y atX atY t legal matched read inR,
    fun ⟨t,legal,matched,read,inR⟩ => carry y x atY atX t legal matched read inR⟩

end CVLab.ThresholdSeamClosure.ProbeTransport

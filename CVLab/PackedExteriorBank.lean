import CVLab.PackedExteriorCut

namespace CVLab.CausalColumnSeam.ExteriorCut

/-- Retain every intermediate word while calling the local packed update
    once per generation. All observations in the band share this trace. -/
def wordTrace (box : PlanarRaster) (high : Bool) (start : BitVec box.capacity) :
    (depth : Nat) → Vector (BitVec box.capacity) (depth+1)
  | 0 => #v[start]
  | n+1 =>
    let prior := wordTrace box high start n
    prior.push (box.stepWord high prior[n])

theorem wordTrace_exact (box : PlanarRaster) (high : Bool) (start : BitVec box.capacity) (depth : Nat) (t : Fin (depth+1)) :
    (wordTrace box high start depth).get t = StencilCompletion.runWords box high t.val start := by
  induction depth with
  | zero =>
    have atStart : t = 0 := Fin.ext (by have bound := t.isLt; omega)
    subst t
    rfl
  | succ depth earlier =>
    have bound := t.isLt
    by_cases already : t.val < depth+1
    · change ((wordTrace box high start depth).push (box.stepWord high (wordTrace box high start depth)[depth]))[t.val] = _
      rw [Vector.getElem_push_lt already]
      exact earlier ⟨t.val,already⟩
    · have here : t.val = depth+1 := by omega
      have step := earlier ⟨depth,by omega⟩
      rw [show t = Fin.last (depth+1) from Fin.ext here]
      change ((wordTrace box high start depth).push (box.stepWord high (wordTrace box high start depth)[depth]))[depth+1] = _
      rw [Vector.getElem_push_eq]
      change (wordTrace box high start depth)[depth] = _ at step
      rw [step]
      rfl

private def interval (q : QuietProbe.Observation span) : List Nat :=
  List.range' q.lo (q.hi+1-q.lo)

private theorem mem_interval (q : QuietProbe.Observation span) (i : Nat) :
    i ∈ interval q ↔ q.lo ≤ i ∧ i ≤ q.hi := by
  rw [interval,List.mem_range']
  constructor
  · rintro ⟨j,bound,address⟩
    simp only [Nat.one_mul] at address
    omega
  · rintro ⟨lo,hi⟩
    exact ⟨i-q.lo,by omega,by simp only [Nat.one_mul]; omega⟩

private theorem interval_all (q : QuietProbe.Observation span) (p : Nat → Bool) :
    (interval q).all p = true ↔ ∀ i, q.lo ≤ i → i ≤ q.hi → p i = true := by
  simp only [List.all_eq_true,mem_interval,and_imp]

def checkInterval (q : QuietProbe.Observation span) (clear front : Nat → Bool) : Bool :=
  (interval q).all clear && ((interval q).all front == q.live)

theorem checkInterval_exact (q : QuietProbe.Observation span) (clear front : Nat → Bool) :
    checkInterval q clear front = true ↔ q.satisfied clear front := by
  rw [checkInterval,Bool.and_eq_true_iff,interval_all]
  unfold QuietProbe.Observation.satisfied
  apply and_congr_right'
  rw [beq_iff_eq]
  cases wanted : q.live
  · simp only [if_false,← QuietProbe.false_in_interval]
    rw [← interval_all]
    cases (interval q).all front <;> simp
  · simp only [if_true,interval_all]

theorem checkInterval_congr (q : QuietProbe.Observation span) (clear newClear front newFront : Nat → Bool)
    (same : ∀ i, i < span → clear i = newClear i ∧ front i = newFront i) :
    checkInterval q clear front = checkInterval q newClear newFront := by
  have eqAll (p next : Nat → Bool) (eq : ∀ i, i < span → p i = next i) :
      (interval q).all p = (interval q).all next := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro all i mem
      exact (eq i (q.inside_span ((mem_interval q i).mp mem).2)).symm ▸ all i mem
    · intro all i mem
      exact (eq i (q.inside_span ((mem_interval q i).mp mem).2)) ▸ all i mem
  unfold checkInterval
  rw [eqAll clear newClear (fun i h => (same i h).1),eqAll front newFront (fun i h => (same i h).2)]

private def checkGroup (queries : List (QuietProbe.Observation span)) (box : PlanarRaster)
    (word : BitVec box.capacity) (phase width : Nat) (origin : Int) : Bool :=
  let values := Vector.ofFn fun i : Fin span =>
    let checked := cutCells box word phase width (origin+(i.val : Int))
    (cleared checked,checked.get 0)
  let atRow (i : Nat) := if inside : i < span then values[i] else (false,false)
  queries.all fun q => checkInterval q (fun i => (atRow i).1) (fun i => (atRow i).2)

private theorem checkGroup_exact (queries : List (QuietProbe.Observation span)) (high : Bool) (origin : Int)
    (line : Int → Bool) (rows : Int → Row width) (depth : Nat) (phase : Fin (depth+1)) :
    let box := cutRaster depth width span origin
    checkGroup queries box (StencilCompletion.runWords box high phase.val (packSeed depth span origin line rows)) phase.val width origin = true ↔
      ∀ q ∈ queries, physical q high phase.val origin line rows := by
  intro box
  unfold checkGroup
  dsimp only
  rw [List.all_eq_true]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro _
  rw [checkInterval_congr q _ (fun i => clearAt high phase.val line rows (origin+(i : Int))) _
    (fun i => frontAt high phase.val line rows (origin+(i : Int))),checkInterval_exact,physical_exact]
  intro i fits
  simp only [dif_pos fits,Vector.getElem_ofFn]
  have equals := cutCells_exact high line rows origin depth span phase.val (by omega)
    (center := origin+(i : Int)) ⟨by omega,by omega⟩
  rw [equals]
  exact ⟨rfl,rfl⟩

def Bank.verifyPacked (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool)
    (rows : Int → Row width) : Bool :=
  let box := cutRaster depth width span origin
  let trace := wordTrace box high (packSeed depth span origin line rows) depth
  (List.finRange (tracked+1)).all fun stage =>
    let phase := bank.time stage
    checkGroup (bank.requests stage) box (trace.get phase) phase.val width origin

theorem Bank.verifyPacked_exact (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool)
    (rows : Int → Row width) : bank.verifyPacked high origin line rows = true ↔ bank.Holds high origin line rows := by
  unfold Bank.verifyPacked Bank.Holds
  simp only [List.all_eq_true,mem_finRange,true_implies]
  apply forall_congr'
  intro stage
  rw [wordTrace_exact]
  exact checkGroup_exact _ high origin line rows depth (bank.time stage)

theorem Bank.verifyPacked_eq (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool)
    (rows : Int → Row width) : bank.verifyPacked high origin line rows = bank.verify high origin line rows :=
  Bool.eq_iff_iff.mpr ((bank.verifyPacked_exact high origin line rows).trans (bank.verify_exact high origin line rows).symm)

end CVLab.CausalColumnSeam.ExteriorCut

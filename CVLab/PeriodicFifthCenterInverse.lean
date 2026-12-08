import CVLab.PeriodicFifthMixedInverse

namespace CVLab.PeriodicColumns.FifthCenterInverse

open TrailColumns (Gap)
open FifthMixedInterfaces (label label_two seamPulse)
open FifthPulseInverse (coordinate residue_coordinate pulse_residue walk_iff_all closingEdges_sources)
open OrderedCycles.WithState (closingEdges seamTriples seamTriples_outgoing seamTriples_preceding)
open FifthMixedInverse (edgeLabel)

/-- Observe the third cell of the run to the right of a seed hole at age eight.
The default compiler requires width five. Inference allows other widths. -/
structure Request where
  anchor : Int
  live : Bool
  upper : Bool := false

def Request.site (q : Request) (origin : Int) : Point :=
  (q.anchor+3,if q.upper then origin+4 else origin-4)

private def Request.fixedProbes (q : Request) : List ThreeLines.Reading :=
  [.outer ⟨q.anchor,⟨0,false,false,false⟩⟩,
   .outer ⟨q.anchor+6,⟨0,false,false,false⟩⟩,
   .outer ⟨q.anchor+3,⟨2,false,true,false⟩⟩]

private def Request.prefixProbes (q : Request) : List ThreeLines.Reading :=
  [.outer ⟨q.anchor,⟨0,false,false,false⟩⟩,.outer ⟨q.anchor+2,⟨1,false,true,false⟩⟩]

private def Request.probes (q : Request) (inferWidth : Bool) : List ThreeLines.Reading :=
  if inferWidth && !q.live then q.prefixProbes else q.fixedProbes

private def augment (readings : List ThreeLines.Reading) (centers : List Request) (inferWidth : Bool) :
    List ThreeLines.Reading :=
  readings ++ centers.flatMap (fun q => q.probes inferWidth)

def Request.Guard (q : Request) (row : Row p) : Prop :=
  row (residue p q.anchor) = false ∧ row (residue p (q.anchor+6)) = false ∧
    ∀ x : Int, q.anchor+1 ≤ x → x ≤ q.anchor+5 → row (residue p x) = true

/-- The read lies in the initial run that starts immediately after the anchor. -/
def Request.Prefix (q : Request) (row : Row p) : Prop :=
  row (residue p q.anchor) = false ∧
    ∀ x : Int, q.anchor+1 ≤ x → x ≤ q.anchor+3 → row (residue p x) = true

def Request.GuardFor (q : Request) (row : Row p) (inferWidth : Bool) : Prop :=
  if inferWidth && !q.live then q.Prefix row else q.Guard row

private theorem Request.fixedProbes_iff (q : Request) (row : Row p) :
    ThreeLines.Fits q.fixedProbes row ↔ q.Guard row := by
  have seed (x : Int) : leadingRow row 0 x = row (residue p x) :=
    FifthPulseInverse.seedReading_exact ⟨x,false,false⟩ row
  simp only [ThreeLines.Fits,Request.fixedProbes,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,ThreeLines.Reading.readFor,ThreeLines.Reading.live,TrailColumns.Probe.read,
    TrailDistance.Query.read,Request.Guard,Bool.false_eq_true,if_false,seed,leadingRow_iff]
  constructor
  · rintro ⟨first,last,live⟩
    exact ⟨first,last,fun x lo hi => live x (by omega) (by omega)⟩
  · rintro ⟨first,last,live⟩
    exact ⟨first,last,fun x lo hi => live x (by omega) (by omega)⟩

private theorem Request.prefixProbes_iff (q : Request) (row : Row p) :
    ThreeLines.Fits q.prefixProbes row ↔ q.Prefix row := by
  have seed (x : Int) : leadingRow row 0 x = row (residue p x) :=
    FifthPulseInverse.seedReading_exact ⟨x,false,false⟩ row
  simp only [ThreeLines.Fits,Request.prefixProbes,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,ThreeLines.Reading.readFor,ThreeLines.Reading.live,TrailColumns.Probe.read,
    TrailDistance.Query.read,Request.Prefix,Bool.false_eq_true,if_false,seed,leadingRow_iff]
  constructor
  · rintro ⟨first,live⟩
    exact ⟨first,fun x lo hi => live x (by omega) (by omega)⟩
  · rintro ⟨first,live⟩
    exact ⟨first,fun x lo hi => live x (by omega) (by omega)⟩

private theorem Request.probes_iff (q : Request) (row : Row p) (inferWidth : Bool) :
    ThreeLines.Fits (q.probes inferWidth) row ↔ q.GuardFor row inferWidth := by
  simp only [Request.probes,Request.GuardFor]
  split
  · exact q.prefixProbes_iff row
  · exact q.fixedProbes_iff row

private theorem Request.Guard.toPrefix {q : Request} {row : Row p} (guard : q.Guard row) : q.Prefix row :=
  ⟨guard.1,fun x low high => guard.2.2 x low (by omega)⟩

private theorem Request.GuardFor.toPrefix {q : Request} {row : Row p} {inferWidth : Bool}
    (guard : q.GuardFor row inferWidth) : q.Prefix row := by
  unfold Request.GuardFor at guard
  split at guard
  · exact guard
  · exact guard.toPrefix

private theorem Request.GuardFor.dark {q : Request} {row : Row p} {inferWidth : Bool}
    (guard : q.GuardFor row inferWidth) (notFive : ¬q.Guard row) : q.live = false := by
  unfold Request.GuardFor at guard
  split at guard
  · rename_i yes
    cases live : q.live <;> simp [live] at yes ⊢
  · exact False.elim (notFive guard)

def Request.readFor (q : Request) (row : Row p) (high : Bool) : Bool :=
  (fifthReplay (planarRule high) (fun x => row (residue p x)) 8).2 (q.anchor+3)

theorem Request.read_exact (q : Request) (row : Row p) (high : Bool) (guard : q.Guard row) :
    q.readFor row high = (fifthPulse (fun x => row (residue p x)) q.anchor ||
      fifthPulse (fun x => row (residue p x)) (q.anchor+6)) := by
  let seed := fun x => row (residue p x)
  let run := FifthRunProgram.ofSeed seed (q.anchor+1) 5
  let index : Fin 5 := ⟨2,by decide⟩
  have live (x : Int) (lo : q.anchor+1 ≤ x) (hi : x < q.anchor+1+5) : seed x = true :=
    guard.2.2 x lo (by omega)
  have left : seed (q.anchor+1-1) = false := by
    rw [show q.anchor+1-1 = q.anchor by omega]
    exact guard.1
  have right : seed (q.anchor+1+5) = false := by
    rw [show q.anchor+1+5 = q.anchor+6 by omega]
    exact guard.2.1
  have exactAt := FifthRunProgram.read_exact seed high (q.anchor+1) 5 8 index live left right
  change run.read high 8 index = (fifthReplay (planarRule high) seed 8).2 (q.anchor+1+2) at exactAt
  rw [run.readEight_width_five_center high rfl index rfl,show q.anchor+1+2 = q.anchor+3 by omega] at exactAt
  simpa only [run,FifthRunProgram.ofSeed,show q.anchor+1-1 = q.anchor by omega,
    show q.anchor+1+(5 : Nat) = q.anchor+6 by omega] using exactAt.symm

theorem Request.guard_if_live (q : Request) (row : Row p) (high : Bool)
    (nearby : q.Prefix row) (lit : q.readFor row high = true) : q.Guard row := by
  let seed := fun x => row (residue p x)
  let x := q.anchor+3
  obtain ⟨branch,matched⟩ := TrailInverse.Branch.exists_matches row x
  cases branch with
  | uniform =>
    have clash := (matched (residue p q.anchor)).symm.trans nearby.1
    contradiction
  | hole =>
    have found : row (residue p x) = true := nearby.2 x (by dsimp [x]; omega) (by dsimp [x]; omega)
    change row (residue p x) = false at matched
    rw [matched] at found
    contradiction
  | run l r lp rp =>
    obtain ⟨first,last,inside⟩ := matched
    have distance : l.val = 3 := by
      by_cases tooClose : l.val < 3
      · have live := nearby.2 (x-l.val) (by dsimp [x]; omega) (by dsimp [x]; omega)
        rw [first] at live
        contradiction
      by_cases tooFar : 3 < l.val
      · have live := inside q.anchor (by dsimp [x]; omega) (by dsimp [x]; omega)
        rw [nearby.1] at live
        contradiction
      omega
    let width := 2+r.val
    have left : seed (q.anchor+1-1) = false := by
      rw [show q.anchor+1-1 = q.anchor by omega]
      exact nearby.1
    have right : seed (q.anchor+1+width) = false := by
      rw [show q.anchor+1+(width : Int) = x+r.val by dsimp [width,x]; omega]
      exact last
    have live (y : Int) (lo : q.anchor+1 ≤ y) (hi : y < q.anchor+1+width) : seed y = true :=
      inside y (by dsimp [x]; omega) (by dsimp [width,x] at *; omega)
    let run := FifthRunProgram.ofSeed seed (q.anchor+1) width
    let i : Fin width := ⟨2,by dsimp [width]; omega⟩
    have hit := FifthRunProgram.read_exact seed high (q.anchor+1) width 8 i live left right
    change run.read high 8 i = (fifthReplay (planarRule high) seed 8).2 (q.anchor+1+2) at hit
    rw [run.readEight_prefix high i (by change (2 : Nat) < 3; decide),show q.anchor+1+2 = q.anchor+3 by omega] at hit
    have bit : (width == 5 && (run.leftPulse || run.rightPulse)) = true := hit.trans lit
    have exactWidth := beq_iff_eq.mp (Bool.and_eq_true_iff.mp bit).1
    refine ⟨nearby.1,?_,fun y lo hi => live y lo (by omega)⟩
    rw [show q.anchor+6 = q.anchor+1+(width : Int) by omega]
    exact right

private def crossingSeed : Row 23 := fun i => i != 0 && i != 1 && i != 9

set_option maxRecDepth 4096 in
/-- If the first cell is itself a hole, the third cell can light in the next run. -/
theorem crossing_third_live :
    ∃ row : Row 23, row (residue 23 0) = false ∧ row (residue 23 1) = false ∧
      ∀ high, (Request.mk 0 true false).readFor row high = true := by
  refine ⟨crossingSeed,by decide +kernel,by decide +kernel,?_⟩
  intro high
  change (FifthRows.column (fifthReplay (planarRule high) (fun x => crossingSeed (residue 23 x)) 8) 3).fifth = true
  rw [← congrArg FifthColumn.fifth (fifthCone_exact (planarRule high) (fun x => crossingSeed (residue 23 x)) 8 3)]
  cases high <;> decide +kernel

def Fits (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (centers : List Request) (row : Row p) (high : Bool := false) (inferWidth : Bool := false) : Prop :=
  FifthMixedInverse.Fits (augment readings centers inferWidth) mixed row high ∧
    ∀ q ∈ centers, q.readFor row high = q.live

private theorem guard_of_fits {readings : List ThreeLines.Reading} {mixed : List FifthMixedInverse.Request}
    {centers : List Request} {row : Row p} {high inferWidth : Bool}
    (fit : FifthMixedInverse.Fits (augment readings centers inferWidth) mixed row high)
    (q : Request) (used : q ∈ centers) : q.GuardFor row inferWidth :=
  (q.probes_iff row inferWidth).mp fun probe listed =>
    fit.1 probe (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨q,used,listed⟩)))))

theorem fits_scope_iff (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (centers : List Request) (row : Row p) (high inferWidth : Bool) :
    Fits readings mixed centers row high inferWidth ↔ ThreeLines.Fits readings row ∧
      (∀ q ∈ mixed, row (residue p q.anchor) = false ∧ q.readFor row high = q.live) ∧
      (∀ q ∈ centers, q.GuardFor row inferWidth ∧ q.readFor row high = q.live) := by
  constructor
  · rintro ⟨fit,center⟩
    have ordinary := (FifthMixedInverse.fits_iff _ _ _ high).mp fit
    exact ⟨fun probe used => ordinary.1 probe (List.mem_append.mpr (.inl used)),ordinary.2,
      fun q used => ⟨guard_of_fits fit q used,center q used⟩⟩
  · rintro ⟨ordinary,neighbors,center⟩
    refine ⟨(FifthMixedInverse.fits_iff _ _ _ high).mpr ⟨?_,neighbors⟩,fun q used => (center q used).2⟩
    intro probe used
    rcases List.mem_append.mp used with old | new
    · exact ordinary probe old
    · obtain ⟨q,listed,marked⟩ := List.mem_flatMap.mp new
      exact (q.probes_iff row inferWidth).mpr (center q listed).1 probe marked

theorem fits_iff (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (centers : List Request) (row : Row p) (high : Bool) :
    Fits readings mixed centers row high ↔ ThreeLines.Fits readings row ∧
      (∀ q ∈ mixed, row (residue p q.anchor) = false ∧ q.readFor row high = q.live) ∧
      (∀ q ∈ centers, q.Guard row ∧ q.readFor row high = q.live) :=
  fits_scope_iff readings mixed centers row high false

theorem fitsInferred_iff (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (centers : List Request) (row : Row p) (high : Bool) :
    Fits readings mixed centers row high true ↔ ThreeLines.Fits readings row ∧
      (∀ q ∈ mixed, row (residue p q.anchor) = false ∧ q.readFor row high = q.live) ∧
      (∀ q ∈ centers, q.Prefix row ∧ q.readFor row high = q.live) := by
  rw [fits_scope_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro fit q used
    exact ⟨(fit q used).1.toPrefix,(fit q used).2⟩
  · intro fit q used
    obtain ⟨nearby,bit⟩ := fit q used
    refine ⟨?_,bit⟩
    cases value : q.live
    · simpa [Request.GuardFor,value] using nearby
    · have lit : q.readFor row high = true := by simpa only [value] using bit
      have width := q.guard_if_live row high nearby lit
      simpa [Request.GuardFor,value] using width

/-- Width-six arcs are the only ones that can deliver the left pulse of a five-cell run. -/
private def carry (tag : Fin 6) (value : Bool) : Fin 7 :=
  if tag = 2 ∧ value = true then 6 else tag.castSucc

private def tag (state : Fin 7) : Fin 6 :=
  if h : state.val < 6 then ⟨state.val,h⟩ else 2

private def carried (state : Fin 7) : Bool := state == 6

private theorem tag_carry : ∀ a b, tag (carry a b) = a := by decide +kernel

private theorem carried_carry : ∀ a b, carried (carry a b) = (a == 2 && b) := by decide +kernel

private def endRequests (p : Nat) (centers : List Request) (stop : Fin (p+1)) : List Request :=
  centers.filter fun q => residue p (q.anchor+6) == stop

private def centerPermits (p : Nat) (centers : List Request) (stop : Fin (p+1)) : Fin 6 → Bool → Bool → Bool :=
  let nearby := endRequests p centers stop
  fun incoming left right => if incoming = 2 then nearby.all fun q => (left || right) == q.live else true

private def step (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (centers : List Request) (inferWidth : Bool) (a b : Fin (p+1)) (state : Fin 7) : Option (Fin 7) :=
  let next := edgeLabel a b
  let pulse := seamPulse (tag state) next
  if FifthMixedInverse.allowed (augment readings centers inferWidth) mixed a b (tag state) next &&
      centerPermits p centers a (tag state) (carried state) pulse
  then some (carry next pulse) else none

/-- Both arcs ending at one certified dead residue have the same width. -/
theorem sameWidth_before (row : Row p) (a b : Gap p) (same : a.stop = b.stop)
    (first : a.Clear row) (second : b.Clear row) : a.width = b.width := by
  have not_lt (g h : Gap p) (same : g.stop = h.stop) (gc : g.Clear row) (hc : h.Clear row) :
      ¬g.width < h.width := by
    intro shorter
    let x := coordinate h.stop
    have atEnd : residue p x = h.stop := residue_coordinate _
    have firstG := g.startpoint x (atEnd.trans same.symm)
    have firstH := h.startpoint x atEnd
    have pos := g.width_bounds.1
    have inside := h.open_live row hc (x-h.width) (x-g.width) firstH (by omega) (by omega)
    rw [firstG,gc.1] at inside
    contradiction
  exact Nat.le_antisymm (Nat.le_of_not_gt (not_lt b a same.symm second first))
    (Nat.le_of_not_gt (not_lt a b same first second))

private theorem width_of_guard (q : Request) (row : Row p) (guard : q.Guard row)
    (gap : Gap p) (placed : residue p (q.anchor+6) = gap.stop) (clear : gap.Clear row) : gap.width = 6 := by
  have first := gap.startpoint (q.anchor+6) placed
  have pos := gap.width_bounds.1
  by_cases short : gap.width < 6
  · have on := guard.2.2 (q.anchor+6-gap.width) (by omega) (by omega)
    rw [first,clear.1] at on
    contradiction
  by_cases long : 6 < gap.width
  · have on := gap.open_live row clear (q.anchor+6-gap.width) q.anchor first (by omega) (by omega)
    rw [guard.1] at on
    contradiction
  omega

/-- Used only in proofs: take the width label of any certified incoming arc. -/
private noncomputable def rowLabel (row : Row p) (stop : Fin (p+1)) : Fin 6 := by
  classical
  exact if found : ∃ g : Gap p, g.stop = stop ∧ g.Clear row then label (Classical.choose found).width else 0

private theorem rowLabel_exact (row : Row p) (gap : Gap p) (clear : gap.Clear row) :
    rowLabel row gap.stop = label gap.width := by
  have found : ∃ g : Gap p, g.stop = gap.stop ∧ g.Clear row := ⟨gap,rfl,clear⟩
  have exactGap := Classical.choose_spec found
  rw [rowLabel,dif_pos found,sameWidth_before row _ gap exactGap.1 exactGap.2 clear]

private theorem pulse_at_same (row : Row p) {x y : Int} (atSame : residue p x = residue p y) :
    fifthPulse (fun z => row (residue p z)) x = fifthPulse (fun z => row (residue p z)) y := by
  rw [← pulse_residue row x,← pulse_residue row y,atSame]

private theorem cycle_fits (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (centers : List Request) (inferWidth : Bool) (head : Fin (p+1)) (rest : List (Fin (p+1)))
    (ordered : (head::rest).Pairwise (fun a b => a.val < b.val)) (high : Bool) :
    OrderedCycles.WithState.Cycle (step readings mixed centers inferWidth) (head::rest) ↔
      Fits readings mixed centers (SparseRow.ofZeros p (head::rest)).alive high inferWidth := by
  classical
  let row := (SparseRow.ofZeros p (head::rest)).alive
  let pulse (x : Int) := fifthPulse (fun z => row (residue p z)) x
  let actual (a : Fin (p+1)) := carry (rowLabel row a) (pulse (coordinate a-6))
  let original := FifthMixedInverse.allowed (p := p) (augment readings centers inferWidth) mixed
  let mixedCheck (a b : Fin (p+1)) := original a b (rowLabel row a) (edgeLabel a b)
  let centerCheck (a : Fin (p+1)) := centerPermits p centers a (rowLabel row a) (carried (actual a)) (pulse (coordinate a))
  let check (a b : Fin (p+1)) := mixedCheck a b && centerCheck a
  have clear (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) : (Gap.mk a b).Clear row :=
    TrailColumns.ringGaps_clear _ ordered _ (TrailColumns.closingEdges_mem_ringGaps _ _ _ _ used)
  have nextTag (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) :
      edgeLabel a b = rowLabel row b := (rowLabel_exact row _ (clear a b used)).symm
  have triple (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) :
      ∃ prev, (prev,a,b) ∈ seamTriples head rest := by
    rw [← seamTriples_outgoing] at used
    obtain ⟨⟨prev,c,d⟩,found,same⟩ := List.mem_map.mp used
    have ea : c = a := (Prod.mk.inj same).1
    have eb : d = b := (Prod.mk.inj same).2
    subst c
    subst d
    exact ⟨prev,found⟩
  have localPulse (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) :
      seamPulse (rowLabel row a) (edgeLabel a b) = pulse (coordinate a) := by
    obtain ⟨prev,found⟩ := triple a b used
    have preceding := clear prev a (seamTriples_preceding _ _ _ _ _ found)
    rw [rowLabel_exact row (Gap.mk prev a) preceding]
    let seam : FifthInterfaces.Seam p := ⟨⟨prev,a⟩,⟨a,b⟩,rfl⟩
    exact FifthMixedInterfaces.seamPulse_exact seam row (coordinate a) (residue_coordinate _) preceding (clear a b used)
  have normalized (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) :
      carry (edgeLabel a b) (pulse (coordinate a)) = actual b := by
    dsimp only [actual]
    rw [← nextTag a b used]
    by_cases two : edgeLabel a b = 2
    · have width := (label_two (Gap.mk a b).width).mp two
      have atStart := (Gap.mk a b).startpoint (coordinate b) (residue_coordinate b)
      rw [width] at atStart
      change residue p (coordinate b-6) = a at atStart
      have same : residue p (coordinate a) = residue p (coordinate b-6) :=
        (residue_coordinate a).trans atStart.symm
      have pulses : pulse (coordinate a) = pulse (coordinate b-6) := pulse_at_same row same
      rw [pulses]
    · simp [carry,two]
  have checked (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) :
      step readings mixed centers inferWidth a b (actual a) = if check a b then some (actual b) else none := by
    simp only [step,actual,tag_carry,localPulse a b used]
    rw [normalized a b used]
  have output (a b : Fin (p+1)) (s t : Fin 7)
      (hit : step readings mixed centers inferWidth a b s = some t) : t = carry (edgeLabel a b) (seamPulse (tag s) (edgeLabel a b)) := by
    unfold step at hit
    dsimp only at hit
    split at hit
    · exact (Option.some.inj hit).symm
    · contradiction
  have projected (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) (s t : Fin 7)
      (hit : step readings mixed centers inferWidth a b s = some t) : tag t = tag (actual b) := by
    simp only [output a b s t hit,actual,tag_carry,nextTag a b used]
  have destination (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) (s t : Fin 7)
      (hit : step readings mixed centers inferWidth a b s = some t) (known : tag s = tag (actual a)) : t = actual b := by
    simp only [actual,tag_carry] at known
    rw [output a b s t hit,known,localPulse a b used,normalized a b used]
  have oldCycle : OrderedCycles.WithState.Cycle (OrderedCycles.WithState.labelledStep edgeLabel original) (head::rest) ↔
      ∀ a b, (a,b) ∈ closingEdges head head rest → mixedCheck a b = true := by
    rw [OrderedCycles.WithState.labelledCycle_iff]
    constructor
    · intro all a b used
      obtain ⟨prev,found⟩ := triple a b used
      simpa only [mixedCheck,← nextTag prev a (seamTriples_preceding _ _ _ _ _ found)] using all prev a b found
    · intro all prev a b found
      have next : (a,b) ∈ closingEdges head head rest := by
        rw [← seamTriples_outgoing]
        exact List.mem_map.mpr ⟨(prev,a,b),found,rfl⟩
      simpa only [mixedCheck,← nextTag prev a (seamTriples_preceding _ _ _ _ _ found)] using all a b next
  have centerExact (fit : FifthMixedInverse.Fits (augment readings centers inferWidth) mixed row high)
      (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) (q : Request) (listed : q ∈ centers)
      (placed : residue p (q.anchor+6) = a) (stored : rowLabel row a = 2) :
      (carried (actual a) || pulse (coordinate a)) = q.readFor row high := by
    obtain ⟨prev,found⟩ := triple a b used
    have arc := seamTriples_preceding _ _ _ _ _ found
    have incoming := clear prev a arc
    have width : (Gap.mk prev a).width = 6 := (label_two _).mp ((nextTag prev a arc).trans stored)
    have atStart := (Gap.mk prev a).startpoint (coordinate a) (residue_coordinate a)
    have atAnchor := (Gap.mk prev a).startpoint (q.anchor+6) placed
    rw [width] at atStart atAnchor
    change residue p (coordinate a-6) = prev at atStart
    change residue p (q.anchor+6-6) = prev at atAnchor
    rw [show q.anchor+6-6 = q.anchor by omega] at atAnchor
    have guard : q.Guard row := by
      refine ⟨(guard_of_fits fit q listed).toPrefix.1,placed ▸ incoming.2.1,?_⟩
      intro x lo hi
      apply (Gap.mk prev a).open_live row incoming q.anchor x atAnchor (by omega)
      rw [width]
      omega
    have begin : residue p (coordinate a-6) = residue p q.anchor := by
      exact atStart.trans atAnchor.symm
    have left : pulse (coordinate a-6) = pulse q.anchor := pulse_at_same row begin
    have right : pulse (coordinate a) = pulse (q.anchor+6) :=
      pulse_at_same row ((residue_coordinate a).trans placed.symm)
    rw [q.read_exact row high guard]
    simp only [actual,carried_carry,stored,left,right,show ((2 : Fin 6) == 2) = true by decide,Bool.true_and]
    rfl
  rw [OrderedCycles.WithState.cycle_of_projected_state _ actual tag check _ _ projected destination checked,walk_iff_all]
  constructor
  · intro all
    have old := oldCycle.mpr fun a b used => (Bool.and_eq_true_iff.mp (all a b used)).1
    have fit := (FifthMixedInverse.cycle_fits (augment readings centers inferWidth) mixed head rest ordered high).mp old
    refine ⟨fit,?_⟩
    intro q listed
    have requestGuard := guard_of_fits fit q listed
    by_cases guard : q.Guard row
    · have member := (TrailColumns.dead_ofZeros ..).mp guard.2.1
      rw [← closingEdges_sources head head rest] at member
      obtain ⟨⟨a,b⟩,used,atEnd⟩ := List.mem_map.mp member
      change a = residue p (q.anchor+6) at atEnd
      obtain ⟨prev,found⟩ := triple a b used
      have arc := seamTriples_preceding _ _ _ _ _ found
      have width := width_of_guard q row guard ⟨prev,a⟩ atEnd.symm (clear prev a arc)
      have stored : rowLabel row a = 2 := (nextTag prev a arc).symm.trans ((label_two _).mpr width)
      have checkBit := (Bool.and_eq_true_iff.mp (all a b used)).2
      simp only [centerCheck,centerPermits,stored,if_true] at checkBit
      have included : q ∈ endRequests p centers a := List.mem_filter.mpr ⟨listed,beq_iff_eq.mpr atEnd.symm⟩
      have good := beq_iff_eq.mp (List.all_eq_true.mp checkBit q included)
      exact (centerExact fit a b used q listed atEnd.symm stored).symm.trans good
    · rw [requestGuard.dark guard]
      apply Bool.eq_false_iff.mpr
      exact fun lit => guard (q.guard_if_live row high requestGuard.toPrefix lit)
  · rintro ⟨fit,reads⟩ a b used
    have old := (FifthMixedInverse.cycle_fits (augment readings centers inferWidth) mixed head rest ordered high).mpr fit
    apply Bool.and_eq_true_iff.mpr
    refine ⟨oldCycle.mp old a b used,?_⟩
    by_cases stored : rowLabel row a = 2
    · simp only [centerCheck,centerPermits,stored,if_true,List.all_eq_true]
      intro q found
      obtain ⟨listed,placed⟩ := List.mem_filter.mp found
      exact beq_iff_eq.mpr ((centerExact fit a b used q listed (beq_iff_eq.mp placed) stored).trans (reads q listed))
    · simp [centerCheck,centerPermits,stored]

def windowCuts (p : Nat) (q : Request) : List Nat :=
  (List.range 17).flatMap fun (j : Nat) => TrailColumns.columnCuts p (q.anchor-5+(j : Int)) []

private def cuts (p : Nat) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (centers : List Request) (inferWidth : Bool) : List Nat :=
  FifthMixedInverse.cuts p (augment readings centers inferWidth) mixed ++ centers.flatMap (windowCuts p)

def candidates (p : Nat) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (centers : List Request) (inferWidth : Bool := false) : List (Fin (p+1)) :=
  TrailColumns.candidatesAtCuts p (cuts p readings mixed centers inferWidth)

theorem candidates_length (p : Nat) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (centers : List Request) (inferWidth : Bool := false) :
    (candidates p readings mixed centers inferWidth).length ≤
      2*ThreeLines.cutBudget (FifthMixedInverse.augmented (augment readings centers inferWidth) mixed)+1+
      30*mixed.length+34*centers.length := by
  have samples (qs : List Request) : (qs.flatMap (windowCuts p)).length = 34*qs.length := by
    induction qs with
    | nil => rfl
    | cons q rest ih =>
      have size : (windowCuts p q).length = 34 := rfl
      simp only [List.flatMap_cons,List.length_append,List.length_cons,size,ih]
      omega
  have core := FifthMixedInverse.cuts_length p (augment readings centers inferWidth) mixed
  have span := samples centers
  exact Nat.le_trans (TrailColumns.candidatesAtCuts_length p _) (by simp only [cuts,List.length_append]; omega)

theorem compress_read_of_cuts (q : Request) (directory : List Nat) (holes : List (Fin (p+1)))
    (high : Bool) (covers : windowCuts p q ⊆ directory) :
    q.readFor (SparseRow.ofZeros p (TrailColumns.compressAtCuts p directory holes)).alive high =
      q.readFor (SparseRow.ofZeros p holes).alive high := by
  let row := (SparseRow.ofZeros p holes).alive
  let small := (SparseRow.ofZeros p (TrailColumns.compressAtCuts p directory holes)).alive
  have values (d : Int) (lo : -8 ≤ d) (hi : d ≤ 8) :
      small (residue p (q.anchor+3+d)) = row (residue p (q.anchor+3+d)) := by
    let j := (d+8).toNat
    have within : j ∈ List.range 17 := List.mem_range.mpr (by dsimp [j]; omega)
    have lifted : q.anchor+3+d = q.anchor-5+(j : Int) := by dsimp [j]; omega
    have includes : TrailColumns.columnCuts p (q.anchor+3+d) [] ⊆ directory := by
      intro c hit
      apply covers
      refine List.mem_flatMap.mpr ⟨j,within,?_⟩
      rwa [← lifted]
    exact TrailColumns.compressAtCuts_alive directory _ holes
      (includes (by simp [TrailColumns.columnCuts])) (includes (by simp [TrailColumns.columnCuts]))
  exact FifthMixedInverse.sameRead (planarRule high) (fun x => small (residue p x)) (fun x => row (residue p x))
    (q.anchor+3) 8 values

private theorem compress_fits (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (centers : List Request) (inferWidth : Bool) (holes : List (Fin (p+1))) (high : Bool)
    (fit : Fits readings mixed centers (SparseRow.ofZeros p holes).alive high inferWidth) :
    Fits readings mixed centers
      (SparseRow.ofZeros p (TrailColumns.compressAtCuts p (cuts p readings mixed centers inferWidth) holes)).alive high inferWidth := by
  let directory := cuts p readings mixed centers inferWidth
  refine ⟨FifthMixedInverse.compress_fits_of_cuts (augment readings centers inferWidth) mixed directory holes high
    (fun _ found => List.mem_append.mpr (.inl found)) fit.1,?_⟩
  intro q used
  have stable := compress_read_of_cuts q directory holes high (fun _ hit =>
    List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨q,used,hit⟩)))
  exact stable.trans (fit.2 q used)

def solveHoles (p : Nat) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (centers : List Request) (inferWidth : Bool := false) : Option (List (Fin (p+1))) :=
  match centers with
  | [] => FifthMixedInverse.solveHolesByRanges p readings mixed
  | _::_ => OrderedCycles.WithState.solve (step readings mixed centers inferWidth) (candidates p readings mixed centers inferWidth)

theorem solveHoles_sound {p : Nat} {readings : List ThreeLines.Reading} {mixed : List FifthMixedInverse.Request}
    {centers : List Request} {holes : List (Fin (p+1))} {inferWidth : Bool} (hit : solveHoles p readings mixed centers inferWidth = some holes)
    (high : Bool) :
    holes.Pairwise (fun a b => a.val < b.val) ∧ Fits readings mixed centers (SparseRow.ofZeros p holes).alive high inferWidth := by
  cases centers with
  | nil =>
    change FifthMixedInverse.solveHolesByRanges p readings mixed = _ at hit
    rw [FifthMixedInverse.solveHolesByRanges_exact] at hit
    obtain ⟨ordered,fit⟩ := FifthMixedInverse.solveHoles_sound hit high
    exact ⟨ordered,by simpa [Fits,augment] using fit⟩
  | cons q rest =>
    obtain ⟨within,closed⟩ := OrderedCycles.WithState.solve_sound _ _ _ hit
    have sorted := (TrailColumns.candidatesAtCuts_ordered p (cuts p readings mixed (q::rest) inferWidth)).sublist within
    cases holes with
    | nil => contradiction
    | cons head tail => exact ⟨sorted,(cycle_fits readings mixed (q::rest) inferWidth head tail sorted high).mp closed⟩

theorem solveHoles_le (p : Nat) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (centers : List Request) (row : Row p) (high : Bool) {inferWidth : Bool} (fit : Fits readings mixed centers row high inferWidth) :
    ∃ holes, solveHoles p readings mixed centers inferWidth = some holes ∧ holes.length ≤ FrontInverse.zeroCount row := by
  cases centers with
  | nil =>
    simp only [solveHoles,FifthMixedInverse.solveHolesByRanges_exact]
    exact FifthMixedInverse.solveHoles_le p readings mixed row high (by simpa [augment] using fit.1)
  | cons q rest =>
    let original := (List.finRange (p+1)).filter fun i => !row i
    let directory := cuts p readings mixed (q::rest) inferWidth
    let smaller := TrailColumns.compressAtCuts p directory original
    have exactRow : (SparseRow.ofZeros p original).alive = row := funext (SparseRow.alive_encode p row)
    have good := compress_fits readings mixed (q::rest) inferWidth original high (exactRow.symm ▸ fit)
    have zero : 0 ∈ directory := List.mem_append.mpr (.inl (List.mem_append.mpr (.inl List.mem_cons_self)))
    have sorted := TrailColumns.compressAtCuts_ordered directory original
    have within := TrailColumns.ordered_sublist smaller (candidates p readings mixed (q::rest) inferWidth) sorted
      (TrailColumns.candidatesAtCuts_ordered p directory) (TrailColumns.compressAtCuts_subset directory zero original)
    have dead := (guard_of_fits good.1 q List.mem_cons_self).toPrefix.1
    have atLeastOne := (TrailColumns.dead_ofZeros ..).mp dead
    cases shape : smaller with
    | nil => rw [show TrailColumns.compressAtCuts p directory original = [] from shape] at atLeastOne; contradiction
    | cons head tail =>
      change smaller.Pairwise _ at sorted
      rw [shape] at sorted within
      change Fits readings mixed (q::rest) (SparseRow.ofZeros p smaller).alive high inferWidth at good
      rw [shape] at good
      obtain ⟨answer,chosen,bound⟩ := OrderedCycles.WithState.solve_le _ _ _ within
        ((cycle_fits readings mixed (q::rest) inferWidth head tail sorted high).mpr good)
      rw [← shape] at bound
      exact ⟨answer,chosen,Nat.le_trans bound (TrailColumns.compressAtCuts_length directory original)⟩

def compile (p : Nat) (origin : Int) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (centers : List Request) (inferWidth : Bool := false) : Option (FrontProgram p) :=
  (solveHoles p readings mixed centers inferWidth).map fun holes => ⟨SparseRow.ofZeros p holes,origin,0⟩

theorem compile_complete (p : Nat) (origin : Int) (readings : List ThreeLines.Reading)
    (mixed : List FifthMixedInverse.Request) (centers : List Request) (high : Bool) (inferWidth : Bool := false) :
    (compile p origin readings mixed centers inferWidth).isSome = true ↔ ∃ row : Row p, Fits readings mixed centers row high inferWidth := by
  constructor
  · intro success
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨holes,chosen,_⟩ := Option.map_eq_some'.mp hit
    exact ⟨_,(solveHoles_sound chosen high).2⟩
  · rintro ⟨row,fit⟩
    obtain ⟨holes,chosen,_⟩ := solveHoles_le p readings mixed centers row high fit
    simp [compile,chosen]

theorem compile_optimal {p : Nat} {origin : Int} {readings : List ThreeLines.Reading}
    {mixed : List FifthMixedInverse.Request} {centers : List Request}
    {program : FrontProgram p} {inferWidth : Bool} (hit : compile p origin readings mixed centers inferWidth = some program)
    (row : Row p) (high : Bool) (fit : Fits readings mixed centers row high inferWidth) :
    FrontInverse.zeroCount program.row.alive ≤ FrontInverse.zeroCount row := by
  obtain ⟨holes,chosen,rfl⟩ := Option.map_eq_some'.mp hit
  obtain ⟨other,found,bound⟩ := solveHoles_le p readings mixed centers row high fit
  rw [TrailColumns.zeroCount_exact holes (solveHoles_sound chosen high).1,Option.some.inj (chosen.symm.trans found)]
  exact bound

theorem compile_physical {p : Nat} {origin : Int} {readings : List ThreeLines.Reading}
    {mixed : List FifthMixedInverse.Request} {centers : List Request}
    {program : FrontProgram p} {inferWidth : Bool} (hit : compile p origin readings mixed centers inferWidth = some program) (high : Bool) :
    (∀ q ∈ readings, evolve (planarRule high) q.age program.initial (q.site origin) = q.live) ∧
    (∀ q ∈ mixed, program.row.alive (residue p q.anchor) = false ∧
      evolve (planarRule high) q.age program.initial (q.site origin) = q.live) ∧
    (∀ q ∈ centers, q.GuardFor program.row.alive inferWidth ∧
      evolve (planarRule high) 8 program.initial (q.site origin) = q.live) := by
  obtain ⟨holes,chosen,rfl⟩ := Option.map_eq_some'.mp hit
  have fit := (solveHoles_sound chosen high).2
  have physical := (FifthMixedInverse.fits_iff _ _ _ high).mp fit.1
  refine ⟨?_,?_,?_⟩
  · intro q used
    rw [FrontProgram.initial,← q.readFor_physical _ (ruleChoice high),← q.rules_agree _ (ruleChoice high)]
    exact physical.1 q (List.mem_append.mpr (.inl used))
  · intro q used
    obtain ⟨dead,value⟩ := physical.2 q used
    refine ⟨dead,?_⟩
    let seed := fun y => (SparseRow.ofZeros p holes).alive (residue p y)
    change (fifthReplay (planarRule high) seed q.age).2 q.column = _ at value
    cases upper : q.upper
    · rw [fifth_exact _ (ruleChoice high) seed origin q.age q.column] at value
      simpa [FifthMixedInverse.Request.site,FifthMixedInverse.Request.column,FifthMixedInverse.Request.age,
        FifthMixedInterfaces.Observation.site,upper,FrontProgram.initial] using value
    · rw [fifth_above _ (ruleChoice high) seed origin q.age q.column] at value
      simpa [FifthMixedInverse.Request.site,FifthMixedInverse.Request.column,FifthMixedInverse.Request.age,
        FifthMixedInterfaces.Observation.site,upper,FrontProgram.initial] using value
  · intro q used
    refine ⟨guard_of_fits fit.1 q used,?_⟩
    have bit := fit.2 q used
    let seed := fun y => (SparseRow.ofZeros p holes).alive (residue p y)
    change (fifthReplay (planarRule high) seed 8).2 (q.anchor+3) = _ at bit
    cases upper : q.upper
    · rw [fifth_exact _ (ruleChoice high) seed origin 8 (q.anchor+3)] at bit
      simpa [Request.site,upper,FrontProgram.initial,show origin-8+4 = origin-4 by omega] using bit
    · rw [fifth_above _ (ruleChoice high) seed origin 8 (q.anchor+3)] at bit
      simpa [Request.site,upper,FrontProgram.initial,show origin+8-4 = origin+4 by omega] using bit

private def transition (mixed : List FifthMixedInverse.Request) (centers : List Request)
    (start : Fin (p+1)) : Fin 7 → Fin 6 → Option (Fin 7) :=
  let allowMixed := FifthMixedInverse.permits mixed start
  let allowCenter := centerPermits p centers start
  fun state outgoing =>
    let pulse := seamPulse (tag state) outgoing
    if allowMixed (tag state) outgoing && allowCenter (tag state) (carried state) pulse
    then some (carry outgoing pulse) else none

/-- Prepare the six arc bands and the seven-state transitions once per candidate. -/
def solveHolesByRanges (p : Nat) (readings : List ThreeLines.Reading)
    (mixed : List FifthMixedInverse.Request) (centers : List Request) (inferWidth : Bool := false) : Option (List (Fin (p+1))) :=
  match centers with
  | [] => FifthMixedInverse.solveHolesByRanges p readings mixed
  | _::_ =>
    SeamRanges.solveTransitions (FifthMixedInverse.rangeLayout p) (candidates p readings mixed centers inferWidth)
      (FifthMixedInverse.augmented (augment readings centers inferWidth) mixed) (transition mixed centers)

theorem solveHolesByRanges_exact (p : Nat) (readings : List ThreeLines.Reading)
    (mixed : List FifthMixedInverse.Request) (centers : List Request) (inferWidth : Bool := false) :
    solveHolesByRanges p readings mixed centers inferWidth = solveHoles p readings mixed centers inferWidth := by
  cases centers with
  | nil => rfl
  | cons q rest =>
    let ordinary := FifthMixedInverse.augmented (augment readings (q::rest) inferWidth) mixed
    let pool := candidates p readings mixed (q::rest) inferWidth
    let layout := FifthMixedInverse.rangeLayout p
    change SeamRanges.solveTransitions layout pool ordinary (transition mixed (q::rest)) =
      OrderedCycles.WithState.solve (step readings mixed (q::rest) inferWidth) pool
    have sorted : pool.Pairwise (fun a b => a.val < b.val) := TrailColumns.candidatesAtCuts_ordered p _
    rw [SeamRanges.solveTransitions_exact _ _ _ _ sorted]
    apply OrderedCycles.WithState.solve_congr
    intro a b state
    change (if ThreeLines.allows ordinary a b then transition mixed (q::rest) a state (edgeLabel a b) else none) =
      step readings mixed (q::rest) inferWidth a b state
    cases h : ThreeLines.allows ordinary a b <;>
      simp [ordinary,step,FifthMixedInverse.allowed,transition] at h ⊢
    all_goals simp [h]

def compileByRanges (p : Nat) (origin : Int) (readings : List ThreeLines.Reading)
    (mixed : List FifthMixedInverse.Request) (centers : List Request) (inferWidth : Bool := false) : Option (FrontProgram p) :=
  (solveHolesByRanges p readings mixed centers inferWidth).map fun holes => ⟨SparseRow.ofZeros p holes,origin,0⟩

theorem compileByRanges_exact (p : Nat) (origin : Int) (readings : List ThreeLines.Reading)
    (mixed : List FifthMixedInverse.Request) (centers : List Request) (inferWidth : Bool := false) :
    compileByRanges p origin readings mixed centers inferWidth = compile p origin readings mixed centers inferWidth := by
  simp only [compileByRanges,solveHolesByRanges_exact,compile]

def readAt (q : FifthMixedInterfaces.Observation) (state : Fin 7) (outgoing : Fin 6) (left : Bool) : Bool :=
  FifthMixedInterfaces.read q (tag state) outgoing left

/-- This read applies when the incoming arc has width six. -/
def readCenter (state : Fin 7) (outgoing : Fin 6) : Bool :=
  carried state || seamPulse (tag state) outgoing

abbrev HasCenter (state : Fin 7) : Prop := tag state = 2

theorem summary_injective {Summary : Type} (encode : Fin 7 → Summary)
    (decode : FifthMixedInterfaces.Observation → Summary → Fin 6 → Bool → Bool)
    (center : Summary → Fin 6 → Bool)
    (reads : ∀ q state outgoing left, decode q (encode state) outgoing left = readAt q state outgoing left)
    (centers : ∀ state, HasCenter state → ∀ outgoing, center (encode state) outgoing = readCenter state outgoing) :
    ∀ a b, encode a = encode b → a = b := by
  intro a b same
  have labels : tag a = tag b := (FifthMixedInterfaces.label_context_eq _ _).mp (by
    intro outgoing left
    constructor <;> change readAt _ a outgoing left = readAt _ b outgoing left <;>
      rw [← reads _ a,← reads _ b,same])
  by_cases guard : HasCenter a
  · have second : HasCenter b := labels.symm.trans guard
    have bits : readCenter a 0 = readCenter b 0 := by rw [← centers a guard,← centers b second,same]
    have separates : ∀ a b : Fin 7, HasCenter a → HasCenter b → readCenter a 0 = readCenter b 0 → a = b := by
      decide +kernel
    exact separates a b guard second bits
  · have separates : ∀ a b : Fin 7, ¬HasCenter a → tag a = tag b → a = b := by decide +kernel
    exact separates a b guard labels

private def sampleGaps (state : Fin 7) (outgoing : Fin 6) : FifthInterfaces.RunWindow 27 :=
  let width := FifthMixedInterfaces.representative (tag state)
  let extension : Nat := if state = 6 then 4 else 6
  let before : Fin 28 := ⟨28-width-extension,by
    have positive : 0 < width := (FifthMixedInterfaces.representatives_bounded (tag state)).1
    omega⟩
  let start : Fin 28 := ⟨28-width,by
    have positive : 0 < width := (FifthMixedInterfaces.representatives_bounded (tag state)).1
    omega⟩
  let stop : Fin 28 := ⟨FifthMixedInterfaces.representative outgoing,by
    have bound := (FifthMixedInterfaces.representatives_bounded outgoing).2
    omega⟩
  ⟨⟨⟨before,start⟩,⟨start,0⟩,rfl⟩,⟨⟨start,0⟩,⟨0,stop⟩,rfl⟩,rfl⟩

private def sampleRow (state : Fin 7) (outgoing : Fin 6) : Row 27 :=
  let window := sampleGaps state outgoing
  fun i => i != 0 && i != window.left.incoming.start &&
    i != window.left.outgoing.start && i != window.right.outgoing.stop

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem sample_correct : ∀ (state : Fin 7) (outgoing : Fin 6),
    let window := sampleGaps state outgoing
    let row := sampleRow state outgoing
    window.left.incoming.Clear row ∧ window.left.outgoing.Clear row ∧ window.right.outgoing.Clear row ∧
      label window.left.outgoing.width = tag state ∧ label window.right.outgoing.width = outgoing ∧
      carry (label window.left.outgoing.width) window.left.bit = state := by
  unfold Gap.Clear
  decide +kernel

/-- Each state and continuation occurs at one dead residue in a common period.
The ordinary reads and, where defined, the center read use the same seed. -/
theorem reads_realized (state : Fin 7) (outgoing : Fin 6) :
    ∃ row : Row 27, row (residue 27 0) = false ∧
      (∀ q high left, readAt q state outgoing left =
        (fifthReplay (planarRule high) (fun y => row (residue 27 y)) q.age).2
          (FifthEdgeInverse.toward 0 left q.offset)) ∧
      (HasCenter state → (Request.mk (-6) false false).Guard row ∧ ∀ high, readCenter state outgoing =
        (fifthReplay (planarRule high) (fun y => row (residue 27 y)) 8).2 (-3)) := by
  let window := sampleGaps state outgoing
  let row := sampleRow state outgoing
  obtain ⟨before,incoming,after,inCode,outCode,stored⟩ := sample_correct state outgoing
  change window.left.incoming.Clear row at before
  change window.left.outgoing.Clear row at incoming
  change window.right.outgoing.Clear row at after
  change label window.left.outgoing.width = tag state at inCode
  change label window.right.outgoing.width = outgoing at outCode
  change carry (label window.left.outgoing.width) window.left.bit = state at stored
  have placed : residue 27 0 = window.right.outgoing.start := rfl
  refine ⟨row,placed ▸ after.1,?_,?_⟩
  · intro q high left
    have value := FifthMixedInterfaces.read_exact q window.right row high 0 left placed (window.shared ▸ incoming) after
    change FifthMixedInterfaces.read q (label window.left.outgoing.width) (label window.right.outgoing.width) left = _ at value
    simpa only [inCode,outCode,readAt] using value
  · intro guard
    have code : label window.left.outgoing.width = 2 := inCode.trans guard
    have arcWidth := (label_two _).mp code
    have width : window.width = 5 := by simp [FifthInterfaces.RunWindow.width,arcWidth]
    have atEnd : residue 27 0 = window.left.outgoing.stop := rfl
    have anchor := window.left.outgoing.startpoint 0 atEnd
    rw [arcWidth] at anchor
    change residue 27 (-6) = window.left.outgoing.start at anchor
    refine ⟨⟨anchor ▸ incoming.1,by exact atEnd ▸ incoming.2.1,?_⟩,?_⟩
    · intro x lo hi
      apply window.left.outgoing.open_live row incoming (-6) x anchor
      · change -6+1 ≤ x at lo
        omega
      · rw [arcWidth]
        change x ≤ -6+5 at hi
        omega
    intro high
    let i : Fin window.width := ⟨2,by rw [width]; decide⟩
    have bit := window.read_exact row (-6) anchor before incoming after high 8 i
    rw [(window.program (-6)).readEight_width_five_center high width i rfl] at bit
    have leftPulse : carried state = window.left.bit := by
      rw [← stored,carried_carry,code]
      rfl
    have rightPulse : window.right.bit = seamPulse (tag state) outgoing := by
      have clear := window.shared ▸ incoming
      rw [window.right.bit_exact row 0 placed clear after]
      have exactPulse := FifthMixedInterfaces.seamPulse_exact window.right row 0 placed clear after
      change seamPulse (label window.left.outgoing.width) (label window.right.outgoing.width) = _ at exactPulse
      rwa [inCode,outCode,eq_comm] at exactPulse
    change (window.left.bit || window.right.bit) =
      (fifthReplay (planarRule high) (fun y => row (residue 27 y)) 8).2 (-3) at bit
    simpa only [← leftPulse,rightPulse,readCenter] using bit

end CVLab.PeriodicColumns.FifthCenterInverse

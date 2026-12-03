import CVLab.ThresholdMarkerInterface
import CVLab.ThresholdProjection
import CVLab.HighLifeProbeSignatureWidth
import CVLab.IndependentChainConditionalBudget

namespace CVLab.ThresholdSeamClosure.EndpointSignatures

open HighLifeRowBlocks HighLifeRowBlocks.Clause
open IndependentGliderQueries (Thresholds)
open IndependentChainConditionalBudget (Port)
open MarkerInterface (Name)
open Projection (Range)

variable {m : Nat} {widths : Fin m → Nat}

def Legal (seams : List (Seam widths)) (t : Thresholds widths) : Prop :=
  ∀ e ∈ seams, e.fits (fun i => (t i).val)

def portName (p : Port widths) : Name m := (p.1,p.2.val)

def zeros (widths : Fin m → Nat) : Thresholds widths := fun _ => ⟨0,Nat.zero_lt_succ _⟩

def tops (widths : Fin m → Nat) : Thresholds widths := fun i => ⟨widths i,Nat.lt_succ_self _⟩

theorem zeros_legal (seams : List (Seam widths)) : Legal seams (zeros widths) :=
  fun _ _ _ => Nat.zero_le _

theorem tops_legal (seams : List (Seam widths)) : Legal seams (tops widths) :=
  fun e _ on => (Nat.not_le_of_lt e.trigger.isLt on).elim

private def limit (a : Name m) (i : Fin m) : Nat := if i = a.1 then min (widths i) a.2 else widths i

/-- Compute the worst allowed threshold vector when one marker is asserted true. -/
def under (seams : List (Seam widths)) (a : Name m) : Vector Nat m :=
  close seams (limit (widths := widths) a)

def reaches (seams : List (Seam widths)) (a b : Name m) : Bool :=
  decide ((under seams a).get b.1 ≤ b.2)

theorem reaches_exact (seams : List (Seam widths)) (a b : Name m) :
    reaches seams a b = true ↔ ∀ t, Legal seams t → MarkerInterface.bit t a = true → MarkerInterface.bit t b = true := by
  have ⟨bounded,legal,greatest⟩ := close_greatest seams (limit (widths := widths) a)
  have limitWidth (i : Fin m) : limit (widths := widths) a i ≤ widths i := by
    by_cases same : i = a.1 <;> simp [limit,same,Nat.min_le_left]
  rw [reaches,decide_eq_true_eq]
  constructor
  · intro hit t fits atA
    have within (i : Fin m) : (t i).val ≤ (limit (widths := widths) a) i := by
      by_cases same : i = a.1
      · subst i
        simpa only [limit,if_pos rfl] using Nat.le_min.mpr
          ⟨Nat.le_of_lt_succ (t a.1).isLt,of_decide_eq_true atA⟩
      · simpa [limit,same] using Nat.le_of_lt_succ (t i).isLt
    exact decide_eq_true (Nat.le_trans (greatest _ within fits b.1) hit)
  · intro all
    let cuts : Thresholds widths := fun i =>
      ⟨(under seams a).get i,Nat.lt_succ_of_le (Nat.le_trans (bounded i) (limitWidth i))⟩
    have atA : MarkerInterface.bit cuts a = true := decide_eq_true (Nat.le_trans (bounded a.1) (by
      simp [limit,Nat.min_le_right]))
    exact of_decide_eq_true (all cuts legal atA)

def signature (seams : List (Seam widths)) (outer : List (Port widths)) (a : Name m) : ProbeSignature :=
  let start := under seams a
  outer.map fun p =>
    let b := portName p
    (decide (start.get b.1 ≤ b.2), reaches seams b a)

theorem signature_eq_map (seams : List (Seam widths)) (outer : List (Port widths)) (a : Name m) :
    signature seams outer a = outer.map fun p => (reaches seams a (portName p),reaches seams (portName p) a) := by
  rfl

/-- Cache each outer probe's closure before asking for any marker signatures. -/
def signatureReader (seams : List (Seam widths)) (outer : List (Port widths)) : Name m → ProbeSignature :=
  let cached := outer.map fun p => (portName p,under seams (portName p))
  fun a =>
    let forward := under seams a
    cached.map fun (b,backward) => (decide (forward.get b.1 ≤ b.2),decide (backward.get a.1 ≤ a.2))

theorem signatureReader_exact (seams : List (Seam widths)) (outer : List (Port widths)) :
    signatureReader seams outer = signature seams outer := by
  funext a
  unfold signatureReader
  rw [List.map_map,signature_eq_map]
  rfl

def selfSeam (p : Port widths) : Seam widths := ⟨p.1,p.2,p.1,p.2⟩

def augmented (seams : List (Seam widths)) (outer : List (Port widths)) : List (Seam widths) :=
  seams ++ outer.map selfSeam

theorem augmented_legal (seams : List (Seam widths)) (outer : List (Port widths)) (t : Thresholds widths) :
    Legal (augmented seams outer) t ↔ Legal seams t := by
  constructor
  · exact fun good e used => good e (List.mem_append_left _ used)
  · intro good e used
    rcases List.mem_append.mp used with found | self
    · exact good e found
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp self
    exact fun x => x

def pieces (seams : List (Seam widths)) (outer : List (Port widths)) (lane : Fin m) : List Range :=
  Projection.segments (augmented seams outer) lane 0 (widths lane+1)

def supported (seams : List (Seam widths)) (outer : List (Port widths)) (lane : Fin m) : List Range :=
  Projection.compile (augmented seams outer) (fun _ => 0) widths lane

theorem supported_exact (seams : List (Seam widths)) (outer : List (Port widths)) (lane : Fin m) (x : Nat) :
    (∃ r ∈ supported seams outer lane, r.Has x) ↔ ∃ t, Legal seams t ∧ (t lane).val = x := by
  rw [supported,Projection.compile_exact,Projection.Witness]
  constructor
  · rintro ⟨vals,inside,legal,h⟩
    let t : Thresholds widths := fun i => ⟨vals i,Nat.lt_succ_of_le (inside i).2⟩
    exact ⟨t,(augmented_legal ..).mp legal,h⟩
  · rintro ⟨t,legal,h⟩
    exact ⟨fun i => (t i).val,fun i => ⟨Nat.zero_le _,Nat.le_of_lt_succ (t i).isLt⟩,
      (augmented_legal ..).mpr legal,h⟩

theorem supported_piece (seams : List (Seam widths)) (outer : List (Port widths)) {lane : Fin m} {r : Range}
    (member : r ∈ supported seams outer lane) : r ∈ pieces seams outer lane :=
  Projection.mem_compile_segment _ _ _ _ member


theorem supported_range (seams : List (Seam widths)) (outer : List (Port widths)) {lane : Fin m} {r : Range}
    (member : r ∈ supported seams outer lane) : r.lo < r.hi ∧ r.hi ≤ widths lane+1 :=
  (Projection.compile_range _ _ _ _ _ member).2

def endpoints (seams : List (Seam widths)) (outer : List (Port widths)) : List (Name m) :=
  ((augmented seams outer).flatMap fun e => [MarkerInterface.source e,MarkerInterface.target e]).eraseDups

theorem endpoints_exact (seams : List (Seam widths)) (outer : List (Port widths)) (a : Name m) :
    a ∈ endpoints seams outer ↔ ∃ e ∈ augmented seams outer,
      a = MarkerInterface.source e ∨ a = MarkerInterface.target e := by
  simp [endpoints,List.eraseDups,eraseDupsLoop_member,eq_comm]

theorem endpoints_distinct (seams : List (Seam widths)) (outer : List (Port widths)) :
    (endpoints seams outer).Nodup := eraseDupsLoop_distinct _ [] List.Pairwise.nil

theorem endpoints_length (seams : List (Seam widths)) (outer : List (Port widths)) :
    (endpoints seams outer).length ≤ 2*(seams.length+outer.length) := by
  let raw (xs : List (Seam widths)) := xs.flatMap fun e => [MarkerInterface.source e,MarkerInterface.target e]
  have cap (xs : List (Seam widths)) : (raw xs).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons e rest ih =>
      have calcSize : (raw (e::rest)).length = 2+(raw rest).length := by simp [raw]; omega
      rw [calcSize,ih,List.length_cons]
      omega
  have subset : ∀ a ∈ endpoints seams outer, a ∈ raw (augmented seams outer) := by
    intro a seen
    simpa only [endpoints,List.eraseDups,eraseDupsLoop_member,List.not_mem_nil,or_false] using seen
  have size := nodup_length_of_subset _ _ (endpoints_distinct seams outer) subset
  rw [cap,augmented,List.length_append,List.length_map] at size
  exact size

theorem endpoints_bound (seams : List (Seam widths)) (outer : List (Port widths)) {a : Name m}
    (member : a ∈ endpoints seams outer) : a.2 < widths a.1 := by
  obtain ⟨e,_,rfl | rfl⟩ := (endpoints_exact ..).mp member
  · exact e.trigger.isLt
  · exact e.target.isLt

private theorem cut_named (seams : List (Seam widths)) (outer : List (Port widths)) (lane : Fin m)
    {endAt : Nat} (member : endAt ∈ Projection.cuts (augmented seams outer) lane 0 (widths lane+1)) :
    (lane,endAt-1) ∈ endpoints seams outer := by
  obtain ⟨e,inSeams,starts | ends⟩ := Projection.mem_cut_endpoint _ _ member
  · apply (endpoints_exact ..).mpr
    exact ⟨e,inSeams,.inl (by simp [MarkerInterface.source,starts.1,starts.2])⟩
  · apply (endpoints_exact ..).mpr
    exact ⟨e,inSeams,.inr (by simp [MarkerInterface.target,ends.1,ends.2])⟩

theorem pieces_cover (seams : List (Seam widths)) (outer : List (Port widths)) (lane : Fin m) {x : Nat}
    (bound : x ≤ widths lane) : ∃ r ∈ pieces seams outer lane, r.Has x :=
  Projection.segments_cover (augmented seams outer) lane ⟨Nat.zero_le _,Nat.lt_succ_of_le bound⟩

theorem pieces_unique (seams : List (Seam widths)) (outer : List (Port widths)) (lane : Fin m)
    {a b : Range} (hasA : a ∈ pieces seams outer lane) (hasB : b ∈ pieces seams outer lane)
    (x : Nat) (atA : a.Has x) (atB : b.Has x) : a = b := by
  have order := Projection.segments_ordered (augmented seams outer) lane (lo := 0) (hi := widths lane+1) (Nat.zero_le _)
  have disjoint : ∀ {ranges : List Range}, ranges.Pairwise (fun a b => a.hi ≤ b.lo) →
      a ∈ ranges → b ∈ ranges → a = b := by
    intro ranges
    induction ranges with
    | nil => simp
    | cons c tail ih =>
      intro ordered first second
      obtain ⟨out,still⟩ := List.pairwise_cons.mp ordered
      rcases List.mem_cons.mp first with same | follows <;> rcases List.mem_cons.mp second with equal | after
      · exact same.trans equal.symm
      · subst a
        have contradiction := out b after
        have lo := atB.1
        have hi := atA.2
        omega
      · subst b
        have contradiction := out a follows
        have lo := atA.1
        have hi := atB.2
        omega
      · exact ih still follows after
  exact disjoint order hasA hasB

def Range.Internal (r : Range) (x : Nat) : Prop := r.lo ≤ x ∧ x+1 < r.hi

theorem internal_not_endpoint (seams : List (Seam widths)) (outer : List (Port widths)) (lane : Fin m)
    {r : Range} (inPiece : r ∈ pieces seams outer lane) {x : Nat} (inner : Range.Internal r x) :
    (lane,x) ∉ endpoints seams outer := by
  intro event
  obtain ⟨e,listed,source | target⟩ := (endpoints_exact ..).mp event
  · have h := Projection.segments_same_side _ lane (Nat.zero_le _) inPiece
      (x := x) (y := x+1) ⟨inner.1,by have := inner.2; omega⟩ ⟨by have := inner.1; omega,inner.2⟩ listed
    have same := h.1 (congrArg Prod.fst source).symm
    have coordinate : x = e.trigger.val := congrArg Prod.snd source
    omega
  · have h := Projection.segments_same_side _ lane (Nat.zero_le _) inPiece
      (x := x) (y := x+1) ⟨inner.1,by have := inner.2; omega⟩ ⟨by have := inner.1; omega,inner.2⟩ listed
    have same := h.2 (congrArg Prod.fst target).symm
    have coordinate : x = e.target.val := congrArg Prod.snd target
    omega

private def setThreshold (t : Thresholds widths) (lane : Fin m) (next : Fin (widths lane+1)) :
    Thresholds widths := fun i => if same : lane = i then same ▸ next else t i

private theorem set_at (t : Thresholds widths) (lane : Fin m) (next : Fin (widths lane+1)) :
    setThreshold t lane next lane = next := by simp [setThreshold]

private theorem set_other (t : Thresholds widths) (lane i : Fin m) (next : Fin (widths lane+1)) (no : i ≠ lane) :
    setThreshold t lane next i = t i := by simp [setThreshold,Ne.symm no]

private theorem moveWithin (seams : List (Seam widths)) (outer : List (Port widths)) (lane : Fin m)
    {r : Range} (inPiece : r ∈ pieces seams outer lane) (t : Thresholds widths) (next : Fin (widths lane+1))
    (current : r.Has (t lane).val) (moved : r.Has next.val) (legal : Legal seams t) :
    Legal seams (setThreshold t lane next) ∧ ∀ b ∈ outer,
      MarkerInterface.bit (setThreshold t lane next) (portName b) = MarkerInterface.bit t (portName b) := by
  have agree (i : Fin m) (slot : Nat) (test : i = lane → ((t lane).val ≤ slot ↔ next.val ≤ slot)) :
      (t i).val ≤ slot ↔ (setThreshold t lane next i).val ≤ slot := by
    by_cases same : i = lane
    · subst i
      rw [set_at]
      exact test rfl
    · rw [set_other _ _ _ _ same]
  refine ⟨fun e listed => ?_,fun b listed => ?_⟩
  · have h := Projection.segments_same_side _ lane (Nat.zero_le _) inPiece current moved
      (List.mem_append_left (outer.map selfSeam) listed)
    exact fun on => (agree _ _ h.2).mp (legal e listed ((agree _ _ h.1).mpr on))
  · have present : selfSeam b ∈ augmented seams outer := List.mem_append_right _ (List.mem_map_of_mem listed)
    have h := Projection.segments_same_side _ lane (Nat.zero_le _) inPiece current moved present
    exact Bool.eq_iff_iff.mpr (by simpa [MarkerInterface.bit,portName] using (agree _ _ h.1).symm)

/-- The graph signature of a marker is constant over the interior of a piece. -/
theorem internal_signature (seams : List (Seam widths)) (outer : List (Port widths)) (lane : Fin m)
    {r : Range} (member : r ∈ pieces seams outer lane) {x y : Nat}
    (innerX : Range.Internal r x) (innerY : Range.Internal r y) :
    signature seams outer (lane,x) = signature seams outer (lane,y) := by
  have hi := (Projection.segments_range _ lane (Nat.zero_le _) member).2.2
  have transfers (a b : Nat) (inA : Range.Internal r a) (inB : Range.Internal r b) (p : Port widths) (listed : p ∈ outer)
      (direction : Bool) :
      (if direction then reaches seams (lane,a) (portName p) else reaches seams (portName p) (lane,a)) = true →
        (if direction then reaches seams (lane,b) (portName p) else reaches seams (portName p) (lane,b)) = true := by
    have fitsA : a+1 < widths lane+1 := by have := inA.2; omega
    by_cases dir : direction = true
    · simp only [dir,if_true]
      intro available
      apply (reaches_exact ..).mpr
      intro t legal onB
      have bTrue : (t lane).val ≤ b := of_decide_eq_true onB
      by_cases reachesA : (t lane).val ≤ a
      · exact (reaches_exact ..).mp available t legal (decide_eq_true reachesA)
      · have now : r.Has (t lane).val := ⟨by have := inA.1; omega,by have := inB.2; omega⟩
        let target : Fin (widths lane+1) := ⟨a,by omega⟩
        obtain ⟨newLegal,same⟩ := moveWithin seams outer lane member t target now
          ⟨inA.1,by change a < r.hi; have := inA.2; omega⟩ legal
        have goes : MarkerInterface.bit (setThreshold t lane target) (lane,a) = true := by
          change decide ((setThreshold t lane target lane).val ≤ a) = true
          simp [set_at,target]
        exact (same p listed).symm.trans ((reaches_exact ..).mp available _ newLegal goes)
    · have off : direction = false := Bool.eq_false_iff.mpr dir
      simp only [off, Bool.false_eq_true, if_false]
      intro available
      apply (reaches_exact ..).mpr
      intro t legal onP
      apply decide_eq_true
      apply Nat.le_of_not_gt
      intro notB
      change b < (t lane).val at notB
      have aTrue := of_decide_eq_true ((reaches_exact ..).mp available t legal onP)
      change (t lane).val ≤ a at aTrue
      have now : r.Has (t lane).val := ⟨by have := inB.1; omega,by have := inA.2; omega⟩
      let target : Fin (widths lane+1) := ⟨a+1,fitsA⟩
      obtain ⟨newLegal,same⟩ := moveWithin seams outer lane member t target now
        ⟨by change r.lo ≤ a+1; have := inA.1; omega,inA.2⟩ legal
      have impossible := of_decide_eq_true ((reaches_exact ..).mp available _ newLegal ((same p listed).trans onP))
      change (setThreshold t lane target lane).val ≤ a at impossible
      rw [set_at] at impossible
      dsimp [target] at impossible
      omega
  rw [signature_eq_map,signature_eq_map]
  apply List.map_congr_left
  intro p listed
  congr 1
  · exact Bool.eq_iff_iff.mpr ⟨transfers x y innerX innerY p listed true,transfers y x innerY innerX p listed true⟩
  · exact Bool.eq_iff_iff.mpr ⟨transfers x y innerX innerY p listed false,transfers y x innerY innerX p listed false⟩

def Twins (seams : List (Seam widths)) (a b : Name m) : Prop :=
  reaches seams a b = true ∧ reaches seams b a = true

theorem twins_exact (seams : List (Seam widths)) (a b : Name m) :
    Twins seams a b ↔ ∀ t, Legal seams t → MarkerInterface.bit t a = MarkerInterface.bit t b := by
  simp only [Twins,reaches_exact]
  exact ⟨fun ⟨there,back⟩ t good => Bool.eq_iff_iff.mpr ⟨there t good,back t good⟩,
    fun everyone => ⟨fun t legal hit => (everyone t legal).symm ▸ hit,
      fun t legal hit => (everyone t legal) ▸ hit⟩⟩

/-- In a feasible piece each internal marker is a singleton mutual-reachability class. -/
theorem internal_singleton (seams : List (Seam widths)) (outer : List (Port widths)) (lane : Fin m)
    {r : Range} (valid : r ∈ supported seams outer lane) {x : Nat} (inner : Range.Internal r x)
    (b : Name m) (twin : Twins seams (lane,x) b) : b = (lane,x) := by
  have cap := (supported_range seams outer valid).2
  have fits : x+1 < widths lane+1 := by have := inner.2; omega
  obtain ⟨t,legal,named⟩ := (supported_exact seams outer lane x).mp
    ⟨r,valid,inner.1,by have := inner.2; omega⟩
  let next : Fin (widths lane+1) := ⟨x+1,fits⟩
  have within : r.Has (t lane).val := by rw [named]; exact ⟨inner.1,by have := inner.2; omega⟩
  obtain ⟨moved,_⟩ := moveWithin seams outer lane (supported_piece seams outer valid) t next within
    ⟨by change r.lo ≤ x+1; have := inner.1; omega,inner.2⟩ legal
  have was : MarkerInterface.bit t (lane,x) = true := by simp [MarkerInterface.bit,named]
  have now : MarkerInterface.bit (setThreshold t lane next) (lane,x) = false := by
    simp [MarkerInterface.bit,set_at,next]
  have thenB := ((twins_exact ..).mp twin t legal).symm.trans was
  have nowB := ((twins_exact ..).mp twin _ moved).symm.trans now
  by_cases same : b.1 = lane
  · have yes : x ≤ b.2 := by
      have pos := of_decide_eq_true thenB
      rwa [same,named] at pos
    have no : ¬x+1 ≤ b.2 := by
      have neg := of_decide_eq_false nowB
      rwa [same,set_at] at neg
    exact Prod.ext same (by omega)
  · have sameBit : MarkerInterface.bit (setThreshold t lane next) b = MarkerInterface.bit t b := by
      simp [MarkerInterface.bit,set_other _ _ _ _ same]
    exact Bool.noConfusion (nowB.symm.trans (sameBit.trans thenB))

theorem internal_residual (seams : List (Seam widths)) (outer : List (Port widths)) (lane : Fin m)
    {r : Range} (valid : r ∈ supported seams outer lane) {x : Nat} (inner : Range.Internal r x) :
    (signature seams outer (lane,x)).before (signature seams outer (lane,x)) = false := by
  simp only [signature_eq_map]
  have check (ports : List (Port widths)) (listed : ∀ p ∈ ports, p ∈ outer) :
      ProbeSignature.before (List.map (fun p => (reaches seams (lane,x) (portName p),reaches seams (portName p) (lane,x))) ports)
        (List.map (fun p => (reaches seams (lane,x) (portName p),reaches seams (portName p) (lane,x))) ports) = false := by
    induction ports with
    | nil => rfl
    | cons p tail ih =>
      have noTwin : (reaches seams (lane,x) (portName p) && reaches seams (portName p) (lane,x)) = false := by
        apply Bool.eq_false_iff.mpr
        intro both
        have same := internal_singleton seams outer lane valid inner _ (Bool.and_eq_true_iff.mp both)
        have event : portName p ∈ endpoints seams outer := (endpoints_exact ..).mpr
          ⟨selfSeam p,List.mem_append_right _ (List.mem_map_of_mem (listed p (by simp))),.inl rfl⟩
        exact internal_not_endpoint seams outer lane (supported_piece seams outer valid) inner (same ▸ event)
      change ((_ && _) || _) = false
      rw [noTwin, Bool.false_or]
      exact ih (fun q found => listed q (List.mem_cons_of_mem _ found))
  exact check outer fun _ h => h

/-- A marker outside a feasible interior shares an equivalence class with an endpoint. -/
theorem endpoint_or_internal (seams : List (Seam widths)) (outer : List (Port widths)) (lane : Fin m)
    {x : Nat} (bounded : x < widths lane) :
    (∃ b ∈ endpoints seams outer, Twins seams (lane,x) b) ∨
      ∃ r ∈ supported seams outer lane, Range.Internal r x := by
  obtain ⟨r,found,atX⟩ := pieces_cover seams outer lane (Nat.le_of_lt bounded)
  by_cases next : x+1 < r.hi
  · by_cases valid : r ∈ supported seams outer lane
    · exact .inr ⟨r,valid,atX.1,next⟩
    · have none (t : Thresholds widths) (legal : Legal seams t) : ¬ r.Has (t lane).val := by
        intro inR
        obtain ⟨other,member,atT⟩ := (supported_exact seams outer lane _).mpr ⟨t,legal,rfl⟩
        have same := pieces_unique seams outer lane found (supported_piece seams outer member) _ inR atT
        exact valid (same.symm ▸ member)
      have notZero : r.lo ≠ 0 := by
        intro zero
        exact none (zeros widths) (zeros_legal seams) ⟨by rw [zero]; exact Nat.zero_le _,by
          change 0 < r.hi
          have := atX.2
          omega⟩
      have cut := ((Projection.segments_ends _ lane found).1.resolve_left notZero)
      refine .inl ⟨(lane,r.lo-1),cut_named seams outer lane cut,(twins_exact ..).mpr ?_⟩
      intro t legal
      have outside := none t legal
      apply Bool.eq_iff_iff.mpr
      change decide ((t lane).val ≤ x) = true ↔ decide ((t lane).val ≤ r.lo-1) = true
      simp only [decide_eq_true_eq]
      have lo := atX.1
      have hi := atX.2
      change ¬(r.lo ≤ (t lane).val ∧ (t lane).val < r.hi) at outside
      omega
  · have endAt : r.hi = x+1 := by have := atX.2; omega
    have notEnd : r.hi ≠ widths lane+1 := by omega
    have cut := (Projection.segments_ends _ lane found).2.resolve_left notEnd
    have endpoint := cut_named seams outer lane cut
    rw [endAt,Nat.add_sub_cancel] at endpoint
    exact .inl ⟨(lane,x),endpoint,(twins_exact ..).mpr (fun _ _ => rfl)⟩

end CVLab.ThresholdSeamClosure.EndpointSignatures

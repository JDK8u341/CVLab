import CVLab.ThresholdEndpointSignatures
import CVLab.HighLifeSummaryEquivalence

namespace CVLab.ThresholdSeamClosure.EndpointSignatures

open HighLifeRowBlocks.Clause
open IndependentGliderQueries (Thresholds)
open IndependentChainConditionalBudget (Port Layout)
open MarkerInterface (Name)
open Projection (Range)
open DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

variable {m : Nat} {widths : Fin m → Nat}

theorem Twins.refl (seams : List (Seam widths)) (a : Name m) : Twins seams a a :=
  (twins_exact ..).mpr (fun _ _ => rfl)

theorem Twins.symm {seams : List (Seam widths)} {a b : Name m} (eq : Twins seams a b) : Twins seams b a :=
  ⟨eq.2,eq.1⟩

theorem Twins.trans {seams : List (Seam widths)} {a b c : Name m} (ab : Twins seams a b) (bc : Twins seams b c) :
    Twins seams a c :=
  (twins_exact ..).mpr (fun t legal => ((twins_exact ..).mp ab t legal).trans ((twins_exact ..).mp bc t legal))

theorem Twins.signature_eq {seams : List (Seam widths)} {a b : Name m} (twin : Twins seams a b) (outer : List (Port widths)) :
    signature seams outer a = signature seams outer b := by
  rw [signature_eq_map,signature_eq_map]
  apply List.map_congr_left
  intro p _
  have same (t : Thresholds widths) (valid : Legal seams t) :=
    (twins_exact ..).mp twin t valid
  congr 1
  · apply Bool.eq_iff_iff.mpr
    rw [reaches_exact,reaches_exact]
    exact ⟨fun left t good on => left t good ((same t good).trans on),
      fun right t good on => right t good ((same t good).symm.trans on)⟩
  · apply Bool.eq_iff_iff.mpr
    rw [reaches_exact,reaches_exact]
    exact ⟨fun left t good on => (same t good).symm.trans (left t good on),
      fun right t good on => (same t good).trans (right t good on)⟩

private def firstTwin (seams : List (Seam widths)) (names : List (Name m)) (a : Name m) : Name m :=
  ((names.find? fun b => reaches seams a b && reaches seams b a)).getD a

private theorem firstTwin_related (seams : List (Seam widths)) (names : List (Name m)) (a : Name m) :
    Twins seams a (firstTwin seams names a) := by
  unfold firstTwin
  cases hit : names.find? (fun b => reaches seams a b && reaches seams b a) with
  | none => exact Twins.refl seams a
  | some b => exact Bool.and_eq_true_iff.mp (List.find?_some (p := fun b => reaches seams a b && reaches seams b a) hit)

private theorem firstTwin_mem (seams : List (Seam widths)) (names : List (Name m)) {a : Name m}
    (member : a ∈ names) : firstTwin seams names a ∈ names := by
  unfold firstTwin
  cases hit : names.find? (fun b => reaches seams a b && reaches seams b a) with
  | none => exact member
  | some b => exact List.mem_of_find?_eq_some hit

private theorem firstTwin_congr {seams : List (Seam widths)} (names : List (Name m)) {a b : Name m}
    (member : a ∈ names) (twin : Twins seams a b) : firstTwin seams names a = firstTwin seams names b := by
  have test : (fun c => reaches seams a c && reaches seams c a) = (fun c => reaches seams b c && reaches seams c b) := by
    funext c
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true_iff]
    exact ⟨twin.symm.trans,twin.trans⟩
  have nonempty : (names.find? (fun c => reaches seams a c && reaches seams c a)).isSome :=
    List.find?_isSome.mpr ⟨a,member,Bool.and_eq_true_iff.mpr (Twins.refl seams a)⟩
  obtain ⟨c,found⟩ := Option.isSome_iff_exists.mp nonempty
  have also : names.find? (fun c => reaches seams b c && reaches seams c b) = some c := test ▸ found
  simp [firstTwin,found,also]

def endpointClasses (seams : List (Seam widths)) (outer : List (Port widths)) : List (Name m) :=
  let names := endpoints seams outer
  names.filter (fun a => firstTwin seams names a == a &&
    !(signature seams outer a).before (signature seams outer a))

private def cacheClosure (seams : List (Seam widths)) (a : Name m) : Name m × Vector Nat m := (a,under seams a)

private def cachedTwin (a b : Name m × Vector Nat m) : Bool :=
  decide (a.2.get b.1.1 ≤ b.1.2) && decide (b.2.get a.1.1 ≤ a.1.2)

private def cachedRepresentative (records : List (Name m × Vector Nat m)) (a : Name m × Vector Nat m) : Name m :=
  ((records.find? (cachedTwin a)).map Prod.fst).getD a.1

private theorem cachedRepresentative_exact (seams : List (Seam widths)) (names : List (Name m)) (a : Name m) :
    cachedRepresentative (names.map (cacheClosure seams)) (cacheClosure seams a) = firstTwin seams names a := by
  unfold cachedRepresentative firstTwin
  rw [List.find?_map,Option.map_map]
  change (Option.map id (names.find? (fun b => reaches seams a b && reaches seams b a))).getD a = _
  rw [Option.map_id]
  rfl

def cachedEndpointClasses (seams : List (Seam widths)) (outer : List (Port widths)) : List (Name m) :=
  let records := (endpoints seams outer).map (cacheClosure seams)
  let read := signatureReader seams outer
  (records.filter fun a => cachedRepresentative records a == a.1 && !(read a.1).before (read a.1)).map Prod.fst

theorem cachedEndpointClasses_exact (seams : List (Seam widths)) (outer : List (Port widths)) :
    cachedEndpointClasses seams outer = endpointClasses seams outer := by
  unfold cachedEndpointClasses endpointClasses
  simp only [List.filter_map,List.map_map,signatureReader_exact,Function.comp_def]
  let names := endpoints seams outer
  change List.map id (names.filter fun a => (cachedRepresentative (names.map (cacheClosure seams))
    (cacheClosure seams a) == a) && !(signature seams outer a).before (signature seams outer a)) = _
  simp only [cachedRepresentative_exact,List.map_id]
  rfl

private theorem endpointClasses_exact (seams : List (Seam widths)) (outer : List (Port widths)) (a : Name m) :
    a ∈ endpointClasses seams outer ↔ a ∈ endpoints seams outer ∧
      firstTwin seams (endpoints seams outer) a = a ∧
      (signature seams outer a).before (signature seams outer a) = false := by
  simp [endpointClasses,beq_iff_eq,Bool.and_eq_true_iff]

private theorem endpointClasses_cover (seams : List (Seam widths)) (outer : List (Port widths)) {a : Name m}
    (named : a ∈ endpoints seams outer) (residual : (signature seams outer a).before (signature seams outer a) = false) :
    ∃ b ∈ endpointClasses seams outer, Twins seams a b := by
  let b := firstTwin seams (endpoints seams outer) a
  have same : Twins seams a b := firstTwin_related ..
  have isEnd : b ∈ endpoints seams outer := firstTwin_mem _ _ named
  refine ⟨b,(endpointClasses_exact ..).mpr ⟨isEnd,?_ ,?_⟩,same⟩
  · exact (firstTwin_congr _ named same).symm
  · rwa [← same.signature_eq outer]

def internalNames (lane : Fin m) (r : Range) : List (Name m) :=
  (List.range (r.hi-r.lo-1)).map (fun shift => (lane,r.lo+shift))

private theorem internalNames_exact (lane : Fin m) (r : Range) (a : Name m) :
    a ∈ internalNames lane r ↔ a.1 = lane ∧ Range.Internal r a.2 := by
  constructor
  · intro occurs
    obtain ⟨shift,inside,rfl⟩ := List.mem_map.mp occurs
    have short := List.mem_range.mp inside
    refine ⟨rfl,?_⟩
    change r.lo ≤ r.lo+shift ∧ r.lo+shift+1 < r.hi
    omega
  · obtain ⟨i,x⟩ := a
    rintro ⟨rfl,low,high⟩
    exact List.mem_map.mpr ⟨x-r.lo,List.mem_range.mpr (by omega),Prod.ext rfl (by dsimp; omega)⟩

def internalPool (seams : List (Seam widths)) (outer : List (Port widths)) : List (Name m) :=
  (List.finRange m).flatMap (fun lane => (supported seams outer lane).flatMap (internalNames lane))

private theorem internalPool_exact (seams : List (Seam widths)) (outer : List (Port widths)) (a : Name m) :
    a ∈ internalPool seams outer ↔ ∃ r ∈ supported seams outer a.1, Range.Internal r a.2 := by
  simp only [internalPool,List.mem_flatMap,mem_finRange,true_and,internalNames_exact]
  constructor
  · rintro ⟨lane,r,member,same,inside⟩
    subst lane
    exact ⟨r,member,inside⟩
  · rintro ⟨r,member,inside⟩
    exact ⟨a.1,r,member,rfl,inside⟩

private theorem internalPool_distinct (seams : List (Seam widths)) (outer : List (Port widths)) :
    (internalPool seams outer).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro lane _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro r _
      apply List.pairwise_map.mpr
      exact List.nodup_range.imp (fun diff eq => diff (by have := congrArg Prod.snd eq; dsimp at this; omega))
    · have ordered := Projection.compile_ordered (augmented seams outer) (fun _ => 0) widths lane
      apply ordered.imp
      intro a b order i inA j inB same
      subst j
      have first := ((internalNames_exact ..).mp inA).2.2
      have second := ((internalNames_exact ..).mp inB).2.1
      omega
  · apply (finRange_distinct m).imp
    intro lane other different a hasA b hasB same
    subst b
    obtain ⟨_,_,whereA⟩ := List.mem_flatMap.mp hasA
    obtain ⟨_,_,whereB⟩ := List.mem_flatMap.mp hasB
    exact different (((internalNames_exact ..).mp whereA).1.symm.trans ((internalNames_exact ..).mp whereB).1)

/-- Explicit representative expansion used by specifications. Executable searches use endpoint runs. -/
def classPool (seams : List (Seam widths)) (outer : List (Port widths)) : List (Name m) :=
  endpointClasses seams outer ++ internalPool seams outer

private theorem internal_not_named (seams : List (Seam widths)) (outer : List (Port widths)) {a : Name m}
    (inside : a ∈ internalPool seams outer) : a ∉ endpoints seams outer := by
  obtain ⟨r,found,inner⟩ := (internalPool_exact ..).mp inside
  exact internal_not_endpoint seams outer a.1 (supported_piece seams outer found) inner

theorem classPool_distinct (seams : List (Seam widths)) (outer : List (Port widths)) :
    (classPool seams outer).Nodup := by
  apply List.pairwise_append.mpr
  exact ⟨(endpoints_distinct seams outer).filter _,internalPool_distinct seams outer,fun a first b second same => by
    subst b
    exact internal_not_named seams outer second ((endpointClasses_exact ..).mp first).1⟩

theorem classPool_info (seams : List (Seam widths)) (outer : List (Port widths)) {a : Name m}
    (included : a ∈ classPool seams outer) : a.2 < widths a.1 ∧
      (signature seams outer a).before (signature seams outer a) = false := by
  rcases List.mem_append.mp included with e | i
  · obtain ⟨listed,_,residual⟩ := (endpointClasses_exact ..).mp e
    exact ⟨endpoints_bound seams outer listed,residual⟩
  · obtain ⟨r,found,inner⟩ := (internalPool_exact ..).mp i
    have cap := (supported_range seams outer found).2
    exact ⟨by have := inner.2; omega,internal_residual seams outer a.1 found inner⟩

theorem classPool_unique (seams : List (Seam widths)) (outer : List (Port widths)) {a b : Name m}
    (first : a ∈ classPool seams outer) (second : b ∈ classPool seams outer) (twin : Twins seams a b) : a = b := by
  rcases List.mem_append.mp first with aEnd | aInner <;> rcases List.mem_append.mp second with bEnd | bInner
  · obtain ⟨namedA,isRepA,_⟩ := (endpointClasses_exact ..).mp aEnd
    obtain ⟨_,isRepB,_⟩ := (endpointClasses_exact ..).mp bEnd
    exact isRepA.symm.trans ((firstTwin_congr _ namedA twin).trans isRepB)
  · obtain ⟨r,member,inside⟩ := (internalPool_exact ..).mp bInner
    exact internal_singleton seams outer b.1 member inside a twin.symm
  · obtain ⟨r,member,inside⟩ := (internalPool_exact ..).mp aInner
    exact (internal_singleton seams outer a.1 member inside b twin).symm
  · obtain ⟨r,member,inside⟩ := (internalPool_exact ..).mp aInner
    exact (internal_singleton seams outer a.1 member inside b twin).symm

theorem classPool_cover (seams : List (Seam widths)) (outer : List (Port widths)) (a : Name m)
    (within : a.2 < widths a.1) (residual : (signature seams outer a).before (signature seams outer a) = false) :
    ∃ b ∈ classPool seams outer, Twins seams a b := by
  rcases endpoint_or_internal seams outer a.1 within with boundary | ⟨r,member,inside⟩
  · obtain ⟨b,isEnd,twin⟩ := boundary
    obtain ⟨c,representative,rest⟩ := endpointClasses_cover seams outer isEnd (by rwa [← twin.signature_eq outer])
    exact ⟨c,List.mem_append_left _ representative,twin.trans rest⟩
  · exact ⟨a,List.mem_append_right _ ((internalPool_exact ..).mpr ⟨r,member,inside⟩),Twins.refl seams a⟩

/-- One record per endpoint class and per nonempty feasible interior. -/
def weightedPieces (seams : List (Seam widths)) (outer : List (Port widths)) : List (ProbeSignature × Nat) :=
  let read := signatureReader seams outer
  ((cachedEndpointClasses seams outer).map fun a => (read a,1)) ++
    (List.finRange m).flatMap (fun i => ((supported seams outer i).filter fun r => r.lo+1 < r.hi).map
      fun r => (read (i,r.lo),r.hi-r.lo-1))

theorem weightedPieces_length (seams : List (Seam widths)) (outer : List (Port widths)) :
    (weightedPieces seams outer).length ≤ 2*(seams.length+outer.length)+m*(2*(seams.length+outer.length)+1) := by
  simp only [weightedPieces,cachedEndpointClasses_exact,List.length_append,List.length_map,List.length_flatMap]
  apply Nat.add_le_add
  · exact Nat.le_trans (List.length_filter_le ..) (endpoints_length seams outer)
  · let maxRows := 2*(seams.length+outer.length)+1
    let count := fun i : Fin m => ((supported seams outer i).filter fun r => r.lo+1 < r.hi).length
    have bound (i : Fin m) : count i ≤ maxRows := by
      have support := Projection.compile_length (augmented seams outer) (fun _ => 0) widths i
      rw [augmented,List.length_append,List.length_map] at support
      exact Nat.le_trans (List.length_filter_le ..) support
    have sums (lanes : List (Fin m)) : (lanes.map count).sum ≤ lanes.length*maxRows := by
      induction lanes with
      | nil => simp
      | cons i tail ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
        simpa only [Nat.add_comm maxRows] using Nat.add_le_add (bound i) ih
    simpa only [List.length_finRange] using sums (List.finRange m)

def pieceWeight (pieces : List (ProbeSignature × Nat)) (sig : ProbeSignature) : Nat :=
  (pieces.map (fun row => if row.1 == sig then row.2 else 0)).sum

theorem pieceWeight_ge {pieces : List (ProbeSignature × Nat)} {row : ProbeSignature × Nat}
    (present : row ∈ pieces) : row.2 ≤ pieceWeight pieces row.1 := by
  induction pieces with
  | nil => contradiction
  | cons head tail ih =>
    rcases List.mem_cons.mp present with rfl | earlier
    · simp [pieceWeight]
    · exact Nat.le_trans (ih earlier) (Nat.le_add_left _ _)

theorem pieceWeight_positive (pieces : List (ProbeSignature × Nat)) (sig : ProbeSignature) :
    0 < pieceWeight pieces sig ↔ ∃ row ∈ pieces, 0 < row.2 ∧ row.1 = sig := by
  constructor
  · intro positive
    induction pieces with
    | nil => contradiction
    | cons row rest ih =>
      by_cases hit : 0 < row.2 ∧ row.1 = sig
      · exact ⟨row,List.mem_cons_self,hit⟩
      · have zero : (if row.1 == sig then row.2 else 0) = 0 := by
          by_cases same : row.1 = sig
          · simp [same,Nat.eq_zero_of_le_zero (Nat.le_of_not_lt fun weight => hit ⟨weight,same⟩)]
          · simp [beq_iff_eq,same]
        have tail : 0 < pieceWeight rest sig := by
          simpa only [pieceWeight,List.map_cons,List.sum_cons,zero,Nat.zero_add] using positive
        obtain ⟨previous,member,positive,eq⟩ := ih tail
        exact ⟨previous,List.mem_cons_of_mem _ member,positive,eq⟩
  · rintro ⟨row,member,positive,rfl⟩
    exact Nat.lt_of_lt_of_le positive (pieceWeight_ge member)

private theorem length_filter_flatMap (xs : List α) (f : α → List β) (p : β → Bool) :
    ((xs.flatMap f).filter p).length = (xs.map (fun a => ((f a).filter p).length)).sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [ih]

private theorem sum_append (xs ys : List Nat) : (xs++ys).sum = xs.sum+ys.sum := by
  induction xs <;> simp_all [Nat.add_assoc]

private theorem map_weight_length {α : Type} (items : List α) (p : α → Bool) :
    (items.map (fun a => if p a then 1 else 0)).sum = (items.filter p).length := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    cases hit : p a <;> simp [hit,ih,Nat.add_comm]

private theorem weightedPieces_count (seams : List (Seam widths)) (outer : List (Port widths)) (sig : ProbeSignature) :
    pieceWeight (weightedPieces seams outer) sig = ((classPool seams outer).filter
      (fun a => signature seams outer a == sig)).length := by
  let target := fun a : Name m => signature seams outer a == sig
  unfold pieceWeight
  simp only [weightedPieces,signatureReader_exact,cachedEndpointClasses_exact,classPool,List.map_append,sum_append,
    List.filter_append,List.length_append,List.map_map]
  congr 1
  · exact map_weight_length _ target
  · unfold internalPool
    rw [length_filter_flatMap]
    rw [show ∀ (xs : List (Fin m)) (f : Fin m → List (ProbeSignature × Nat)),
        List.map (fun row => if row.1 == sig then row.2 else 0) (xs.flatMap f) =
          xs.flatMap (fun a => (f a).map fun row => if row.1 == sig then row.2 else 0) from by
      intro xs f
      induction xs with
      | nil => rfl
      | cons a tail ih => simp only [List.flatMap_cons,List.map_append,ih]]
    have total (xs : List (Fin m)) (f : Fin m → List Nat) :
        (xs.flatMap f).sum = (xs.map (fun a => (f a).sum)).sum := by
      induction xs with
      | nil => rfl
      | cons a tail ih => simp [sum_append,ih]
    rw [total]
    congr 1
    apply List.map_congr_left
    intro lane _
    rw [length_filter_flatMap]
    let live : Range → Bool := fun r => decide (r.lo+1 < r.hi)
    have exactRange (r : Range) (used : r ∈ supported seams outer lane) :
        ((internalNames lane r).filter target).length =
          if live r then (if signature seams outer (lane,r.lo) == sig then r.hi-r.lo-1 else 0) else 0 := by
      by_cases longer : r.lo+1 < r.hi
      · have uniform : (internalNames lane r).filter target =
            (internalNames lane r).filter (fun _ => signature seams outer (lane,r.lo) == sig) := by
          apply List.filter_congr
          intro name ofRange
          obtain ⟨laneEq,within⟩ := (internalNames_exact ..).mp ofRange
          obtain ⟨i,x⟩ := name
          change i = lane at laneEq
          subst i
          unfold target
          rw [internal_signature seams outer lane (supported_piece seams outer used) within ⟨Nat.le_refl _,longer⟩]
        rw [uniform]
        cases test : signature seams outer (lane,r.lo) == sig
        · simp [live,longer,test]
        · rw [show ((internalNames lane r).filter (fun _ => true)) =
            internalNames lane r from List.filter_eq_self.mpr (fun _ _ => rfl)]
          simp [live,longer,test,internalNames]
      · have none : r.hi-r.lo-1 = 0 := by omega
        simp [live,longer,internalNames,none]
    let ranges := supported seams outer lane
    rw [List.map_map]
    change (((ranges.filter live).map fun r =>
      if signature seams outer (lane,r.lo) == sig then r.hi-r.lo-1 else 0).sum) =
        (ranges.map (fun a => ((internalNames lane a).filter target).length)).sum
    have filtered (all : List Range) (score : Range → Nat) :
        ((all.filter live).map score).sum = (all.map fun r => if live r then score r else 0).sum := by
      induction all with
      | nil => rfl
      | cons r rest ih => cases hit : live r <;> simp [hit,ih]
    rw [List.map_congr_left exactRange,filtered]


/-- Every positive signature is realized by a class that remains after the first batch. -/
theorem positiveWeight_realized (seams : List (Seam widths)) (outer : List (Port widths)) {sig : ProbeSignature}
    (positive : 0 < pieceWeight (weightedPieces seams outer) sig) :
    ∃ a : Name m, a.2 < widths a.1 ∧ signature seams outer a = sig ∧ sig.before sig = false := by
  rw [weightedPieces_count] at positive
  obtain ⟨a,member⟩ := List.exists_mem_of_length_pos positive
  obtain ⟨inPool,matchSig⟩ := List.mem_filter.mp member
  obtain ⟨within,residual⟩ := classPool_info seams outer inPool
  have same := beq_iff_eq.mp matchSig
  exact ⟨a,within,same,same ▸ residual⟩

theorem signature_before_exact (seams : List (Seam widths)) (outer : List (Port widths)) (a b : Name m) :
    (signature seams outer a).before (signature seams outer b) = true ↔
      ∃ p ∈ outer, reaches seams a (portName p) = true ∧ reaches seams (portName p) b = true := by
  induction outer with
  | nil => simp [signature_eq_map,ProbeSignature.before]
  | cons p rest ih =>
    rw [signature_eq_map seams (p::rest) a,signature_eq_map seams (p::rest) b]
    rw [signature_eq_map seams rest a,signature_eq_map seams rest b] at ih
    simp only [ProbeSignature.before,List.map_cons,List.zip_cons_cons,List.any_cons,Bool.or_eq_true,
      Bool.and_eq_true] at ih ⊢
    rw [ih]
    constructor
    · rintro (⟨ap,pb⟩ | ⟨q,used,aq,qb⟩)
      · exact ⟨p,List.mem_cons_self,ap,pb⟩
      · exact ⟨q,List.mem_cons_of_mem _ used,aq,qb⟩
    · rintro ⟨q,used,aq,qb⟩
      rcases List.mem_cons.mp used with rfl | inner
      · exact .inl ⟨aq,qb⟩
      · exact .inr ⟨q,inner,aq,qb⟩

/-- The positive signature support is a strict order, proved using endpoint semantics. -/
theorem weightedOrder (seams : List (Seam widths)) (outer : List (Port widths)) :
    (∀ a, 0 < pieceWeight (weightedPieces seams outer) a → a.before a = false) ∧
    ∀ a b c, 0 < pieceWeight (weightedPieces seams outer) a →
      0 < pieceWeight (weightedPieces seams outer) b → 0 < pieceWeight (weightedPieces seams outer) c →
      a.before b = true → b.before c = true → a.before c = true := by
  refine ⟨fun _ pos => (positiveWeight_realized seams outer pos).choose_spec.2.2,?_⟩
  intro a b c posA posB posC ab bc
  obtain ⟨i,_,rfl,_⟩ := positiveWeight_realized seams outer posA
  obtain ⟨j,_,rfl,_⟩ := positiveWeight_realized seams outer posB
  obtain ⟨k,_,rfl,_⟩ := positiveWeight_realized seams outer posC
  obtain ⟨p,listed,ip,pj⟩ := (signature_before_exact ..).mp ab
  obtain ⟨q,_,jq,qk⟩ := (signature_before_exact ..).mp bc
  refine (signature_before_exact ..).mpr ⟨p,listed,ip,(reaches_exact ..).mpr ?_⟩
  intro t legal hit
  exact (reaches_exact ..).mp qk t legal ((reaches_exact ..).mp jq t legal ((reaches_exact ..).mp pj t legal hit))

/-- The full port layout is used as a specification for the endpoint algorithm. -/
def denseRoot (seams : List (Seam widths)) (layout : Layout widths) : Summary layout.size :=
  MarkerInterface.compile seams [] layout.name

theorem denseRoot_closed (seams : List (Seam widths)) (layout : Layout widths) : (denseRoot seams layout).Closed := by
  unfold denseRoot MarkerInterface.compile summarizeLocal
  exact summarize_closed _ _

theorem denseRoot_exact (seams : List (Seam widths)) (layout : Layout widths) (v : Fin layout.size → Bool) :
    (denseRoot seams layout).Accepts v ↔ ∃ t, Legal seams t ∧ (fun i => MarkerInterface.bit t (layout.name i)) = v := by
  rw [denseRoot,MarkerInterface.compile_exact]
  exact ⟨fun ⟨t,legal,_,atPorts⟩ => ⟨t,legal,funext atPorts⟩,
    fun ⟨t,legal,atPorts⟩ => ⟨t,legal,by simp,congrFun atPorts⟩⟩

def evolvedMarkers (layout : Layout widths) (rule : Rule) (time : Nat) (t : Thresholds widths)
    (i : Fin layout.size) : Bool :=
  let port := layout.port i
  evolve rule time ((IndependentGliderQueries.grid widths t).decode 0)
    (Glider.marker time port.1.val port.2.val)

theorem evolvedMarkers_exact (layout : Layout widths) (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (time : Nat) (t : Thresholds widths) : evolvedMarkers layout rule time t = layout.values t := by
  funext i
  unfold evolvedMarkers
  rw [← IndependentGliderQueries.read_exact rule supported]
  exact IndependentGliderQueries.marker_read widths t time (layout.port i).1 (layout.port i).2

theorem denseRoot_evolution (seams : List (Seam widths)) (layout : Layout widths) (rule : Rule)
    (supported : rule = life ∨ rule = highLife) (t : Thresholds widths) (time : Nat) :
    (denseRoot seams layout).Accepts (fun i =>
      let p := layout.port i
      evolve rule time ((IndependentGliderQueries.grid widths t).decode 0) (Glider.marker time p.1.val p.2.val)) ↔
        Legal seams t := by
  change (denseRoot seams layout).Accepts (evolvedMarkers layout rule time t) ↔ _
  rw [evolvedMarkers_exact layout rule supported,denseRoot_exact]
  exact ⟨fun ⟨u,fits,equal⟩ => layout.values_injective equal ▸ fits, fun fits => ⟨t,fits,rfl⟩⟩

private theorem denseRoot_seed (seams : List (Seam widths)) (layout : Layout widths) :
    (denseRoot seams layout).Accepts (fun i => MarkerInterface.bit (zeros widths) (layout.name i)) :=
  (denseRoot_exact ..).mpr ⟨zeros widths,zeros_legal seams,rfl⟩

private theorem denseRoot_free (seams : List (Seam widths)) (layout : Layout widths) (i : Fin layout.size) :
    (denseRoot seams layout).Free i := by
  have low := denseRoot_seed seams layout
  have high := (denseRoot_exact seams layout (fun i => MarkerInterface.bit (tops widths) (layout.name i))).mpr
    ⟨tops widths,tops_legal seams,rfl⟩
  refine ⟨Bool.eq_false_iff.mpr (fun on => ?_),Bool.eq_false_iff.mpr (fun off => ?_)⟩
  · have hit := high.2.1 i on
    have inside := (layout.port i).2.isLt
    exact Nat.not_le_of_lt inside (of_decide_eq_true hit)
  · have hit := low.2.2.1 i off
    exact Nat.not_lt_zero _ (Nat.lt_of_not_ge (of_decide_eq_false hit))

theorem denseRoot_reaches (seams : List (Seam widths)) (layout : Layout widths) (i j : Fin layout.size) :
    (denseRoot seams layout).reaches i j = reaches seams (layout.name i) (layout.name j) := by
  apply Bool.eq_iff_iff.mpr
  have arrow := Summary.entailsArrow_exact (denseRoot_closed seams layout) (denseRoot_seed seams layout) i j
  simp only [Summary.entailsArrow,(denseRoot_free seams layout i).2,(denseRoot_free seams layout j).1,Bool.false_or] at arrow
  rw [arrow,reaches_exact]
  constructor
  · intro all t legal on
    exact all _ ((denseRoot_exact ..).mpr ⟨t,legal,rfl⟩) on
  · intro all v legal on
    obtain ⟨t,fits,rfl⟩ := (denseRoot_exact ..).mp legal
    exact all t fits on

theorem denseRoot_signature (seams : List (Seam widths)) (layout : Layout widths)
    (outer : List (Fin layout.size)) (i : Fin layout.size) :
    (denseRoot seams layout).probeSignature outer i = signature seams (outer.map layout.port) (layout.name i) := by
  rw [signature_eq_map,List.map_map]
  apply List.map_congr_left
  intro j _
  simp [denseRoot_reaches,portName,Layout.name]

theorem denseRoot_twin (seams : List (Seam widths)) (layout : Layout widths) (i j : Fin layout.size) :
    (denseRoot seams layout).Twin i j ↔ Twins seams (layout.name i) (layout.name j) := by
  simp [Twins,Summary.Twin,denseRoot_reaches]

theorem layout_covers_name (layout : Layout widths) {a : Name m} (valid : a.2 < widths a.1) :
    ∃ i, layout.name i = a := by
  obtain ⟨i,x⟩ := a
  obtain ⟨j,equal⟩ := layout.covers ⟨i,⟨x,valid⟩⟩
  exact ⟨j,congrArg portName equal⟩

private theorem denseRoot_candidate (seams : List (Seam widths)) (layout : Layout widths)
    (outer : List (Fin layout.size)) (i : Fin layout.size) :
    i ∈ (denseRoot seams layout).residualCandidates outer ↔
      (denseRoot seams layout).representative i = i ∧
        (signature seams (outer.map layout.port) (layout.name i)).before
          (signature seams (outer.map layout.port) (layout.name i)) = false := by
  rw [Summary.mem_residualCandidates,Summary.mem_freeRepresentatives,← (denseRoot seams layout).probeSignature_before outer i i]
  simp only [denseRoot_signature,denseRoot_free,and_true,true_and]

private theorem length_of_bijection {α β : Type} [DecidableEq β] (xs : List α) (ys : List β)
    (dx : xs.Nodup) (dy : ys.Nodup) (f : {a // a ∈ xs} → β)
    (into : ∀ a, f a ∈ ys) (surj : ∀ b ∈ ys, ∃ a, f a = b) (inj : ∀ a b, f a = f b → a = b) :
    xs.length = ys.length := by
  have attached : xs.attach.Nodup := by
    have mapped : (xs.attach.map (fun a => a.val)).Nodup := by simpa using dx
    exact (List.pairwise_map.mp mapped).imp (fun unequal eq => unequal (congrArg Subtype.val eq))
  have distinct : (xs.attach.map f).Nodup :=
    List.pairwise_map.mpr (attached.imp (fun {a b} diff same => diff (inj a b same)))
  have same (b : β) : b ∈ xs.attach.map f ↔ b ∈ ys := by
    constructor
    · rintro found
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp found
      exact into a
    · intro listed
      obtain ⟨a,equal⟩ := surj b listed
      exact List.mem_map.mpr ⟨a,List.mem_attach ..,equal⟩
  have eql := Nat.le_antisymm
    (nodup_length_of_subset _ _ distinct (fun b => (same b).mp))
    (nodup_length_of_subset _ _ dy (fun b => (same b).mpr))
  simpa only [List.length_map,List.length_attach] using eql

/-- The endpoint sums count precisely the same classes as the full marker compiler. -/
theorem weightedPieces_exact (seams : List (Seam widths)) (layout : Layout widths)
    (outer : List (Fin layout.size)) (sig : ProbeSignature) :
    pieceWeight (weightedPieces seams (outer.map layout.port)) sig =
      (denseRoot seams layout).signatureWeight outer sig := by
  let root := denseRoot seams layout
  let named := outer.map layout.port
  let small := (classPool seams named).filter (fun a => signature seams named a == sig)
  let full := root.signaturePorts outer sig
  rw [weightedPieces_count]
  change small.length = full.length
  have toFull (a : Name m) (used : a ∈ small) : ∃ i ∈ full, Twins seams a (layout.name i) := by
    obtain ⟨inPool,sigMatch⟩ := List.mem_filter.mp used
    obtain ⟨bounds,residual⟩ := classPool_info seams named inPool
    obtain ⟨i,same⟩ := layout_covers_name layout bounds
    let j := root.representative i
    have twin : Twins seams a (layout.name j) := by
      rw [← same]
      exact (denseRoot_twin ..).mp (root.representative_twin (denseRoot_closed seams layout) i)
    have sigJ := twin.signature_eq named
    have canonical := root.representative_fixed (denseRoot_closed seams layout) i
    refine ⟨j,(root.mem_signaturePorts outer sig j).mpr ⟨?_,?_⟩,twin⟩
    · exact (denseRoot_candidate seams layout outer j).mpr ⟨canonical,by rwa [← sigJ]⟩
    · rw [denseRoot_signature,← sigJ]
      exact beq_iff_eq.mp sigMatch
  have toSmall (i : Fin layout.size) (used : i ∈ full) : ∃ a ∈ small, Twins seams (layout.name i) a := by
    obtain ⟨candidate,sigMatch⟩ := (root.mem_signaturePorts outer sig i).mp used
    have resid := ((denseRoot_candidate seams layout outer i).mp candidate).2
    obtain ⟨a,seen,twin⟩ := classPool_cover seams named (layout.name i) (layout.port i).2.isLt resid
    refine ⟨a,List.mem_filter.mpr ⟨seen,beq_iff_eq.mpr ?_⟩,twin⟩
    rw [← twin.signature_eq named]
    exact (denseRoot_signature seams layout outer i).symm.trans sigMatch
  classical
  let choose (a : {name // name ∈ small}) : Fin layout.size := Classical.choose (toFull a.val a.property)
  have choice (a : {name // name ∈ small}) : choose a ∈ full ∧ Twins seams a.val (layout.name (choose a)) :=
    Classical.choose_spec (toFull a.val a.property)
  have injective (a b : {name // name ∈ small}) (same : choose a = choose b) : a = b := by
    have twinB := (choice b).2
    rw [← same] at twinB
    apply Subtype.ext
    exact classPool_unique seams named (List.mem_filter.mp a.property).1 (List.mem_filter.mp b.property).1
      ((choice a).2.trans twinB.symm)
  apply length_of_bijection small full ((classPool_distinct seams named).filter _)
    (((finRange_distinct layout.size).filter _).filter _ |>.filter _) choose (fun a => (choice a).1) _ injective
  intro i used
  obtain ⟨a,part,twin⟩ := toSmall i used
  let item : {name // name ∈ small} := ⟨a,part⟩
  have twin2 := (denseRoot_twin ..).mpr (twin.trans (choice item).2)
  have same := (root.representative_eq (denseRoot_closed seams layout) i (choose item)).mpr twin2
  have before := ((denseRoot_candidate seams layout outer i).mp ((root.mem_signaturePorts ..).mp used).1).1
  have after := ((denseRoot_candidate seams layout outer (choose item)).mp
    ((root.mem_signaturePorts ..).mp (choice item).1).1).1
  exact ⟨item,after.symm.trans (same.symm.trans before)⟩

/-- Budget equivalence stated on the compressed list, including its support condition. -/
theorem secondBatch_exact (seams : List (Seam widths)) (layout : Layout widths)
    (outer : List (Fin layout.size)) (budget : Nat) :
    (denseRoot seams layout).HasSecondBatchBudget outer budget ↔
      let weights := weightedPieces seams (outer.map layout.port)
      ∀ picked : List ProbeSignature, picked.Nodup → (∀ sig ∈ picked, 0 < pieceWeight weights sig) →
        (∀ a ∈ picked, ∀ b ∈ picked, a.before b = false) →
        (picked.map (pieceWeight weights)).sum ≤ budget := by
  rw [Summary.weightedSecondBatch_exact _ (denseRoot_closed ..) (denseRoot_seed ..)]
  dsimp only
  have count : pieceWeight (weightedPieces seams (outer.map layout.port)) =
      (denseRoot seams layout).signatureWeight outer := funext (weightedPieces_exact seams layout outer)
  simp only [count,Summary.SignatureAntichain,Summary.signatureWeight,and_imp,gt_iff_lt]

end CVLab.ThresholdSeamClosure.EndpointSignatures

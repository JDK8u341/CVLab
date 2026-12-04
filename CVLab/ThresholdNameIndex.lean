import CVLab.OrderedCutKeys

namespace CVLab.ThresholdCuts

open Std

variable {m : Nat}

abbrev CutName (m : Nat) := Fin m × Nat

/-- An interior coordinate and its two consecutive distinct retained cutoffs on the same lane. -/
structure NameGap (known : List (CutName m)) where
  lane : Fin m
  middle : Nat
  lower : Nat
  upper : Nat
  lower_mem : (lane,lower) ∈ known
  upper_mem : (lane,upper) ∈ known
  lower_lt : lower < middle
  upper_gt : middle < upper
  noInterior : ∀ p, (lane,p) ∈ known → p ≤ lower ∨ upper ≤ p

theorem NameGap.fresh {known : List (CutName m)} (gap : NameGap known) : (gap.lane,gap.middle) ∉ known := by
  intro used
  have outside := gap.noInterior gap.middle used
  have lo := gap.lower_lt
  have hi := gap.upper_gt
  omega

/-- Two certified brackets for one lane and coordinate have the same endpoints. -/
theorem NameGap.bounds_unique {known : List (CutName m)} (a b : NameGap known)
    (lane : a.lane = b.lane) (point : a.middle = b.middle) :
    a.lower = b.lower ∧ a.upper = b.upper := by
  have bl : (a.lane,b.lower) ∈ known := lane.symm ▸ b.lower_mem
  have bu : (a.lane,b.upper) ∈ known := lane.symm ▸ b.upper_mem
  have al : (b.lane,a.lower) ∈ known := lane ▸ a.lower_mem
  have au : (b.lane,a.upper) ∈ known := lane ▸ a.upper_mem
  have loA := a.lower_lt
  have hiA := a.upper_gt
  have loB := b.lower_lt
  have hiB := b.upper_gt
  have older := a.noInterior _ bl
  have newer := a.noInterior _ bu
  have left := b.noInterior _ al
  have right := b.noInterior _ au
  omega

/-- Validate a proposed bracket against the complete current name table. -/
def NameGap.check (known : List (CutName m)) (lane : Fin m) (middle lower upper : Nat) :
    Option (NameGap known) := by
  let distinct := known.all fun p => p.1 != lane || p.2 ≤ lower || upper ≤ p.2
  if lo : lower < middle then
    if hi : middle < upper then
      if left : known.contains (lane,lower) = true then
        if right : known.contains (lane,upper) = true then
          if checked : distinct = true then
            have contains := List.all_eq_true.mp checked
            exact some ⟨lane,middle,lower,upper,by simpa using left,by simpa using right,lo,hi,
              fun p present => by simpa using contains (lane,p) present⟩
          else exact none
        else exact none
      else exact none
    else exact none
  else exact none

theorem NameGap.check_isSome (known : List (CutName m)) (lane : Fin m) (middle lower upper : Nat) :
    (NameGap.check known lane middle lower upper).isSome = true ↔
      lower < middle ∧ middle < upper ∧ (lane,lower) ∈ known ∧ (lane,upper) ∈ known ∧
        (∀ p, (lane,p) ∈ known → p ≤ lower ∨ upper ≤ p) := by
  have distinct : (known.all fun p => p.1 != lane || p.2 ≤ lower || upper ≤ p.2) = true ↔
      (∀ p, (lane,p) ∈ known → p ≤ lower ∨ upper ≤ p) := by
    rw [List.all_eq_true]
    constructor
    · intro h p used
      simpa using h (lane,p) used
    · rintro h ⟨i,p⟩ used
      by_cases same : i = lane
      · subst i
        simpa using h p used
      · simp [same]
  by_cases lo : lower < middle <;> by_cases hi : middle < upper <;>
    by_cases left : (lane,lower) ∈ known <;> by_cases right : (lane,upper) ∈ known <;>
    simp [NameGap.check,lo,hi,left,right,distinct]

/-- Per-lane ordered coordinates, with the corresponding stable residual addresses. -/
structure NameIndex (keys : List (CutName m)) (addr : CutName m → Nat) where
  lanes : TreeMap Nat (TreeMap Nat Nat)
  present : ∀ (i : Fin m) p, p ∈ lanes.getD i.val ∅ ↔ (i,p) ∈ keys
  exactAddress : ∀ (i : Fin m) p, (i,p) ∈ keys → (lanes.getD i.val ∅)[p]? = some (addr (i,p))

variable {keys : List (CutName m)} {addr : CutName m → Nat}

def NameIndex.read (index : NameIndex keys addr) (p : CutName m) : Nat :=
  (index.lanes.getD p.1.val ∅).getD p.2 0

/-- Check a named coordinate using just its ordered lane map. -/
def NameIndex.contains (index : NameIndex keys addr) (p : CutName m) : Bool :=
  (index.lanes.getD p.1.val ∅).contains p.2

@[simp] theorem NameIndex.contains_exact (index : NameIndex keys addr) (p : CutName m) :
    index.contains p = true ↔ p ∈ keys := index.present p.1 p.2

theorem NameIndex.read_eq (index : NameIndex keys addr) (p : CutName m) (used : p ∈ keys) : index.read p = addr p := by
  rw [read,TreeMap.getD_eq_getD_getElem?,index.exactAddress p.1 p.2 used]
  rfl

/-- Locate the last false cut on this lane by testing the residual address held at each visited node. -/
def NameIndex.lastFalse (index : NameIndex keys addr) (side : Nat → Bool) (i : Fin m) : Nat :=
  (OrderedCutKeys.lastPassing (index.lanes.getD i.val ∅) (fun address => !side address)).getD 0

/-- A named threshold matching all cut bits is recovered exactly by the tree traversal. -/
theorem NameIndex.lastFalse_eq (index : NameIndex keys addr) (side : Nat → Bool) (i : Fin m) (t : Nat)
    (retained : (i,t) ∈ keys) (agrees : ∀ p, (i,p) ∈ keys → (side (addr (i,p)) = true ↔ t < p)) :
    index.lastFalse side i = t := by
  let track := index.lanes.getD i.val ∅
  let passes := fun address => !side address
  have exactEntry (p v) (hit : track[p]? = some v) : passes v = decide (p ≤ t) := by
    have used : p ∈ track := by
      rw [TreeMap.mem_iff_isSome_getElem?,hit]
      rfl
    have named := (index.present i p).mp used
    have same := Option.some.inj (hit.symm.trans (index.exactAddress i p named))
    have bit := agrees p named
    dsimp only [passes]
    rw [same]
    by_cases le : p ≤ t
    · have off := Bool.eq_false_iff.mpr (fun on => (Nat.not_lt_of_ge le) (bit.mp on))
      simp [off,le]
    · have on := bit.mpr (Nat.lt_of_not_ge le)
      simp [on,le]
  have best := OrderedCutKeys.lastPassing_exact track passes t exactEntry
  have used : t ∈ track := (index.present i t).mpr retained
  unfold lastFalse
  change (OrderedCutKeys.lastPassing track passes).getD 0 = t
  cases found : OrderedCutKeys.lastPassing track passes with
  | none =>
    rw [found] at best
    exact False.elim (best t ⟨used,Nat.le_refl _⟩)
  | some p =>
    rw [found] at best
    exact Nat.le_antisymm best.1.2 (best.2 t ⟨used,Nat.le_refl _⟩)

private def store (lanes : TreeMap Nat (TreeMap Nat Nat)) (lane position value : Nat) :
    TreeMap Nat (TreeMap Nat Nat) :=
  lanes.insert lane ((lanes.getD lane ∅).insert position value)

private theorem store_lane (lanes : TreeMap Nat (TreeMap Nat Nat)) (lane position value query : Nat) :
    (store lanes lane position value).getD query ∅ =
      if lane = query then (lanes.getD query ∅).insert position value else lanes.getD query ∅ := by
  by_cases same : lane = query
  · subst lane
    simp [store]
  · simp [store,TreeMap.getD_insert,compare_eq_iff_eq,same]

/-- Store one new name or refresh a duplicate with the same address. -/
def NameIndex.insert (index : NameIndex keys addr) (p : CutName m) (next : CutName m → Nat)
    (retained : ∀ q ∈ keys, q ≠ p → next q = addr q) : NameIndex (p::keys) next := by
  refine ⟨store index.lanes p.1.val p.2 (next p),?_,?_⟩
  · intro i q
    obtain ⟨j,p⟩ := p
    rw [store_lane]
    by_cases same : j = i
    · subst j
      have lane : i.val = i.val := rfl
      rw [if_pos lane,TreeMap.mem_insert,index.present]
      simp [compare_eq_iff_eq,Prod.mk.injEq]
      exact or_congr eq_comm Iff.rfl
    · rw [if_neg (fun eq => same (Fin.ext eq)),index.present]
      simp [Ne.symm same]
  · intro i q used
    rw [store_lane]
    by_cases same : p.1 = i
    · simp only [if_pos (congrArg Fin.val same),TreeMap.getElem?_insert,compare_eq_iff_eq]
      by_cases equal : p.2 = q
      · have eq : p = (i,q) := Prod.ext same equal
        simp [equal,eq]
      · rw [if_neg equal]
        have ne : (i,q) ≠ p := fun h => equal (congrArg Prod.snd h).symm
        rw [retained _ ((List.mem_cons.mp used).resolve_left ne) ne]
        exact index.exactAddress i q ((List.mem_cons.mp used).resolve_left ne)
    · rw [if_neg (fun eq => same (Fin.ext eq))]
      have ne : (i,q) ≠ p := fun eq => same (congrArg Prod.fst eq).symm
      rw [retained _ ((List.mem_cons.mp used).resolve_left ne) ne]
      exact index.exactAddress i q ((List.mem_cons.mp used).resolve_left ne)

/-- Build once from the name list. Each duplicate is assigned the same existing address. -/
def NameIndex.build (addr : CutName m → Nat) : (keys : List (CutName m)) → NameIndex keys addr
  | [] => ⟨∅,by simp,by simp⟩
  | p::rest => (build addr rest).insert p addr (fun _ _ _ => rfl)

private abbrev LaneTables := TreeMap Nat (TreeMap Nat Nat)

private def locate (lanes : LaneTables) (p : CutName m) : Option Nat :=
  (lanes.getD p.1.val ∅)[p.2]?

private def remember (lanes : LaneTables) (p : CutName m) (address : Nat) : LaneTables :=
  if (locate lanes p).isSome then lanes else store lanes p.1.val p.2 address

private theorem locate_store (lanes : LaneTables) (p q : CutName m) (address : Nat) :
    locate (store lanes p.1.val p.2 address) q = if p = q then some address else locate lanes q := by
  by_cases lane : p.1 = q.1
  · have same : p.1.val = q.1.val := congrArg Fin.val lane
    simp only [locate,store_lane,same,if_true,TreeMap.getElem?_insert,compare_eq_iff_eq]
    by_cases sameCut : p.2 = q.2
    · simp [sameCut,Prod.ext lane sameCut]
    · have different : p ≠ q := fun h => sameCut (congrArg Prod.snd h)
      simp [sameCut,different]
  · have diff : p.1.val ≠ q.1.val := fun h => lane (Fin.ext h)
    have different : p ≠ q := fun h => lane (congrArg Prod.fst h)
    simp [locate,store_lane,diff,different]

private theorem locate_remember (lanes : LaneTables) (p q : CutName m) (address : Nat) :
    locate (remember lanes p address) q =
      if p = q then (locate lanes q).or (some address) else locate lanes q := by
  unfold remember
  by_cases same : p = q
  · subst q
    cases old : locate lanes p <;> simp [old,locate_store]
  · split <;> simp [same,locate_store]

private def numberFrom (push : α → CutName m → α) :
    List (CutName m) → Nat → LaneTables → α → LaneTables × α
  | [],_,lanes,pending => (lanes,pending)
  | p::rest,next,lanes,pending => numberFrom push rest (next+1) (remember lanes p next) (push pending p)

private theorem locate_numberFrom (push : α → CutName m → α) (keys : List (CutName m)) (start : Nat)
    (lanes : LaneTables) (pending : α) (p : CutName m) :
    locate (numberFrom push keys start lanes pending).1 p =
      (locate lanes p).or (if p ∈ keys then some (keys.idxOf p+start) else none) := by
  induction keys generalizing start lanes pending with
  | nil => simp [numberFrom]
  | cons q rest ih =>
    rw [numberFrom,ih,locate_remember]
    by_cases same : q = p
    · subst q
      cases old : locate lanes p <;> simp [old]
    · simp [same,Ne.symm same,List.idxOf_cons,cond_eq_if,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem numberFrom_fold (push : α → CutName m → α) (keys : List (CutName m))
    (start : Nat) (lanes : LaneTables) (pending : α) :
    (numberFrom push keys start lanes pending).2 = keys.foldl push pending := by
  induction keys generalizing start lanes pending with
  | nil => rfl
  | cons p rest ih => exact ih (start+1) (remember lanes p start) (push pending p)

private theorem numberFrom_tables (push : α → CutName m → α) (keys : List (CutName m))
    (start : Nat) (lanes : LaneTables) (pending : α) :
    (numberFrom push keys start lanes pending).1 = (numberFrom (α := Unit) (fun _ _ => ()) keys start lanes ()).1 := by
  induction keys generalizing start lanes pending with
  | nil => rfl
  | cons p rest ih => exact ih (start+1) (remember lanes p start) (push pending p)

@[inline] private def numberedScan (keys : List (CutName m)) (start : Nat) (push : α → CutName m → α) (init : α) :
    NameIndex keys (fun p => keys.idxOf p+start) × {out : α // out = keys.foldl push init} := by
  let result := numberFrom push keys start ∅ init
  have read (p : CutName m) : locate result.1 p = if p ∈ keys then some (keys.idxOf p+start) else none := by
    simpa [result,locate] using locate_numberFrom push keys start ∅ init p
  refine ⟨⟨result.1,?_,?_⟩,⟨result.2,numberFrom_fold push keys start ∅ init⟩⟩
  · intro i p
    rw [TreeMap.mem_iff_isSome_getElem?]
    change (locate result.1 (i,p)).isSome = true ↔ (i,p) ∈ keys
    by_cases used : (i,p) ∈ keys <;> simp [read,used]
  · intro i p used
    change locate result.1 (i,p) = _
    simp [read,used]

/-- Read names once, assigning the original list position plus the starting offset.
Repeated names keep their first address without shifting later names. -/
def NameIndex.numbered (keys : List (CutName m)) (start : Nat) :
    NameIndex keys (fun p => keys.idxOf p+start) := (numberedScan keys start (fun (_ : Unit) _ => ()) ()).1

private abbrev LaneLists (m : Nat) := Vector (List Nat) m

private def consOccurrence (rows : LaneLists m) (p : CutName m) : LaneLists m :=
  rows.set p.1.val (p.2 :: rows.get p.1) p.1.isLt

private theorem consOccurrence_get (rows : LaneLists m) (p : CutName m) (i : Fin m) :
    (consOccurrence rows p).get i = if p.1 = i then p.2 :: rows.get i else rows.get i := by
  by_cases same : p.1 = i
  · simp [consOccurrence,same,Vector.get]
  · rw [if_neg same]
    exact Vector.getElem_set_ne p.1.isLt i.isLt (fun h => same (Fin.ext h))

private theorem foldOccurrences_get (keys : List (CutName m)) (rows : LaneLists m) (i : Fin m) :
    (keys.foldl consOccurrence rows).get i =
      ((keys.filter fun p => p.1 == i).map Prod.snd).reverse ++ rows.get i := by
  induction keys generalizing rows with
  | nil => simp
  | cons p rest ih =>
    by_cases same : p.1 = i <;> simp [ih,consOccurrence_get,same,List.filter_cons]

/-- Occurrences are grouped by lane while retaining duplicates and their original order. -/
structure LaneOccurrences (keys : List (CutName m)) where
  private reversed : LaneLists m
  private agrees : ∀ i, reversed.get i = ((keys.filter fun p => p.1 == i).map Prod.snd).reverse

def LaneOccurrences.read (occurrences : LaneOccurrences keys) (i : Fin m) : List Nat :=
  (occurrences.reversed.get i).reverse

theorem LaneOccurrences.read_exact (occurrences : LaneOccurrences keys) (i : Fin m) :
    occurrences.read i = (keys.filter fun p => p.1 == i).map Prod.snd := by
  rw [read,occurrences.agrees,List.reverse_reverse]

/-- Number distinct cut names and group every occurrence during the same scan. -/
def NameIndex.numberedWithLanes (keys : List (CutName m)) (start : Nat) :
    NameIndex keys (fun p => keys.idxOf p+start) × LaneOccurrences keys := by
  let initial : LaneLists m := Vector.replicate m []
  let result := numberedScan keys start consOccurrence initial
  refine ⟨result.1,⟨result.2.val,fun i => ?_⟩⟩
  rw [result.2.property,foldOccurrences_get]
  have empty : initial.get i = [] := Vector.getElem_replicate i.isLt
  rw [empty,List.append_nil]

theorem NameIndex.numberedWithLanes_index (keys : List (CutName m)) (start : Nat) :
    (NameIndex.numberedWithLanes keys start).1 = NameIndex.numbered keys start := by
  have same (a b : NameIndex keys (fun p => keys.idxOf p+start)) (h : a.lanes = b.lanes) : a = b := by
    cases a
    cases b
    cases h
    rfl
  apply same
  exact numberFrom_tables consOccurrence keys start ∅ (Vector.replicate m [])

/-- Share the trees across an unchanged name set and address function. -/
@[inline] def NameIndex.rebase (index : NameIndex keys addr) {other : List (CutName m)} {read : CutName m → Nat}
    (names : keys = other) (agrees : ∀ p ∈ other, read p = addr p) : NameIndex other read :=
  ⟨index.lanes,fun i p => names ▸ index.present i p,
    fun i p used => by rw [agrees _ used]; exact index.exactAddress i p (names.symm ▸ used)⟩

/-- Find both neighbors on the same lane. Existing cutoffs cannot be inserted again. -/
def NameIndex.findGap (index : NameIndex keys addr) (lane : Fin m) (c : Nat) :
    Option {gap : NameGap keys // gap.lane = lane ∧ gap.middle = c} := by
  let track := index.lanes.getD lane.val ∅
  if here : c ∈ track then exact none
  else
    match left : track.getKeyLT? c, right : track.getKeyGT? c with
    | some a, some b =>
      have lo := OrderedCutKeys.predecessor track c
      have hi := OrderedCutKeys.successor track c
      rw [left] at lo
      rw [right] at hi
      have earlier : a ∈ track ∧ a < c := lo.1
      have later : b ∈ track ∧ c < b := hi.1
      exact some ⟨⟨lane,c,a,b,(index.present _ _).mp earlier.1,(index.present _ _).mp later.1,
        earlier.2,later.2,fun p used => by
          have present : p ∈ track := (index.present lane p).mpr used
          by_cases low : p < c
          · exact .inl (lo.2 p ⟨present,low⟩)
          · have high : c < p := by
              have different : p ≠ c := fun eq => here (eq ▸ present)
              omega
            exact .inr (hi.2 p ⟨present,high⟩)⟩,rfl,rfl⟩
    | _,_ => exact none

/-- Admission is equivalent to a genuinely new coordinate with old names on both sides. -/
theorem NameIndex.findGap_isSome (index : NameIndex keys addr) (i : Fin m) (c : Nat) :
    (index.findGap i c).isSome = true ↔ (i,c) ∉ keys ∧ (∃ a, (i,a) ∈ keys ∧ a < c) ∧
      (∃ b, (i,b) ∈ keys ∧ c < b) := by
  let track := index.lanes.getD i.val ∅
  have lo := OrderedCutKeys.predecessor track c
  have hi := OrderedCutKeys.successor track c
  unfold findGap
  dsimp only
  split
  · rename_i here
    have used := (index.present i c).mp here
    simp [used]
  · rename_i missing
    have fresh : (i,c) ∉ keys := fun here => missing ((index.present i c).mpr here)
    split
    · rename_i a b left right
      change track.getKeyLT? c = some a at left
      change track.getKeyGT? c = some b at right
      rw [left] at lo
      rw [right] at hi
      exact ⟨fun _ => ⟨fresh,⟨a,(index.present _ _).mp lo.1.1,lo.1.2⟩,
        ⟨b,(index.present _ _).mp hi.1.1,hi.1.2⟩⟩,fun _ => rfl⟩
    · rename_i notBoth
      constructor
      · intro h
        cases h
      · rintro ⟨_,⟨a,al,ac⟩,⟨b,br,cb⟩⟩
        have earlier : a ∈ track := (index.present i a).mpr al
        have later : b ∈ track := (index.present i b).mpr br
        cases left : track.getKeyLT? c with
        | none =>
          rw [left] at lo
          exact False.elim (lo a ⟨earlier,ac⟩)
        | some x =>
          cases right : track.getKeyGT? c with
          | none =>
            rw [right] at hi
            exact False.elim (hi b ⟨later,cb⟩)
          | some y => exact False.elim (notBoth x y left right)

end CVLab.ThresholdCuts

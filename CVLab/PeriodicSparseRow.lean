import CVLab.PeriodicFourthRuns
import CVLab.PersistentRangeMaximum

namespace CVLab.PeriodicColumns

open PersistentRangeMaximum

private def ringDepth (p : Nat) : Nat := (p+1).log2+1

private theorem withinTree (i : Fin (p+1)) : i.val < 2^ringDepth p :=
  Nat.lt_trans i.isLt Nat.lt_log2_self

/-- A periodic row represented by a persistent range index of its dead cells.
The default cell is live. -/
structure SparseRow (p : Nat) where
  private zeros : Root (ringDepth p)

def SparseRow.full (p : Nat) : SparseRow p := ⟨Root.empty _⟩

def SparseRow.alive (row : SparseRow p) (i : Fin (p+1)) : Bool := row.zeros.get i.val == 0

def SparseRow.set (row : SparseRow p) (i : Fin (p+1)) (live : Bool) : SparseRow p :=
  ⟨row.zeros.modify i.val (fun _ => (!live).toNat)⟩

theorem SparseRow.alive_set (row : SparseRow p) (i j : Fin (p+1)) (live : Bool) :
    (row.set i live).alive j = if i = j then live else row.alive j := by
  rw [SparseRow.alive,SparseRow.set,Root.get_modify _ _ _ _ (withinTree i) (withinTree j)]
  by_cases same : i = j
  · subst j
    cases live <;> simp
  · have different : i.val ≠ j.val := fun h => same (Fin.ext h)
    simp [different,same,SparseRow.alive]

def SparseRow.ofZeros (p : Nat) (zeros : List (Fin (p+1))) : SparseRow p :=
  zeros.foldl (fun row i => row.set i false) (.full p)

theorem SparseRow.ofZeros_alive (p : Nat) (zeros : List (Fin (p+1))) (i : Fin (p+1)) :
    (SparseRow.ofZeros p zeros).alive i = true ↔ i ∉ zeros := by
  have exact (xs : List (Fin (p+1))) (row : SparseRow p) :
      (xs.foldl (fun row j => row.set j false) row).alive i = true ↔ row.alive i = true ∧ i ∉ xs := by
    induction xs generalizing row with
    | nil => simp
    | cons j rest ih =>
      rw [List.foldl_cons,ih,row.alive_set]
      by_cases same : j = i
      · subst j
        simp
      · simp [same,Ne.symm same]
  simpa [ofZeros,full,alive,Root.empty,Root.get,Tree.get] using exact zeros (.full p)

def SparseRow.encode (p : Nat) (row : Row p) : SparseRow p :=
  SparseRow.ofZeros p ((List.finRange (p+1)).filter fun i => !row i)

@[simp] theorem SparseRow.alive_encode (p : Nat) (row : Row p) (i : Fin (p+1)) :
    (SparseRow.encode p row).alive i = row i := by
  apply Bool.eq_iff_iff.mpr
  rw [encode,ofZeros_alive,List.mem_filter]
  simp [mem_finRange i]

private def SparseRow.clearRange (row : SparseRow p) (s e : Nat) : Bool :=
  row.zeros.query s e == 0

private theorem SparseRow.clearRange_iff (row : SparseRow p) (s e : Nat) (fits : e ≤ p+1) :
    row.clearRange s e = true ↔ ∀ i : Fin (p+1), s ≤ i.val → i.val < e → row.alive i = true := by
  simp only [clearRange,alive,beq_iff_eq]
  constructor
  · intro zero i begins ends
    have each := (row.zeros.query_le s e 0).mp (by omega) i.val (withinTree i) begins ends
    omega
  · intro each
    apply Nat.le_zero.mp
    apply (row.zeros.query_le s e 0).mpr
    intro j _ begins ends
    have zero := each ⟨j,by omega⟩ begins ends
    exact Nat.le_zero.mpr zero

/-- Test for a period with every position live using the existing
range index. -/
def SparseRow.isFull (row : SparseRow p) : Bool := row.clearRange 0 (p+1)

theorem SparseRow.isFull_iff (row : SparseRow p) :
    row.isFull = true ↔ ∀ i, row.alive i = true := by
  rw [isFull,row.clearRange_iff 0 (p+1) (Nat.le_refl _)]
  exact ⟨fun all i => all i (Nat.zero_le _) i.isLt,fun all i _ _ => all i⟩

private theorem residue_nat_value (p i : Nat) : (residue p (i : Int)).val = i%(p+1) := by
  have exact := residue_value p (i : Int)
  rw [← Int.ofNat_emod] at exact
  exact Int.ofNat.inj exact

private theorem translate_within_ring (start : Fin (p+1)) (j : Nat) (fits : j < p+1) :
    (translate p start j).val = if start.val+j < p+1 then start.val+j else start.val+j-(p+1) := by
  have startFits := start.isLt
  unfold translate
  rw [← Int.natCast_add,residue_nat_value]
  split <;> rename_i within
  · exact Nat.mod_eq_of_lt within
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

/-- Read a cyclic all-live window with at most two range-tree queries.
Additional turns around the ring repeat the same coordinates. -/
def SparseRow.clearCyclic (row : SparseRow p) (start : Fin (p+1)) (width : Nat) : Bool :=
  let length := min (p+1) width
  let stop := start.val+length
  if stop ≤ p+1 then row.clearRange start.val stop
  else row.clearRange start.val (p+1) && row.clearRange 0 (stop-(p+1))

theorem SparseRow.clearCyclic_iff (row : SparseRow p) (start : Fin (p+1)) (width : Nat) :
    row.clearCyclic start width = true ↔
      ∀ j < min (p+1) width, row.alive (translate p start j) = true := by
  let length := min (p+1) width
  let stop := start.val+length
  have starts := start.isLt
  have short : length ≤ p+1 := Nat.min_le_left ..
  change (if stop ≤ p+1 then row.clearRange start.val stop
    else row.clearRange start.val (p+1) && row.clearRange 0 (stop-(p+1))) = true ↔ _
  change _ ↔ ∀ j < length, row.alive (translate p start j) = true
  have coordinate (j : Nat) (inside : j < length) :=
    translate_within_ring start j (Nat.lt_of_lt_of_le inside short)
  by_cases one : stop ≤ p+1
  · rw [if_pos one,row.clearRange_iff _ _ one]
    constructor
    · intro all j inside
      have coord := coordinate j inside
      have before : start.val+j < p+1 := by dsimp [stop] at one; omega
      rw [if_pos before] at coord
      apply all
      · omega
      · dsimp [stop]; omega
    · intro all i lo hi
      have inside : i.val-start.val < length := by dsimp [stop] at hi; omega
      have coord := coordinate (i.val-start.val) inside
      have before : start.val+(i.val-start.val) < p+1 := by have := i.isLt; omega
      rw [if_pos before] at coord
      have atI : translate p start ((i.val-start.val : Nat) : Int) = i := Fin.ext (coord.trans (by omega))
      simpa only [atI] using all (i.val-start.val) inside
  · have backFits : stop-(p+1) ≤ p+1 := by dsimp [stop]; omega
    rw [if_neg one,Bool.and_eq_true,row.clearRange_iff _ _ (Nat.le_refl _),row.clearRange_iff _ _ backFits]
    constructor
    · rintro ⟨front,back⟩ j inside
      have coord := coordinate j inside
      by_cases before : start.val+j < p+1
      · rw [if_pos before] at coord
        exact front _ (by omega) (by omega)
      · rw [if_neg before] at coord
        exact back _ (by omega) (by dsimp [stop]; omega)
    · intro all
      constructor
      · intro i lo hi
        have room : i.val-start.val < length := by dsimp [stop] at one; omega
        have coord := coordinate (i.val-start.val) room
        have before : start.val+(i.val-start.val) < p+1 := by omega
        rw [if_pos before] at coord
        have atI : translate p start ((i.val-start.val : Nat) : Int) = i := Fin.ext (coord.trans (by omega))
        simpa only [atI] using all (i.val-start.val) room
      · intro i _ hi
        let j := i.val+(p+1)-start.val
        have room : j < length := by dsimp [j,stop] at *; omega
        have coord := coordinate j room
        have beyond : ¬ start.val+j < p+1 := by dsimp [j]; omega
        rw [if_neg beyond] at coord
        have atI : translate p start j = i := Fin.ext (coord.trans (by dsimp [j]; omega))
        simpa only [atI] using all j room

def SparseRow.front (row : SparseRow p) (t : Nat) (x : Int) : Bool :=
  row.clearCyclic (residue p (x-t)) (2*t+1)

theorem SparseRow.front_exact (row : SparseRow p) (t : Nat) (x : Int) :
    row.front t x = leadingRow row.alive t x := by
  apply Bool.eq_iff_iff.mpr
  rw [front,row.clearCyclic_iff,leadingRow,List.all_eq_true]
  constructor
  · intro all i listed
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp listed
    simpa only [translate_residue] using all j.val j.isLt
  · intro all j fits
    rw [translate_residue]
    exact all _ (List.mem_map.mpr ⟨⟨j,fits⟩,by simp [List.finRange],rfl⟩)

private def ringGap {p : Nat} (stop start : Fin (p+1)) : Int :=
  if start.val ≤ stop.val then (stop.val : Int)-start.val else (stop.val : Int)-start.val+(p+1 : Nat)

private theorem ringGap_mod {p : Nat} (stop start : Fin (p+1)) :
    ((stop.val : Int)-start.val) % ((p+1 : Nat) : Int) = ringGap stop start := by
  have stopFits := stop.isLt
  have startFits := start.isLt
  unfold ringGap
  split
  · exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [Int.emod_eq_add_self_emod]
    exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem leftDistance_gap {p : Nat} (x : Int) (i : Fin (p+1)) :
    leftDistance x i = ringGap (residue p x) i := by
  rw [leftDistance,← ringGap_mod,residue_value,Int.emod_sub_emod]

private theorem rightDistance_gap {p : Nat} (x : Int) (i : Fin (p+1)) :
    rightDistance x i = ringGap i (residue p x) := by
  rw [rightDistance,← ringGap_mod,residue_value,Int.sub_emod_emod]

private theorem SparseRow.dead_iff (row : SparseRow p) (i : Fin (p+1)) :
    row.alive i = false ↔ 0 < row.zeros.get i.val := by
  simp only [SparseRow.alive,beq_eq_false_iff_ne]
  omega

private inductive NearestHole (row : Row p) (measure : Fin (p+1) → Int) where
  | full (alive : ∀ i, row i = true)
  | found (distance : Int) (nearest : DeadDistance row measure distance)

private def SparseRow.nearestLeft (row : SparseRow p) (r : Fin (p+1)) :
    NearestHole row.alive (ringGap r) :=
  let localHit := row.zeros.lastPositive r.val
  match localEq : localHit.index with
  | some j =>
    let bound := localHit.sound j localEq
    let i : Fin (p+1) := ⟨j,by have := r.isLt; omega⟩
    .found ((r.val : Int)-j) ⟨by omega,
      ⟨i,(row.dead_iff i).mpr bound.2.2,by simp [ringGap,i,bound.2.1]⟩,
      fun k dead => by
        have fits := r.isLt
        have fitsK := k.isLt
        by_cases localK : k.val ≤ r.val
        · obtain ⟨q,hit,below⟩ := localHit.ceiling _ (withinTree k) localK ((row.dead_iff k).mp dead)
          have same := Option.some.inj (localEq.symm.trans hit)
          simp only [ringGap,if_pos localK]
          omega
        · simp only [ringGap,if_neg localK]
          omega⟩
  | none =>
    let wrap := row.zeros.lastPositive p
    match wrapEq : wrap.index with
    | none =>
      .full fun i => by
        cases bit : row.alive i with
        | true => rfl
        | false =>
          obtain ⟨q,hit,_⟩ := wrap.ceiling _ (withinTree i) (by have := i.isLt; omega)
            ((row.dead_iff i).mp bit)
          rw [wrapEq] at hit
          contradiction
    | some j =>
      let bound := wrap.sound j wrapEq
      let i : Fin (p+1) := ⟨j,by omega⟩
      have off (k : Fin (p+1)) (dead : row.alive k = false) : ¬ k.val ≤ r.val := by
        intro localK
        obtain ⟨q,hit,_⟩ := localHit.ceiling _ (withinTree k) localK ((row.dead_iff k).mp dead)
        rw [localEq] at hit
        contradiction
      have dead := (row.dead_iff i).mpr bound.2.2
      .found ((r.val : Int)-j+(p+1 : Nat)) ⟨by omega,
        ⟨i,dead,by simp [ringGap,off i dead,i]⟩,
        fun k deadK => by
          obtain ⟨q,hit,below⟩ := wrap.ceiling _ (withinTree k) (by have := k.isLt; omega)
            ((row.dead_iff k).mp deadK)
          have same := Option.some.inj (wrapEq.symm.trans hit)
          simp only [ringGap,if_neg (off k deadK)]
          omega⟩

private structure FirstDead (row : SparseRow p) (start : Nat) where
  index : Option (Fin (p+1))
  sound : ∀ i, index = some i → start ≤ i.val ∧ row.alive i = false
  floor : ∀ i : Fin (p+1), start ≤ i.val → row.alive i = false →
    ∃ j : Fin (p+1), index = some j ∧ j.val ≤ i.val

private def SparseRow.firstDead (row : SparseRow p) (start : Nat) : FirstDead row start :=
  let hit := row.zeros.firstPositive start
  match eq : hit.index with
  | none =>
    ⟨none,fun _ same => by contradiction,fun i begins dead => by
      obtain ⟨k,h,_⟩ := hit.floor _ (withinTree i) begins ((row.dead_iff i).mp dead)
      rw [eq] at h
      contradiction⟩
  | some j =>
    if fits : j < p+1 then
      let key : Fin (p+1) := ⟨j,fits⟩
      ⟨some key,fun i same => by
        obtain rfl := Option.some.inj same
        have spec := hit.sound j eq
        exact ⟨spec.2.1,(row.dead_iff key).mpr spec.2.2⟩,
      fun i begins dead => by
        obtain ⟨k,h,bound⟩ := hit.floor _ (withinTree i) begins ((row.dead_iff i).mp dead)
        have same := Option.some.inj (eq.symm.trans h)
        exact ⟨key,rfl,by dsimp [key]; omega⟩⟩
    else
      ⟨none,fun _ same => by contradiction,fun i begins dead => by
        obtain ⟨k,h,bound⟩ := hit.floor _ (withinTree i) begins ((row.dead_iff i).mp dead)
        have same := Option.some.inj (eq.symm.trans h)
        have := i.isLt
        omega⟩

private def SparseRow.nearestRight (row : SparseRow p) (r : Fin (p+1)) :
    NearestHole row.alive (fun i => ringGap i r) :=
  let localHit := row.firstDead r.val
  match localEq : localHit.index with
  | some i =>
    let bound := localHit.sound i localEq
    .found ((i.val : Int)-r.val) ⟨by omega,
      ⟨i,bound.2,by simp [ringGap,bound.1]⟩,
      fun k dead => by
        have fits := i.isLt
        have rFits := r.isLt
        by_cases localK : r.val ≤ k.val
        · obtain ⟨j,hit,above⟩ := localHit.floor k localK dead
          have same := Option.some.inj (localEq.symm.trans hit)
          subst j
          simp only [ringGap,if_pos localK]
          omega
        · simp only [ringGap,if_neg localK]
          omega⟩
  | none =>
    let wrap := row.firstDead 0
    match wrapEq : wrap.index with
    | none =>
      .full fun i => by
        cases bit : row.alive i with
        | true => rfl
        | false =>
          obtain ⟨j,hit,_⟩ := wrap.floor i (by omega) bit
          rw [wrapEq] at hit
          contradiction
    | some i =>
      let dead := (wrap.sound i wrapEq).2
      have off (k : Fin (p+1)) (dead : row.alive k = false) : ¬ r.val ≤ k.val := by
        intro localK
        obtain ⟨j,hit,_⟩ := localHit.floor k localK dead
        rw [localEq] at hit
        contradiction
      .found ((i.val : Int)-r.val+(p+1 : Nat)) ⟨by have := r.isLt; omega,
        ⟨i,dead,by simp [ringGap,off i dead]⟩,
        fun k deadK => by
          obtain ⟨j,hit,above⟩ := wrap.floor k (by omega) deadK
          have same := Option.some.inj (wrapEq.symm.trans hit)
          subst j
          simp only [ringGap,if_neg (off k deadK)]
          omega⟩

private def NearestHole.distance? {row : Row p} {measure : Fin (p+1) → Int} :
    NearestHole row measure → Option Int
  | .full _ => none
  | .found d _ => some d

private theorem NearestHole.distance_exists {row : Row p} {measure : Fin (p+1) → Int}
    (result : NearestHole row measure) (hole : ∃ i, row i = false) :
    ∃ d, result.distance? = some d ∧ DeadDistance row measure d := by
  cases result with
  | full all =>
    obtain ⟨i,dead⟩ := hole
    rw [all i] at dead
    contradiction
  | found d nearest => exact ⟨d,rfl,nearest⟩

/-- Inclusive distance to the nearest dead cell in one direction. -/
def SparseRow.holeDistance? (row : SparseRow p) (left : Bool) (x : Int) : Option Int :=
  if left then (row.nearestLeft (residue p x)).distance? else (row.nearestRight (residue p x)).distance?

theorem SparseRow.holeDistance_exact (row : SparseRow p) (left : Bool) (x : Int)
    (hole : ∃ i, row.alive i = false) :
    ∃ d, row.holeDistance? left x = some d ∧
      DeadDistance row.alive (if left then leftDistance x else rightDistance x) d := by
  cases left
  · obtain ⟨d,found,nearest⟩ := (row.nearestRight (residue p x)).distance_exists hole
    have measure := funext (rightDistance_gap (p := p) x)
    exact ⟨d,found,measure.symm ▸ nearest⟩
  · obtain ⟨d,found,nearest⟩ := (row.nearestLeft (residue p x)).distance_exists hole
    have measure := funext (leftDistance_gap (p := p) x)
    exact ⟨d,found,measure.symm ▸ nearest⟩

/-- Choose between a uniform seed and the run with the two nearest holes.
The distances include zero when the query itself is a hole. -/
def SparseRow.readSeparated (row : SparseRow p) (x : Int)
    (readFull : Bool) (readRun : Int → Int → Bool) : Bool :=
  let r := residue p x
  match row.nearestLeft r with
  | .full _ => readFull
  | .found left _ =>
    match row.nearestRight r with
    | .full _ => readFull
    | .found right _ => readRun left right

theorem SparseRow.readSeparated_exact (row : SparseRow p) (x : Int)
    (readFull : Bool) (readRun : Int → Int → Bool) (target : Bool)
    (fullExact : (∀ i, row.alive i = true) → readFull = target)
    (runExact : ∀ left right, DeadDistance row.alive (leftDistance x) left →
      DeadDistance row.alive (rightDistance x) right → readRun left right = target) :
    row.readSeparated x readFull readRun = target := by
  cases leftHit : row.nearestLeft (residue p x) with
  | full full =>
    simpa only [SparseRow.readSeparated,leftHit] using fullExact full
  | found left lSpec =>
    cases rightHit : row.nearestRight (residue p x) with
    | full full =>
      simpa only [SparseRow.readSeparated,leftHit,rightHit] using fullExact full
    | found right rSpec =>
      have l : (leftDistance x : Fin (p+1) → Int) = ringGap (residue p x) :=
        funext (leftDistance_gap x)
      have r : (rightDistance x : Fin (p+1) → Int) = fun i => ringGap i (residue p x) :=
        funext (rightDistance_gap x)
      simpa only [SparseRow.readSeparated,leftHit,rightHit] using
        runExact left right (l.symm ▸ lSpec) (r.symm ▸ rSpec)

/-- A uniform row or two certified nearest-hole distances at a column. -/
inductive RowSeparation (row : Row p) (x : Int) where
  | uniform (full : ∀ i, row i = true)
  | nearest (left right : Int)
      (leftNear : DeadDistance row (leftDistance x) left)
      (rightNear : DeadDistance row (rightDistance x) right)

def SparseRow.separation (row : SparseRow p) (x : Int) : RowSeparation row.alive x := by
  cases row.nearestLeft (residue p x) with
  | full all => exact .uniform all
  | found left leftSpec =>
    cases row.nearestRight (residue p x) with
    | full all => exact .uniform all
    | found right rightSpec =>
      have nearLeft : (leftDistance x : Fin (p+1) → Int) = ringGap (residue p x) := funext (leftDistance_gap x)
      have nearRight : (rightDistance x : Fin (p+1) → Int) = fun i => ringGap i (residue p x) := funext (rightDistance_gap x)
      exact .nearest left right (nearLeft.symm ▸ leftSpec) (nearRight.symm ▸ rightSpec)

/-- Second moving row. An unsuccessful search wraps at most once per direction. -/
def SparseRow.trail (row : SparseRow p) (t : Nat) (x : Int) : Bool :=
  row.readSeparated x (t%2 == 1) (fun left right => readTrailDistances left right t x)

theorem SparseRow.trail_exact (row : SparseRow p) (t : Nat) (x : Int) :
    row.trail t x = trailingRow row.alive (fun _ => false) t x :=
  row.readSeparated_exact x _ _ _ (fun full => trailingRow_full row.alive full t x)
    (readTrailDistances_exact row.alive x t)

/-- Third moving row, with the same executable decoder in Life and HighLife. -/
def SparseRow.inner (row : SparseRow p) (t : Nat) (x : Int) : Bool :=
  row.readSeparated x (t%2 == 1) (fun left right => readInnerDistances left right t x)

theorem SparseRow.inner_exact (row : SparseRow p) (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (t : Nat) (x : Int) :
    row.inner t x = (innerReplay rule (fun z => row.alive (residue p z)) t).2 x := by
  apply row.readSeparated_exact x
  · intro full
    have lift : (fun z => row.alive (residue p z)) = fun _ => true := funext fun z => full (residue p z)
    rw [lift,inner_full rule supported]
  · exact readInnerDistances_exact rule supported row.alive x t

/-- Fourth moving row. The full seed row has a dark fourth line. -/
def SparseRow.fourth (row : SparseRow p) (t : Nat) (x : Int) : Bool :=
  row.readSeparated x false (fun left right => readFourthDistances left right t x)

theorem SparseRow.fourth_exact (row : SparseRow p) (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (t : Nat) (x : Int) :
    row.fourth t x = (fourthReplay rule (fun z => row.alive (residue p z)) t).2 x := by
  apply row.readSeparated_exact x
  · intro full
    have lift : (fun z => row.alive (residue p z)) = fun _ => true := funext fun z => full (residue p z)
    rw [lift,fourth_full rule supported]
  · exact readFourthDistances_exact rule supported row.alive x t

/-- Editing a different run preserves the read at every clock. The
address exclusion includes both delimiting holes and periodic aliases. -/
theorem SparseRow.trail_set_outside_run (row : SparseRow p) (edit : Fin (p+1)) (newValue : Bool)
    (a b x : Int) (t : Nat) (lo : a ≤ x) (hi : x ≤ b)
    (live : ∀ z, a ≤ z → z ≤ b → row.alive (residue p z) = true)
    (left : row.alive (residue p (a-1)) = false) (right : row.alive (residue p (b+1)) = false)
    (separate : ∀ z, a-1 ≤ z → z ≤ b+1 → edit ≠ residue p z) :
    (row.set edit newValue).trail t x = row.trail t x := by
  let initial := fun z => row.alive (residue p z)
  let changed := fun z => (row.set edit newValue).alive (residue p z)
  have same (z : Int) (lower : a-1 ≤ z) (upper : z ≤ b+1) : changed z = initial z := by
    simp [initial,changed,SparseRow.alive_set,separate z lower upper]
  have old := (moving_isolate initial a b live left right t x lo hi).2
  have revised := (moving_isolate changed a b
    (fun z lower upper => (same z (by omega) (by omega)).trans (live z lower upper))
    ((same (a-1) (by omega) (by omega)).trans left)
    ((same (b+1) (by omega) (by omega)).trans right) t x lo hi).2
  rw [SparseRow.trail_exact,SparseRow.trail_exact,← moving_periodic_trail,← moving_periodic_trail]
  exact revised.trans old.symm

private theorem singleRow_agreement_of_periodic (row : Int → Bool)
    (origin : Int) (t : Nat) (x offset : Int)
    (periodic : ∀ (p : Nat) (indexed : SparseRow p),
      evolve life t (rowSeed origin (fun z => indexed.alive (residue p z))) (x,origin-t+offset) =
        evolve highLife t (rowSeed origin (fun z => indexed.alive (residue p z))) (x,origin-t+offset)) :
    evolve life t (rowSeed origin row) (x,origin-t+offset) =
      evolve highLife t (rowSeed origin row) (x,origin-t+offset) := by
  let p := 2*t
  let start := x-(t : Int)
  let sample : Row p := fun i => row (start+(((i.val : Int)-start) % ((p+1 : Nat) : Int)))
  let indexed := SparseRow.encode p sample
  let copy := fun z => indexed.alive (residue p z)
  let site : Point := (x,origin-t+offset)
  have same : agreeWithin t site (rowSeed origin row) (rowSeed origin copy) := by
    rintro ⟨z,y⟩ near
    have sameRow : row z = copy z := by
      have delta : 0 ≤ z-start ∧ z-start < ((p+1 : Nat) : Int) := by
        dsimp only [site] at near
        dsimp only [p,start]
        omega
      simp only [copy,indexed,SparseRow.alive_encode,sample,residue_value,Int.emod_sub_emod,
        Int.emod_eq_of_lt delta.1 delta.2]
      congr 1
      omega
    simp only [rowSeed,sameRow]
  exact (evolve_local life t same).trans ((periodic p indexed).trans (evolve_local highLife t same).symm)

/-- Agreement on the third moving row holds for any single seed row.
A periodic copy of the requested light cone supplies the same read. -/
theorem singleRow_third_agreement (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    evolve life t (rowSeed origin row) (x,origin-t+2) =
      evolve highLife t (rowSeed origin row) (x,origin-t+2) := by
  apply singleRow_agreement_of_periodic
  intro p indexed
  rw [← innerReplay_exact life (.inl rfl),← innerReplay_exact highLife (.inr rfl),
    ← indexed.inner_exact life (.inl rfl),← indexed.inner_exact highLife (.inr rfl)]

theorem singleRow_third_agreement_above (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    evolve life t (rowSeed origin row) (x,origin+t-2) =
      evolve highLife t (rowSeed origin row) (x,origin+t-2) := by
  rw [rowSeed_evolve_reflect life origin row t (x,origin+t-2),
    rowSeed_evolve_reflect highLife origin row t (x,origin+t-2)]
  change evolve life t (rowSeed (-origin) row) (x,-(origin+(t : Int)-2)) = _
  rw [show -(origin+(t : Int)-2) = -origin-(t : Int)+2 by omega]
  exact singleRow_third_agreement row (-origin) t x

/-- Agreement extends to the fourth moving row for any single seed row. -/
theorem singleRow_fourth_agreement (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    evolve life t (rowSeed origin row) (x,origin-t+3) =
      evolve highLife t (rowSeed origin row) (x,origin-t+3) := by
  apply singleRow_agreement_of_periodic
  intro p indexed
  rw [← fourth_exact life (.inl rfl),← fourth_exact highLife (.inr rfl),
    ← indexed.fourth_exact life (.inl rfl),← indexed.fourth_exact highLife (.inr rfl)]

theorem singleRow_fourth_agreement_above (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    evolve life t (rowSeed origin row) (x,origin+t-3) =
      evolve highLife t (rowSeed origin row) (x,origin+t-3) := by
  rw [rowSeed_evolve_reflect life origin row t (x,origin+t-3),
    rowSeed_evolve_reflect highLife origin row t (x,origin+t-3)]
  change evolve life t (rowSeed (-origin) row) (x,-(origin+(t : Int)-3)) = _
  rw [show -(origin+(t : Int)-3) = -origin-(t : Int)+3 by omega]
  exact singleRow_fourth_agreement row (-origin) t x

/-- The four outermost moving lines agree at every clock for every
single seed row. -/
theorem singleRow_first_four_agree (row : Int → Bool) (origin : Int) (t : Nat) (x : Int)
    (depth : Fin 4) :
    evolve life t (rowSeed origin row) (x,origin-t+depth.val) =
      evolve highLife t (rowSeed origin row) (x,origin-t+depth.val) := by
  have indices : depth.val = 0 ∨ depth.val = 1 ∨ depth.val = 2 ∨ depth.val = 3 := by
    have := depth.isLt
    omega
  rcases indices with h | h | h | h
  · simpa only [h,Int.ofNat_zero,Int.add_zero] using
      (moving_front_seed life (.inl rfl) row origin t x).symm.trans
        (moving_front_seed highLife (.inr rfl) row origin t x)
  · simpa only [h] using
      (moving_trail_seed life (.inl rfl) row origin t x).symm.trans
        (moving_trail_seed highLife (.inr rfl) row origin t x)
  · simpa only [h] using singleRow_third_agreement row origin t x
  · simpa only [h] using singleRow_fourth_agreement row origin t x

end CVLab.PeriodicColumns

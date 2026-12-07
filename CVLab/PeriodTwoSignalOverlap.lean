import CVLab.PeriodTwoSignalSchedule

namespace CVLab.PeriodicColumns.HighLifeStripeOscillator

def RightSignal.Covers (packet : RightSignal) (y : Int) : Prop :=
  packet.origin ≤ y ∧ y ≤ packet.last

instance (packet : RightSignal) (y : Int) : Decidable (packet.Covers y) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem RightSignal.emit_inside (packet : RightSignal) (x y : Int) (lower : packet.origin ≤ y) :
    packet.emit (x,y) =
      if y = packet.origin then packet.payload
      else row false (residue 3 (y-packet.origin)) (packet.labels ((y-packet.origin)/4)) (residue 1 x) := by
  change signal packet.payload packet.labels (x-0,y-packet.origin) = _
  rw [Int.sub_zero,signal_initial_right _ _ _ _ (by omega)]
  have launch : y-packet.origin = 0 ↔ y = packet.origin := by omega
  simp only [launch]
  rfl

def RightSignal.Compatible (a b : RightSignal) : Prop :=
  ∀ p : Point, a.Covers p.2 → b.Covers p.2 → a.emit p = b.emit p

theorem RightSignal.Compatible.symm {a b : RightSignal} (compatible : a.Compatible b) : b.Compatible a :=
  fun p hb ha => (compatible p ha hb).symm

def RightSignal.Agrees (packet : RightSignal) (seed : Config) : Prop :=
  ∀ p : Point, packet.Covers p.2 → seed p = packet.emit p

private def assemble : List RightSignal → Config
  | [],_ => false
  | packet::rest,p => if packet.Covers p.2 then packet.emit p else assemble rest p

private theorem assemble_agrees (packets : List RightSignal)
    (compatible : packets.Pairwise RightSignal.Compatible)
    (packet : RightSignal) (member : packet ∈ packets) :
    packet.Agrees (assemble packets) := by
  induction packets with
  | nil => simp at member
  | cons first rest ih =>
    intro p covered
    rcases List.mem_cons.mp member with same|later
    · subst first
      simp [assemble,covered]
    · by_cases other : first.Covers p.2
      · rw [assemble,if_pos other]
        exact List.rel_of_pairwise_cons compatible later p other covered
      · rw [assemble,if_neg other]
        exact ih compatible.of_cons later p covered

private theorem assemble_outside (packets : List RightSignal) (p : Point)
    (outside : ∀ packet ∈ packets, ¬ packet.Covers p.2) : assemble packets p = false := by
  induction packets with
  | nil => rfl
  | cons next rest ih =>
    rw [assemble,if_neg (outside next List.mem_cons_self)]
    exact ih fun packet member => outside packet (List.mem_cons_of_mem _ member)

theorem common_seed_iff (packets : List RightSignal) :
    (∃ seed : Config, ∀ packet ∈ packets, packet.Agrees seed) ↔
      packets.Pairwise RightSignal.Compatible := by
  constructor
  · rintro ⟨seed,agrees⟩
    induction packets with
    | nil => exact .nil
    | cons first rest ih =>
      rw [List.pairwise_cons]
      refine ⟨fun packet member p hFirst hPacket => ?_,
        ih (fun packet member => agrees packet (List.mem_cons_of_mem _ member))⟩
      have firstRead := agrees first List.mem_cons_self p hFirst
      have otherRead := agrees packet (List.mem_cons_of_mem _ member) p hPacket
      exact firstRead.symm.trans otherRead
  · intro compatible
    exact ⟨assemble packets,fun packet member => assemble_agrees packets compatible packet member⟩

private def lower (a b : RightSignal) : Int := max a.origin b.origin
private def upper (a b : RightSignal) : Int := min a.last b.last

private theorem covers_both (a b : RightSignal) (y : Int) :
    a.Covers y ∧ b.Covers y ↔ lower a b ≤ y ∧ y ≤ upper a b := by
  unfold RightSignal.Covers lower upper
  omega

private def scan (test : Int → Bool) (start : Int) : Nat → Bool
  | 0 => true
  | n+1 => if test start then scan test (start+1) n else false

private theorem scan_exact (test : Int → Bool) (start : Int) (n : Nat) :
    scan test start n = true ↔ ∀ y, start ≤ y → y < start+(n : Int) → test y = true := by
  induction n generalizing start with
  | zero =>
    simp only [scan,true_iff,Int.ofNat_zero,Int.add_zero]
    intro y lo hi
    omega
  | succ n ih =>
    constructor
    · intro good y lo hi
      by_cases hit : test start = true
      · rw [scan,if_pos hit,ih] at good
        by_cases first : y = start
        · exact first ▸ hit
        · exact good y (by omega) (by omega)
      · simp [scan,hit] at good
    · intro all
      have first := all start (Int.le_refl _) (by omega)
      rw [scan,if_pos first,ih]
      exact fun y lo hi => all y (by omega) (by omega)

private def guard (packet : RightSignal) (y : Int) : Bool := if y = packet.origin then packet.payload else false

private def alignedLabel (packet : RightSignal) (base j : Int) : Bool :=
  packet.labels ((base-packet.origin)/4+j)

private theorem lower_congruent (a b : RightSignal) (aligned : a.origin%4 = b.origin%4) :
    (lower a b-a.origin)%4 = 0 ∧ (lower a b-b.origin)%4 = 0 := by
  unfold lower
  omega

private theorem emit_rebased (packet : RightSignal) (base x y : Int)
    (above : packet.origin ≤ base) (aligned : (base-packet.origin)%4 = 0) (inside : base ≤ y) :
    packet.emit (x,y) = if y = base then guard packet base else
      row false (residue 3 (y-base)) (alignedLabel packet base ((y-base)/4)) (residue 1 x) := by
  rw [packet.emit_inside _ _ (by omega)]
  have level : residue 3 (y-packet.origin) = residue 3 (y-base) := by
    apply Fin.ext
    have a := residue_value 3 (y-packet.origin)
    have b := residue_value 3 (y-base)
    omega
  have shifted : (y-packet.origin)/4 = (base-packet.origin)/4+(y-base)/4 := by omega
  rw [level,shifted]
  by_cases first : y = base
  · simp only [first,guard,if_pos rfl,Int.sub_self]
    split <;> rfl
  · rw [if_neg first,if_neg (by omega)]
    rfl

private theorem row_ignores_label (level : Fin 4) (lane : Fin 2) (a b : Bool)
    (flat : level = 0 ∨ level = 3) : row false level a lane = row false level b lane := by
  revert level lane a b
  decide +kernel

private theorem row_label (label : Bool) : row false 1 label 1 = label := by
  cases label <;> rfl

private theorem aligned_overlap (a b : RightSignal) (aligned : a.origin%4 = b.origin%4) :
    a.Compatible b ↔
      (lower a b ≤ upper a b → guard a (lower a b) = guard b (lower a b)) ∧
      (∀ j : Int, 0 ≤ j → lower a b+4*j+1 ≤ upper a b →
        alignedLabel a (lower a b) j = alignedLabel b (lower a b) j) := by
  let base := lower a b
  have aLow : a.origin ≤ base := Int.le_max_left _ _
  have bLow : b.origin ≤ base := Int.le_max_right _ _
  obtain ⟨alignA,alignB⟩ := lower_congruent a b aligned
  have aRead (x y : Int) (lo : base ≤ y) := emit_rebased a base x y aLow alignA lo
  have bRead (x y : Int) (lo : base ≤ y) := emit_rebased b base x y bLow alignB lo
  constructor
  · intro same
    constructor
    · intro overlaps
      have covers := (covers_both a b base).mpr ⟨Int.le_refl _,overlaps⟩
      have hit := same (0,base) covers.1 covers.2
      simpa only [aRead 0 base (Int.le_refl _),bRead 0 base (Int.le_refl _),if_pos rfl] using hit
    · intro j lo hi
      let y := base+4*j+1
      have inside : base ≤ y := by dsimp [y]; omega
      have covers := (covers_both a b y).mpr ⟨inside,hi⟩
      have hit := same (1,y) covers.1 covers.2
      change a.emit (1,y) = b.emit (1,y) at hit
      have level : residue 3 (y-base) = 1 := by
        have address : y-base = 4*j+((1 : Fin 4).val : Int) := by dsimp [y]; omega
        rw [address,residue_level]
      rw [aRead _ _ inside,bRead _ _ inside,if_neg (by dsimp [y]; omega),if_neg (by dsimp [y]; omega),
        show (y-base)/4 = j by dsimp [y]; omega,level,show residue 1 1 = 1 by decide,row_label,row_label] at hit
      exact hit
  · rintro ⟨guardSame,labels⟩ ⟨x,y⟩ ha hb
    obtain ⟨lo,hi⟩ := (covers_both a b y).mp ⟨ha,hb⟩
    rw [aRead _ _ lo,bRead _ _ lo]
    by_cases first : y = base
    · rw [if_pos first,if_pos first]
      exact guardSame (by change base ≤ upper a b; omega)
    · rw [if_neg first,if_neg first]
      let level := residue 3 (y-base)
      have value : (level.val : Int) = (y-base)%4 := residue_value 3 (y-base)
      by_cases flat : level = 0 ∨ level = 3
      · exact row_ignores_label _ _ _ _ flat
      · have pos : 0 ≤ (y-base)/4 := by omega
        have reaches : base+4*((y-base)/4)+1 ≤ upper a b := by
          have nonzero : level.val ≠ 0 := fun same => flat (.inl (Fin.ext same))
          omega
        rw [labels _ pos reaches]

private def scanAligned (a b : RightSignal) : Bool :=
  let base := lower a b
  let stop := upper a b
  if base ≤ stop then (guard a base == guard b base) &&
    scan (fun j => alignedLabel a base j == alignedLabel b base j) 0 ((stop-base+3)/4).toNat
  else true

private theorem scanAligned_exact (a b : RightSignal) (aligned : a.origin%4 = b.origin%4) :
    scanAligned a b = true ↔ a.Compatible b := by
  rw [aligned_overlap a b aligned]
  unfold scanAligned
  dsimp only
  split
  · rename_i meets
    rw [Bool.and_eq_true,beq_iff_eq,scan_exact]
    simp only [Int.zero_add,beq_iff_eq]
    constructor
    · rintro ⟨guardSame,labels⟩
      exact ⟨fun _ => guardSame,fun j lo hi => labels j lo (by omega)⟩
    · rintro ⟨guardSame,labels⟩
      exact ⟨guardSame meets,fun j lo hi => labels j lo (by omega)⟩
  · rename_i separated
    simp only [true_iff]
    exact ⟨fun hit => False.elim (separated hit),fun _ lo hi => False.elim (separated (by omega))⟩

private theorem uniform_row_eq (level : Fin 4) (label value : Bool) :
    row false level label 0 = value ∧ row false level label 1 = value ↔
      (level = 0 ∧ value = false) ∨ (level = 3 ∧ value = true) := by
  revert level label value
  decide +kernel

private def scanUnalignedOrdered (earlier later : RightSignal) : Bool :=
  if earlier.last < later.origin then true else
    ((later.origin-earlier.origin)%4 == 3) && later.payload && (later.time == 0)

private theorem scanUnalignedOrdered_exact (earlier later : RightSignal)
    (ordered : earlier.origin ≤ later.origin) (alignment : earlier.origin%4 ≠ later.origin%4) :
    scanUnalignedOrdered earlier later = true ↔ earlier.Compatible later := by
  have strictly : earlier.origin < later.origin := by omega
  have notZero : residue 3 (later.origin-earlier.origin) ≠ 0 := by
    intro zero
    have value := residue_value 3 (later.origin-earlier.origin)
    rw [zero] at value
    change (0 : Int) = (later.origin-earlier.origin)%4 at value
    exact alignment (by omega)
  have earlierRead (x : Int) :
      earlier.emit (x,later.origin) =
        row false (residue 3 (later.origin-earlier.origin))
          (earlier.labels ((later.origin-earlier.origin)/4)) (residue 1 x) := by
    rw [earlier.emit_inside _ _ ordered,if_neg (by omega)]
  have laterRead (x : Int) : later.emit (x,later.origin) = later.payload := by
    rw [later.emit_inside _ _ (Int.le_refl _),if_pos rfl]
  unfold scanUnalignedOrdered
  split
  · rename_i separate
    simp only [true_iff]
    exact fun p h₁ h₂ => False.elim (Int.not_le_of_gt separate (Int.le_trans h₂.1 h₁.2))
  · rename_i meets
    have ha : earlier.Covers later.origin := ⟨ordered,Int.not_lt.mp meets⟩
    have hb : later.Covers later.origin := ⟨Int.le_refl _,later.origin_le_last⟩
    simp only [Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨⟨offset,live⟩,zeroTime⟩ ⟨x,y⟩ first second
      have launch : y = later.origin := by
        have top := second.2
        unfold RightSignal.last at top
        have bottom := second.1
        omega
      subst y
      have full : residue 3 (later.origin-earlier.origin) = 3 := by
        apply Fin.ext
        change (residue 3 (later.origin-earlier.origin)).val = 3
        have value := residue_value 3 (later.origin-earlier.origin)
        omega
      rw [earlierRead,laterRead,full,live]
      rfl
    · intro same
      have equal (x : Int) := same (x,later.origin) ha hb
      have columns := And.intro (equal 0) (equal 1)
      change (earlier.emit (0,later.origin) = later.emit (0,later.origin)) ∧
        (earlier.emit (1,later.origin) = later.emit (1,later.origin)) at columns
      rw [earlierRead,laterRead,earlierRead,laterRead,show residue 1 0 = 0 by decide,
        show residue 1 1 = 1 by decide,uniform_row_eq] at columns
      obtain ⟨full,live⟩ := columns.resolve_left (fun flat => notZero flat.1)
      have offset : (later.origin-earlier.origin)%4 = 3 := by
        have value := residue_value 3 (later.origin-earlier.origin)
        rw [full] at value
        exact value.symm
      refine ⟨⟨offset,live⟩,?_⟩
      apply Decidable.byContradiction
      intro notImmediate
      let y := later.origin+1
      have aTop := ha.2
      unfold RightSignal.last at aTop
      have aCovers : earlier.Covers y := ⟨by dsimp [y]; omega,by unfold RightSignal.last; dsimp [y]; omega⟩
      have bCovers : later.Covers y := ⟨by dsimp [y]; omega,by unfold RightSignal.last; dsimp [y]; omega⟩
      have erased : residue 3 (y-earlier.origin) = 0 := by
        apply Fin.ext
        change (residue 3 (y-earlier.origin)).val = 0
        have value := residue_value 3 (y-earlier.origin)
        dsimp [y] at value ⊢
        omega
      have single : residue 3 (y-later.origin) = 1 := by
        rw [show y-later.origin = 1 by dsimp [y]; omega]
        decide
      have blank (x : Int) : earlier.emit (x,y) = false := by
        rw [earlier.emit_inside _ _ aCovers.1,if_neg (by dsimp [y]; omega),erased]
        rfl
      have laterSingle (x : Int) :
          later.emit (x,y) = row false 1 (later.labels ((y-later.origin)/4)) (residue 1 x) := by
        rw [later.emit_inside _ _ bCovers.1,if_neg (by dsimp [y]; omega),single]
      have quiet (x : Int) := (same (x,y) aCovers bCovers).symm.trans (blank x)
      have left : row false 1 (later.labels ((y-later.origin)/4)) 0 = false :=
        (laterSingle 0).symm.trans (quiet 0)
      have right : row false 1 (later.labels ((y-later.origin)/4)) 1 = false :=
        (laterSingle 1).symm.trans (quiet 1)
      have impossible := (uniform_row_eq 1 _ false).mp ⟨left,right⟩
      simp at impossible

/-- Compare the exposed labels of aligned packets. For differing
residues, the only possible overlap is a full later launch row. -/
def RightSignal.checkOverlap (a b : RightSignal) : Bool :=
  if a.origin%4 = b.origin%4 then scanAligned a b
  else if a.origin ≤ b.origin then scanUnalignedOrdered a b else scanUnalignedOrdered b a

theorem RightSignal.checkOverlap_exact (a b : RightSignal) :
    a.checkOverlap b = true ↔ a.Compatible b := by
  unfold checkOverlap
  split
  · exact scanAligned_exact a b (by assumption)
  · rename_i different
    split
    · exact scanUnalignedOrdered_exact a b (by assumption) different
    · rw [scanUnalignedOrdered_exact b a (by omega) (Ne.symm different)]
      exact ⟨RightSignal.Compatible.symm,RightSignal.Compatible.symm⟩

/-- A closed schedule may share rows, subject to pairwise agreement
of all the requested templates on their intersections. -/
structure OverlapSignalSchedule where
  packets : List RightSignal
  compatible : packets.Pairwise RightSignal.Compatible

def OverlapSignalSchedule.decode (schedule : OverlapSignalSchedule) : Config := assemble schedule.packets

theorem OverlapSignalSchedule.agrees (schedule : OverlapSignalSchedule) (packet : RightSignal)
    (member : packet ∈ schedule.packets) : packet.Agrees schedule.decode :=
  assemble_agrees schedule.packets schedule.compatible packet member

theorem OverlapSignalSchedule.decode_ext (a b : OverlapSignalSchedule)
    (same : ∀ packet, packet ∈ a.packets ↔ packet ∈ b.packets) : a.decode = b.decode := by
  classical
  funext p
  by_cases covers : ∃ packet ∈ a.packets, packet.Covers p.2
  · obtain ⟨packet,member,inside⟩ := covers
    rw [a.agrees packet member p inside,b.agrees packet ((same packet).mp member) p inside]
  · exact (assemble_outside _ p (fun packet member hit => covers ⟨packet,member,hit⟩)).trans
      (assemble_outside _ p (fun packet member hit => covers ⟨packet,(same packet).mpr member,hit⟩)).symm

theorem OverlapSignalSchedule.predictCell_exact (schedule : OverlapSignalSchedule) (packet : RightSignal)
    (member : packet ∈ schedule.packets) :
    evolve highLife packet.time schedule.decode packet.site = packet.predictCell :=
  packet.predictCell_local schedule.decode (fun p lo hi => schedule.agrees packet member p ⟨lo,hi⟩)

theorem OverlapSignalSchedule.observe_exact (schedule : OverlapSignalSchedule) (packet : RightSignal)
    (member : packet ∈ schedule.packets) :
    packet.observe (evolve highLife packet.time schedule.decode) = packet.payload :=
  packet.observe_local schedule.decode (fun p lo hi => schedule.agrees packet member p ⟨lo,hi⟩)

private def checkPairs {α : Type} (test : α → α → Bool) : List α → Bool
  | [] => true
  | first::rest => (rest.all (test first)) && checkPairs test rest

private theorem checkPairs_exact {α : Type} (packet : α → RightSignal) (test : α → α → Bool)
    (sound : ∀ a b, test a b = true ↔ (packet a).Compatible (packet b)) (inputs : List α) :
    checkPairs test inputs = true ↔ (inputs.map packet).Pairwise RightSignal.Compatible := by
  rw [List.pairwise_map]
  induction inputs with
  | nil => simp [checkPairs]
  | cons first rest ih =>
    simp only [checkPairs,Bool.and_eq_true,List.all_eq_true,sound,ih,List.pairwise_cons]

private def compileUsing {α : Type} (packet : α → RightSignal) (test : α → α → Bool)
    (sound : ∀ a b, test a b = true ↔ (packet a).Compatible (packet b))
    (inputs : List α) : Option OverlapSignalSchedule :=
  if valid : checkPairs test inputs = true then
    some ⟨inputs.map packet,(checkPairs_exact packet test sound inputs).mp valid⟩
  else none

private theorem compileUsing_exact {α : Type} (packet : α → RightSignal) (test : α → α → Bool)
    (sound : ∀ a b, test a b = true ↔ (packet a).Compatible (packet b)) (inputs : List α) :
    (∃ schedule, compileUsing packet test sound inputs = some schedule ∧ schedule.packets = inputs.map packet) ↔
      ∃ seed : Config, ∀ p ∈ inputs.map packet, p.Agrees seed := by
  rw [common_seed_iff]
  unfold compileUsing
  split
  · rename_i valid
    exact ⟨fun _ => (checkPairs_exact packet test sound inputs).mp valid,
      fun _ => ⟨_,rfl,rfl⟩⟩
  · rename_i invalid
    exact ⟨fun ⟨_,failure,_⟩ => by contradiction,
      fun ok => False.elim (invalid ((checkPairs_exact packet test sound inputs).mpr ok))⟩

def OverlapSignalSchedule.compile (packets : List RightSignal) : Option OverlapSignalSchedule :=
  compileUsing id RightSignal.checkOverlap RightSignal.checkOverlap_exact packets

theorem OverlapSignalSchedule.compile_exact (packets : List RightSignal) :
    (∃ schedule, compile packets = some schedule ∧ schedule.packets = packets) ↔
      ∃ seed : Config, ∀ packet ∈ packets, packet.Agrees seed := by
  simpa only [compile,List.map_id] using
    compileUsing_exact id RightSignal.checkOverlap RightSignal.checkOverlap_exact packets

/-- A request in a common block coordinate system. All requests in the
shared compiler receive the same label function in that coordinate system. -/
structure SharedSignalRequest where
  startBlock : Int
  time : Nat
  payload : Bool

def SharedSignalRequest.packet (request : SharedSignalRequest) (offset : Int) (labels : Int → Bool) : RightSignal :=
  ⟨offset+4*request.startBlock,request.time,request.payload,fun j => labels (request.startBlock+j)⟩

def SharedSignalRequest.checkOverlap (a b : SharedSignalRequest) : Bool :=
  let base := max (4*a.startBlock) (4*b.startBlock)
  let stop := min (4*a.startBlock+2*(a.time : Int)) (4*b.startBlock+2*(b.time : Int))
  if base ≤ stop then
    (if base = 4*a.startBlock then a.payload else false) ==
      (if base = 4*b.startBlock then b.payload else false)
  else true

theorem SharedSignalRequest.checkOverlap_exact (offset : Int) (labels : Int → Bool)
    (a b : SharedSignalRequest) :
    a.checkOverlap b = true ↔ (a.packet offset labels).Compatible (b.packet offset labels) := by
  let first := a.packet offset labels
  let second := b.packet offset labels
  have aligned : first.origin%4 = second.origin%4 := by
    change (offset+4*a.startBlock)%4 = (offset+4*b.startBlock)%4
    omega
  have shared (j : Int) : alignedLabel first (lower first second) j = alignedLabel second (lower first second) j := by
    change labels (a.startBlock+((lower first second-(offset+4*a.startBlock))/4+j)) =
      labels (b.startBlock+((lower first second-(offset+4*b.startBlock))/4+j))
    exact congrArg labels (by omega)
  rw [aligned_overlap _ _ aligned]
  change a.checkOverlap b = true ↔
    (lower first second ≤ upper first second → guard first (lower first second) = guard second (lower first second)) ∧ _
  have base : lower first second = offset+max (4*a.startBlock) (4*b.startBlock) := by
    change max (offset+4*a.startBlock) (offset+4*b.startBlock) = _
    omega
  have stop : upper first second =
      offset+min (4*a.startBlock+2*(a.time : Int)) (4*b.startBlock+2*(b.time : Int)) := by
    change min (offset+4*a.startBlock+2*(a.time : Int)) (offset+4*b.startBlock+2*(b.time : Int)) = _
    omega
  have cancel (x y : Int) : offset+x = offset+y ↔ x = y := by omega
  constructor
  · intro good
    refine ⟨fun meets => ?_,fun j _ _ => shared j⟩
    rw [base,stop] at meets
    have inRange : max (4*a.startBlock) (4*b.startBlock) ≤
        min (4*a.startBlock+2*(a.time : Int)) (4*b.startBlock+2*(b.time : Int)) := by omega
    simp only [checkOverlap,if_pos inRange,beq_iff_eq] at good
    rw [guard,guard,base]
    simpa only [first,second,packet,cancel] using good
  · rintro ⟨guardSame,_⟩
    unfold checkOverlap
    dsimp only
    split
    · rename_i inRange
      have meets : lower first second ≤ upper first second := by rw [base,stop]; omega
      have same := guardSame meets
      rw [guard,guard,base] at same
      simpa only [first,second,packet,cancel,beq_iff_eq] using same
    · rfl

/-- Keep the common label identity attached after admission, so a
subsequent join can also avoid evaluating the labels. -/
structure SharedOverlapSchedule (offset : Int) (labels : Int → Bool) where
  requests : List SharedSignalRequest
  compatible : (requests.map (fun r => r.packet offset labels)).Pairwise RightSignal.Compatible

def SharedOverlapSchedule.toSchedule {offset : Int} {labels : Int → Bool}
    (schedule : SharedOverlapSchedule offset labels) : OverlapSignalSchedule :=
  ⟨schedule.requests.map (fun r => r.packet offset labels),schedule.compatible⟩

def SharedOverlapSchedule.compile (offset : Int) (labels : Int → Bool)
    (requests : List SharedSignalRequest) : Option (SharedOverlapSchedule offset labels) :=
  if valid : checkPairs SharedSignalRequest.checkOverlap requests = true then
    some ⟨requests,(checkPairs_exact _ _ (SharedSignalRequest.checkOverlap_exact offset labels) requests).mp valid⟩
  else none

private def sharedCross {offset : Int} {labels : Int → Bool} (left right : SharedOverlapSchedule offset labels) :
    Bool :=
  left.requests.all fun a => right.requests.all (a.checkOverlap ·)

private theorem sharedCross_exact {offset : Int} {labels : Int → Bool}
    (left right : SharedOverlapSchedule offset labels) :
    sharedCross left right = true ↔
      ∀ a ∈ left.toSchedule.packets, ∀ b ∈ right.toSchedule.packets, a.Compatible b := by
  simp only [sharedCross,List.all_eq_true,SharedOverlapSchedule.toSchedule,List.forall_mem_map,
    SharedSignalRequest.checkOverlap_exact offset labels]

def SharedOverlapSchedule.tryMerge {offset : Int} {labels : Int → Bool}
    (left right : SharedOverlapSchedule offset labels) : Option (SharedOverlapSchedule offset labels) :=
  if cross : sharedCross left right = true then
    some ⟨left.requests++right.requests,by
      rw [List.map_append,List.pairwise_append]
      exact ⟨left.compatible,right.compatible,(sharedCross_exact _ _).mp cross⟩⟩
  else none

theorem SharedOverlapSchedule.tryMerge_exact {offset : Int} {labels : Int → Bool}
    (left right : SharedOverlapSchedule offset labels) :
    (∃ merged, left.tryMerge right = some merged ∧ merged.requests = left.requests++right.requests) ↔
      ∃ seed : Config, ∀ packet ∈ left.toSchedule.packets++right.toSchedule.packets, packet.Agrees seed := by
  rw [common_seed_iff,List.pairwise_append]
  unfold tryMerge
  split
  · rename_i valid
    exact ⟨fun _ => ⟨left.compatible,right.compatible,(sharedCross_exact _ _).mp valid⟩,fun _ => ⟨_,rfl,rfl⟩⟩
  · rename_i invalid
    exact ⟨fun ⟨_,failure,_⟩ => by contradiction,
      fun ⟨_,_,cross⟩ => False.elim (invalid ((sharedCross_exact _ _).mpr cross))⟩

/-- Admission takes only geometry and payload checks. It never calls
the shared label source, even for an arbitrarily long overlap. -/
def OverlapSignalSchedule.compileShared (offset : Int) (labels : Int → Bool)
    (requests : List SharedSignalRequest) : Option OverlapSignalSchedule :=
  (SharedOverlapSchedule.compile offset labels requests).map SharedOverlapSchedule.toSchedule

theorem OverlapSignalSchedule.compileShared_exact (offset : Int) (labels : Int → Bool)
    (requests : List SharedSignalRequest) :
    (∃ schedule, compileShared offset labels requests = some schedule ∧
      schedule.packets = requests.map (fun r => r.packet offset labels)) ↔
      ∃ seed : Config, ∀ packet ∈ requests.map (fun r => r.packet offset labels), packet.Agrees seed := by
  have same : compileShared offset labels requests =
      compileUsing (fun request => request.packet offset labels) SharedSignalRequest.checkOverlap
        (SharedSignalRequest.checkOverlap_exact offset labels) requests := by
    unfold compileShared SharedOverlapSchedule.compile compileUsing
    split <;> rfl
  rw [same]
  exact compileUsing_exact _ _ (SharedSignalRequest.checkOverlap_exact offset labels) requests

def OverlapSignalSchedule.Cross (left right : OverlapSignalSchedule) : Prop :=
  ∀ a ∈ left.packets, ∀ b ∈ right.packets, a.Compatible b

def OverlapSignalSchedule.merge (left right : OverlapSignalSchedule)
    (cross : left.Cross right) : OverlapSignalSchedule :=
  ⟨left.packets++right.packets,List.pairwise_append.mpr ⟨left.compatible,right.compatible,cross⟩⟩

theorem OverlapSignalSchedule.merge_assoc (a b c : OverlapSignalSchedule)
    (ab : a.Cross b) (bc : b.Cross c) (ab_c : (a.merge b ab).Cross c) (a_bc : a.Cross (b.merge c bc)) :
    (a.merge b ab).merge c ab_c = a.merge (b.merge c bc) a_bc := by
  have packets : ((a.merge b ab).merge c ab_c).packets = (a.merge (b.merge c bc) a_bc).packets :=
    List.append_assoc _ _ _
  generalize (a.merge b ab).merge c ab_c = left at packets ⊢
  generalize a.merge (b.merge c bc) a_bc = right at packets ⊢
  cases left
  cases right
  cases packets
  rfl

private def testCross (left right : OverlapSignalSchedule) : Bool :=
  left.packets.all fun a => right.packets.all (a.checkOverlap ·)

private theorem testCross_exact (left right : OverlapSignalSchedule) :
    testCross left right = true ↔ left.Cross right := by
  simp only [testCross,OverlapSignalSchedule.Cross,List.all_eq_true,RightSignal.checkOverlap_exact]

/-- Reuse the admission certificates of both inputs and check only
the pairs that cross the join. -/
def OverlapSignalSchedule.tryMerge (left right : OverlapSignalSchedule) : Option OverlapSignalSchedule :=
  if cross : testCross left right = true then some (left.merge right ((testCross_exact _ _).mp cross)) else none

theorem OverlapSignalSchedule.tryMerge_exact (left right : OverlapSignalSchedule) :
    (∃ merged, left.tryMerge right = some merged ∧ merged.packets = left.packets++right.packets) ↔
      ∃ seed : Config, ∀ packet ∈ left.packets++right.packets, packet.Agrees seed := by
  rw [common_seed_iff,List.pairwise_append]
  unfold tryMerge
  split
  · rename_i valid
    exact ⟨fun _ => ⟨left.compatible,right.compatible,(testCross_exact _ _).mp valid⟩,
      fun _ => ⟨_,rfl,rfl⟩⟩
  · rename_i invalid
    exact ⟨fun ⟨_,failure,_⟩ => by contradiction,
      fun ⟨_,_,cross⟩ => False.elim (invalid ((testCross_exact _ _).mpr cross))⟩

theorem receiver_only_witness :
    ∃ (a b : RightSignal) (seed : Config),
      0 < a.time ∧ 0 < b.time ∧ ¬ a.Compatible b ∧
      a.observe (evolve highLife a.time seed) = a.payload ∧
      b.observe (evolve highLife b.time seed) = b.payload := by
  let a : RightSignal := ⟨0,3,false,fun _ => false⟩
  let b : RightSignal := ⟨1,1,false,fun _ => false⟩
  refine ⟨a,b,a.emit,by decide,by decide,fun same => ?_,?_,?_⟩
  · have reject : a.checkOverlap b = false := by decide +kernel
    rw [(RightSignal.checkOverlap_exact _ _).mpr same] at reject
    contradiction
  · exact a.observe_local a.emit (fun _ _ _ => rfl)
  · decide +kernel

end CVLab.PeriodicColumns.HighLifeStripeOscillator

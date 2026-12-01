import CVLab.AdaptiveExteriorBand
import CVLab.SlidingRankScan

namespace CVLab.CausalColumnSeam.ExteriorCut

open QuietProbe (bankGuard deadDeadline deadlineRows deadlineRows_exact slotDeadlines_exact)

private theorem quietRule (high : Bool) : probeRule high false 0 = false := by cases high <;> decide

private theorem supportedRule (high : Bool) : probeRule high = life ∨ probeRule high = highLife := by
  cases high
  · exact .inl rfl
  · exact .inr rfl

def clearAt (high : Bool) (phase : Nat) (line : Int → Bool) (rows : Int → Row width) (y : Int) : Bool :=
  cleared (evaluate (probeRule high) phase (window phase line y) (window phase rows y))

def frontAt (high : Bool) (phase : Nat) (line : Int → Bool) (rows : Int → Row width) (y : Int) : Bool :=
  front (probeRule high) phase (window phase line y) (window phase rows y)

def physical (q : QuietProbe.Observation span) (high : Bool) (phase : Nat) (origin : Int)
    (line : Int → Bool) (rows : Int → Row width) : Prop :=
  (∀ j, q.inCone origin j → clearAt high phase line rows j = true) ∧
    evolve (probeRule high) (phase+q.delay) (seed line rows) ((phase : Int)+(q.delay : Int),origin+(q.center : Int)) = q.live

theorem physical_exact (q : QuietProbe.Observation span) (high : Bool) (phase : Nat) (origin : Int)
    (line : Int → Bool) (rows : Int → Row width) :
    physical q high phase origin line rows ↔ q.satisfied
      (fun i => clearAt high phase line rows (origin+(i : Int)))
      (fun i => frontAt high phase line rows (origin+(i : Int))) := by
  let rule := probeRule high
  let center := origin+(q.center : Int)
  let state := evolve rule phase (seed line rows)
  let alive := fun i : Nat => frontAt high phase line rows (origin+(i : Int))
  let found := evolve rule (phase+q.delay) (seed line rows) ((phase : Int)+(q.delay : Int),center)
  let Clear := ∀ j, q.inCone origin j → clearAt high phase line rows j = true
  have ranges : Clear ↔ ∀ i, q.lo ≤ i → i ≤ q.hi → clearAt high phase line rows (origin+(i : Int)) = true :=
    q.quantify_cone origin _
  have trueRead (before : Clear) : found = true ↔ ∀ i, q.lo ≤ i → i ≤ q.hi → alive i = true := by
    have valid : CutClear state phase q.delay center := by
      intro x j ahead _ lo hi
      exact (cleared_exact rule (quietRule high) phase line rows j).mp (before j ⟨lo,hi⟩) _ ahead
    have read := clear_after_evolve rule (supportedRule high) (seed line rows) phase q.delay phase center valid
    have frontier (j : Int) : state ((phase : Int),j) = frontAt high phase line rows j := by
      symm
      unfold frontAt front
      simpa only [Fin.val_zero,Int.natCast_zero,Int.add_zero] using
        evaluate_exact rule phase line rows j (0 : Fin (width+1))
    simpa only [state,frontier] using read.trans (show
      (∀ j, center-(q.delay : Int) ≤ j → j ≤ center+(q.delay : Int) → state ((phase : Int),j) = true) ↔ _
      from by simpa only [frontier,QuietProbe.Observation.inCone,and_imp,center,alive] using
        q.quantify_cone origin (fun j => frontAt high phase line rows j = true))
  have read (before : Clear) : found = q.live ↔
      if q.live then (∀ i, q.lo ≤ i → i ≤ q.hi → alive i = true)
      else (∃ i, q.lo ≤ i ∧ i ≤ q.hi ∧ alive i = false) := by
    cases wants : q.live with
    | true => simpa only [if_true] using trueRead before
    | false =>
      simp only [Bool.false_eq_true,if_false,← QuietProbe.false_in_interval q alive,← trueRead before]
      cases found <;> simp
  exact ⟨fun ⟨before,ans⟩ => ⟨ranges.mp before,(read before).mp ans⟩,
    fun ⟨before,ans⟩ => ⟨ranges.mpr before,(read (ranges.mpr before)).mpr ans⟩⟩

theorem clearAt_later (high : Bool) (phase elapsed : Nat) (line : Int → Bool) (rows : Int → Row width) (y : Int)
    (clearedBefore : ∀ j, y-(elapsed : Int) ≤ j → j ≤ y+(elapsed : Int) → clearAt high phase line rows j = true) :
    clearAt high (phase+elapsed) line rows y = true := by
  let rule := probeRule high
  apply (cleared_exact rule (quietRule high) (phase+elapsed) line rows y).mpr
  intro x ahead
  have empty (n : Nat) : evolve rule n emptyConfig = emptyConfig := by
    induction n with
    | zero => rfl
    | succ n earlier => rw [evolve,earlier,step_empty rule (quietRule high)]
  rw [evolve_add,← show evolve rule elapsed emptyConfig (x,y) = false by rw [empty]; rfl]
  apply evolve_local
  intro p nearby
  exact (cleared_exact rule (quietRule high) phase line rows p.2).mp
    (clearedBefore p.2 (by omega) (by omega)) p.1 (by omega)

def earlierObservation (q : QuietProbe.Observation span) (elapsed : Nat)
    (left : q.delay+elapsed ≤ q.center) (right : q.center+(q.delay+elapsed) < span) : QuietProbe.Observation span :=
  ⟨q.center,q.delay+elapsed,q.live,left,right⟩

/-- A request can use an earlier cut without changing its physical
    observable if that cut's wider clearance interval is supplied. -/
theorem physical_earlier_iff (q : QuietProbe.Observation span) (high : Bool) (phase elapsed : Nat) (origin : Int)
    (line : Int → Bool) (rows : Int → Row width)
    (left : q.delay+elapsed ≤ q.center) (right : q.center+(q.delay+elapsed) < span)
    (clearedBefore : ∀ j, (earlierObservation q elapsed left right).inCone origin j → clearAt high phase line rows j = true) :
    physical (earlierObservation q elapsed left right) high phase origin line rows ↔
      physical q high (phase+elapsed) origin line rows := by
  have later : ∀ j, q.inCone origin j → clearAt high (phase+elapsed) line rows j = true := by
    intro j within
    apply clearAt_later
    intro y lo hi
    apply clearedBefore
    unfold QuietProbe.Observation.inCone at within ⊢
    simp only [earlierObservation,Int.natCast_add]
    omega
  unfold physical
  rw [and_iff_right clearedBefore,and_iff_right later]
  simp only [earlierObservation,Int.natCast_add]
  have time : phase+(q.delay+elapsed) = phase+elapsed+q.delay := by omega
  have column : (phase : Int)+((q.delay : Int)+(elapsed : Int)) = (phase : Int)+(elapsed : Int)+(q.delay : Int) := by omega
  rw [time,column]

/-- Each slot group has a prescribed cut time at most `depth`. The last
    group is the coordinate maximized in the conditional table. -/
structure Bank (depth tracked span : Nat) where
  time : Fin (tracked+1) → Fin (depth+1)
  requests : Fin (tracked+1) → List (QuietProbe.Observation span)

private def laterPhase (a b : Fin (depth+1)) : Fin (depth+1) :=
  if a.val ≤ b.val then b else a

def Bank.maxPhase (bank : Bank depth tracked span) : Fin (depth+1) :=
  (List.finRange (tracked+1)).foldr (fun j later => laterPhase (bank.time j) later) 0

theorem Bank.time_le_maxPhase (bank : Bank depth tracked span) (stage : Fin (tracked+1)) :
    (bank.time stage).val ≤ bank.maxPhase.val := by
  have inList (stages : List (Fin (tracked+1))) (present : stage ∈ stages) :
      (bank.time stage).val ≤ (stages.foldr (fun j later => laterPhase (bank.time j) later) 0).val := by
    induction stages with
    | nil => contradiction
    | cons j rest earlier =>
      simp only [List.mem_cons] at present
      rw [List.foldr_cons,laterPhase]
      split
      · rename_i fits
        rcases present with rfl | member
        · exact fits
        · exact earlier member
      · rename_i bigger
        rcases present with rfl | member
        · exact Nat.le_refl _
        · exact Nat.le_trans (earlier member) (by omega)
  exact inList _ (mem_finRange stage)

private def crop (phase : Fin (depth+1)) (frame : ConditionalRanks.State (2^width) (2*depth+1))
    (j : Fin (1+2*phase.val)) : Row width :=
  frame ⟨depth-phase.val+j.val,by have a := j.isLt; have b := phase.isLt; omega⟩

private def values (phase : Fin (depth+1)) (high : Bool) (origin : Int) (line : Int → Bool)
    (i : Nat) (frame : ConditionalRanks.State (2^width) (2*depth+1)) : Vector Bool (width+1) :=
  evaluate (probeRule high) phase.val (window phase.val line (origin+(i : Int))) (crop phase frame)

private theorem shared_values (phase peak : Fin (depth+1)) (fits : phase.val ≤ peak.val)
    (high : Bool) (origin : Int) (line : Int → Bool) (i : Nat)
    (frame : ConditionalRanks.State (2^width) (2*depth+1)) :
    (MovingBand.layer (MovingBand.windowTrace (probeRule high) peak.val
      (window peak.val line (origin+(i : Int))) (crop peak frame))
      ⟨phase.val,by omega⟩).get 0 = values phase high origin line i frame := by
  rw [MovingBand.windowTrace_layer _ (quietRule high)]
  have seam : (fun j : Fin (1+2*phase.val) => window peak.val line (origin+(i : Int))
      ⟨peak.val-phase.val+j.val,by omega⟩) = window phase.val line (origin+(i : Int)) := by
    funext j
    unfold window
    congr 1
    change origin+(i : Int)-(peak.val : Int)+((peak.val-phase.val+j.val : Nat) : Int) =
      origin+(i : Int)-(phase.val : Int)+(j.val : Int)
    omega
  have exterior : (fun j : Fin (1+2*phase.val) => crop peak frame
      ⟨peak.val-phase.val+j.val,by omega⟩) = crop phase frame := by
    funext j
    apply congrArg frame
    apply Fin.ext
    have peakFits := peak.isLt
    change depth-peak.val+(peak.val-phase.val+j.val) = depth-phase.val+j.val
    omega
  rw [seam,exterior]
  rfl

private def buildGate (queries : List (QuietProbe.Observation span)) (i : Nat)
    (checks : Bool × Bool) : ConditionalRanks.Gate :=
  ⟨if bankGuard queries checks.1 checks.2 i then some checks.2 else none,deadDeadline queries i⟩

private abbrev WindowReader (width : Nat) :=
  (depth : Nat) → (Fin (1+2*depth) → Bool) → (Fin (1+2*depth) → Row width) →
    Fin (depth+1) → Bool × Bool

private def adaptiveRead (high : Bool) : WindowReader width := fun depth seam rows =>
  let history := MovingBand.adaptiveWindow (probeRule high) depth seam rows
  fun phase =>
    let cell := history.layer phase
    (cell.isClear 0,cell.front 0)

private def fixedRead (high : Bool) : WindowReader width := fun depth seam rows =>
  let history := MovingBand.windowTrace (probeRule high) depth seam rows
  fun phase =>
    let cell := (MovingBand.layer history phase).get 0
    (cleared cell,cell.get 0)

private theorem adaptiveRead_eq (high : Bool) : adaptiveRead (width := width) high = fixedRead high := by
  funext depth seam rows phase
  simp only [adaptiveRead,fixedRead,MovingBand.CompactRaster.clear_expand,MovingBand.CompactRaster.front_expand,
    MovingBand.adaptiveWindow_exact _ (quietRule high)]
  rfl

private def Bank.scriptFrom (bank : Bank depth tracked span) (origin : Int) (line : Int → Bool)
    (evaluate : WindowReader width) : ConditionalRanks.Script (2^width) (2*depth) tracked :=
  let peak := bank.maxPhase
  fun i target tag =>
    let frame := ConditionalRanks.frame target tag
    let reads := evaluate peak.val (window peak.val line (origin+(i : Int))) (crop peak frame)
    let check := fun stage =>
      let phase : Fin (peak.val+1) := ⟨(bank.time stage).val,by have := bank.time_le_maxPhase stage; omega⟩
      buildGate (bank.requests stage) i (reads phase)
    (fun j => check j.castSucc,check (Fin.last tracked))

def Bank.script (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) :
    ConditionalRanks.Script (2^width) (2*depth) tracked :=
  bank.scriptFrom origin line (adaptiveRead high)

/-- The fixed trace also serves small concrete certificates evaluated by
    kernel reduction, for which shape changes add conversion work. -/
def Bank.scriptFixed (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) :
    ConditionalRanks.Script (2^width) (2*depth) tracked :=
  bank.scriptFrom origin line (fixedRead high)

theorem Bank.script_eq_fixed (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool)
    (width : Nat) : bank.script high origin line width = bank.scriptFixed high origin line width := by
  simp only [script,scriptFixed,adaptiveRead_eq]

def sampled (depth : Nat) (origin : Int) (rows : Int → Row width) (i : Nat) : Row width := rows (origin-(depth : Int)+(i : Int))

private theorem crop_sample (phase : Fin (depth+1)) (origin : Int) (rows : Int → Row width) (i : Nat) :
    crop phase (ConditionalRanks.boundary (sampled depth origin rows) (2*depth+1) i) =
      window phase.val rows (origin+(i : Int)) := by
  funext j
  have bound := phase.isLt
  unfold crop ConditionalRanks.boundary sampled window
  congr 1
  simp only [Int.natCast_add,Fin.val_mk]
  omega

def rankAt (ranks : ConditionalRanks.Thresholds tracked × Nat) (phase : Fin (tracked+1)) : Nat :=
  if earlier : phase.val < tracked then ranks.1 ⟨phase.val,earlier⟩ else ranks.2

@[simp] theorem rankAt_castSucc (ranks : ConditionalRanks.Thresholds tracked × Nat) (j : Fin tracked) :
    rankAt ranks j.castSucc = ranks.1 j := dif_pos j.isLt

@[simp] theorem rankAt_last (ranks : ConditionalRanks.Thresholds tracked × Nat) :
    rankAt ranks (Fin.last tracked) = ranks.2 := dif_neg (Nat.lt_irrefl _)

theorem rankAt_step (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool)
    (rows : Nat → Row width) (stage : Fin (tracked+1)) (n : Nat) :
    rankAt (ConditionalRanks.run (bank.script high origin line width) rows (n+1)) stage =
      (buildGate (bank.requests stage) n
        (let cell := values (bank.time stage) high origin line n (ConditionalRanks.boundary rows (2*depth+1) n)
         (cleared cell,cell.get 0))).advance n
        (rankAt (ConditionalRanks.run (bank.script high origin line width) rows n) stage) := by
  rw [bank.script_eq_fixed]
  cases stage using Fin.lastCases <;>
    simp only [ConditionalRanks.run,rankAt_last,rankAt_castSucc,ConditionalRanks.streamGate,
      Bank.scriptFixed,Bank.scriptFrom,fixedRead,ConditionalRanks.frame_reads,
      shared_values _ _ (bank.time_le_maxPhase _)]

/-- Before a cut's shorter window has passed the start of the stored
    boundary, that cut's entire rank is determined by the boundary. -/
theorem rankAt_fixed_short_prefix (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool)
    (rows other : Nat → Row width) (stage : Fin (tracked+1)) (n : Nat)
    (short : n ≤ depth-(bank.time stage).val)
    (same : ConditionalRanks.boundary rows (2*depth) n = ConditionalRanks.boundary other (2*depth) n) :
    rankAt (ConditionalRanks.run (bank.script high origin line width) rows n) stage =
      rankAt (ConditionalRanks.run (bank.script high origin line width) other n) stage := by
  have windows (i : Nat) (before : i < n) :
      crop (bank.time stage) (ConditionalRanks.boundary rows (2*depth+1) i) =
        crop (bank.time stage) (ConditionalRanks.boundary other (2*depth+1) i) := by
    funext j
    let k := i+(depth-(bank.time stage).val+j.val)
    have phase := (bank.time stage).isLt
    have size := j.isLt
    have within : n ≤ k ∧ k < n+2*depth := by dsimp [k]; omega
    have reads := congrFun same (⟨k-n,by omega⟩ : Fin (2*depth))
    change rows (n+(k-n)) = other (n+(k-n)) at reads
    change rows k = other k
    rwa [show n+(k-n) = k by omega] at reads
  clear short same
  induction n with
  | zero => rfl
  | succ n earlier =>
    rw [rankAt_step,rankAt_step,earlier (fun i h => windows i (by omega))]
    unfold values
    rw [windows n (by omega)]

private theorem run_sampled (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool)
    (rows : Int → Row width) (phase : Fin (tracked+1)) (n : Nat) :
    rankAt (ConditionalRanks.run (bank.script high origin line width) (sampled depth origin rows) n) phase =
      QuietProbe.runRows (deadlineRows
        (fun i _ _ _ => bankGuard (bank.requests phase) (clearAt high (bank.time phase).val line rows (origin+(i : Int)))
          (frontAt high (bank.time phase).val line rows (origin+(i : Int))) i)
        (fun i _ _ _ => frontAt high (bank.time phase).val line rows (origin+(i : Int)))
        (deadDeadline (bank.requests phase))) (fun _ => 0) n := by
  induction n with
  | zero =>
    cases phase using Fin.lastCases <;>
      simp only [rankAt_last,rankAt_castSucc,ConditionalRanks.run,QuietProbe.runRows]
  | succ n previous =>
    rw [rankAt_step,QuietProbe.runRows,← previous]
    simp only [values,crop_sample]
    rfl

theorem bank_stage_exact (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool)
    (rows : Int → Row width) (phase : Fin (tracked+1)) :
    0 < rankAt (ConditionalRanks.run (bank.script high origin line width) (sampled depth origin rows) span) phase ↔
      ∀ q ∈ bank.requests phase, physical q high (bank.time phase).val origin line rows := by
  rw [run_sampled,deadlineRows_exact,slotDeadlines_exact]
  exact forall_congr' (fun q => forall_congr' (fun _ => (physical_exact q high (bank.time phase).val origin line rows).symm))

theorem bank_run_exact (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool)
    (rows : Int → Row width) :
    (∀ phase, 0 < rankAt (ConditionalRanks.run (bank.script high origin line width) (sampled depth origin rows) span) phase) ↔
      ∀ phase, ∀ q ∈ bank.requests phase, physical q high (bank.time phase).val origin line rows := by
  exact forall_congr' (bank_stage_exact bank high origin line rows)

def place (depth span : Nat) (origin : Int) (rows : Nat → Row width) (j : Int) : Row width :=
  if origin-(depth : Int) ≤ j ∧ j < origin+(span : Int)+(depth : Int) then
    rows (j-origin+(depth : Int)).toNat
  else ⟨0,Nat.two_pow_pos width⟩

theorem place_support (depth span : Nat) (origin : Int) (rows : Nat → Row width)
    (j : Int) (outside : j < origin-(depth : Int) ∨ origin+(span : Int)+(depth : Int) ≤ j) :
    (place depth span origin rows j).val = 0 := by
  unfold place
  rw [if_neg (by omega)]

theorem sample_place (depth span : Nat) (origin : Int) (rows : Nat → Row width)
    (i : Nat) (fits : i < span+2*depth) : sampled depth origin (place depth span origin rows) i = rows i := by
  unfold sampled place
  rw [if_pos (by omega),show (origin-(depth : Int)+(i : Int)-origin+(depth : Int)).toNat = i by omega]

def Bank.accepts (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) : Bool :=
  ConditionalRanks.hasScore (ConditionalRanks.scan (ConditionalRanks.sliding (2^width) (2*depth)) (bank.script high origin line width) (span+2) span)

def Bank.Holds (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool) (rows : Int → Row width) : Prop :=
  ∀ phase, ∀ q ∈ bank.requests phase, physical q high (bank.time phase).val origin line rows

/-- Verify one given exterior by local replay, without building the
    boundary search table. -/
def Bank.verify (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool)
    (rows : Int → Row width) : Bool :=
  let ranks := ConditionalRanks.run (bank.script high origin line width) (sampled depth origin rows) span
  (List.finRange (tracked+1)).all fun phase => 0 < rankAt ranks phase

theorem Bank.verify_exact (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool)
    (rows : Int → Row width) : bank.verify high origin line rows = true ↔ bank.Holds high origin line rows := by
  simp only [verify,List.all_eq_true,mem_finRange,true_implies,decide_eq_true_eq]
  exact bank_run_exact bank high origin line rows

private theorem all_ranks (ranks : ConditionalRanks.Thresholds tracked × Nat) :
    (∀ j, 0 < rankAt ranks j) ↔ (∀ j, 0 < ranks.1 j) ∧ 0 < ranks.2 := by
  constructor
  · intro all
    exact ⟨fun j => by simpa only [rankAt_castSucc] using all j.castSucc,
      by simpa only [rankAt_last] using all (Fin.last tracked)⟩
  · rintro ⟨early,late⟩ j
    cases j using Fin.lastCases with
    | last => simpa only [rankAt_last] using late
    | cast j => simpa only [rankAt_castSucc] using early j

theorem Bank.accepts_complete (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) :
    bank.accepts high origin line width = true ↔ ∃ rows : Int → Row width, bank.Holds high origin line rows := by
  rw [accepts,ConditionalRanks.hasScore_exact _ ⟨0,Nat.two_pow_pos width⟩ _ _ (by omega)]
  constructor
  · rintro ⟨stream,passes⟩
    let rows := place depth span origin stream
    have samplesMatch := ConditionalRanks.run_congr (bank.script high origin line width) _ stream span (sample_place depth span origin stream)
    exact ⟨rows,(bank_run_exact bank high origin line rows).mp
      (samplesMatch.symm ▸ (all_ranks _).mpr passes)⟩
  · rintro ⟨rows,valid⟩
    exact ⟨sampled depth origin rows,(all_ranks _).mp ((bank_run_exact bank high origin line rows).mpr valid)⟩

theorem Bank.accepts_supported (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat)
    (accepted : bank.accepts high origin line width = true) :
    ∃ rows : Int → Row width, bank.Holds high origin line rows ∧
      ∀ j, j < origin-(depth : Int) ∨ origin+(span : Int)+(depth : Int) ≤ j → (rows j).val = 0 := by
  obtain ⟨rows,holds⟩ := (bank.accepts_complete high origin line width).mp accepted
  let stream := sampled depth origin rows
  let clipped := place depth span origin stream
  have same := ConditionalRanks.run_congr (bank.script high origin line width) _ stream span (sample_place depth span origin stream)
  exact ⟨clipped,(bank_run_exact bank high origin line clipped).mp
    (same.symm ▸ (bank_run_exact bank high origin line rows).mpr holds),place_support depth span origin stream⟩

end CVLab.CausalColumnSeam.ExteriorCut

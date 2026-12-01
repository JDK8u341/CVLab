import CVLab.ExteriorCutBanks
import CVLab.SparseConditionalRanks
import CVLab.MovingConditionalRanks

namespace CVLab.CausalColumnSeam.ExteriorCut

private def distinctKeys : List Nat → List Nat
  | [] => []
  | key::rest =>
    let tail := distinctKeys rest
    if tail.contains key then tail else key::tail

private theorem mem_distinct (keys : List Nat) (k : Nat) : k ∈ distinctKeys keys ↔ k ∈ keys := by
  induction keys generalizing k with
  | nil => rfl
  | cons key rest ih =>
    by_cases older : key ∈ distinctKeys rest
    · have present := (ih key).mp older
      simp only [distinctKeys,List.contains_iff_mem,if_pos older,List.mem_cons,ih k]
      exact ⟨.inr,fun found => found.elim (fun eq => eq.symm ▸ present) id⟩
    · simp only [distinctKeys,List.contains_iff_mem,if_neg older,List.mem_cons,ih k]

private theorem distinct_length (keys : List Nat) : (distinctKeys keys).length ≤ keys.length := by
  induction keys with
  | nil => simp [distinctKeys]
  | cons key rest ih =>
    by_cases older : key ∈ distinctKeys rest <;>
      simp only [distinctKeys,List.contains_iff_mem,if_pos,if_neg,older,not_false_eq_true,List.length_cons] <;> omega

private theorem distinct_nodup (keys : List Nat) : (distinctKeys keys).Nodup := by
  induction keys with
  | nil => simp [distinctKeys]
  | cons key rest earlier =>
    by_cases older : key ∈ distinctKeys rest
    · simpa only [distinctKeys,List.contains_iff_mem,if_pos older] using earlier
    · simpa only [distinctKeys,List.contains_iff_mem,if_neg older,List.nodup_cons] using And.intro older earlier

private def deathKeys (bank : Bank depth tracked span) : List Nat :=
  (List.finRange tracked).flatMap fun stage =>
    ((bank.requests stage.castSucc).filter fun q => !q.live).map (·.lo + 2)

/-- The initial liveness check and the distinct positive deadlines
    appearing in the tracked groups. The maximized group carries no
    threshold index. -/
def Bank.thresholdKeys (bank : Bank depth tracked span) : List Nat := distinctKeys (1::deathKeys bank)

theorem Bank.thresholdKeys_bound (bank : Bank depth tracked span) :
    bank.thresholdKeys.length ≤ 1+(deathKeys bank).length := by
  simpa only [Bank.thresholdKeys,List.length_cons,Nat.add_comm] using distinct_length (1::deathKeys bank)

theorem Bank.thresholdKeys_nodup (bank : Bank depth tracked span) : bank.thresholdKeys.Nodup :=
  distinct_nodup _

private theorem has_one (bank : Bank depth tracked span) : 1 ∈ bank.thresholdKeys :=
  (mem_distinct _ _).mpr List.mem_cons_self

private theorem key_small (bank : Bank depth tracked span) (k : Nat) (mem : k ∈ bank.thresholdKeys) :
    k < span+2 := by
  have known := (mem_distinct _ _).mp mem
  simp only [List.mem_cons] at known
  rcases known with rfl|earlier
  · omega
  · obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp earlier
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hit
    have fits := q.rightFits
    unfold QuietProbe.Observation.lo
    omega

private theorem max_mem (keys : List Nat) (positive : 0 < keys.foldr max 0) :
    keys.foldr max 0 ∈ keys := by
  induction keys with
  | nil => simp at positive
  | cons first rest ih =>
    simp only [List.foldr_cons,List.mem_cons] at positive ⊢
    by_cases before : first ≤ rest.foldr max 0
    · rw [Nat.max_eq_right before] at positive ⊢
      exact .inr (ih positive)
    · exact .inl (Nat.max_eq_left (by omega))

private theorem bank_keeps_deadlines (bank : Bank depth tracked span) (high : Bool) (origin : Int)
    (line : Int → Bool) (width : Nat) :
    ConditionalRanks.Sparse.KeepsDeadlines bank.thresholdKeys (bank.script high origin line width) span := by
  intro i _ _ _ stage
  let qs := bank.requests stage.castSucc
  change QuietProbe.deadDeadline qs i = 0 ∨ QuietProbe.deadDeadline qs i ∈ bank.thresholdKeys
  by_cases zero : QuietProbe.deadDeadline qs i = 0
  · exact .inl zero
  · apply Or.inr
    apply (mem_distinct _ _).mpr
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨stage,mem_finRange _,?_⟩
    have positive : 0 < QuietProbe.deadDeadline qs i := by omega
    have hit := max_mem _ positive
    obtain ⟨q,there,chosen⟩ := List.mem_map.mp hit
    by_cases ends : (!q.live && (q.hi == i)) = true
    · have dead := (Bool.and_eq_true_iff.mp ends).1
      simp only [if_pos ends] at chosen
      exact List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨there,dead⟩,chosen⟩
    · have absent : 0 = QuietProbe.deadDeadline qs i := by simpa only [if_neg ends] using chosen
      exact False.elim (zero absent.symm)

def Bank.acceptsSparse (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) : Bool :=
  ConditionalRanks.Sparse.accepts bank.thresholdKeys (ConditionalRanks.sliding (2^width) (2*depth))
    (bank.script high origin line width) (span+2) span

theorem Bank.acceptsSparse_eq (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) :
    bank.acceptsSparse high origin line width = bank.accepts high origin line width :=
  ConditionalRanks.Sparse.accepts_eq _ _ _ _ _ (has_one bank) (key_small bank) (bank_keeps_deadlines bank high origin line width)

theorem Bank.acceptsSparse_exact (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) :
    bank.acceptsSparse high origin line width = true ↔ ∃ rows : Int → Row width, bank.Holds high origin line rows := by
  rw [bank.acceptsSparse_eq,bank.accepts_complete]

private structure DeathInterval where
  lo : Nat
  hi : Nat

private def trackedIntervals (bank : Bank depth tracked span) (stage : Fin tracked) : List DeathInterval :=
  ((bank.requests stage.castSucc).filter fun q => !q.live).map fun q => ⟨q.lo,q.hi⟩

private theorem mem_intervals (bank : Bank depth tracked span) (stage : Fin tracked) (range : DeathInterval) :
    range ∈ trackedIntervals bank stage ↔ ∃ q ∈ bank.requests stage.castSucc,
      q.live = false ∧ q.lo = range.lo ∧ q.hi = range.hi := by
  unfold trackedIntervals
  simp only [List.mem_map,List.mem_filter,Bool.not_eq_true']
  constructor
  · rintro ⟨q,⟨member,dead⟩,rfl⟩
    exact ⟨q,member,dead,rfl,rfl⟩
  · rintro ⟨q,member,dead,lo,hi⟩
    exact ⟨q,⟨member,dead⟩,by cases range; simp_all⟩

private def crossingKeys (events : List DeathInterval) (cut : Nat) : List Nat :=
  distinctKeys (1::((events.filter fun range => range.lo < cut && cut ≤ range.hi).map fun range => range.lo+2))

private theorem mem_crossingKeys (events : List DeathInterval) (cut k : Nat) :
    k ∈ crossingKeys events cut ↔ k = 1 ∨ ∃ range ∈ events, range.lo < cut ∧ cut ≤ range.hi ∧ k = range.lo+2 := by
  simp only [crossingKeys,mem_distinct,List.mem_cons,List.mem_filter,List.mem_map,Bool.and_eq_true_iff,decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨range,⟨member,lo,hi⟩,rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨range,member,lo,hi,rfl⟩
  · rintro (rfl | ⟨range,member,lo,hi,rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨range,⟨member,lo,hi⟩,rfl⟩

/-- The liveness test and the left endpoints of dead requests that have
    both a consumed row and an unconsumed row at the cut. -/
def Bank.crossingThresholds (bank : Bank depth tracked span) (stage : Fin tracked) (cut : Nat) : List Nat :=
  crossingKeys (trackedIntervals bank stage) cut

theorem Bank.crossingThresholds_exact (bank : Bank depth tracked span) (stage : Fin tracked) (cut k : Nat) :
    k ∈ bank.crossingThresholds stage cut ↔ k = 1 ∨ ∃ q ∈ bank.requests stage.castSucc,
      q.live = false ∧ q.lo < cut ∧ cut ≤ q.hi ∧ k = q.lo+2 := by
  rw [Bank.crossingThresholds,mem_crossingKeys]
  constructor
  · rintro (rfl | ⟨range,member,left,right,value⟩)
    · exact .inl rfl
    · obtain ⟨q,found,dead,lo,hi⟩ := (mem_intervals bank stage range).mp member
      exact .inr ⟨q,found,dead,by omega,by omega,by omega⟩
  · rintro (rfl | ⟨q,found,dead,left,right,rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨⟨q.lo,q.hi⟩,(mem_intervals bank stage _).mpr ⟨q,found,dead,rfl,rfl⟩,left,right,rfl⟩

theorem Bank.crossingThresholds_nodup (bank : Bank depth tracked span) (stage : Fin tracked) (cut : Nat) :
    (bank.crossingThresholds stage cut).Nodup :=
  distinct_nodup _

theorem Bank.crossingThresholds_final (bank : Bank depth tracked span) (stage : Fin tracked) :
    bank.crossingThresholds stage span = [1] := by
  have singleton (k : Nat) (member : k ∈ bank.crossingThresholds stage span) : k = 1 := by
    rcases (bank.crossingThresholds_exact stage span k).mp member with one|⟨q,_,_,_,before,_⟩
    · exact one
    · have fits := q.rightFits
      unfold QuietProbe.Observation.hi at before
      omega
  have live := (bank.crossingThresholds_exact stage span 1).mpr (.inl rfl)
  have unique := bank.crossingThresholds_nodup stage span
  cases e : bank.crossingThresholds stage span with
  | nil => simp [e] at live
  | cons head tail =>
    have head_one := singleton head (e ▸ List.mem_cons_self)
    subst head
    cases tail with
    | nil => rfl
    | cons value rest =>
      have mem : value ∈ bank.crossingThresholds stage span := by rw [e]; simp
      have atOne := singleton value mem
      subst value
      simp [e] at unique

private theorem cutoff_shape (gate : ConditionalRanks.Gate) (i cap out : Nat) :
    gate.cutoff i cap out = cap ∨ gate.cutoff i cap out = 1 ∨
      gate.cutoff i cap out = max 1 (max gate.deadline out) := by
  cases chosen : gate.pulse with
  | none => exact .inl (by simp [ConditionalRanks.Gate.cutoff,chosen])
  | some live =>
    have value : gate.cutoff i cap out =
        if !live && decide (max 1 (max gate.deadline out) ≤ i+2) then 1 else max 1 (max gate.deadline out) := by
      simp only [ConditionalRanks.Gate.cutoff,chosen]
    rw [value]
    split <;> simp

private theorem deadline_source (qs : List (QuietProbe.Observation span)) (i : Nat)
    (positive : 0 < QuietProbe.deadDeadline qs i) :
    ∃ q ∈ qs, q.live = false ∧ q.hi = i ∧ QuietProbe.deadDeadline qs i = q.lo+2 := by
  have hit := max_mem _ positive
  obtain ⟨q,member,chosen⟩ := List.mem_map.mp hit
  by_cases ends : (!q.live && (q.hi == i)) = true
  · obtain ⟨dead,atEnd⟩ := Bool.and_eq_true_iff.mp ends
    exact ⟨q,member,by simpa only [Bool.not_eq_true'] using dead,beq_iff_eq.mp atEnd,
      by simpa only [if_pos ends] using chosen.symm⟩
  · have zero : QuietProbe.deadDeadline qs i = 0 := by simpa only [if_neg ends] using chosen.symm
    omega

def Bank.crossingTuples (bank : Bank depth tracked span) (cut : Nat) : Nat :=
  ((List.finRange tracked).map fun stage => (bank.crossingThresholds stage cut).length).foldr (· * ·) 1

private def bankAlphabets (bank : Bank depth tracked span) : Nat → Vector ConditionalRanks.Moving.Alphabet tracked :=
  let intervals := Vector.ofFn (trackedIntervals bank)
  fun cut => Vector.ofFn fun stage => .ofList (crossingKeys (intervals.get stage) cut)

private theorem alphabet_keys (bank : Bank depth tracked span) (cut : Nat) (stage : Fin tracked) :
    ((bankAlphabets bank cut).get stage).keys = bank.crossingThresholds stage cut := by
  change ((Vector.ofFn fun j : Fin tracked =>
    ConditionalRanks.Moving.Alphabet.ofList
      (crossingKeys ((Vector.ofFn (trackedIntervals bank)).get j) cut))[stage.val]).keys = _
  rw [Vector.getElem_ofFn]
  change crossingKeys ((Vector.ofFn (trackedIntervals bank))[stage.val]) cut = _
  rw [Vector.getElem_ofFn,Bank.crossingThresholds]

private theorem crossing_compatible (bank : Bank depth tracked span) (high : Bool) (origin : Int)
    (line : Int → Bool) (width : Nat) :
    ConditionalRanks.Moving.Compatible (bankAlphabets bank) (bank.script high origin line width)
      (span+2) span := by
  intro i before target tag stage out available bound
  let gate := ((bank.script high origin line width) i target tag).1 stage
  let cut := gate.cutoff i (span+2) out
  have deadline : gate.deadline = QuietProbe.deadDeadline (bank.requests stage.castSucc) i := rfl
  change cut ≤ i+1 at bound
  rw [alphabet_keys] at available ⊢
  change cut ∈ bank.crossingThresholds stage i
  apply (bank.crossingThresholds_exact stage i cut).mpr
  rcases cutoff_shape gate i (span+2) out with invalid | unity | maximum
  · change cut = span+2 at invalid
    omega
  · exact .inl unity
  · change cut = max 1 (max gate.deadline out) at maximum
    by_cases one : max gate.deadline out ≤ 1
    · exact .inl (by rw [maximum,Nat.max_eq_left one])
    · rw [Nat.max_eq_right (by omega)] at maximum
      by_cases fromOut : gate.deadline ≤ out
      · rw [Nat.max_eq_right fromOut] at maximum
        rcases (bank.crossingThresholds_exact stage (i+1) out).mp available with identity|⟨q,member,dead,_,right,key⟩
        · exact .inl (maximum.trans identity)
        · exact .inr ⟨q,member,dead,by omega,by omega,maximum.trans key⟩
      · rw [Nat.max_eq_left (by omega),deadline] at maximum
        have positive : 0 < QuietProbe.deadDeadline (bank.requests stage.castSucc) i := by omega
        obtain ⟨q,member,dead,right,key⟩ := deadline_source _ _ positive
        exact .inr ⟨q,member,dead,by omega,by omega,maximum.trans key⟩

def Bank.acceptsMoving (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) : Bool :=
  ConditionalRanks.Moving.accepts (bankAlphabets bank)
    (ConditionalRanks.sliding (2^width) (2*depth)) (bank.script high origin line width) (span+2) span

theorem Bank.acceptsMoving_eq (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) :
    bank.acceptsMoving high origin line width = bank.accepts high origin line width := by
  refine ConditionalRanks.Moving.accepts_eq _ _ _ _ _ (by omega) ?_ (crossing_compatible bank high origin line width) ?_
  · intro i _ stage k member
    rw [alphabet_keys] at member
    rcases (bank.crossingThresholds_exact stage i k).mp member with one|⟨q,_,_,_,_,key⟩
    · omega
    · have fits := q.rightFits
      unfold QuietProbe.Observation.lo at key
      omega
  · intro stage
    rw [alphabet_keys]
    exact (bank.crossingThresholds_exact stage span 1).mpr (.inl rfl)

theorem Bank.acceptsMoving_exact (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) :
    bank.acceptsMoving high origin line width = true ↔ ∃ rows : Int → Row width, bank.Holds high origin line rows := by
  rw [bank.acceptsMoving_eq,bank.accepts_complete]

end CVLab.CausalColumnSeam.ExteriorCut

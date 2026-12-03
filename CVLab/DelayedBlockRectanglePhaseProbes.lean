import CVLab.DelayedBlockRectangleRuleCapacity

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

/-- A point has at most one candidate name, determined without the clock. -/
def pointOwner (high : Bool) (n : Nat) (p : Point) : Option (Fin n) :=
  let row := p.2 / (3 * (dy high : Int))
  if h : 0 ≤ row ∧ row.toNat < n then some ⟨row.toNat,h.2⟩ else none

private def offsetInLane (high : Bool) (p : Point) : Point := (p.1,p.2 % (3 * (dy high : Int)))

theorem readNamed_owner (high : Bool) (bits : Fin n → Bool) (t : Nat) (p : Point) :
    readNamed high bits t p = match pointOwner high n p with
      | none => false
      | some i => finitePattern (laneCells t) (p.1,p.2 % (3 * (dy high : Int))) && bits i := by
  dsimp only [readNamed,pointOwner]
  split
  next h =>
    change 0 ≤ p.2 / (3 * (dy high : Int)) ∧ (p.2 / (3 * (dy high : Int))).toNat < n at h
    rw [dif_pos h]
    rfl
  next h =>
    change ¬ (0 ≤ p.2 / (3 * (dy high : Int)) ∧ (p.2 / (3 * (dy high : Int))).toNat < n) at h
    rw [dif_neg h]

theorem singleton_dark_of_owner_ne {high : Bool} (atlas : Atlas high) (i : Fin n) (t : Nat)
    (p : Point) (other : pointOwner high n p ≠ some i) : renderRule atlas (singleton i) t p = false := by
  rw [← readLane_exact,readLane,readNamed_owner]
  cases h : pointOwner high n p with
  | none => rfl
  | some j =>
    have dark : member (singleton i) j = false := Bool.eq_false_iff.mpr fun lit =>
      other ((member_singleton i j).mp lit ▸ h)
    simp [dark]

/-- At least one of the three upper templates misses each local coordinate. -/
theorem lane_phase_missed (q : Point) : ∃ t : Fin 3, finitePattern (laneCells t.val) q = false := by
  by_cases first : finitePattern (laneCells 0) q = true
  · have mem : q ∈ [(0,2),(1,2),(2,2),(3,2)] := List.contains_iff_mem.mp first
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> first | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩
  · exact ⟨0,Bool.eq_false_iff.mpr first⟩

theorem singleton_missed {high : Bool} (atlas : Atlas high) (i : Fin n) (p : Point) :
    ∃ t : Fin 3, renderRule atlas (singleton i) t.val p = false := by
  obtain ⟨t,miss⟩ := lane_phase_missed (offsetInLane high p)
  refine ⟨t,?_⟩
  rw [← readLane_exact,readLane,readNamed_owner]
  cases pointOwner high n p <;> simp [offsetInLane] at miss ⊢ <;> simp [miss]

/-- Ordered observations at the two clock-independent addresses of one name. -/
def probePair (high : Bool) (i : Fin n) (x : Config) : Bool × Bool :=
  (x (lanePoint high i (0,2)),x (lanePoint high i (1,2)))

private theorem probe_address (high : Bool) (i : Fin n) (x : Int) :
    pointOwner high n (lanePoint high i (x,2)) = some i ∧
      offsetInLane high (lanePoint high i (x,2)) = (x,2) := by
  have coords : (lanePoint high i (x,2)).1 = x ∧
      (lanePoint high i (x,2)).2 / (3 * (dy high : Int)) = (i.val : Int) ∧
      (lanePoint high i (x,2)).2 % (3 * (dy high : Int)) = 2 := by
    cases high <;> dsimp [lanePoint,add,IndexedStrips.Tight2.translation,dy] <;> omega
  simp [pointOwner,offsetInLane,coords.1,coords.2.1,coords.2.2,i.isLt]

/-- Inactive lanes emit 00. Active lanes emit 11, 01, then 10. -/
def phasePair (on : Bool) (time : Nat) : Bool × Bool :=
  if on then match time with
    | 0 => (true,true)
    | 1 => (false,true)
    | _+2 => (true,false)
  else (false,false)

theorem probePair_exact {high : Bool} (atlas : Atlas high) (a : Slice n) (time : Nat) (i : Fin n) :
    probePair high i (renderRule atlas a time) = phasePair (member a i) time := by
  have read (x : Int) : renderRule atlas a time (lanePoint high i (x,2)) =
      (finitePattern (laneCells time) (x,2) && member a i) := by
    rw [← readLane_exact,readLane,readNamed_owner,(probe_address high i x).1]
    change (finitePattern _ (offsetInLane _ _) && _) = _
    rw [(probe_address high i x).2]
  rw [probePair,read,read]
  cases member a i <;> rcases time with _ | (_ | t) <;> rfl

/-- Store both observations once per name before computing the global label. -/
def probeSamples (high : Bool) (n : Nat) (x : Config) : Vector (Bool × Bool) n :=
  Vector.ofFn (fun i => probePair high i x)

private theorem sample_at (high : Bool) (i : Fin n) (x : Config) :
    (probeSamples high n x).get i = probePair high i x := by
  exact Vector.getElem_ofFn i.isLt

private def pairLive (p : Bool × Bool) := p.1 || p.2

private def pairTime (p : Bool × Bool) : Nat := if p.2 then (if p.1 then 0 else 1) else 2

private theorem pairLive_phase (on : Bool) (t : Nat) : pairLive (phasePair on t) = on := by
  cases on <;> rcases t with _ | (_ | t) <;> rfl

private theorem pairTime_phase (t : Nat) : pairTime (phasePair true t) = min t 2 := by
  rcases t with _ | (_ | t)
  · rfl
  · rfl
  · exact (Nat.min_eq_right (show 2 ≤ t+2 by omega)).symm

/-- Recover the clock-free capacity label from stored observations. The first
    active pair gives the common phase. All-zero observations get label zero. -/
def recoverProbeLabel (samples : Vector (Bool × Bool) n) : Fin (RuleCapacity.clockClasses n) :=
  let bits i := pairLive (samples.get i)
  let time := match (List.finRange n).find? bits with
    | none => 0
    | some i => pairTime (samples.get i)
  RuleCapacity.clockLabel (RuleCapacity.pack bits) time

theorem recoverProbeLabel_exact {high : Bool} (atlas : Atlas high) (a : Slice n) (t : Nat) :
    recoverProbeLabel (probeSamples high n (renderRule atlas a t)) =
      RuleCapacity.clockLabel (RuleCapacity.pack (member a)) t := by
  have bits : (fun i => pairLive ((probeSamples high n (renderRule atlas a t)).get i)) = member a := by
    funext i
    rw [sample_at,probePair_exact,pairLive_phase]
  unfold recoverProbeLabel
  dsimp only
  rw [bits]
  cases found : (List.finRange n).find? (member a) with
  | none =>
    let zeroWord : Fin (2^n) := ⟨0,Nat.two_pow_pos n⟩
    have dark : member a = member (RuleCapacity.wordSlice zeroWord) := by
      funext i
      have no := List.find?_eq_none.mp found i (mem_finRange i)
      rw [RuleCapacity.wordSlice_bit]
      exact (Bool.eq_false_iff.mpr no).trans (Nat.zero_testBit i.val).symm
    rw [dark,RuleCapacity.pack_wordSlice]
    simp [RuleCapacity.clockLabel,zeroWord]
  | some i =>
    have on := List.find?_some found
    simp only [sample_at,probePair_exact,on,pairTime_phase]
    unfold RuleCapacity.clockLabel
    simp

/-- All coordinates used by the two-observation scan, in read order. -/
def probeSites (high : Bool) (n : Nat) : List Point :=
  (List.finRange n).flatMap fun i => [lanePoint high i (0,2),lanePoint high i (1,2)]

theorem probeSites_length (high : Bool) (n : Nat) : (probeSites high n).length = 2*n := by
  have length (xs : List (Fin n)) :
      (xs.flatMap fun i => [lanePoint high i (0,2),lanePoint high i (1,2)]).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons]
      omega
  simpa [probeSites] using length (List.finRange n)

/-- Equality on the 2n fixed physical addresses decides equality on the
    infinite plane, including comparisons between unknown different clocks. -/
theorem probeSites_complete {high : Bool} (atlas : Atlas high) (a b : Slice n) (s t : Nat) :
    (probeSites high n).map (renderRule atlas a s) = (probeSites high n).map (renderRule atlas b t) ↔
      renderRule atlas a s = renderRule atlas b t := by
  constructor
  · intro same
    have readings := List.map_inj_left.mp same
    have eq : probeSamples high n (renderRule atlas a s) = probeSamples high n (renderRule atlas b t) := by
      apply Vector.ext
      intro j hj
      let i : Fin n := ⟨j,hj⟩
      change (probeSamples high n (renderRule atlas a s)).get i = (probeSamples high n (renderRule atlas b t)).get i
      rw [sample_at,sample_at]
      apply Prod.ext
      · exact readings _ (List.mem_flatMap.mpr ⟨i,mem_finRange i,by simp⟩)
      · exact readings _ (List.mem_flatMap.mpr ⟨i,mem_finRange i,by simp⟩)
    have codes := congrArg recoverProbeLabel eq
    rw [recoverProbeLabel_exact,recoverProbeLabel_exact] at codes
    rw [← RuleCapacity.readClock_exact atlas a s,codes,RuleCapacity.readClock_exact]
  · intro same
    rw [same]

/-- Parse adjacent answers in one pass. An unpaired final answer gets a dark
    second coordinate. -/
private def pairAnswers : List Bool → List (Bool × Bool)
  | first :: second :: rest => (first,second) :: pairAnswers rest
  | [first] => [(first,false)]
  | [] => []

/-- Decode a flat transcript in the order of `probeSites`. Missing coordinates
    default to darkness, and surplus pairs do not enter the n-name result. -/
def answersLabel (n : Nat) (bits : List Bool) : Fin (RuleCapacity.clockClasses n) :=
  let pairs := (pairAnswers bits).toArray
  recoverProbeLabel (Vector.ofFn fun i : Fin n => pairs[i.val]?.getD (false,false))

private theorem pairAnswers_observed (high : Bool) (x : Config) (indices : List (Fin n)) :
    pairAnswers ((indices.flatMap fun i => [lanePoint high i (0,2),lanePoint high i (1,2)]).map x) =
      indices.map fun i => probePair high i x := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,pairAnswers,ih,probePair]

theorem answersLabel_exact {high : Bool} (atlas : Atlas high) (a : Slice n) (t : Nat) :
    answersLabel n ((probeSites high n).map (renderRule atlas a t)) =
      RuleCapacity.clockLabel (RuleCapacity.pack (member a)) t := by
  rw [← recoverProbeLabel_exact atlas a t]
  unfold answersLabel probeSites
  dsimp only
  rw [pairAnswers_observed]
  apply congrArg recoverProbeLabel
  apply Vector.ext
  intro j hj
  simp [probeSamples,Vector.getElem_ofFn,List.getElem?_eq_getElem,hj]

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

import CVLab.QuietSeamPlanarBank

namespace CVLab.CausalColumnSeam.QuietProbe

private def periodicRows (y : Int) : Row :=
  if y%6 = 2 then 3 else if y%6 = 3 ∨ y%6 = 5 then 5 else 1

private theorem periodicRows_facts (high : Bool) (y : Int) :
    quiet high (periodicRows (y-1)) (periodicRows y) (periodicRows (y+1)) = true ∧
    active high (periodicRows (y-1)) (periodicRows y) (periodicRows (y+1)) 1 0 = true := by
  have checked : ∀ (rule : Bool) (phase : Fin 6),
      let i := (phase.val : Int)
      quiet rule (periodicRows (i-1)) (periodicRows i) (periodicRows (i+1)) = true ∧
      active rule (periodicRows (i-1)) (periodicRows i) (periodicRows (i+1)) 1 0 = true := by
    decide +kernel
  let phase : Fin 6 := ⟨(y%6).toNat,by omega⟩
  have atPhase : (phase.val : Int) = y%6 := by dsimp [phase]; omega
  have left : periodicRows (y%6-1) = periodicRows (y-1) := by
    unfold periodicRows
    rw [show (y%6-1)%6 = (y-1)%6 by omega]
  have middle : periodicRows (y%6) = periodicRows y := by
    unfold periodicRows
    rw [show (y%6)%6 = y%6 by omega]
  have right : periodicRows (y%6+1) = periodicRows (y+1) := by
    unfold periodicRows
    rw [show (y%6+1)%6 = (y+1)%6 by omega]
  have facts := checked high phase
  dsimp only at facts
  rwa [atPhase,left,middle,right] at facts

private def oneHoleRows (y : Int) : Row := if y = 0 then 3 else periodicRows y

private theorem oneHoleRows_facts (high : Bool) (y : Int) :
    quiet high (oneHoleRows (y-1)) (oneHoleRows y) (oneHoleRows (y+1)) = true ∧
    active high (oneHoleRows (y-1)) (oneHoleRows y) (oneHoleRows (y+1)) 1 0 = decide (y ≠ 1) := by
  by_cases affected : -1 ≤ y ∧ y ≤ 1
  · have checked : ∀ (rule : Bool) (phase : Fin 3),
        let i := (phase.val : Int)-1
        quiet rule (oneHoleRows (i-1)) (oneHoleRows i) (oneHoleRows (i+1)) = true ∧
        active rule (oneHoleRows (i-1)) (oneHoleRows i) (oneHoleRows (i+1)) 1 0 = decide (i ≠ 1) := by
      decide +kernel
    let phase : Fin 3 := ⟨(y+1).toNat,by omega⟩
    have atPosition : (phase.val : Int)-1 = y := by dsimp [phase]; omega
    have facts := checked high phase
    dsimp only at facts
    rwa [atPosition] at facts
  · simpa only [oneHoleRows,if_neg (show y-1 ≠ 0 by omega),if_neg (show y ≠ 0 by omega),
      if_neg (show y+1 ≠ 0 by omega),decide_eq_true (show y ≠ 1 by omega)] using periodicRows_facts high y

private def allLiveRows (i : Nat) : Row := periodicRows ((i : Int)-1)

private def missingRow (mark i : Nat) : Row := oneHoleRows ((i : Int)-(mark : Int))

private theorem allLiveRows_facts (high : Bool) (i : Nat) :
    rowClear high allLiveRows i = true ∧ rowFront high (fun _ => 0) allLiveRows i = true := by
  simpa only [rowClear,rowFront,allLiveRows,Int.natCast_add,Int.natCast_one,
    show ((2 : Nat) : Int) = 2 from rfl,
    show (i : Int)+1-1 = (i : Int) by omega,show (i : Int)+2-1 = (i : Int)+1 by omega] using
    periodicRows_facts high (i : Int)

private theorem missingRow_facts (high : Bool) (mark i : Nat) :
    rowClear high (missingRow mark) i = true ∧ rowFront high (fun _ => 0) (missingRow mark) i = decide (i ≠ mark) := by
  have atCenter : (i : Int)+1-(mark : Int)-1 = (i : Int)-(mark : Int) := by omega
  have after : (i : Int)+1-(mark : Int)+1 = (i : Int)+2-(mark : Int) := by omega
  have decision : ((i : Int)+1-(mark : Int) ≠ 1) ↔ i ≠ mark := by omega
  simpa only [rowClear,rowFront,missingRow,Int.natCast_add,Int.natCast_one,atCenter,after,decision] using
    oneHoleRows_facts high ((i : Int)+1-(mark : Int))

def allRowsDeadRequest (delay : Nat) : Observation (2*delay+1) :=
  ⟨delay,delay,false,by omega,by omega⟩

def livePoint (i : Fin span) : Observation span := ⟨i.val,0,true,by omega,i.isLt⟩

def singletonLives (span : Nat) : List (Observation span) := (List.finRange span).map livePoint

def intervalConflict (delay : Nat) : List (Observation (2*delay+1)) :=
  allRowsDeadRequest delay :: singletonLives (2*delay+1)

theorem intervalConflict_rejected (high : Bool) (delay : Nat) (counts : Nat → Nat) :
    solveBank high counts (intervalConflict delay) = false := by
  apply Bool.eq_false_iff.mpr
  intro accepts
  obtain ⟨rows,all⟩ := (solveBank_exact high counts _).mp accepts
  have dead := (all (allRowsDeadRequest delay) List.mem_cons_self).2
  change ∃ i, (allRowsDeadRequest delay).lo ≤ i ∧ i ≤ (allRowsDeadRequest delay).hi ∧
    rowFront high counts rows i = false at dead
  obtain ⟨i,_,last,gone⟩ := dead
  let mark : Fin (2*delay+1) := ⟨i,(allRowsDeadRequest delay).inside_span last⟩
  have known := (all (livePoint mark) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨mark,mem_finRange _,rfl⟩))).2
  change ∀ j, (livePoint mark).lo ≤ j → j ≤ (livePoint mark).hi → rowFront high counts rows j = true at known
  have live := known i (by simp [livePoint,Observation.lo,mark]) (by simp [livePoint,Observation.hi,mark])
  rw [gone] at live
  contradiction

theorem singletonLives_realized (high : Bool) (span : Nat) :
    solveBank high (fun _ => 0) (singletonLives span) = true := by
  apply (solveBank_exact high _ _).mpr
  refine ⟨allLiveRows,?_⟩
  intro q member
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
  constructor
  · exact fun j _ _ => (allLiveRows_facts high j).1
  · exact fun j _ _ => (allLiveRows_facts high j).2

def intervalConflictWithout (delay : Nat) (mark : Fin (2*delay+1)) : List (Observation (2*delay+1)) :=
  allRowsDeadRequest delay :: ((List.finRange (2*delay+1)).filter (· != mark)).map livePoint

theorem intervalConflictWithout_realized (high : Bool) (delay : Nat) (mark : Fin (2*delay+1)) :
    solveBank high (fun _ => 0) (intervalConflictWithout delay mark) = true := by
  apply (solveBank_exact high _ _).mpr
  refine ⟨missingRow mark.val,?_⟩
  intro q member
  constructor
  · exact fun j _ _ => (missingRow_facts high mark.val j).1
  · rcases List.mem_cons.mp member with rfl | other
    · change ∃ i, (allRowsDeadRequest delay).lo ≤ i ∧ i ≤ (allRowsDeadRequest delay).hi ∧
        rowFront high (fun _ => 0) (missingRow mark.val) i = false
      have bound := mark.isLt
      refine ⟨mark.val,by simp [allRowsDeadRequest,Observation.lo],?_,?_⟩
      · unfold allRowsDeadRequest Observation.hi
        dsimp
        omega
      · simpa using (missingRow_facts high mark.val mark.val).2
    · obtain ⟨i,kept,equal⟩ := List.mem_map.mp other
      rw [← equal]
      have excluded : i ≠ mark := by
        have neq := (List.mem_filter.mp kept).2
        simpa using neq
      change ∀ j, (livePoint i).lo ≤ j → j ≤ (livePoint i).hi →
        rowFront high (fun _ => 0) (missingRow mark.val) j = true
      intro j lo hi
      have same : j = i.val := by simpa [livePoint,Observation.lo,Observation.hi] using Nat.le_antisymm hi lo
      have different : j ≠ mark.val := by
        intro eq
        exact excluded (Fin.ext (same.symm.trans eq))
      rw [(missingRow_facts high mark.val j).2,decide_eq_true different]

theorem intervalConflict_length (delay : Nat) : (intervalConflict delay).length = 2*delay+2 := by
  simp only [intervalConflict,singletonLives,List.length_cons,List.length_map,List.length_finRange]

theorem intervalConflict_proper (high : Bool) (delay : Nat) (part : List (Observation (2*delay+1)))
    (subset : ∀ q ∈ part, q ∈ intervalConflict delay)
    (omits : ∃ q ∈ intervalConflict delay, q ∉ part) : solveBank high (fun _ => 0) part = true := by
  obtain ⟨q,member,missing⟩ := omits
  rcases List.mem_cons.mp member with first | other
  · apply solveBank_subset high _ _ (singletonLives_realized high _)
    intro r here
    rcases List.mem_cons.mp (subset r here) with equal | point
    · exact False.elim (missing (equal.trans first.symm ▸ here))
    · exact point
  · obtain ⟨mark,_,equal⟩ := List.mem_map.mp other
    apply solveBank_subset high _ _ (intervalConflictWithout_realized high delay mark)
    intro r here
    rcases List.mem_cons.mp (subset r here) with first | point
    · exact List.mem_cons.mpr (.inl first)
    · obtain ⟨i,inRange,atPoint⟩ := List.mem_map.mp point
      have different : i ≠ mark := by
        intro eq
        have same : r = q := atPoint.symm.trans ((congrArg livePoint eq).trans equal)
        exact missing (same ▸ here)
      exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨inRange,by simp [different]⟩,atPoint⟩))

def cutExterior (tag : Nat) (y : Int) : Row := oneHoleRows (y-6*(tag : Int))

/-- Every member of the family agrees on the same two cut rows and on
    the entire continuation. Its first-step shadow has one earlier hole. -/
theorem cutExterior_agree (n : Nat) (a b : Fin n) (y : Int) (after : 6*(n : Int)-1 ≤ y) :
    cutExterior a.val y = cutExterior b.val y := by
  have tail (i : Fin n) : cutExterior i.val y = periodicRows y := by
    have count := i.isLt
    have later : y-6*(i.val : Int) ≠ 0 := by omega
    have same : (y-6*(i.val : Int))%6 = y%6 := by omega
    simp only [cutExterior,oneHoleRows,if_neg later,periodicRows,same]
  exact (tail a).trans (tail b).symm

private theorem cutExterior_facts (high : Bool) (tag : Nat) (y : Int) :
    clearAt high (cutExterior tag) y = true ∧
    active high (cutExterior tag (y-1)) (cutExterior tag y) (cutExterior tag (y+1)) 1 0 =
      decide (y ≠ 6*(tag : Int)+1) := by
  have back : y-1-6*(tag : Int) = y-6*(tag : Int)-1 := by omega
  have next : y+1-6*(tag : Int) = y-6*(tag : Int)+1 := by omega
  have decision : (y-6*(tag : Int) ≠ 1) ↔ (y ≠ 6*(tag : Int)+1) := by omega
  simpa only [clearAt,cutExterior,back,next,decision] using oneHoleRows_facts high (y-6*(tag : Int))

private theorem cutExterior_reads (high : Bool) (tag delay : Nat) (y : Int) :
    readout (probeRule high) delay (fun _ => false) (exterior (cutExterior tag)) y = true ↔
      6*(tag : Int)+1 < y-(delay : Int) ∨ y+(delay : Int) < 6*(tag : Int)+1 := by
  have all := quiet_readout high delay y (fun _ => false) (cutExterior tag)
    (fun j _ _ => (cutExterior_facts high tag j).1)
  rw [all]
  simp only [show ∀ j, verticalCount (fun _ => false) j = 0 by intro; rfl,fun j => (cutExterior_facts high tag j).2,
    decide_eq_true_eq]
  constructor
  · intro exclude
    by_cases yes : 6*(tag : Int)+1 < y-(delay : Int)
    · exact .inl yes
    · refine .inr ?_
      by_cases notAfter : 6*(tag : Int)+1 ≤ y+(delay : Int)
      · exact False.elim (exclude _ (by omega) notAfter rfl)
      · omega
  · intro apart j lo hi eq
    rw [eq] at lo hi
    rcases apart with before | after <;> omega

def finiteCutExterior (n tag : Nat) (y : Int) : Row :=
  if -1 ≤ y ∧ y ≤ 12*(n : Int)+1 then cutExterior tag y else 0

theorem finiteCutExterior_agree (n : Nat) (a b : Fin n) (y : Int) (after : 6*(n : Int)-1 ≤ y) :
    finiteCutExterior n a.val y = finiteCutExterior n b.val y := by
  rw [finiteCutExterior,finiteCutExterior,cutExterior_agree n a b y after]

theorem finiteCutExterior_support (n tag : Nat) (y : Int) (outside : y < -1 ∨ 12*(n : Int)+1 < y) :
    finiteCutExterior n tag y = 0 := if_neg (by omega)

def cutReadout (high : Bool) (n tag delay : Nat) : Bool :=
  readout (probeRule high) delay (fun _ => false) (exterior (finiteCutExterior n tag)) (6*(n : Int))

private theorem cutReadout_uncrop (high : Bool) (n tag delay : Nat) (bound : delay ≤ 6*n) :
    cutReadout high n tag delay =
      readout (probeRule high) delay (fun _ => false) (exterior (cutExterior tag)) (6*(n : Int)) := by
  unfold cutReadout readout
  apply evolve_local
  intro p close
  change selectSites (fun q => decide (q.1 < 0)) (fun _ => false) (exterior (finiteCutExterior n tag)) p =
    selectSites (fun q => decide (q.1 < 0)) (fun _ => false) (exterior (cutExterior tag)) p
  have inside : -1 ≤ p.2 ∧ p.2 ≤ 12*(n : Int)+1 := by omega
  simp only [selectSites,exterior,finiteCutExterior,if_pos inside]

private theorem cutReadout_sep (high : Bool) (n : Nat) (a b : Fin n) (order : a.val < b.val) :
    ∃ delay ≤ 6*n, cutReadout high n a.val delay = true ∧ cutReadout high n b.val delay = false := by
  let delay := 6*n-(6*b.val+1)
  have fits := b.isLt
  have starts : 6*(n : Int)-(delay : Int) = 6*(b.val : Int)+1 := by dsimp [delay]; omega
  have bound : delay ≤ 6*n := Nat.sub_le ..
  refine ⟨delay,bound,?_,?_⟩
  · rw [cutReadout_uncrop _ _ _ _ bound]
    exact (cutExterior_reads high a.val delay _).mpr (.inl (by omega))
  · apply Bool.eq_false_iff.mpr
    intro live
    rw [cutReadout_uncrop _ _ _ _ bound] at live
    have off := (cutExterior_reads high b.val delay _).mp live
    rcases off with before | after <;> omega

/-- Knowing just the geometric overlap loses the index of the last
    dead row. A future readout whose cone crosses the cut recovers it. -/
theorem cutSummary_injective (high : Bool) (n : Nat) {Code : Type} (encode : Fin n → Code)
    (preserves : ∀ a b, encode a = encode b → ∀ delay ≤ 6*n,
      cutReadout high n a.val delay = cutReadout high n b.val delay) : ∀ {a b}, encode a = encode b → a = b := by
  intro a b same
  rcases Nat.lt_trichotomy a.val b.val with lt | eq | gt
  · obtain ⟨d,bound,yes,no⟩ := cutReadout_sep high n a b lt
    have readouts := preserves a b same d bound
    rw [yes,no] at readouts
    contradiction
  · exact Fin.ext eq
  · obtain ⟨d,bound,yes,no⟩ := cutReadout_sep high n b a gt
    have readouts := preserves b a same.symm d bound
    rw [yes,no] at readouts
    contradiction

theorem cutSummary_bits (high : Bool) (n bits : Nat) (encode : Fin n → Fin (2^bits))
    (preserves : ∀ a b, encode a = encode b → ∀ delay ≤ 6*n,
      cutReadout high n a.val delay = cutReadout high n b.val delay) : n ≤ 2^bits := by
  have distinct : ((List.finRange n).map encode).Nodup :=
    List.pairwise_map.mpr ((finRange_distinct n).imp fun ne eq => ne (cutSummary_injective high n encode preserves eq))
  have bound := nodup_length_of_subset _ (List.finRange (2^bits)) distinct (fun a _ => mem_finRange a)
  simpa only [List.length_map,List.length_finRange] using bound

end CVLab.CausalColumnSeam.QuietProbe

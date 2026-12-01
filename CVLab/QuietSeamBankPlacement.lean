import CVLab.QuietSeamBankTransfer
import CVLab.QuietSeamTransferRepeat

namespace CVLab.CausalColumnSeam.QuietProbe

private theorem Observation.place_lo (q : Observation width) (offset : Nat) (fits : offset+width ≤ span) :
    (q.place offset fits).lo = offset+q.lo := by
  have left := q.leftFits
  simp only [Observation.lo,Observation.place]
  omega

private theorem Observation.place_hi (q : Observation width) (offset : Nat) (fits : offset+width ≤ span) :
    (q.place offset fits).hi = offset+q.hi := by
  simp only [Observation.hi,Observation.place,Nat.add_assoc]

private theorem Observation.place_covers (q : Observation width) (offset : Nat) (fits : offset+width ≤ span) (i : Nat) :
    (q.place offset fits).covers (offset+i) = q.covers i := by
  simp only [Observation.covers,q.place_lo offset fits,q.place_hi offset fits,Nat.add_le_add_iff_left]

private theorem coverage_place (queries : List (Observation width)) (offset : Nat) (fits : offset+width ≤ span)
    (i : Nat) : coverage (queries.map (·.place offset fits)) (offset+i) = coverage queries i := by
  induction queries with
  | nil => rfl
  | cons q rest ih =>
    simp only [coverage,List.map_cons,List.any_cons,Observation.place_covers] at ih ⊢
    rw [ih]

private theorem liveCoverage_place (queries : List (Observation width)) (offset : Nat) (fits : offset+width ≤ span)
    (i : Nat) : liveCoverage (queries.map (·.place offset fits)) (offset+i) = liveCoverage queries i := by
  induction queries with
  | nil => rfl
  | cons q rest ih =>
    simp only [liveCoverage,List.map_cons,List.any_cons,Observation.place_covers] at ih ⊢
    rw [ih]
    rfl

private theorem contribution_place (q : Observation width) (offset : Nat) (fits : offset+width ≤ span) (i : Nat) :
    (if !(q.place offset fits).live && ((q.place offset fits).hi == offset+i) then (q.place offset fits).lo+2 else 0) =
      RankFunction.shiftIndex offset (if !q.live && (q.hi == i) then q.lo+2 else 0) := by
  have placeEnd : ((offset+q.hi) == (offset+i)) = (q.hi == i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,Nat.add_left_cancel_iff]
  rw [q.place_hi offset fits,q.place_lo offset fits,placeEnd]
  change (if !q.live && (q.hi == i) then offset+q.lo+2 else 0) = _
  split
  · simp only [RankFunction.shiftIndex,if_neg (show q.lo+2 ≠ 0 by omega)]
    omega
  · rfl

private theorem deadline_place (queries : List (Observation width)) (offset : Nat) (fits : offset+width ≤ span)
    (i : Nat) : deadDeadline (queries.map (·.place offset fits)) (offset+i) =
      RankFunction.shiftIndex offset (deadDeadline queries i) := by
  induction queries with
  | nil => rfl
  | cons q rest ih =>
    simp only [deadDeadline,List.map_cons,List.foldr_cons,RankFunction.shiftIndex_max] at ih ⊢
    rw [contribution_place q offset fits i,ih]

private theorem deadline_not_one (queries : List (Observation span)) (i : Nat) : deadDeadline queries i ≠ 1 := by
  have restOrActive : deadDeadline queries i = 0 ∨ 2 ≤ deadDeadline queries i := by
    induction queries with
    | nil => exact .inl rfl
    | cons q rest ih =>
      have shape : deadDeadline (q::rest) i = max
          (if !q.live && (q.hi == i) then q.lo+2 else 0) (deadDeadline rest i) := rfl
      rw [shape]
      split
      · exact .inr (Nat.le_trans (by omega : 2 ≤ q.lo+2) (Nat.le_max_left _ _))
      · simpa using ih
  omega

theorem bankMonitor_place (high : Bool) (counts : Nat → Nat) (queries : List (Observation width))
    (offset : Nat) (fits : offset+width ≤ span) (i : Nat) :
    bankMonitor high counts (queries.map (·.place offset fits)) (offset+i) =
      (bankMonitor high (fun k => counts (offset+k)) queries i).translate offset := by
  have stamp : RankFunction.shiftIndex offset (i+2) = offset+i+2 := by
    simp only [RankFunction.shiftIndex,if_neg (show i+2 ≠ 0 by omega)]
    omega
  have deadline : (if deadDeadline queries i ≤ 1 then deadDeadline queries i else deadDeadline queries i+offset) =
      RankFunction.shiftIndex offset (deadDeadline queries i) := by
    have notOne := deadline_not_one queries i
    by_cases valid : deadDeadline queries i ≤ 1
    · have zero : deadDeadline queries i = 0 := by omega
      simp [zero]
    · simp only [if_neg valid,RankFunction.shiftIndex,if_neg (show deadDeadline queries i ≠ 0 by omega)]
  simp only [bankMonitor,MonitorRow.translate,coverage_place,liveCoverage_place,deadline_place,stamp,deadline]

private theorem placed_monitor_slice (high : Bool) (counts : Nat → Nat) (queries : List (Observation width))
    (offset : Nat) (fits : offset+width ≤ span) (start length : Nat) :
    monitorSlice (bankMonitor high counts (queries.map (·.place offset fits))) (offset+start) length =
      (monitorSlice (bankMonitor high (fun k => counts (offset+k)) queries) start length).map (MonitorRow.translate offset) := by
  simp only [monitorSlice,List.range'_eq_map_range,List.map_map,Function.comp_def,Nat.add_assoc,bankMonitor_place]

/-- Compile one placed block by translating the entries of the local
    compilation. The spine values are taken from the placed footprint. -/
theorem planarSlice_place (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (Observation width))
    (offset : Nat) (fits : offset+width ≤ span) (start length : Nat) :
    (CompiledSlice.build (planarChecks high origin line (queries.map (·.place offset fits))) (offset+start) length).transfer =
      RankTransfer.shift offset
        (CompiledSlice.build (planarChecks high (origin+(offset : Int)) line queries) start length).transfer := by
  have spine (k : Nat) : seamCounts origin line (offset+k) = seamCounts (origin+(offset : Int)) line k := by
    simp only [seamCounts,Int.natCast_add,Int.add_assoc]
  simp only [CompiledSlice.build,planarChecks,placed_monitor_slice,RankTransfer.shift_compile,spine]

/-- A verified repeated schedule can be solved using the compiled
    block, without expanding it in the executable transfer. -/
theorem repeatedPlanarBank_exact (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (Observation span))
    (block : List MonitorRow) (stride copies : Nat)
    (schedule : RankTransfer.repeatedRows block stride 0 copies = monitorSlice (planarChecks high origin line queries) 0 span) :
    hasRank (RankTransfer.act (RankTransfer.shift 0 (RankTransfer.repeatBlocks (RankTransfer.compile block) stride copies)) startRanks) = true ↔
      ∃ rows : Int → Row, ∀ q ∈ queries, q.physical high origin line rows := by
  rw [RankTransfer.repeat_exact, schedule]
  let slice := CompiledSlice.build (planarChecks high origin line queries) 0 span
  rw [← slice.act_exact]
  exact compiledPlanarBank high origin line queries slice

end CVLab.CausalColumnSeam.QuietProbe

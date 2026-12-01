import CVLab.QuietSeamTransferEquality
import CVLab.QuietSeamBankGrammar

namespace CVLab.CausalColumnSeam.QuietProbe

def monitorSlice (check : Nat → MonitorRow) (start length : Nat) : List MonitorRow :=
  (List.range' start length).map check

theorem monitorSlice_append (check : Nat → MonitorRow) (start left right : Nat) :
    monitorSlice check start (left+right) =
      monitorSlice check start left ++ monitorSlice check (start+left) right := by
  simp only [monitorSlice,← List.map_append,List.range'_append_1]

/-- A certificate for an interval of a fixed compiled bank. Queries
    crossing the interval are represented by its absolute deadlines. -/
structure CompiledSlice (check : Nat → MonitorRow) (start length : Nat) where
  transfer : RankTransfer
  correct : RankTransfer.Equivalent transfer (RankTransfer.compile (monitorSlice check start length))

namespace CompiledSlice

def build (check : Nat → MonitorRow) (start length : Nat) : CompiledSlice check start length :=
  ⟨RankTransfer.compile (monitorSlice check start length),fun _ _ _ => rfl⟩

theorem act_exact (slice : CompiledSlice check start length) (input : RankMessage) :
    RankTransfer.act slice.transfer input = scanRanks input (monitorSlice check start length) := by
  calc
    _ = RankTransfer.act (RankTransfer.compile (monitorSlice check start length)) input :=
      (RankTransfer.equivalents_iff_act ..).mp slice.correct input
    _ = _ := RankTransfer.act_compile ..

def join (left : CompiledSlice check start m) (right : CompiledSlice check (start+m) n) :
    CompiledSlice check start (m+n) := by
  refine ⟨RankTransfer.multiply left.transfer right.transfer,?_⟩
  apply (RankTransfer.equivalents_iff_act ..).mpr
  intro input
  rw [RankTransfer.act_multiply,left.act_exact,right.act_exact,RankTransfer.act_compile,monitorSlice_append,scanRanks_append]

theorem checked_substitution (slice : CompiledSlice check start length) (replacement : RankTransfer)
    (same : RankTransfer.eqCheck replacement slice.transfer = true) :
    ∃ certified : CompiledSlice check start length, certified.transfer = replacement := by
  have equal := (RankTransfer.eqCheck_exact ..).mp same
  exact ⟨⟨replacement,fun a b rank => (equal a b rank).trans (slice.correct a b rank)⟩,rfl⟩

end CompiledSlice

def planarChecks (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (Observation span)) : Nat → MonitorRow :=
  bankMonitor high (seamCounts origin line) queries

theorem compiledPlanarBank (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (Observation span))
    (slice : CompiledSlice (planarChecks high origin line queries) 0 span) :
    hasRank (RankTransfer.act slice.transfer startRanks) = true ↔
      ∃ rows : Int → Row, ∀ q ∈ queries, q.physical high origin line rows := by
  rw [slice.act_exact]
  change hasRank (scanRanks startRanks ((List.range' 0 span).map (bankMonitor high (seamCounts origin line) queries))) = true ↔ _
  rw [← List.range_eq_range']
  exact solvePlanarBank_exact high origin line queries

theorem BankForm.compiled_solves_exact (form : BankForm Slot span) (bindings : ∀ {n}, Slot n → List (Observation n))
    (high : Bool) (origin : Int) (line : Int → Bool)
    (certificate : CompiledSlice (planarChecks high origin line (form.compile bindings)) 0 span) :
    hasRank (RankTransfer.act certificate.transfer startRanks) = true ↔ ∃ rows, form.Holds bindings high line rows origin := by
  rw [compiledPlanarBank]
  exact exists_congr (fun rows => form.compile_physical bindings high line rows origin)

private theorem foldMax_value (values : List Nat) : values.foldr max 0 = 0 ∨ values.foldr max 0 ∈ values := by
  induction values with
  | nil => exact .inl rfl
  | cons a rest ih =>
    simp only [List.foldr_cons]
    cases Nat.le_total a (rest.foldr max 0) with
    | inl order =>
      rw [Nat.max_eq_right order]
      exact ih.imp_right (List.mem_cons_of_mem _)
    | inr order => rw [Nat.max_eq_left order]; exact .inr List.mem_cons_self

private theorem deadline_key (queries : List (Observation span)) (i : Nat) :
    deadDeadline queries i - 1 = 0 ∨ ∃ q ∈ queries, q.live = false ∧ deadDeadline queries i-1 = q.lo+1 := by
  let contribution (q : Observation span) := if !q.live && (q.hi == i) then q.lo+2 else 0
  have defn : deadDeadline queries i = (queries.map contribution).foldr max 0 := rfl
  rcases foldMax_value (queries.map contribution) with empty | picked
  · simp [defn,empty]
  · obtain ⟨q,mem,eq⟩ := List.mem_map.mp picked
    by_cases use : (!q.live && (q.hi == i)) = true
    · have wantsDead : q.live = false := by
        simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp use).1
      rw [defn,← eq]
      refine .inr ⟨q,mem,wantsDead,?_⟩
      simp only [contribution,if_pos use]
      omega
    · rw [defn,← eq]
      simp only [contribution,if_neg use,Nat.zero_sub,true_or]

def bankCutKeys (queries : List (Observation span)) : List Nat :=
  0 :: (queries.filter (fun q => !q.live)).map (fun q => q.lo+1)

/-- The size of each entry is bounded by the number of dead queries
    plus one, regardless of the vertical extent of the segment. -/
theorem planarSlice_entry_bound (high : Bool) (origin : Int) (line : Int → Bool)
    (queries : List (Observation span)) (start length : Nat) (source target : SeamPair) :
    (RankTransfer.entry (CompiledSlice.build (planarChecks high origin line queries) start length).transfer source target).length
      ≤ (queries.filter (fun q => !q.live)).length+1 := by
  have bound := RankTransfer.compile_entry_length (monitorSlice (planarChecks high origin line queries) start length)
    source target (bankCutKeys queries) List.mem_cons_self ?_
  · simpa only [CompiledSlice.build,bankCutKeys,List.length_cons,List.length_map] using bound
  · intro check mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    change deadDeadline queries i - 1 ∈ bankCutKeys queries
    rcases deadline_key queries i with zero | ⟨q,mem,dead,eq⟩
    · rw [zero]
      exact List.mem_cons_self
    · rw [eq]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨mem,by simp [dead]⟩,rfl⟩)

end CVLab.CausalColumnSeam.QuietProbe

import CVLab.QuietSeamBankPlacement

namespace CVLab.CausalColumnSeam.QuietProbe.RankFunction

def entranceFloor (clauses : RankFunction) : Nat :=
  (clauses.map fun gate => if gate.key = 0 then gate.floor else 0).foldr max 0

def entranceOpen (clauses : RankFunction) : Bool := clauses.any fun gate => gate.key == 0

private theorem entranceOpen_cons (c : RankClause) (rest : RankFunction) :
    entranceOpen (c::rest) = ((c.key == 0) || entranceOpen rest) := rfl

private theorem entranceFloor_cons (c : RankClause) (rest : RankFunction) :
    entranceFloor (c::rest) = max (if c.key = 0 then c.floor else 0) (entranceFloor rest) := rfl

private theorem entranceFloor_closed (f : RankFunction) (closed : entranceOpen f = false) : entranceFloor f = 0 := by
  induction f with
  | nil => rfl
  | cons c rest ih =>
    have parts : (c.key == 0) = false ∧ entranceOpen rest = false := Bool.or_eq_false_iff.mp closed
    have positive : c.key ≠ 0 := by intro zero; simp [zero] at parts
    simp only [entranceFloor,List.map_cons,List.foldr_cons,if_neg positive,Nat.zero_max]
    exact ih parts.2

private theorem shifted_early (f : RankFunction) (offset rank : Nat) (positive : 0 < rank) (before : rank ≤ offset) :
    eval (shift offset f) rank =
      if entranceOpen f then max rank (shiftIndex offset (entranceFloor f)) else 0 := by
  induction f with
  | nil => rfl
  | cons c rest ih =>
    have tail := entranceFloor_closed rest
    change max ((shiftClause offset c).eval rank) (eval (shift offset rest) rank) = _
    rw [ih]
    by_cases zero : c.key = 0
    · simp only [RankClause.eval,shiftClause,zero,shiftIndex_zero,if_pos positive,entranceOpen_cons,
        beq_self_eq_true,Bool.true_or,if_true,entranceFloor_cons,shiftIndex_max]
      cases openTail : entranceOpen rest with
      | true =>
        simp only [openTail,if_true]
        omega
      | false =>
        simp only [openTail,Bool.false_eq_true,if_false]
        have noFloor := tail openTail
        change entranceFloor rest = 0 at noFloor
        change max (max rank (shiftIndex offset c.floor)) 0 =
          max rank (max (shiftIndex offset c.floor) (shiftIndex offset (entranceFloor rest)))
        simp [noFloor]
    · have late : ¬ shiftIndex offset c.key < rank := by simp only [shiftIndex,if_neg zero]; omega
      simp only [RankClause.eval,shiftClause,if_neg late,Nat.zero_max,entranceOpen,List.any_cons,
        show (c.key == 0) = false from beq_eq_false_iff_ne.mpr zero,Bool.false_or,
        entranceFloor,List.map_cons,List.foldr_cons,if_neg zero,Nat.zero_max]

private theorem entrance_eval (f : RankFunction) : eval f 1 = if entranceOpen f then max 1 (entranceFloor f) else 0 := by
  induction f with
  | nil => rfl
  | cons c rest ih =>
    rw [eval_cons,ih]
    by_cases zero : c.key = 0
    · simp only [RankClause.eval,zero,if_pos (show 0 < 1 by decide),entranceOpen_cons,
        beq_self_eq_true,Bool.true_or,if_true,entranceFloor_cons]
      cases opened : entranceOpen rest with
      | true => simp only [opened,if_true]; omega
      | false =>
        simp only [opened,Bool.false_eq_true,if_false]
        have dead := entranceFloor_closed rest opened
        change max (max 1 c.floor) 0 = max 1 (max c.floor (entranceFloor rest))
        simp [dead]
    · have closed : ¬ c.key < 1 := by omega
      simp only [RankClause.eval,if_neg closed,Nat.zero_max,entranceOpen,List.any_cons,
        show (c.key == 0) = false from beq_eq_false_iff_ne.mpr zero,Bool.false_or,
        entranceFloor,List.map_cons,List.foldr_cons,if_neg zero,Nat.zero_max]

private theorem same_entrance (f g : RankFunction) (same : eval f 1 = eval g 1) : entranceOpen f = entranceOpen g := by
  rw [entrance_eval,entrance_eval] at same
  cases a : entranceOpen f <;> cases b : entranceOpen g <;> simp [a,b] at same ⊢ <;> omega

private theorem shifted_late (f : RankFunction) (offset rank : Nat) (later : offset < rank) :
    eval (shift offset f) rank = shiftIndex offset (eval f (rank-offset)) := by
  have moved : shiftIndex offset (rank-offset) = rank := by
    unfold shiftIndex
    rw [if_neg (by omega)]
    omega
  rw [← eval_shift,moved]

theorem eval_shift_zero_offset (f : RankFunction) (r : Nat) : eval (shift 0 f) r = eval f r := by
  have fixed (i : Nat) : shiftIndex 0 i = i := by by_cases zero : i = 0 <;> simp [shiftIndex,zero]
  simpa only [fixed] using eval_shift 0 f r

/-- Besides ordinary semantics, one shifted probe reads the only
    extra datum visible to ranks predating a relocated segment. -/
def relocationCheck (f g : RankFunction) : Bool :=
  eqCheck f g && (eval (shift 1 f) 1 == eval (shift 1 g) 1)

theorem relocationCheck_exact (f g : RankFunction) : relocationCheck f g = true ↔
    ∀ offset rank, eval (shift offset f) rank = eval (shift offset g) rank := by
  simp only [relocationCheck,Bool.and_eq_true_iff,eqCheck_exact,beq_iff_eq]
  constructor
  · rintro ⟨same,earliest⟩ offset rank
    have openEq := same_entrance f g (same 1)
    by_cases late : offset < rank
    · rw [shifted_late f offset rank late,shifted_late g offset rank late,same]
    by_cases zero : rank = 0
    · simp [zero]
    rw [shifted_early f offset rank (by omega) (by omega),
      shifted_early g offset rank (by omega) (by omega),← openEq]
    cases status : entranceOpen f with
    | false => rfl
    | true =>
      rw [shifted_early f 1 1 (by decide) (by decide),shifted_early g 1 1 (by decide) (by decide),← openEq,status] at earliest
      have one (i : Nat) : max 1 (shiftIndex 1 i) = i+1 := by
        by_cases zero : i = 0 <;> simp [shiftIndex,zero] <;> omega
      simp only [if_true,one] at earliest
      have floorEq : entranceFloor f = entranceFloor g := by omega
      rw [floorEq]
  · intro same
    exact ⟨fun rank => by simpa only [eval_shift_zero_offset] using same 0 rank,same 1 1⟩

/-- The physical compiler writes time stamps at least two. For such
    terms, ordinary equivalence already certifies relocation. -/
private theorem entranceFloor_not_one (f : RankFunction) (valid : NoUnitFloor f) : entranceFloor f ≠ 1 := by
  induction f with
  | nil => decide
  | cons c rest ih =>
    have prior := ih (fun d h => valid d (List.mem_cons_of_mem _ h))
    have head := valid c List.mem_cons_self
    change max (if c.key = 0 then c.floor else 0) (entranceFloor rest) ≠ 1
    split <;> omega

theorem relocation_of_noUnit (f g : RankFunction) (vf : NoUnitFloor f) (vg : NoUnitFloor g)
    (same : ∀ rank, eval f rank = eval g rank) : relocationCheck f g = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨(eqCheck_exact ..).mpr same,?_⟩
  apply beq_iff_eq.mpr
  have openEq := same_entrance f g (same 1)
  rw [shifted_early f 1 1 (by decide) (by decide),shifted_early g 1 1 (by decide) (by decide),← openEq]
  cases status : entranceOpen f with
  | false => rfl
  | true =>
    have base := same 1
    rw [entrance_eval,entrance_eval,← openEq,status] at base
    have notF := entranceFloor_not_one f vf
    have notG := entranceFloor_not_one g vg
    have equal : entranceFloor f = entranceFloor g := by simp only [if_true] at base; omega
    rw [equal]

end CVLab.CausalColumnSeam.QuietProbe.RankFunction

namespace CVLab.CausalColumnSeam.QuietProbe.RankTransfer

def relocationCheck (left right : RankTransfer) : Bool := pairs.all fun source => pairs.all fun target =>
  RankFunction.relocationCheck (entry left source target) (entry right source target)

theorem relocationCheck_exact (left right : RankTransfer) : relocationCheck left right = true ↔
    ∀ offset, Equivalent (shift offset left) (shift offset right) := by
  simp only [relocationCheck,List.all_eq_true,mem_pairs,true_implies,RankFunction.relocationCheck_exact,Equivalent,entry_shift]
  exact ⟨fun h off source target rank => h source target off rank,fun h source target off rank => h off source target rank⟩

theorem relocationCheck_context (left right : RankTransfer) : relocationCheck left right = true ↔
    ∀ offset before after input,
      act (multiply (multiply before (shift offset left)) after) input =
        act (multiply (multiply before (shift offset right)) after) input := by
  rw [relocationCheck_exact]
  exact ⟨fun same off => (context_exact ..).mp (same off),fun same off => (context_exact ..).mpr (same off)⟩

theorem relocation_of_equivalent (left right : RankTransfer) (first : NoUnitFloor left) (last : NoUnitFloor right)
    (eq : Equivalent left right) : relocationCheck left right = true := by
  simp only [relocationCheck,List.all_eq_true,mem_pairs,true_implies]
  exact fun a b => RankFunction.relocation_of_noUnit _ _ (first a b) (last a b) (eq a b)

end CVLab.CausalColumnSeam.QuietProbe.RankTransfer

namespace CVLab.CausalColumnSeam.QuietProbe

theorem planarSlice_noUnit (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (Observation span))
    (start length : Nat) : RankTransfer.NoUnitFloor
      (CompiledSlice.build (planarChecks high origin line queries) start length).transfer := by
  apply RankTransfer.noUnit_compile
  intro check used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  change i+2 ≠ 1
  omega

end CVLab.CausalColumnSeam.QuietProbe

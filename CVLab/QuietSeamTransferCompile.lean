import CVLab.QuietSeamTransfer

namespace CVLab.CausalColumnSeam.QuietProbe.RankTransfer

open RankFunction (eval keys eq_of_positive_le)

def compile (rows : List MonitorRow) : RankTransfer := rows.foldl extend identity

private theorem act_fold (matrix : RankTransfer) (checks : List MonitorRow) (input : RankMessage) :
    act (checks.foldl extend matrix) input = scanRanks (act matrix input) checks := by
  induction checks generalizing matrix with
  | nil => rfl
  | cons check rest ih =>
    simp only [List.foldl_cons,scanRanks]
    have step := ih (extend matrix check)
    simpa only [act_extend,scanRanks] using step

theorem act_compile (rows : List MonitorRow) (input : RankMessage) : act (compile rows) input = scanRanks input rows := by
  rw [compile,act_fold,act_identity]

private theorem shift_fold (offset : Nat) (checks : List MonitorRow) (matrix : RankTransfer) :
    shift offset (checks.foldl extend matrix) = (checks.map (MonitorRow.translate offset)).foldl extend (shift offset matrix) := by
  induction checks generalizing matrix with
  | nil => rfl
  | cons c rest ih => simp only [List.foldl_cons,List.map_cons,ih,shift_extend]

theorem shift_compile (offset : Nat) (rows : List MonitorRow) :
    shift offset (compile rows) = compile (rows.map (MonitorRow.translate offset)) := by
  rw [compile,shift_fold,shift_identity,compile]

theorem compile_paths_exact {input : RankMessage} {paths : RankPaths} (valid : RepresentsRanks input paths)
    (rows : List MonitorRow) : RepresentsRanks (act (compile rows) input) (scanPaths paths rows) := by
  rw [act_compile]
  exact scanRanks_exact valid rows

private theorem fold_keys (matrix : RankTransfer) (rows : List MonitorRow) (pool : List Nat)
    (before : HasKeys matrix pool) (zero : 0 ∈ pool) (deadlines : ∀ check ∈ rows, check.deadline-1 ∈ pool) :
    HasKeys (rows.foldl extend matrix) pool := by
  induction rows generalizing matrix with
  | nil => exact before
  | cons check rest ih =>
    exact ih (extend matrix check) (extend_keys matrix check pool before zero (deadlines _ List.mem_cons_self))
      (fun check next => deadlines check (List.mem_cons_of_mem _ next))

theorem compile_keys (rows : List MonitorRow) (pool : List Nat)
    (zero : 0 ∈ pool) (deadlines : ∀ check ∈ rows, check.deadline-1 ∈ pool) : HasKeys (compile rows) pool :=
  fold_keys identity rows pool (identity_keys pool zero) zero deadlines

private theorem fold_unique (matrix : RankTransfer) (rows : List MonitorRow)
    (unique : ∀ source target, (keys (entry matrix source target)).Nodup) :
    ∀ source target, (keys (entry (rows.foldl extend matrix) source target)).Nodup := by
  induction rows generalizing matrix with
  | nil => exact unique
  | cons check rest ih => exact ih (extend matrix check) (extend_unique matrix check)

theorem compile_unique (rows : List MonitorRow) (source target : SeamPair) :
    (keys (entry (compile rows) source target)).Nodup :=
  fold_unique identity rows identity_unique source target

/-- The pool may list each distinct deadline just once. No bound on
    the incoming rank or any global board is used. -/
theorem compile_entry_length (rows : List MonitorRow) (source target : SeamPair) (pool : List Nat)
    (zero : 0 ∈ pool) (deadlines : ∀ check ∈ rows, check.deadline-1 ∈ pool) :
    (entry (compile rows) source target).length ≤ pool.length := by
  have covered := compile_keys rows pool zero deadlines
  have count := nodup_length_of_subset _ pool (compile_unique rows source target) (covered source target)
  simpa only [keys,List.length_map] using count

theorem compile_entry_length_rows (rows : List MonitorRow) (source target : SeamPair) :
    (entry (compile rows) source target).length ≤ rows.length+1 := by
  have bound := compile_entry_length rows source target (0::rows.map (fun check => check.deadline-1))
    List.mem_cons_self (fun check has => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨check,has,rfl⟩))
  simpa only [List.length_cons,List.length_map] using bound

theorem noUnit_compile (rows : List MonitorRow) (stamps : ∀ row ∈ rows, row.stamp ≠ 1) : NoUnitFloor (compile rows) := by
  have build (start : RankTransfer) (valid : NoUnitFloor start) : NoUnitFloor (rows.foldl extend start) := by
    induction rows generalizing start with
    | nil => exact valid
    | cons c rest ih =>
      exact ih (fun row has => stamps row (List.mem_cons_of_mem _ has)) (extend start c)
        (noUnit_extend start c valid (stamps c List.mem_cons_self))
  exact build identity noUnit_identity

/-- Point queries on one entrance state recover individual matrix entries. -/
def singleRank (source : SeamPair) (rank : Nat) : RankMessage :=
  rankTable fun a b => if (a,b) = source then rank else 0

theorem act_single (matrix : RankTransfer) (source target : SeamPair) (rank : Nat) :
    rankAt (act matrix (singleRank source rank)) target.1 target.2 = eval (entry matrix source target) rank := by
  rcases target with ⟨b,c⟩
  apply eq_of_positive_le
  intro k pos
  rw [act_reads _ _ _ _ _ pos]
  have eta (p : SeamPair) : (p.1,p.2) = p := by cases p <;> rfl
  simp only [singleRank,rankAt_table,eta]
  constructor
  · rintro ⟨p,hit⟩
    by_cases same : p = source
    · subst p
      simpa only [if_true,if_pos rfl] using hit
    · simp only [if_neg same,RankFunction.eval_zero] at hit
      omega
  · intro hit
    exact ⟨source,by simpa only [if_true,if_pos rfl]⟩

def Equivalent (left right : RankTransfer) : Prop := ∀ source target rank,
  eval (entry left source target) rank = eval (entry right source target) rank

theorem equivalents_iff_act (left right : RankTransfer) :
    Equivalent left right ↔ ∀ input, act left input = act right input := by
  constructor
  · intro same input
    unfold Equivalent at same
    apply rankMessage_ext
    intro b c
    simp only [act,rankAt_table,same]
  · intro same source target rank
    have eq := congrArg (fun values => rankAt values target.1 target.2) (same (singleRank source rank))
    simpa only [act_single] using eq

theorem compile_append (left right : List MonitorRow) :
    Equivalent (compile (left++right)) (multiply (compile left) (compile right)) := by
  apply (equivalents_iff_act ..).mpr
  intro input
  rw [act_multiply,act_compile,act_compile,act_compile,scanRanks_append]

theorem multiply_assoc (a b c : RankTransfer) :
    Equivalent (multiply (multiply a b) c) (multiply a (multiply b c)) := by
  apply (equivalents_iff_act ..).mpr
  intro input
  simp only [act_multiply]

theorem context_exact (left right : RankTransfer) : Equivalent left right ↔
    ∀ before after input, act (multiply (multiply before left) after) input =
      act (multiply (multiply before right) after) input := by
  rw [equivalents_iff_act]
  constructor
  · intro same before after input
    simp only [act_multiply,same]
  · intro all input
    simpa only [act_multiply,act_identity] using all identity identity input

end CVLab.CausalColumnSeam.QuietProbe.RankTransfer

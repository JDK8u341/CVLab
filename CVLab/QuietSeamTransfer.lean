import CVLab.QuietSeamRankCompose

namespace CVLab.CausalColumnSeam.QuietProbe

abbrev SeamPair := Row × Row

/-- A finite matrix indexed by the two entrance rows and two exit rows. -/
abbrev RankTransfer := Vector (Vector (Vector (Vector RankFunction 8) 8) 8) 8

namespace RankTransfer

open RankFunction (eval keys normalize le_eval le_foldMax eq_of_positive_le)

def entry (matrix : RankTransfer) (source target : SeamPair) : RankFunction :=
  (((matrix.get source.1).get source.2).get target.1).get target.2

def table (f : SeamPair → SeamPair → RankFunction) : RankTransfer :=
  .ofFn fun a => .ofFn fun b => .ofFn fun c => .ofFn fun d => f (a,b) (c,d)

@[simp] theorem entry_table (f : SeamPair → SeamPair → RankFunction) (source target : SeamPair) :
    entry (table f) source target = f source target := by
  change (table f)[source.1.val][source.2.val][target.1.val][target.2.val] = _
  simp only [table,Vector.getElem_ofFn]

theorem ext (left right : RankTransfer) (same : ∀ source target, entry left source target = entry right source target) :
    left = right := by
  apply Vector.ext
  intro a ha
  apply Vector.ext
  intro b hb
  apply Vector.ext
  intro c hc
  apply Vector.ext
  intro d hd
  exact same (⟨a,ha⟩,⟨b,hb⟩) (⟨c,hc⟩,⟨d,hd⟩)

def pairs : List SeamPair := (List.finRange 8).flatMap fun a => (List.finRange 8).map fun b => (a,b)

theorem mem_pairs (p : SeamPair) : p ∈ pairs := by
  rcases p with ⟨a,b⟩
  exact List.mem_flatMap.mpr ⟨a,mem_finRange _,List.mem_map.mpr ⟨b,mem_finRange _,rfl⟩⟩

private def best (scores : SeamPair → Nat) : Nat := (pairs.map scores).foldr max 0

private theorem le_best (scores : SeamPair → Nat) (k : Nat) (pos : 0 < k) :
    k ≤ best scores ↔ ∃ p, k ≤ scores p := by
  rw [best,le_foldMax _ _ pos]
  simp only [List.mem_map]
  exact ⟨fun ⟨_,⟨p,_,rfl⟩,bound⟩ => ⟨p,bound⟩,
    fun ⟨p,bound⟩ => ⟨scores p,⟨p,mem_pairs p,rfl⟩,bound⟩⟩

private theorem eval_best (f : RankFunction) (scores : SeamPair → Nat) (k : Nat) (pos : 0 < k) :
    k ≤ eval f (best scores) ↔ ∃ p, k ≤ eval f (scores p) := by
  constructor
  · intro bound
    have reach : 0 < best scores := by
      by_cases empty : best scores = 0
      · rw [empty,RankFunction.eval_zero] at bound
        omega
      · omega
    obtain ⟨p,le⟩ := (le_best scores _ reach).mp (Nat.le_refl _)
    exact ⟨p,Nat.le_trans bound (RankFunction.eval_mono f le)⟩
  · rintro ⟨p,hit⟩
    have positive : 0 < scores p := by
      by_cases empty : scores p = 0
      · rw [empty,RankFunction.eval_zero] at hit
        omega
      · omega
    have le := (le_best scores _ positive).mpr ⟨p,Nat.le_refl _⟩
    exact Nat.le_trans hit (RankFunction.eval_mono f le)

def act (matrix : RankTransfer) (input : RankMessage) : RankMessage :=
  rankTable fun b c => best fun p => eval (entry matrix p (b,c)) (rankAt input p.1 p.2)

theorem act_reads (matrix : RankTransfer) (input : RankMessage) (b c : Row) (k : Nat) (pos : 0 < k) :
    k ≤ rankAt (act matrix input) b c ↔
      ∃ p : SeamPair, k ≤ eval (entry matrix p (b,c)) (rankAt input p.1 p.2) := by
  rw [act,rankAt_table,le_best _ _ pos]

def identity : RankTransfer := table fun a b => if a = b then [⟨0,0⟩] else []

private theorem eval_identity_entry (a b : SeamPair) (rank : Nat) :
    eval (entry identity a b) rank = if a = b then rank else 0 := by
  by_cases eq : a = b
  · simp only [identity,entry_table,if_pos eq,RankFunction.eval_cons,RankFunction.eval_nil,RankClause.eval,Nat.max_zero]
    split <;> omega
  · simp [identity,eq]

theorem act_identity (input : RankMessage) : act identity input = input := by
  apply rankMessage_ext
  intro b c
  apply eq_of_positive_le
  intro k pos
  rw [act_reads _ _ _ _ _ pos]
  simp only [eval_identity_entry]
  constructor
  · rintro ⟨p,reaches⟩
    by_cases equal : p = (b,c)
    · simpa [equal] using reaches
    · rw [if_neg equal] at reaches
      omega
  · intro reaches
    exact ⟨(b,c),by simpa only [if_pos rfl]⟩

private def merge {α : Type} (choices : List α) (f : α → RankFunction) : RankFunction :=
  normalize (choices.flatMap f)

private theorem le_merge {α : Type} (choices : List α) (f : α → RankFunction) (rank k : Nat) (pos : 0 < k) :
    k ≤ eval (merge choices f) rank ↔ ∃ x ∈ choices, k ≤ eval (f x) rank := by
  rw [merge,RankFunction.eval_normalize,le_eval _ _ _ pos]
  constructor
  · rintro ⟨clause,has,fire,bound⟩
    obtain ⟨x,inside,within⟩ := List.mem_flatMap.mp has
    exact ⟨x,inside,(le_eval _ _ _ pos).mpr ⟨clause,within,fire,bound⟩⟩
  · rintro ⟨x,inside,bound⟩
    obtain ⟨clause,within,fire,ge⟩ := (le_eval _ _ _ pos).mp bound
    exact ⟨clause,List.mem_flatMap.mpr ⟨x,inside,within⟩,fire,ge⟩

private theorem key_merge {α : Type} (choices : List α) (f : α → RankFunction) (k : Nat)
    (has : k ∈ keys (merge choices f)) : ∃ x ∈ choices, k ∈ keys (f x) := by
  rw [merge,RankFunction.keys_normalize] at has
  obtain ⟨clause,seen,rfl⟩ := List.mem_map.mp has
  obtain ⟨x,inside,within⟩ := List.mem_flatMap.mp seen
  exact ⟨x,inside,List.mem_map.mpr ⟨clause,within,rfl⟩⟩

def multiply (left right : RankTransfer) : RankTransfer :=
  table fun source target => merge pairs fun middle =>
    RankFunction.compose (entry left source middle) (entry right middle target)

theorem multiply_reads (left right : RankTransfer) (source target : SeamPair) (rank k : Nat) (pos : 0 < k) :
    k ≤ eval (entry (multiply left right) source target) rank ↔
      ∃ middle : SeamPair, k ≤ eval (entry right middle target) (eval (entry left source middle) rank) := by
  simp only [multiply,entry_table,le_merge _ _ _ _ pos,RankFunction.eval_compose,mem_pairs,true_and]

theorem act_multiply (left right : RankTransfer) (input : RankMessage) :
    act (multiply left right) input = act right (act left input) := by
  apply rankMessage_ext
  intro b c
  apply eq_of_positive_le
  intro k pos
  rw [act_reads _ _ _ _ _ pos,act_reads _ _ _ _ _ pos]
  simp only [multiply_reads _ _ _ _ _ _ pos,act,rankAt_table,eval_best _ _ _ pos]
  constructor
  · rintro ⟨source,middle,hit⟩
    exact ⟨middle,source,hit⟩
  · rintro ⟨middle,source,hit⟩
    exact ⟨source,middle,hit⟩

def forRow (check : MonitorRow) : RankTransfer :=
  table fun source target =>
    if source.2 = target.1 then RankFunction.fromRow check source.1 source.2 target.2 else []

theorem act_forRow (check : MonitorRow) (input : RankMessage) : act (forRow check) input = advanceRanks input check := by
  apply rankMessage_ext
  intro b c
  apply eq_of_positive_le
  intro k pos
  rw [act_reads _ _ _ _ _ pos,advanceRanks,rankAt_table]
  change (∃ p : SeamPair, k ≤ eval (entry (forRow check) p (b,c)) (rankAt input p.1 p.2)) ↔
    k ≤ ((List.finRange 8).map fun a => advanceRank check a b c (rankAt input a b)).foldr max 0
  rw [le_foldMax _ _ pos]
  simp only [forRow,entry_table,List.mem_map]
  constructor
  · rintro ⟨⟨a,d⟩,reach⟩
    by_cases aligned : d = b
    · subst d
      refine ⟨_,⟨a,mem_finRange _,rfl⟩,?_⟩
      simpa only [if_pos rfl,if_true,RankFunction.eval_fromRow] using reach
    · simp only [if_neg aligned,RankFunction.eval_nil] at reach
      omega
  · rintro ⟨_,⟨a,_,rfl⟩,reach⟩
    exact ⟨(a,b),by simpa only [if_pos rfl,if_true,RankFunction.eval_fromRow]⟩

/-- Multiplication by one row needs only the eight compatible seam pairs. -/
def extend (left : RankTransfer) (check : MonitorRow) : RankTransfer :=
  table fun source target => merge (List.finRange 8) fun a =>
    RankFunction.compose (entry left source (a,target.1)) (RankFunction.fromRow check a target.1 target.2)

theorem extend_reads (left : RankTransfer) (check : MonitorRow) (source target : SeamPair) (rank : Nat) :
    eval (entry (extend left check) source target) rank = eval (entry (multiply left (forRow check)) source target) rank := by
  apply eq_of_positive_le
  intro k pos
  rw [extend,entry_table,le_merge _ _ _ _ pos,multiply_reads _ _ _ _ _ _ pos]
  simp only [RankFunction.eval_compose,forRow,entry_table,mem_finRange,true_and]
  constructor
  · rintro ⟨a,reaches⟩
    exact ⟨(a,target.1),by simpa only [if_pos rfl]⟩
  · rintro ⟨⟨a,b⟩,reaches⟩
    by_cases matched : b = target.1
    · subst b
      exact ⟨a,by simpa only [if_pos rfl] using reaches⟩
    · simp only [if_neg matched,RankFunction.eval_nil] at reaches
      omega

theorem act_extend (left : RankTransfer) (check : MonitorRow) (input : RankMessage) :
    act (extend left check) input = advanceRanks (act left input) check := by
  rw [← act_forRow,← act_multiply]
  apply rankMessage_ext
  intro b c
  simp only [act,rankAt_table,extend_reads]

def HasKeys (matrix : RankTransfer) (pool : List Nat) : Prop :=
  ∀ source target k, k ∈ keys (entry matrix source target) → k ∈ pool

theorem identity_keys (pool : List Nat) (zero : 0 ∈ pool) : HasKeys identity pool := by
  intro source target k has
  by_cases same : source = target
  · have eq : k = 0 := by simpa [identity,same,keys] using has
    exact eq ▸ zero
  · simp [identity,same,keys] at has

theorem extend_keys (left : RankTransfer) (check : MonitorRow) (pool : List Nat) (keysBefore : HasKeys left pool)
    (zero : 0 ∈ pool) (deadline : check.deadline-1 ∈ pool) : HasKeys (extend left check) pool := by
  intro source target k has
  rw [extend,entry_table] at has
  obtain ⟨a,_,used⟩ := key_merge _ _ _ has
  rcases RankFunction.keys_compose _ _ _ used with old | fresh
  · exact keysBefore _ _ _ old
  · rcases RankFunction.keys_fromRow _ _ _ _ _ fresh with rfl | rfl
    · exact zero
    · exact deadline

theorem identity_unique (source target : SeamPair) : (keys (entry identity source target)).Nodup := by
  by_cases equal : source = target <;> simp [identity,equal,keys]

theorem extend_unique (left : RankTransfer) (check : MonitorRow) (source target : SeamPair) :
    (keys (entry (extend left check) source target)).Nodup := by
  rw [extend,entry_table,merge]
  exact RankFunction.keys_normalize_nodup _

theorem multiply_keys (left right : RankTransfer) (pool : List Nat) (a : HasKeys left pool) (b : HasKeys right pool) :
    HasKeys (multiply left right) pool := by
  intro source target k mem
  rw [multiply,entry_table] at mem
  obtain ⟨middle,_,placed⟩ := key_merge _ _ _ mem
  exact (RankFunction.keys_compose _ _ _ placed).elim (a source middle k) (b middle target k)

theorem multiply_unique (left right : RankTransfer) (source target : SeamPair) :
    (keys (entry (multiply left right) source target)).Nodup := by
  rw [multiply,entry_table,merge]
  exact RankFunction.keys_normalize_nodup _

def shift (offset : Nat) (matrix : RankTransfer) : RankTransfer :=
  table fun source target => RankFunction.shift offset (entry matrix source target)

@[simp] theorem entry_shift (offset : Nat) (matrix : RankTransfer) (source target : SeamPair) :
    entry (shift offset matrix) source target = RankFunction.shift offset (entry matrix source target) := by
  rw [shift,entry_table]

private theorem shift_merge {α : Type} (offset : Nat) (choices : List α) (f : α → RankFunction) :
    RankFunction.shift offset (merge choices f) = merge choices (fun c => RankFunction.shift offset (f c)) := by
  unfold merge
  rw [RankFunction.shift_normalize]
  congr 1
  induction choices with
  | nil => rfl
  | cons x rest ih => simp only [List.flatMap_cons,RankFunction.shift_append,ih]

theorem shift_identity (offset : Nat) : shift offset identity = identity := by
  apply ext
  intro source target
  by_cases same : source = target <;> simp [identity,same,RankFunction.shift,RankFunction.shiftClause]

theorem shift_multiply (offset : Nat) (left right : RankTransfer) :
    shift offset (multiply left right) = multiply (shift offset left) (shift offset right) := by
  apply ext
  intro source target
  simp only [entry_shift,multiply,entry_table,shift_merge,RankFunction.shift_compose]

theorem shift_extend (offset : Nat) (left : RankTransfer) (check : MonitorRow) :
    shift offset (extend left check) = extend (shift offset left) (check.translate offset) := by
  apply ext
  intro source target
  simp only [entry_shift,extend,entry_table,shift_merge,RankFunction.shift_compose,RankFunction.shift_fromRow]

theorem shift_add (first last : Nat) (matrix : RankTransfer) :
    shift last (shift first matrix) = shift (first+last) matrix := by
  apply ext
  intro source target
  simp only [entry_shift,RankFunction.shift,List.map_map,Function.comp_def,RankFunction.shiftClause,
    RankFunction.shiftIndex_add]
  rfl

theorem shift_zero_keys (offset : Nat) (matrix : RankTransfer) (zeroKeys : HasKeys matrix [0]) :
    HasKeys (shift offset matrix) [0] := by
  intro source target k mem
  rw [entry_shift,RankFunction.shift_keys] at mem
  obtain ⟨i,inside,rfl⟩ := List.mem_map.mp mem
  have zero : i = 0 := by simpa only [List.mem_singleton] using zeroKeys source target i inside
  simp [zero]

def NoUnitFloor (matrix : RankTransfer) : Prop := ∀ a b, RankFunction.NoUnitFloor (entry matrix a b)

theorem noUnit_identity : NoUnitFloor identity := by
  intro a b
  by_cases same : a = b <;> simp [identity,same,RankFunction.NoUnitFloor]

private theorem noUnit_merge {A : Type} (choices : List A) (f : A → RankFunction)
    (inside : ∀ a ∈ choices, RankFunction.NoUnitFloor (f a)) : RankFunction.NoUnitFloor (merge choices f) := by
  apply RankFunction.noUnit_normalize
  intro c mem
  obtain ⟨a,listed,has⟩ := List.mem_flatMap.mp mem
  exact inside a listed c has

theorem noUnit_extend (matrix : RankTransfer) (check : MonitorRow) (valid : NoUnitFloor matrix) (stamp : check.stamp ≠ 1) :
    NoUnitFloor (extend matrix check) := by
  intro a b
  rw [extend,entry_table]
  apply noUnit_merge
  intro row _
  exact RankFunction.noUnit_compose _ _ (valid _ _) (RankFunction.noUnit_fromRow check _ _ _ stamp)

theorem noUnit_multiply (left right : RankTransfer) (first : NoUnitFloor left) (last : NoUnitFloor right) :
    NoUnitFloor (multiply left right) := by
  intro a b
  rw [multiply,entry_table]
  apply noUnit_merge
  intro middle _
  exact RankFunction.noUnit_compose _ _ (first a middle) (last middle b)

end RankTransfer

end CVLab.CausalColumnSeam.QuietProbe

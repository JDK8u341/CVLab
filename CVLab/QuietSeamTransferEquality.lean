import CVLab.QuietSeamTransferCompile

namespace CVLab.CausalColumnSeam.QuietProbe.RankFunction

private theorem eval_eq_zero (f : RankFunction) (rank : Nat) (none : ∀ c ∈ f, ¬ c.key < rank) :
    eval f rank = 0 := by
  by_cases zero : eval f rank = 0
  · exact zero
  · obtain ⟨c,mem,fire,_⟩ := (le_eval f 1 rank (by decide)).mp (by omega)
    exact False.elim (none c mem fire)

theorem eval_replay (f : RankFunction) (first last : Nat) (order : first ≤ last)
    (unchanged : ∀ c ∈ f, c.key < last → c.key < first) :
    eval f last = if eval f first = 0 then 0 else max last (eval f first) := by
  by_cases zero : eval f first = 0
  · rw [if_pos zero]
    apply eval_eq_zero
    intro c mem hit
    have earlier := (le_eval f 1 first (by decide)).mpr
      ⟨c,mem,unchanged c mem hit,by have := unchanged c mem hit; omega⟩
    omega
  · rw [if_neg zero]
    apply eq_of_positive_le
    intro k pos
    rw [le_eval f k last pos]
    constructor
    · rintro ⟨c,mem,hit,bound⟩
      have floor : c.floor ≤ eval f first := by
        by_cases noFloor : c.floor = 0
        · omega
        · exact (le_eval f c.floor first (by omega)).mpr
            ⟨c,mem,unchanged c mem hit,Nat.le_max_right _ _⟩
      omega
    · intro bound
      by_cases preserved : k ≤ eval f first
      · obtain ⟨c,mem,hit,value⟩ := (le_eval f k first pos).mp preserved
        exact ⟨c,mem,by omega,by omega⟩
      · obtain ⟨c,mem,hit,_⟩ := (le_eval f 1 first (by decide)).mp (by omega)
        exact ⟨c,mem,by omega,by omega⟩

def eqCheck (left right : RankFunction) : Bool :=
  (keys left ++ keys right).all fun cut => eval left (cut+1) == eval right (cut+1)

/-- Testing immediately above each listed key is complete even for
    unbounded incoming ranks. -/
theorem eqCheck_exact (left right : RankFunction) :
    eqCheck left right = true ↔ ∀ rank, eval left rank = eval right rank := by
  simp only [eqCheck,List.all_eq_true,beq_iff_eq]
  constructor
  · intro checked rank
    let pool := keys left ++ keys right
    let below := pool.filter fun cut => decide (cut < rank)
    have contained (cut : Nat) : cut ∈ below ↔ cut ∈ pool ∧ cut < rank := by
      simp only [below,List.mem_filter,decide_eq_true_eq]
    cases found : below.max? with
    | none =>
      have empty := List.max?_eq_none_iff.mp found
      have noKey (f : RankFunction) (inPool : ∀ k ∈ keys f, k ∈ pool) : eval f rank = 0 := by
        apply eval_eq_zero
        intro c mem hit
        have within : c.key ∈ pool := inPool c.key (List.mem_map.mpr ⟨c,mem,rfl⟩)
        have impossible := (contained c.key).mpr ⟨within,hit⟩
        rw [empty] at impossible
        cases impossible
      rw [noKey left (fun k h => List.mem_append_left _ h),noKey right (fun k h => List.mem_append_right _ h)]
    | some key =>
      obtain ⟨within,largest⟩ := List.max?_eq_some_iff'.mp found
      obtain ⟨piece,cut⟩ := (contained key).mp within
      have sample : key+1 ≤ rank := by omega
      have replay (f : RankFunction) (inPool : ∀ k ∈ keys f, k ∈ pool) :
          eval f rank = if eval f (key+1) = 0 then 0 else max rank (eval f (key+1)) := by
        apply eval_replay f _ _ sample
        intro c mem hit
        have lower := largest c.key ((contained c.key).mpr ⟨inPool c.key (List.mem_map.mpr ⟨c,mem,rfl⟩),hit⟩)
        omega
      rw [replay left (fun k h => List.mem_append_left _ h),replay right (fun k h => List.mem_append_right _ h),
        checked key piece]
  · intro same cut _
    exact same (cut+1)

end CVLab.CausalColumnSeam.QuietProbe.RankFunction

namespace CVLab.CausalColumnSeam.QuietProbe.RankTransfer

def eqCheck (left right : RankTransfer) : Bool := pairs.all fun source => pairs.all fun target =>
  RankFunction.eqCheck (entry left source target) (entry right source target)

theorem eqCheck_exact (left right : RankTransfer) : eqCheck left right = true ↔ Equivalent left right := by
  simp only [eqCheck,List.all_eq_true,mem_pairs,true_implies,RankFunction.eqCheck_exact,Equivalent]

theorem eqCheck_context (left right : RankTransfer) : eqCheck left right = true ↔
    ∀ before after input, act (multiply (multiply before left) after) input =
      act (multiply (multiply before right) after) input :=
  (eqCheck_exact left right).trans (context_exact left right)

end CVLab.CausalColumnSeam.QuietProbe.RankTransfer

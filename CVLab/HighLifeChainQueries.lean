import CVLab.HighLifeLeastEvidence
import CVLab.MonotoneSearch
import CVLab.CellQueryPlan

namespace CVLab.HighLifeRowBlocks.Clause.Chain

variable {n : Nat}

def clauses (n : Nat) : List (Clause (Fin n)) :=
  (List.finRange n).filterMap (fun i =>
    if inRange : i.val+1 < n then some (.arrow i ⟨i.val+1,inRange⟩) else none)

def Increasing (values : Fin n → Bool) : Prop :=
  ∀ i j, i.val ≤ j.val → values i = true → values j = true

theorem clauses_exact (values : Fin n → Bool) :
    (clauses n).all (eval values) = true ↔ Increasing values := by
  rw [List.all_eq_true]
  constructor
  · intro fits
    have next (i : Fin n) (h : i.val+1 < n) : values i = true → values ⟨i.val+1,h⟩ = true := by
      intro on
      have mem : .arrow i ⟨i.val+1,h⟩ ∈ clauses n := List.mem_filterMap.mpr
        ⟨i,mem_finRange i,by simp [h]⟩
      simpa [eval,on] using fits _ mem
    intro i j le on
    have through (d : Nat) (h : i.val+d < n) : values ⟨i.val+d,h⟩ = true := by
      induction d with
      | zero => exact on
      | succ d ih => exact next ⟨i.val+d,by omega⟩ h (ih (by omega))
    have same : i.val+(j.val-i.val) = j.val := Nat.add_sub_of_le le
    have within : i.val+(j.val-i.val) < n := same.symm ▸ j.isLt
    have hit := through (j.val-i.val) within
    rwa [show (⟨_,within⟩ : Fin n) = j from Fin.ext same] at hit
  · intro increasing clause mem
    obtain ⟨i,_,isClause⟩ := List.mem_filterMap.mp mem
    split at isClause
    · rename_i inRange
      cases Option.some.inj isClause
      cases bit : values i
      · simp [eval,bit]
      · simpa [eval,bit] using increasing i ⟨i.val+1,inRange⟩ (Nat.le_succ _) bit
    · contradiction

/-- A threshold is the entire information needed to generate this row word. -/
def bits (threshold : Fin (n+1)) (i : Fin n) : Bool := decide (threshold.val ≤ i.val)

theorem bits_increasing (threshold : Fin (n+1)) : Increasing (bits threshold) := by
  intro i j le on
  exact decide_eq_true (Nat.le_trans (of_decide_eq_true on) le)

def word (threshold : Fin (n+1)) (i : Int) : Bool :=
  decide ((threshold.val : Int) ≤ i ∧ i < (n : Int))

theorem advance (threshold : Fin (n+1)) (clock : Int) (steps : Nat) :
    read (word threshold) (clock+steps) = evolve highLife steps (read (word threshold) clock) :=
  read_advance _ _ _

def marker (i : Nat) : Point := (0,4*(i : Int)+1)

theorem marker_exact (threshold : Fin (n+1)) (i : Fin n) :
    read (word threshold) 0 (marker i.val) = bits threshold i := by
  rw [marker,recover_zero]
  simp [word,bits,i.isLt]

theorem marker_signed_exact (threshold : Fin (n+1)) (clock : Int) (i : Fin n) :
    Bool.xor (read (word threshold) clock (marker i.val)) (decide (2 ≤ (phase clock).val)) = bits threshold i := by
  rw [show Bool.xor (read (word threshold) clock (marker i.val)) (decide (2 ≤ (phase clock).val)) =
    word threshold (i.val : Int) from recover _ _ _]
  simp [word,bits,i.isLt]

/-- The upper sentinel is known, so every predicate call made by search is a marker read. -/
private def readMarker (sample : Nat → Bool) (n i : Nat) : Bool := if i < n then sample i else true

def locateBy (n : Nat) (sample : Nat → Bool) : MonotoneSearch.Result :=
  MonotoneSearch.search (readMarker sample n) 0 n

def locate (n : Nat) (config : Config) : MonotoneSearch.Result :=
  locateBy n (config ∘ marker)

theorem locateBy_exact (threshold : Fin (n+1)) (sample : Nat → Bool)
    (agrees : ∀ i : Fin n, sample i.val = bits threshold i) :
    (locateBy n sample).index = threshold.val := by
  have answer (i : Nat) : readMarker sample n i = decide (threshold.val ≤ i) := by
    by_cases inside : i < n
    · exact (if_pos inside).trans (agrees ⟨i,inside⟩)
    · have past : threshold.val ≤ i := by have := threshold.isLt; omega
      simp [readMarker,inside,past]
  have mono (i j : Nat) (le : i ≤ j) (on : readMarker sample n i = true) :
      readMarker sample n j = true := by
    rw [answer] at on ⊢
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true on) le)
  have spec := MonotoneSearch.search_spec _ mono 0 n (Nat.zero_le n)
  dsimp only at spec
  let pos := (locateBy n sample).index
  change 0 ≤ pos ∧ pos ≤ n ∧
    (∀ i, 0 ≤ i → i < pos → readMarker sample n i = false) ∧
    (∀ i, pos ≤ i → i < n → readMarker sample n i = true) at spec
  change pos = threshold.val
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro smaller
    have no := spec.2.2.1 threshold.val (Nat.zero_le _) smaller
    rw [answer] at no
    simp at no
  · apply Nat.le_of_not_gt
    intro smaller
    have yes := spec.2.2.2 _ (Nat.le_refl _) (by have := threshold.isLt; omega)
    rw [answer] at yes
    exact (Nat.not_le_of_lt smaller) (of_decide_eq_true yes)

theorem locate_of_markers (threshold : Fin (n+1)) (config : Config)
    (agrees : ∀ i : Fin n, config (marker i.val) = bits threshold i) :
    (locate n config).index = threshold.val := locateBy_exact threshold (config ∘ marker) agrees

theorem locate_exact (threshold : Fin (n+1)) :
    (locate n (read (word threshold) 0)).index = threshold.val :=
  locate_of_markers threshold _ (marker_exact threshold)

theorem locateBy_budget (sample : Nat → Bool) (budget : Nat) (fits : n+1 ≤ 2^budget) :
    (locateBy n sample).comparisons ≤ budget := MonotoneSearch.comparison_bound _ budget 0 n (by omega)

theorem locate_budget (config : Config) (budget : Nat) (fits : n+1 ≤ 2^budget) :
    (locate n config).comparisons ≤ budget := locateBy_budget _ budget fits

def locateAt (n : Nat) (clock : Int) (config : Config) : MonotoneSearch.Result :=
  let flip := decide (2 ≤ (phase clock).val)
  locate n (fun p => Bool.xor (config p) flip)

theorem locateAt_exact (threshold : Fin (n+1)) (clock : Int) :
    (locateAt n clock (read (word threshold) clock)).index = threshold.val := by
  exact locate_of_markers threshold _ (marker_signed_exact threshold clock)

theorem locateAt_budget (clock : Int) (config : Config) (budget : Nat) (fits : n+1 ≤ 2^budget) :
    (locateAt n clock config).comparisons ≤ budget := locate_budget _ budget fits

theorem increasing_encoding (v : Fin n → Bool) (increasing : Increasing v) :
    ∃ threshold : Fin (n+1), bits threshold = v := by
  let ext := fun i : Nat => if h : i < n then v ⟨i,h⟩ else true
  have mono (i j : Nat) (le : i ≤ j) (on : ext i = true) : ext j = true := by
    by_cases jIn : j < n
    · have iIn := Nat.lt_of_le_of_lt le jIn
      exact (dif_pos jIn).trans (increasing ⟨i,iIn⟩ ⟨j,jIn⟩ le ((dif_pos iIn).symm.trans on))
    · exact dif_neg jIn
  have spec := MonotoneSearch.search_spec ext mono 0 n (Nat.zero_le n)
  let pos := (MonotoneSearch.search ext 0 n).index
  change 0 ≤ pos ∧ pos ≤ n ∧ _ at spec
  refine ⟨⟨pos,Nat.lt_succ_of_le spec.2.1⟩,funext fun i => ?_⟩
  by_cases past : pos ≤ i.val
  · exact (decide_eq_true past).trans ((dif_pos i.isLt).symm.trans (spec.2.2.2 i.val past i.isLt)).symm
  · exact (decide_eq_false past).trans
      ((dif_pos i.isLt).symm.trans (spec.2.2.1 i.val (Nat.zero_le _) (Nat.lt_of_not_ge past))).symm

theorem summary_thresholds (v : Fin n → Bool) :
    (summarizeLocal (clauses n) id).Accepts v ↔ ∃ threshold : Fin (n+1), bits threshold = v := by
  rw [summarizeLocal_exact]
  constructor
  · rintro ⟨full,valid,atName⟩
    have ⟨t,encodes⟩ := increasing_encoding full ((clauses_exact full).mp valid)
    exact ⟨t,encodes.trans (funext atName)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨bits t,(clauses_exact _).mpr (bits_increasing t),fun _ => rfl⟩

theorem fixed_markers (observed : List (Fin n)) :
    (∀ a b : Fin (n+1), (∀ i ∈ observed, bits a i = bits b i) → a = b) ↔ ∀ i, i ∈ observed := by
  have distinguish (a b : Fin (n+1)) (lt : a.val < b.val) :
      ∃ i : Fin n, bits a i ≠ bits b i := by
    refine ⟨⟨a.val,by have := b.isLt; omega⟩,?_⟩
    simp [bits,Nat.not_le_of_lt lt]
  constructor
  · intro determines i
    apply Decidable.byContradiction
    intro absent
    let a : Fin (n+1) := ⟨i.val,by have := i.isLt; omega⟩
    let b : Fin (n+1) := ⟨i.val+1,by have := i.isLt; omega⟩
    have same := determines a b (fun j mem => by
      have different : i.val ≠ j.val := fun eq => absent ((Fin.ext eq).symm ▸ mem)
      have gate : i.val ≤ j.val ↔ i.val+1 ≤ j.val := by omega
      simp [bits,a,b,gate])
    have impossible := congrArg Fin.val same
    simp [a,b] at impossible
  · intro all a b same
    apply Fin.ext
    rcases Nat.lt_trichotomy a.val b.val with lt | eq | gt
    · obtain ⟨i,notsame⟩ := distinguish a b lt
      exact False.elim (notsame (same i (all i)))
    · exact eq
    · obtain ⟨i,notsame⟩ := distinguish b a gt
      exact False.elim (notsame (same i (all i)).symm)

theorem fixed_budget (observed : List (Fin n))
    (decodes : ∀ a b : Fin (n+1), (∀ i ∈ observed, bits a i = bits b i) → a = b) :
    n ≤ observed.length := by
  have required := (fixed_markers observed).mp decodes
  simpa using nodup_length_of_subset _ observed (finRange_distinct n) (fun i _ => required i)

theorem fixed_markers_at (clock : Int) (observed : List (Fin n)) :
    (∀ a b : Fin (n+1), (∀ i ∈ observed, read (word a) clock (marker i.val) =
      read (word b) clock (marker i.val)) → a = b) ↔ ∀ i, i ∈ observed := by
  rw [← fixed_markers observed]
  have sample (a b : Fin (n+1)) (i : Fin n) :
      read (word a) clock (marker i.val) = read (word b) clock (marker i.val) ↔ bits a i = bits b i := by
    rw [← marker_signed_exact a clock i,← marker_signed_exact b clock i,Bool.xor_left_inj]
  simp only [sample]

private def leaves : CellQueryPlan.Plan α Q → List α
  | .done a => [a]
  | .ask _ next => leaves (next false) ++ leaves (next true)

private theorem run_mem_leaves (plan : CellQueryPlan.Plan α Q) (view : Q → Bool) :
    CellQueryPlan.run view plan ∈ leaves plan := by
  induction plan with
  | done => simp [CellQueryPlan.run,leaves]
  | ask query next ih =>
    cases reply : view query <;> simp [CellQueryPlan.run,leaves,reply,ih]

private theorem leaves_bound (plan : CellQueryPlan.Plan α Q) :
    (leaves plan).length ≤ 2^plan.depth := by
  induction plan with
  | done => simp [leaves,CellQueryPlan.depth]
  | ask query next ih =>
    have left := Nat.le_trans (ih false) (Nat.pow_le_pow_right (by decide)
      (Nat.le_max_left (next false).depth (next true).depth))
    have right := Nat.le_trans (ih true) (Nat.pow_le_pow_right (by decide)
      (Nat.le_max_right (next false).depth (next true).depth))
    simp only [leaves,List.length_append,CellQueryPlan.depth,Nat.pow_succ]
    change _ ≤ 2^max (next false).depth (next true).depth * 2
    omega

/-- Every decoder that distinguishes the thresholds needs this many binary leaves. -/
theorem decision_bound (plan : CellQueryPlan.Plan Nat Q) (view : Fin (n+1) → Q → Bool)
    (decodes : ∀ threshold, CellQueryPlan.run (view threshold) plan = threshold.val) :
    n+1 ≤ 2^plan.depth := by
  apply Nat.le_trans _ (leaves_bound plan)
  rw [← @List.length_range (n+1)]
  apply nodup_length_of_subset _ _ List.nodup_range
  intro i inRange
  let t : Fin (n+1) := ⟨i,List.mem_range.mp inRange⟩
  simpa only [decodes t] using run_mem_leaves plan (view t)

def budget (n : Nat) : Nat := if n = 0 then 0 else n.log2+1

theorem budget_exact (n b : Nat) : budget n ≤ b ↔ n+1 ≤ 2^b := by
  by_cases empty : n = 0
  · subst n
    have pos : 0 < (2 : Nat)^b := Nat.pow_pos (by decide)
    simp [budget]
    omega
  · rw [budget,if_neg empty]
    change n.log2 < b ↔ n < 2^b
    exact Nat.log2_lt empty

theorem optimal_depth (plan : CellQueryPlan.Plan Nat Q) (view : Fin (n+1) → Q → Bool)
    (decodes : ∀ threshold, CellQueryPlan.run (view threshold) plan = threshold.val) :
    budget n ≤ plan.depth := (budget_exact _ _).mpr (decision_bound plan view decodes)

theorem locateAt_worst_bound (clock : Int) (config : Config) :
    (locateAt n clock config).comparisons ≤ budget n :=
  locateAt_budget clock config _ ((budget_exact _ _).mp (Nat.le_refl _))

private theorem allTrue_count (n count : Nat) :
    (MonotoneSearch.searchFrom (fun _ => true) 0 n count).comparisons = count+budget n := by
  by_cases empty : n = 0
  · subst n
    simp [MonotoneSearch.searchFrom,budget]
  by_cases single : n = 1
  · subst n
    simp [MonotoneSearch.searchFrom,budget,show (1 : Nat).log2 = 0 from @Nat.log2_two_pow 0]
  have large : 2 ≤ n := by omega
  have half : 0 < n/2 := by omega
  have log : n.log2 = (n/2).log2+1 := by rw [Nat.log2,if_pos large]
  rw [MonotoneSearch.searchFrom,if_pos (Nat.pos_of_ne_zero empty)]
  simp only [Nat.zero_add,if_true]
  rw [allTrue_count (n/2) (count+1)]
  simp only [budget,if_neg empty,if_neg (Nat.ne_of_gt half),log]
  omega
termination_by n
decreasing_by omega

/-- The physical search attains its worst case even on the all-live finite word. -/
theorem locateAt_worst_attained (clock : Int) :
    (locateAt n clock (read (word (0 : Fin (n+1))) clock)).comparisons = budget n := by
  have allTrue : readMarker (fun i => Bool.xor (read (word (0 : Fin (n+1))) clock (marker i))
      (decide (2 ≤ (phase clock).val))) n = fun _ => true := by
    funext i
    by_cases inside : i < n
    · rw [readMarker,if_pos inside]
      exact (marker_signed_exact (0 : Fin (n+1)) clock ⟨i,inside⟩).trans (by simp [bits])
    · simp [readMarker,inside]
  unfold locateAt locate locateBy MonotoneSearch.search
  dsimp only [Function.comp_def]
  rw [allTrue,allTrue_count]
  simp

end CVLab.HighLifeRowBlocks.Clause.Chain

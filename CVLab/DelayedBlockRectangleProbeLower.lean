import CVLab.DelayedBlockRectanglePhaseProbes

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.ProbeComplexity

/-- If every distinct name owns at least `k` visits, the list contains at least
    `k` visits per name. An unowned visit still contributes to its length. -/
theorem owner_budget {α β : Type} [DecidableEq β] (owner : α → Option β) (k : Nat)
    (names : List β) (visits : List α) (unique : names.Nodup)
    (covered : ∀ i ∈ names, k ≤ (visits.filter fun p => decide (owner p = some i)).length) :
    k * names.length ≤ visits.length := by
  induction names generalizing visits with
  | nil => simp
  | cons i names ih =>
    obtain ⟨fresh,restUnique⟩ := List.nodup_cons.mp unique
    let rest := visits.filter fun p => decide (owner p ≠ some i)
    have headSize := covered i List.mem_cons_self
    have tailSize := ih rest restUnique (by
      intro j hj
      have different : j ≠ i := fun eq => fresh (eq ▸ hj)
      have same : (rest.filter fun p => decide (owner p = some j)) =
          visits.filter fun p => decide (owner p = some j) := by
        dsimp only [rest]
        rw [List.filter_filter]
        apply List.filter_congr
        intro p _
        by_cases atJ : owner p = some j <;> simp [atJ,different]
      rw [same]
      exact covered j (List.mem_cons_of_mem _ hj))
    have total := List.length_eq_countP_add_countP (l := visits) (fun p => decide (owner p = some i))
    simp only [List.countP_eq_length_filter,decide_eq_true_eq] at total
    change visits.length = (visits.filter fun p => decide (owner p = some i)).length + rest.length at total
    simp only [List.length_cons,Nat.mul_succ]
    omega

/-- A short ordered list leaves some optional owner below the requested quota,
    regardless of repeat visits or the presence of unowned elements. -/
theorem exists_sparse_owner {α : Type} (owner : α → Option (Fin n)) (k : Nat)
    (visits : List α) (short : visits.length < k * n) :
    ∃ i, (visits.filter fun p => decide (owner p = some i)).length < k := by
  apply Classical.byContradiction
  intro none
  have frequent (i : Fin n) : k ≤ (visits.filter fun p => decide (owner p = some i)).length :=
    Nat.le_of_not_gt fun low => none ⟨i,low⟩
  have size := owner_budget owner k (List.finRange n) visits (finRange_distinct _) (fun i _ => frequent i)
  rw [List.length_finRange] at size
  omega

/-- With at most one visit to this owner, a choice of time can make all
    visits dark if every individual site is dark at some time. -/
private theorem dark_at_sparse_owner {α β τ : Type} [DecidableEq β] [Inhabited τ]
    (owner : α → Option β) (i : β) (visits : List α) (read : τ → α → Bool)
    (few : (visits.filter fun p => decide (owner p = some i)).length < 2)
    (outside : ∀ t p, owner p ≠ some i → read t p = false)
    (missed : ∀ p, ∃ t, read t p = false) : ∃ t, ∀ p ∈ visits, read t p = false := by
  have listed (p : α) (mem : p ∈ visits) (owned : owner p = some i) :
      p ∈ visits.filter (fun q => decide (owner q = some i)) := List.mem_filter.mpr ⟨mem,by simp [owned]⟩
  cases hits : visits.filter (fun q => decide (owner q = some i)) with
  | nil =>
    refine ⟨default,fun p mem => outside _ _ (fun owned => ?_)⟩
    simpa only [hits,List.not_mem_nil] using listed p mem owned
  | cons q rest =>
    cases rest with
    | nil =>
      obtain ⟨t,dark⟩ := missed q
      refine ⟨t,fun p mem => ?_⟩
      by_cases h : owner p = some i
      · have eq : p = q := by simpa [hits] using listed p mem h
        exact eq ▸ dark
      · exact outside _ _ h
    | cons r tail =>
      simp [hits] at few
      omega

/-- The empty axis realizes the constant-dark plane at every clock. -/
theorem render_empty {high : Bool} (atlas : Atlas high) (n t : Nat) :
    renderRule atlas (⟨[]⟩ : Slice n) t = (fun _ => false) := by
  funext p
  rw [← readLane_exact,readLane,readNamed_owner]
  cases pointOwner high n p <;> simp [member]

/-- A list shorter than two probes per name misses a whole nonempty plane.
    One active name and a clock in the first three generations suffice. -/
theorem short_dark_singleton {high : Bool} (atlas : Atlas high) (n : Nat) (qs : List Point)
    (short : qs.length < 2 * n) :
    ∃ (i : Fin n) (t : Fin 3), (∀ p ∈ qs, renderRule atlas (singleton i) t.val p = false) ∧
      renderRule atlas (singleton i) t.val ≠ (fun _ => false) := by
  let owner := pointOwner high n
  obtain ⟨i,few⟩ := exists_sparse_owner owner 2 qs short
  obtain ⟨t,dark⟩ := dark_at_sparse_owner owner i qs
    (fun (t : Fin 3) => renderRule atlas (singleton i) t.val) few
    (fun t => singleton_dark_of_owner_ne atlas i t.val) (singleton_missed atlas i)
  refine ⟨i,t,dark,fun allDark => ?_⟩
  have eq := congrFun allDark (markerSite high t.val i)
  rw [renderRule_marker,(member_singleton i i).mpr rfl] at eq
  contradiction

theorem short_dark_twin {high : Bool} (atlas : Atlas high) (n : Nat) (qs : List Point)
    (short : qs.length < 2 * n) :
    ∃ (a : Slice n) (t : Nat), (∀ p ∈ qs, renderRule atlas a t p = false) ∧
      renderRule atlas a t ≠ (fun _ => false) := by
  obtain ⟨i,t,dark,ne⟩ := short_dark_singleton atlas n qs short
  exact ⟨singleton i,t.val,dark,ne⟩

/-- Any fixed list that distinguishes all rendered planes needs two visits per
    name. Coordinates may be arbitrary, repeated, and in any order. -/
theorem fixed_probes_lower {high : Bool} (atlas : Atlas high) (n : Nat) (qs : List Point)
    (separates : ∀ (a b : Slice n) (s t : Nat),
      qs.map (renderRule atlas a s) = qs.map (renderRule atlas b t) →
      renderRule atlas a s = renderRule atlas b t) : 2 * n ≤ qs.length := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨a,t,dark,ne⟩ := short_dark_twin atlas n qs short
  apply ne
  rw [← render_empty atlas n 0]
  apply separates
  rw [render_empty]
  exact List.map_congr_left dark

/-- Exact budget for distinguishing the full rendered plane by fixed point
    queries at one unknown clock, including the empty axis. -/
theorem fixed_probe_budget_iff {high : Bool} (atlas : Atlas high) (n budget : Nat) :
    (∃ qs : List Point, qs.length ≤ budget ∧ ∀ (a b : Slice n) (s t : Nat),
      qs.map (renderRule atlas a s) = qs.map (renderRule atlas b t) →
      renderRule atlas a s = renderRule atlas b t) ↔ 2 * n ≤ budget := by
  constructor
  · rintro ⟨qs,length,separates⟩
    exact Nat.le_trans (fixed_probes_lower atlas n qs separates) length
  · intro enough
    exact ⟨probeSites high n,(probeSites_length high n).symm ▸ enough,
      fun a b s t => (probeSites_complete atlas a b s t).mp⟩

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.ProbeComplexity

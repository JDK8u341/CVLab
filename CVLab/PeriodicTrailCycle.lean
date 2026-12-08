import CVLab.PeriodicTrailColumns

namespace CVLab.PeriodicColumns.TrailColumns

/-- Both edges incident to a hole use its same residue identity. -/
def compatible (probes : List Probe) (a b : Fin (p+1)) : Bool := (Gap.mk a b).accepts probes

private theorem ordered_sublist (xs ys : List (Fin (p+1))) (first : xs.Pairwise (fun a b => a.val < b.val))
    (second : ys.Pairwise (fun a b => a.val < b.val)) (included : ∀ x ∈ xs, x ∈ ys) : xs.Sublist ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .slnil
    | cons a rest => exact False.elim (List.not_mem_nil (included a List.mem_cons_self))
  | cons b pool ih =>
    have poolOrder := (List.pairwise_cons.mp second).2
    cases xs with
    | nil => exact List.nil_sublist _
    | cons a rest =>
      have restOrder := (List.pairwise_cons.mp first).2
      by_cases same : a = b
      · subst b
        refine (ih rest restOrder poolOrder ?_).cons₂ a
        intro z used
        have unequal : z ≠ a := fun eq => (Nat.ne_of_lt (List.rel_of_pairwise_cons first used)) (congrArg Fin.val eq).symm
        exact (List.mem_cons.mp (included z (List.mem_cons_of_mem _ used))).resolve_left unequal
      · have known := (List.mem_cons.mp (included a List.mem_cons_self)).resolve_left same
        have lower := List.rel_of_pairwise_cons second known
        refine (ih (a::rest) first poolOrder ?_).cons b
        intro z used
        have upper : a.val ≤ z.val := by
          rcases List.mem_cons.mp used with rfl | tail
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (List.rel_of_pairwise_cons first tail)
        have unequal : z ≠ b := fun eq => (Nat.ne_of_lt (Nat.lt_of_lt_of_le lower upper)) (congrArg Fin.val eq).symm
        exact (List.mem_cons.mp (included z used)).resolve_left unequal

/-- Find an ordered minimum witness by checking the all-live row and then solving the candidate graph. -/
def solveHoles (p : Nat) (probes : List Probe) : Option (List (Fin (p+1))) :=
  if check p probes [] then some [] else
    OrderedCycles.solveCached (compatible probes) (candidates p probes).toArray

theorem solveHoles_sound {p : Nat} {probes : List Probe} {holes : List (Fin (p+1))}
    (found : solveHoles p probes = some holes) :
    holes.Pairwise (fun a b => a.val < b.val) ∧ (∀ i ∈ holes, i ∈ candidates p probes) ∧
      Fits probes (SparseRow.ofZeros p holes).alive := by
  unfold solveHoles at found
  split at found
  · rename_i emptyFits
    cases Option.some.inj found
    exact ⟨.nil,by simp,(check_exact p probes []).mp emptyFits⟩
  · obtain ⟨uses,allowed⟩ := OrderedCycles.solveCached_sound _ _ _ found
    have within : holes.Sublist (candidates p probes) := by simpa using uses
    have ordered := (candidates_ordered p probes).sublist within
    have nonempty : holes ≠ [] := by intro h; simp [h,OrderedCycles.Cycle] at allowed
    have allGaps := (ringGaps_cycle (compatible probes) holes nonempty).mp allowed
    exact ⟨ordered,fun _ haveHole => within.subset haveHole,(ringGaps_exact holes ordered nonempty probes).mp allGaps⟩

/-- Comparison with any fitting row of the same period, including rows not supported on the candidates. -/
theorem solveHoles_le (p : Nat) (probes : List Probe) (row : Row p) (fit : Fits probes row) :
    ∃ holes, solveHoles p probes = some holes ∧ holes.length ≤ FrontInverse.zeroCount row := by
  unfold solveHoles
  split
  · exact ⟨[],rfl,Nat.zero_le _⟩
  · rename_i emptyMisses
    obtain ⟨holes,ordered,within,bound,agrees⟩ := candidate_sorted_form p probes row
    have compressedFit : Fits probes (SparseRow.ofZeros p holes).alive := by
      intro q used
      exact (agrees q used).trans (fit q used)
    have nonempty : holes ≠ [] := by
      intro h
      subst holes
      exact emptyMisses ((check_exact p probes []).mpr compressedFit)
    have allowed := (ringGaps_cycle (compatible probes) holes nonempty).mpr
      ((ringGaps_exact holes ordered nonempty probes).mpr compressedFit)
    have sub := ordered_sublist holes (candidates p probes) ordered (candidates_ordered p probes) within
    obtain ⟨answer,hit,smaller⟩ := OrderedCycles.solveCached_le (compatible probes) (candidates p probes).toArray
      holes (by simpa using sub) allowed
    exact ⟨answer,hit,Nat.le_trans smaller bound⟩

private theorem zeroCount_exact (holes : List (Fin (p+1))) (ordered : holes.Pairwise (fun a b => a.val < b.val)) :
    FrontInverse.zeroCount (SparseRow.ofZeros p holes).alive = holes.length := by
  let zero := (List.finRange (p+1)).filter fun i => !(SparseRow.ofZeros p holes).alive i
  have membership (i : Fin (p+1)) : i ∈ zero ↔ i ∈ holes := by
    simp only [zero,List.mem_filter,Bool.not_eq_true',dead_ofZeros]
    exact ⟨And.right,fun used => ⟨mem_finRange i,used⟩⟩
  have unique : holes.Nodup := ordered.imp fun increasing eq => (Nat.ne_of_lt increasing) (congrArg Fin.val eq)
  exact Nat.le_antisymm
    (nodup_length_of_subset _ _ ((finRange_distinct _).filter _) fun i => (membership i).mp)
    (nodup_length_of_subset _ _ unique fun i => (membership i).mpr)

/-- Produce a sparse program only once, after the graph search has found the minimum witness. -/
def compile (p : Nat) (origin : Int) (probes : List Probe) : Option (FrontProgram p) :=
  (solveHoles p probes).map fun holes => ⟨SparseRow.ofZeros p holes,origin,0⟩

theorem compile_sound {p : Nat} {origin : Int} {probes : List Probe} {program : FrontProgram p}
    (found : compile p origin probes = some program) :
    program.origin = origin ∧ program.time = 0 ∧ Fits probes program.row.alive := by
  obtain ⟨holes,selected,rfl⟩ := Option.map_eq_some'.mp found
  exact ⟨rfl,rfl,(solveHoles_sound selected).2.2⟩

theorem compile_complete (p : Nat) (origin : Int) (probes : List Probe) :
    (compile p origin probes).isSome = true ↔ ∃ row : Row p, Fits probes row := by
  constructor
  · intro success
    obtain ⟨program,hit⟩ := Option.isSome_iff_exists.mp success
    exact ⟨_,(compile_sound hit).2.2⟩
  · rintro ⟨row,fit⟩
    obtain ⟨holes,selected,_⟩ := solveHoles_le p probes row fit
    simp [compile,selected]

theorem compile_optimal {p : Nat} {origin : Int} {probes : List Probe} {program : FrontProgram p}
    (found : compile p origin probes = some program) (row : Row p) (fit : Fits probes row) :
    FrontInverse.zeroCount program.row.alive ≤ FrontInverse.zeroCount row := by
  obtain ⟨holes,selected,rfl⟩ := Option.map_eq_some'.mp found
  obtain ⟨other,hit,cost⟩ := solveHoles_le p probes row fit
  rw [zeroCount_exact holes (solveHoles_sound selected).1,Option.some.inj (selected.symm.trans hit)]
  exact cost

theorem compile_physical {p : Nat} {origin : Int} {probes : List Probe} {program : FrontProgram p}
    (found : compile p origin probes = some program) (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ∀ probe ∈ probes, evolve rule probe.query.age program.initial (probe.site origin) = probe.query.live := by
  obtain ⟨start,_,fit⟩ := compile_sound found
  intro probe used
  rw [FrontProgram.initial,start,Probe.site,← probe.query.read_physical _ _ _ rule supported]
  exact fit probe used

end CVLab.PeriodicColumns.TrailColumns

import CVLab.AffineDirections
import CVLab.AffineNormalize

namespace CVLab.AffineCore

def Equation.normalize (r : Equation n) : Equation n :=
  let pair := AffineNormalize.reduce r.constant r.coeff
  ⟨pair.1,pair.2⟩

theorem Equation.normalize_iff (r : Equation n) (x : Fin n → Int) :
    r.normalize.eval x = 0 ↔ r.eval x = 0 :=
  AffineNormalize.zero_iff r.constant r.coeff x

variable {α : Type}

/-- All labels survive the row transformations. Each recursive call
    drops one coordinate. The result only mentions original labels. -/
private def select : (n : Nat) → List (α × Equation n) → List α
  | 0, rows =>
    match rows.find? (fun p => decide (p.2.constant ≠ 0)) with
    | none => []
    | some p => [p.1]
  | n+1, rows =>
    match rows.find? (fun p => decide (p.2.head ≠ 0)) with
    | none => select n (rows.map (fun q => (q.1,q.2.tail)))
    | some p =>
      p.1 :: select n (rows.map (fun q => (q.1,(p.2.eliminate q.2).normalize)))

/-- Compile each row once, then pivot on at most n variable columns
    and one constant column. There is no search over assignments. -/
def extract (f : α → Equation n) (rs : List α) : List α :=
  select n (rs.map (fun r => (r,f r)))

private theorem extract_zero (f : α → Equation 0) (rs : List α) :
    extract f rs =
      match rs.find? (fun r => decide ((f r).constant ≠ 0)) with
      | none => []
      | some r => [r] := by
  rw [extract,select,List.find?_map]
  simp only [Function.comp_def]
  cases rs.find? (fun r => decide ((f r).constant ≠ 0)) <;> rfl

private theorem extract_succ (f : α → Equation (n+1)) (rs : List α) :
    extract f rs =
      match rs.find? (fun r => decide ((f r).head ≠ 0)) with
      | none => extract (fun r => (f r).tail) rs
      | some r => r :: extract (fun s => ((f r).eliminate (f s)).normalize) rs := by
  rw [extract,select,List.find?_map]
  simp only [Function.comp_def]
  cases rs.find? (fun r => decide ((f r).head ≠ 0)) <;>
    simp only [List.map_map,Function.comp_def,extract] <;> rfl

def Satisfies (f : α → Equation n) (rs : List α) (x : Fin n → Int) :=
  ∀ r ∈ rs, (f r).eval x = 0

/-- The implication from the selected equations to all equations is
    uniform over every integer assignment and every further restriction
    on that assignment, including nonnegativity and aliasing. -/
theorem extract_spec (f : α → Equation n) (rs : List α) :
    extract f rs ⊆ rs ∧ (extract f rs).length ≤ n+1 ∧
      ∀ x, Satisfies f (extract f rs) x ↔ Satisfies f rs x := by
  induction n with
  | zero =>
    rw [extract_zero]
    cases bad : rs.find? (fun r => decide ((f r).constant ≠ 0)) with
    | none =>
      refine ⟨List.nil_subset _,by simp,fun x => ⟨fun _ r mem => ?_,fun _ r h => nomatch h⟩⟩
      rw [Equation.no_variables]
      simpa using List.find?_eq_none.mp bad r mem
    | some r =>
      have rm := List.mem_of_find?_eq_some bad
      have nz : (f r).constant ≠ 0 := by have := List.find?_some bad; exact of_decide_eq_true this
      refine ⟨by simp [rm],by simp,fun x => ?_⟩
      have miss : (f r).eval x ≠ 0 := by rwa [Equation.no_variables]
      exact iff_of_false (fun ok => miss (ok r (by simp))) (fun ok => miss (ok r rm))
  | succ n ih =>
    rw [extract_succ]
    cases step : rs.find? (fun r => decide ((f r).head ≠ 0)) with
    | none =>
      obtain ⟨sub,bound,agree⟩ := ih (fun r => (f r).tail)
      refine ⟨sub,Nat.le_succ_of_le bound,fun x => ⟨?_,fun ok r mem => ok r (sub mem)⟩⟩
      have zero (r : α) (mem : r ∈ rs) :
          (f r).eval x = (f r).tail.eval (fun i => x i.succ) := by
        have h : (f r).head = 0 := by simpa using List.find?_eq_none.mp step r mem
        rw [Equation.split,h,Int.zero_mul,Int.zero_add]
      intro ok r mem
      rw [zero r mem]
      exact (agree (fun i => x i.succ)).mp
        (fun s h => (zero s (sub h)).symm.trans (ok s h)) r mem
    | some p =>
      have pm := List.mem_of_find?_eq_some step
      have nz : (f p).head ≠ 0 := by have := List.find?_some step; exact of_decide_eq_true this
      let g := fun s => ((f p).eliminate (f s)).normalize
      obtain ⟨sub,bound,agree⟩ := ih g
      have included := List.cons_subset.mpr (And.intro pm sub)
      refine ⟨included,Nat.succ_le_succ bound,fun x => ⟨?_,fun ok r mem => ok r (included mem)⟩⟩
      intro ok r mem
      have pivot := ok p (by simp)
      have equiv (s : α) : (g s).eval (fun i => x i.succ) = 0 ↔ (f s).eval x = 0 :=
        (Equation.normalize_iff _ _).trans ((f p).eliminate_iff (f s) x nz pivot)
      exact (equiv r).mp ((agree _).mp
        (fun s h => (equiv s).mpr (ok s (List.mem_cons_of_mem _ h))) r mem)

/-- If a point satisfies every row, the extra constant pivot is never
    selected. The algorithm itself does not need the point. -/
theorem consistent_length (f : α → Equation n) (rs : List α) (x : Fin n → Int)
    (ok : Satisfies f rs x) : (extract f rs).length ≤ n := by
  induction n with
  | zero =>
    have clean : rs.find? (fun r => decide ((f r).constant ≠ 0)) = none := by
      apply List.find?_eq_none.mpr
      intro r mem
      have eq := ok r mem
      rw [Equation.no_variables] at eq
      simp [eq]
    rw [extract_zero,clean]
    exact Nat.le_refl _
  | succ n ih =>
    rw [extract_succ]
    cases step : rs.find? (fun r => decide ((f r).head ≠ 0)) with
    | none =>
      apply Nat.le_succ_of_le
      apply ih (fun r => (f r).tail) (fun i => x i.succ)
      intro r mem
      have zero : (f r).head = 0 := by simpa using List.find?_eq_none.mp step r mem
      have eq := ok r mem
      rwa [Equation.split,zero,Int.zero_mul,Int.zero_add] at eq
    | some p =>
      have pm := List.mem_of_find?_eq_some step
      have nz : (f p).head ≠ 0 := by have := List.find?_some step; exact of_decide_eq_true this
      apply Nat.succ_le_succ
      apply ih (fun s => ((f p).eliminate (f s)).normalize) (fun i => x i.succ)
      intro r mem
      exact (Equation.normalize_iff _ _).mpr
        (((f p).eliminate_iff (f r) x nz (ok p pm)).mpr (ok r mem))

end CVLab.AffineCore

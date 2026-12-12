import CVLab.FrontSixthExactInterleave

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram.Bucket

namespace Sliding

open Universal (RightZero locate)

variable {n z : Nat}

/-- Work with the parametric family without constructing its list. -/
def row (t : Fin n) : Clause (n+2) :=
  ⟨⟨t.val,by omega⟩,⟨t.val+1,by omega⟩,⟨t.val+2,by omega⟩⟩

theorem row_mem (t : Fin n) : row t ∈ sliding n :=
  List.mem_map.mpr ⟨t,mem_finRange _,rfl⟩

theorem row_iff (b : Fin (n+2) → Bool) :
    Satisfies (sliding n) b ↔ ∀ t : Fin n, (row t).TrueAt b := by
  constructor
  · exact fun h t => h _ (row_mem t)
  · intro h c mem
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
    exact h t

def phase (p : Fin 3) (i : Fin (n+2)) := decide (i.val%3 = p.val)

theorem unit_sum (a : Nat) (p : Fin 3) :
    (decide (a%3 = p.val)).toNat + (decide ((a+1)%3 = p.val)).toNat +
      (decide ((a+2)%3 = p.val)).toNat = 1 := by
  simp only [Bool.toNat,cond_eq_if,decide_eq_true_eq]
  split <;> split <;> split <;> omega

theorem phase_sat (p : Fin 3) : Satisfies (sliding n) (phase p) :=
  (row_iff _).mpr (fun t => unit_sum t.val p)

private theorem ends {x a b y : Nat} (l : x+a+b = 1) (r : a+b+y = 1) : y = x := by omega

/-- Subtracting consecutive equations equates the two endpoints.
    Interior references cancel because they use the same assignment. -/
theorem period {b : Fin (n+2) → Bool} (ok : Satisfies (sliding n) b)
    (i : Nat) (inside : i+3 < n+2) :
    b ⟨i+3,inside⟩ = b ⟨i,by omega⟩ := by
  have left := (row_iff _).mp ok ⟨i,by omega⟩
  have right := (row_iff _).mp ok ⟨i+1,by omega⟩
  simp only [Clause.TrueAt,row] at left right
  have eq : (b ⟨i+3,inside⟩).toNat = (b ⟨i,by omega⟩).toNat := ends left right
  exact Bool.eq_iff_iff.mpr (by rw [← Bool.toNat_eq_one,← Bool.toNat_eq_one,eq])

private theorem triple (a b c : Bool) (h : a.toNat + b.toNat + c.toNat = 1) :
    ∃ p : Fin 3, a = decide (0 = p.val) ∧ b = decide (1 = p.val) ∧ c = decide (2 = p.val) := by
  cases a <;> cases b <;> cases c <;> first
    | exact ⟨0,rfl,rfl,rfl⟩
    | exact ⟨1,rfl,rfl,rfl⟩
    | exact ⟨2,rfl,rfl,rfl⟩
    | contradiction

theorem classify (pos : 0 < n) (b : Fin (n+2) → Bool) :
    Satisfies (sliding n) b ↔ ∃ p : Fin 3, b = phase p := by
  constructor
  · intro ok
    have h := (row_iff _).mp ok ⟨0,pos⟩
    simp only [Clause.TrueAt,row] at h
    obtain ⟨p,a,u,v⟩ := triple _ _ _ h
    refine ⟨p,?_⟩
    funext i
    obtain ⟨i,inside⟩ := i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      match i with
      | 0 => exact a
      | 1 => exact u
      | 2 => exact v
      | j+3 =>
        rw [period ok j inside,ih j (by omega) (by omega)]
        simp [phase]
  · rintro ⟨p,rfl⟩
    exact phase_sat _

theorem phase_injective (pos : 0 < n) (p q : Fin 3)
    (same : @phase n p = phase q) : p = q := by
  have hit := congrFun same ⟨p.val,by omega⟩
  simp only [phase,Nat.mod_eq_of_lt p.isLt,decide_true,true_eq_decide_iff] at hit
  exact Fin.ext hit

/-- On a valid nonempty chain the first two slots determine the label. -/
def tag (b : Fin (n+2) → Bool) : Fin 3 :=
  if b ⟨0,by omega⟩ then 0 else if b ⟨1,by omega⟩ then 1 else 2

theorem tag_phase (p : Fin 3) : tag (@phase n p) = p := by
  have h : p = 0 ∨ p = 1 ∨ p = 2 := by revert p; decide
  rcases h with rfl|rfl|rfl <;> rfl

theorem phase_tag (pos : 0 < n) {b : Fin (n+2) → Bool} (ok : Satisfies (sliding n) b) :
    phase (tag b) = b := by
  obtain ⟨p,rfl⟩ := (classify pos _).mp ok
  rw [tag_phase]

/-- With the number of windows given, three labels are necessary to
    losslessly represent *all* admissible Boolean assignments. -/
theorem lower (pos : 0 < n) {m : Nat} (encode : (Fin (n+2) → Bool) → Fin m)
    (decode : Fin m → Fin (n+2) → Bool)
    (exact : ∀ b, Satisfies (sliding n) b → decode (encode b) = b) : 3 ≤ m := by
  apply finCode_card_le (fun p => encode (phase p))
  intro p q same
  exact phase_injective pos p q (by rw [← exact _ (phase_sat p),same,exact _ (phase_sat q)])

def fits (pins : List (Fin (n+2))) (b : Fin (n+2) → Bool) (p : Fin 3) :=
  pins.all fun i => phase p i == b i

def choose (pins : List (Fin (n+2))) (b : Fin (n+2) → Bool) :=
  (List.finRange 3).find? (fits pins b)

theorem choose_sound {pins : List (Fin (n+2))} {b : Fin (n+2) → Bool} {p : Fin 3}
    (hit : choose pins b = some p) : ∀ i ∈ pins, phase p i = b i := by
  simpa only [fits,List.all_eq_true,beq_iff_eq] using List.find?_some hit

theorem choose_exact (pos : 0 < n) (pins : List (Fin (n+2))) (b : Fin (n+2) → Bool) :
    (choose pins b).isSome ↔ ∃ x, Satisfies (sliding n) x ∧ ∀ i ∈ pins, x i = b i := by
  constructor
  · intro h
    obtain ⟨p,hit⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,phase_sat p,choose_sound hit⟩
  · rintro ⟨x,ok,fixed⟩
    obtain ⟨p,rfl⟩ := (classify pos _).mp ok
    cases h : choose pins b with
    | some _ => rfl
    | none =>
      have yes : fits pins b p := by simpa [fits] using fixed
      exact False.elim (List.find?_eq_none.mp h p (mem_finRange _) yes)

/-- Transport to any grouping. The permutation is a proof argument,
    never traversed by the phase solver. -/
def solve {d : Diagram (n+2)} (perm : d.clauses.Perm (sliding n))
    (pins : List (Fin (n+2))) (b : Fin (n+2) → Bool) : Option (d.Solution pins b) :=
  match hit : choose pins b with
  | none => none
  | some p => some ⟨phase p,fun c h => phase_sat p c (perm.mem_iff.mp h),choose_sound hit⟩

theorem physical (pos : 0 < n) {d : Diagram (n+2)} (perm : d.clauses.Perm (sliding n))
    (pins : List (Fin (n+2))) (b : Fin (n+2) → Bool) (zero : RightZero z) (len : locate z = 8) :
    (solve perm pins b).isSome ↔ d.Physical pins b z := by
  have eq : (solve perm pins b).isSome = (choose pins b).isSome := by
    unfold solve
    split <;> simp [*]
  rw [eq,choose_exact pos,d.physical_iff pins b zero len]
  simp only [Solves,Satisfies,perm.mem_iff]

end Sliding
end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram.Bucket

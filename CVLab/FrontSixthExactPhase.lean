import CVLab.FrontSixthExactSliding

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram.Bucket.Sliding

open Universal (RightZero locate)
open FrontStream (span)

variable {n z : Nat}

/-- A point decoder for an implicit chain. Neither the list of clauses
    nor the vector of input widths occurs in the computation. -/
def read (z : Nat) (p : Fin 3) (i : Fin (n+2)) : Input :=
  PairMeasure.replay (PairMeasure.atIndex z (phase p i).toNat)

theorem read_eq (z : Nat) (p : Fin 3) : @read n z p = inputs z (phase p) := by
  funext i
  simp only [read,inputs,payload,materialize,Vector.getElem_ofFn,BitVec.toNat_ofNat]
  cases phase p i <;> rfl

theorem read_joint (zero : RightZero z) (len : locate z = 8) (p : Fin 3) :
    Joint ((sliding n).map Clause.request) (fun _ => z) (read z p) := by
  rw [read_eq]
  exact (verify_iff _ _ _).mp ((verify_exact zero len _ _).mpr (phase_sat p))

theorem read_width (zero : RightZero z) (len : locate z = 8) (p : Fin 3) (i : Fin (n+2)) :
    span (read z p i) = 8 + (phase p i).toNat := by rw [read_eq,width zero len]

theorem read_output (zero : RightZero z) (len : locate z = 8) (p : Fin 3) (t : Fin n) :
    Universal.lift? z 25 = some (Dense.Layout.compile ((row t).request.expand (read z p))) :=
  placement zero (read_joint zero len p) (row_mem t)

/-- With at least one window every slot occurs. Each original solution
    therefore has exactly the widths of one phase, even at both ends. -/
theorem profiles (pos : 0 < n) (len : locate z = 8) {y : Fin (n+2) → Input}
    (ok : Joint ((sliding n).map Clause.request) (fun _ => z) y) :
    ∃ p : Fin 3, ∀ i, span (y i) = 8 + (phase p i).toNat := by
  obtain ⟨p,eq⟩ := (classify pos _).mp (extract len ok)
  refine ⟨p,?_⟩
  have lo (i : Fin (n+2)) : 8 ≤ span (y i) := by
    have h := Universal.locate_le (Dense.Layout.compile (y i))
    rwa [Universal.forget_compile,ok.1 i,len,Universal.distance,Dense.Layout.compile_span] at h
  intro i
  let t : Fin n := ⟨min i.val (n-1),by omega⟩
  let c := row t
  have used := (holds c _).mp (ok.2 _ (List.mem_map.mpr ⟨c,row_mem t,rfl⟩))
  have point : i = c.i ∨ i = c.j ∨ i = c.k := by
    have : i.val = c.i.val ∨ i.val = c.j.val ∨ i.val = c.k.val := by
      simp only [c,row,t]
      omega
    exact this.imp Fin.ext (Or.imp Fin.ext Fin.ext)
  have bound : span (y i) ≤ 9 := by
    have := lo c.i
    have := lo c.j
    have := lo c.k
    rcases point with h|h|h <;> rw [h] <;> omega
  rw [← eq,bits]
  have := lo i
  by_cases h : span (y i) = 9 <;> simp [h] <;> omega

/-- This round trip concerns widths and the given relative actions.
    Multiple physically different strings can have the same layout. -/
theorem roundtrip (pos : 0 < n) (zero : RightZero z) (len : locate z = 8)
    {y : Fin (n+2) → Input} (ok : Joint ((sliding n).map Clause.request) (fun _ => z) y)
    (i : Fin (n+2)) :
    Dense.Layout.compile (read z (tag (bits y)) i) = Dense.Layout.compile (y i) := by
  obtain ⟨p,widths⟩ := profiles pos len ok
  have eq : bits y = phase p := by
    funext j
    rw [bits,widths]
    cases phase p j <;> decide
  rw [eq,tag_phase]
  have h (x : Input) (hz : Universal.compile x = z) (w : span x = 8 + (phase p i).toNat) :
      Universal.lift? z (8 + (phase p i).toNat) = some (Dense.Layout.compile x) :=
    (Universal.lift_some ..).mpr ⟨(Universal.forget_compile _).trans hz,Dense.Layout.compile_span x |>.trans w⟩
  exact Option.some.inj ((h _ ((read_joint zero len p).1 i)
    (read_width zero len _ _)).symm.trans (h _ (ok.1 i) (widths i)))

/-- For fixed z and positive n, existential pinned feasibility on raw
    inputs is decided by at most three passes over the pins. -/
theorem physical_iff (pos : 0 < n) (zero : RightZero z) (len : locate z = 8)
    (pins : List (Fin (n+2))) (b : Fin (n+2) → Bool) :
    (choose pins b).isSome ↔ ∃ y, Joint ((sliding n).map Clause.request) (fun _ => z) y ∧
      ∀ i ∈ pins, span (y i) = 8 + (b i).toNat := by
  constructor
  · intro yes
    obtain ⟨p,h⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨read z p,read_joint zero len p,fun i mem => by
      rw [read_width zero len,choose_sound h i mem]⟩
  · rintro ⟨y,ok,agree⟩
    refine (choose_exact pos _ _).mpr ⟨bits y,extract len ok,?_⟩
    intro i mem
    rw [bits,agree i mem]
    cases b i <;> decide

/-- For every window t there is an assignment violating just t. On
    its left the one is at residue t-1, on its right at residue t. -/
def gap (t : Fin n) (i : Fin (n+2)) : Bool :=
  if i.val ≤ t.val then decide (i.val%3 = (t.val+2)%3) else decide (i.val%3 = t.val%3)

theorem gap_row (t j : Fin n) : (row j).TrueAt (gap t) ↔ j ≠ t := by
  by_cases before : j.val < t.val
  · have left (i : Fin (n+2)) (le : i.val ≤ t.val+1) :
        gap t i = decide (i.val%3 = (t.val+2)%3) := by
      unfold gap
      split
      · rfl
      · exact decide_eq_decide.mpr (by omega)
    rw [iff_true_intro (show j ≠ t by omega),iff_true]
    simp only [Clause.TrueAt,row]
    rw [left _ (by dsimp; omega),left _ (by dsimp; omega),left _ (by dsimp; omega)]
    exact unit_sum j.val ⟨(t.val+2)%3,by omega⟩
  by_cases same : j = t
  · subst j
    simp only [Clause.TrueAt,row,gap,if_pos (Nat.le_refl _),
      if_neg (show ¬t.val+1 ≤ t.val by omega),if_neg (show ¬t.val+2 ≤ t.val by omega),
      decide_eq_false (show ¬t.val%3 = (t.val+2)%3 by omega),
      decide_eq_false (show ¬(t.val+1)%3 = t.val%3 by omega),
      decide_eq_false (show ¬(t.val+2)%3 = t.val%3 by omega)]
    simp
  · simp only [Clause.TrueAt,row,gap,if_neg (show ¬j.val ≤ t.val by omega),
      if_neg (show ¬j.val+1 ≤ t.val by omega),if_neg (show ¬j.val+2 ≤ t.val by omega),
      iff_true_intro same,iff_true]
    exact unit_sum j.val ⟨t.val%3,by omega⟩

theorem gap_physical (zero : RightZero z) (len : locate z = 8) (t j : Fin n) :
    (row j).request.holds (inputs z (gap t)) ↔ j ≠ t := by
  rw [holds,width zero len,width zero len,width zero len,← gap_row,Clause.TrueAt]
  omega

/-- No proper subset of the original rows preserves all assignments.
    In particular this rules out any gain by affine row selection. -/
theorem essential {cs : List (Clause (n+2))} (perm : cs.Perm (sliding n))
    {keep : List (Clause (n+2))} (sub : keep ⊆ cs)
    (preserve : ∀ x, Satisfies keep x → Satisfies cs x) : cs ⊆ keep := by
  intro c mem
  obtain ⟨t,_,eq⟩ := List.mem_map.mp (perm.mem_iff.mp mem)
  change row t = c at eq
  subst c
  apply Classical.byContradiction
  intro missing
  have sat : Satisfies keep (gap t) := by
    intro a h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp (sub h))
    exact (gap_row t j).mpr (fun eq => missing (eq ▸ h))
  exact (gap_row t t).mp (preserve _ sat _ mem) rfl

theorem pruned_interleave {k : Nat} (large : 1 ≤ k) :
    k+1 ≤ (interleave (k+1)).prune.tree.width [] :=
  interleave_select_width large _ (essential (interleave_perm _) (sparse_subset _)
    (fun x => (sparse_bits _ x).mp))

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram.Bucket.Sliding

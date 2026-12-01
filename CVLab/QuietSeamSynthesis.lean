import CVLab.QuietSeamCertificate

namespace CVLab.CausalColumnSeam.QuietProbe

private def fitsPrefix (high : Bool) (line : Int → Bool) (origin : Int) (n : Nat)
    (rows : Int → Row) (u v : Row) : Prop :=
  rows (origin+(n : Int)-1) = u ∧ rows (origin+n) = v ∧
  ∀ y, origin ≤ y → y < origin+(n : Int) →
    accepts high (rows (y-1)) (rows y) (rows (y+1)) (verticalCount line y) = true

private theorem build_prefix (high : Bool) (line : Int → Bool) (origin : Int) (n : Nat) :
    ∃ mask ∈ bases high (line (origin+(n : Int)-1)) (line (origin+n)),
      ∀ u v : Row, member mask u v = true → ∃ rows : Int → Row, fitsPrefix high line origin n rows u v := by
  induction n with
  | zero =>
    let options := bases high (line (origin-1)) (line origin)
    have found : options.isEmpty = false := basis_nonempty ..
    cases h : options with
    | nil => simp [h] at found
    | cons head tail =>
      refine ⟨head,?_,fun u v _ => ?_⟩
      · have one : head ∈ options := h.symm ▸ List.mem_cons_self
        simpa only [Int.natCast_zero,Int.add_zero] using one
      · let rows (y : Int) := if y = origin-1 then u else v
        refine ⟨rows,?_,?_,fun y lo out => (by omega : False).elim⟩
        · simp [rows]
        · simp [rows,show origin ≠ origin-1 by omega]
  | succ n ih =>
    let e := origin+(n : Int)
    obtain ⟨old,listed,restores⟩ := ih
    obtain ⟨next,nextListed,step⟩ := basis_successor high (line (e-1)) (line e) (line (e+1)) old listed
    have position : origin+((n+1 : Nat) : Int) = e+1 := by dsimp [e]; omega
    have previous : origin+((n+1 : Nat) : Int)-1 = e := by rw [position]; omega
    refine ⟨next,?_,fun u v seen => ?_⟩
    · simpa only [position,Int.add_sub_cancel] using nextListed
    · obtain ⟨a,prior,ok⟩ := step u v seen
      obtain ⟨rows,one,two,earlier⟩ := restores a u prior
      let patched (y : Int) := if y = e+1 then v else rows y
      refine ⟨patched,?_,?_,?_⟩
      · rw [previous]
        simpa [patched,show e ≠ e+1 by omega] using two
      · change patched (origin+((n+1 : Nat) : Int)) = v
        rw [position]
        exact if_pos rfl
      · intro y lo hi
        by_cases last : y = e
        · subst y
          have one' : rows (e-1) = a := one
          have two' : rows e = u := two
          simpa [patched, one', two', verticalCount,show e-1 ≠ e+1 by omega,
            show e ≠ e+1 by omega] using ok
        · have prev : y < origin+(n : Int) := by rw [position] at hi; exact (by dsimp [e] at *; omega)
          simpa only [patched,if_neg (by dsimp [e] at *; omega : y-1 ≠ e+1),if_neg (by dsimp [e] at *; omega : y ≠ e+1),
            if_neg (by dsimp [e] at *; omega : y+1 ≠ e+1)] using earlier y lo prev

private theorem counts_reverse (line : Int → Bool) (y : Int) :
    verticalCount (fun p => line (-p)) (-y) = verticalCount line y := by
  simp only [verticalCount,tripleCount,show -(-y-1) = y+1 by omega,Int.neg_neg,
    show -(-y+1) = y-1 by omega]
  omega

/-- For every finite interval of requested counts, synthesize a quiet
    three-column exterior. One row can reject any other count. -/
theorem isolate_count (high : Bool) (line : Int → Bool) (lo mid hi : Int)
    (before : lo ≤ mid) (after : mid ≤ hi) (reject : Fin 4) (different : reject.val ≠ verticalCount line mid) :
    ∃ rows : Int → Row,
      (∀ y, lo ≤ y → y ≤ hi →
        accepts high (rows (y-1)) (rows y) (rows (y+1)) (verticalCount line y) = true) ∧
      active high (rows (mid-1)) (rows mid) (rows (mid+1)) 1 reject.val = false := by
  let first := (mid-lo).toNat
  let last := (hi-mid).toNat
  have endLeft : lo+(first : Int) = mid := by dsimp [first]; omega
  have endRight : -hi+(last : Int) = -mid := by dsimp [last]; omega
  let mirror (y : Int) := line (-y)
  obtain ⟨left,leftListed,existsLeft⟩ := build_prefix high line lo first
  obtain ⟨right,rightListed,existsRight⟩ := build_prefix high mirror (-hi) last
  rw [endLeft] at leftListed
  rw [endRight] at rightListed
  have rightListed' : right ∈ bases high (line (mid+1)) (line mid) := by
    simp only [mirror,show -(-mid-1) = mid+1 by omega,Int.neg_neg] at rightListed
    exact rightListed
  obtain ⟨u,v,w,seenL,seenR,yes,no⟩ := basis_meet high (line (mid-1)) (line mid) (line (mid+1))
    reject different left right leftListed rightListed'
  obtain ⟨l,L₀,L₁,L⟩ := existsLeft u v seenL
  obtain ⟨r,R₀,R₁,R⟩ := existsRight w v seenR
  rw [endLeft] at L₀ L₁
  rw [endRight] at R₀ R₁
  let rows (y : Int) := if y ≤ mid then l y else r (-y)
  have h₀ : rows (mid-1) = u := by simpa only [rows,if_pos (by omega : mid-1 ≤ mid)] using L₀
  have h₁ : rows mid = v := by simpa only [rows,if_pos (Int.le_refl _)] using L₁
  have h₂ : rows (mid+1) = w := by
    simpa only [rows,if_neg (by omega : ¬ mid+1 ≤ mid),show -(mid+1) = -mid-1 by omega] using R₀
  refine ⟨rows,?_,by simpa only [h₀,h₁,h₂] using no⟩
  intro y low highRow
  if side : y < mid then
    simpa only [rows,if_pos (by omega : y-1 ≤ mid),if_pos (by omega : y ≤ mid),if_pos (by omega : y+1 ≤ mid)]
      using L y low (by rw [endLeft]; exact side)
  else if side' : mid < y then
    have toRight (p : Int) (bound : mid ≤ p) : rows p = r (-p) := by
      by_cases same : p = mid
      · subst p
        exact h₁.trans R₁.symm
      · exact if_neg (by omega)
    have mirrored := R (-y) (by omega) (by rw [endRight]; omega)
    change accepts high (r (-y-1)) (r (-y)) (r (-y+1))
      (verticalCount (fun p => line (-p)) (-y)) = true at mirrored
    rw [counts_reverse,accepts_reverse high (r (-y+1)) (r (-y)) (r (-y-1))] at mirrored
    rw [toRight _ (by omega),toRight _ (by omega),toRight _ (by omega),
      show -(y-1) = -y+1 by omega,show -(y+1) = -y-1 by omega]
    exact mirrored
  else
    have same : y = mid := by omega
    subst y
    simpa only [h₀,h₁,h₂] using yes

end CVLab.CausalColumnSeam.QuietProbe

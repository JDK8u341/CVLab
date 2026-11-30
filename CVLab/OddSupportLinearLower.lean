import CVLab.InteractionExamples

namespace CVLab

private theorem involution_even {α : Type} [DecidableEq α] (move : α → α)
    (again : ∀ x, move (move x) = x) (different : ∀ x, move x ≠ x) (points : List α)
    (unique : points.Nodup) (closed : ∀ x ∈ points, move x ∈ points) : points.length % 2 = 0 := by
  induction h : points.length using Nat.strongRecOn generalizing points with
  | ind length ih =>
    cases points with
    | nil => simp [← h]
    | cons head tail =>
      have mate : move head ∈ tail :=
        (List.mem_cons.mp (closed head List.mem_cons_self)).resolve_left (different head)
      let rest := tail.erase (move head)
      have subset : ∀ x ∈ rest, x ∈ tail := fun _ mem => List.mem_of_mem_erase mem
      have uniqueRest : rest.Nodup := (List.nodup_cons.mp unique).2.sublist List.erase_sublist
      have notHead : head ∉ tail := (List.nodup_cons.mp unique).1
      have restClosed (x : α) (member : x ∈ rest) : move x ∈ rest := by
        have xNotHead : x ≠ head := fun same => notHead (same ▸ subset x member)
        have xNotOther : x ≠ move head := fun same =>
          (List.nodup_cons.mp unique).2.not_mem_erase (same ▸ member)
        have yNotHead : move x ≠ head := fun same =>
          xNotOther ((again x).symm.trans (congrArg move same))
        have yNotOther : move x ≠ move head := fun same =>
          xNotHead ((again x).symm.trans ((congrArg move same).trans (again head)))
        have present := (List.mem_cons.mp
          (closed x (List.mem_cons_of_mem _ (subset x member)))).resolve_left yNotHead
        exact (List.mem_erase_of_ne yNotOther).mpr present
      have size : rest.length = tail.length-1 := List.length_erase_of_mem mate
      have tailNonempty := List.length_pos_of_mem mate
      have evenRest := ih rest.length (by simp only [List.length_cons] at h; omega)
        rest uniqueRest restClosed rfl
      simp only [List.length_cons] at h
      omega

def acceptingInputs {n : Nat} (predicate : BitVec n → Bool) : List (Fin (2^n)) :=
  (List.finRange (2^n)).filter (predicate ∘ BitVec.ofFin)

/-- A nonzero XOR period pairs the accepting inputs into disjoint pairs.
    Odd support rules out all such periods at once. -/
theorem no_period_of_odd_support {n : Nat} (predicate : BitVec n → Bool)
    (odd : (acceptingInputs predicate).length % 2 = 1) (delta : BitVec n)
    (unchanged : ∀ x, predicate (x ^^^ delta) = predicate x) : delta = 0 := by
  apply Classical.byContradiction
  intro different
  let move (a : Fin (2^n)) : Fin (2^n) := (BitVec.ofFin a ^^^ delta).toFin
  have again (a : Fin (2^n)) : move (move a) = a := by
    simp only [move,BitVec.ofFin_toFin,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero,BitVec.toFin_ofFin]
  have moved (a : Fin (2^n)) : move a ≠ a := by
    intro fixed
    apply different
    have eq := congrArg (fun i : Fin (2^n) => BitVec.ofFin i) fixed
    change BitVec.ofFin a ^^^ delta = BitVec.ofFin a at eq
    exact (BitVec.xor_right_inj (BitVec.ofFin a)).mp (eq.trans BitVec.xor_zero.symm)
  have closed (a : Fin (2^n)) (member : a ∈ acceptingInputs predicate) : move a ∈ acceptingInputs predicate := by
    have here := (List.mem_filter.mp member).2
    apply List.mem_filter.mpr
    refine ⟨mem_finRange _,?_⟩
    simpa only [Function.comp_def,move,BitVec.ofFin_toFin,unchanged] using here
  have evens := involution_even move again moved _ ((finRange_distinct _).filter _) closed
  exact Nat.noConfusion (odd.symm.trans evens)

def NoXorPeriod {n : Nat} (predicate : BitVec n → Bool) : Prop :=
  ∀ delta, (∀ x, predicate (x ^^^ delta) = predicate x) → delta = 0

/-- A function with no nonzero XOR period cannot factor through a
    noninjective affine map. -/
theorem no_period_affine_readout_lower {n m : Nat} (predicate : BitVec n → Bool)
    (rigid : NoXorPeriod predicate) (encode : BitVec n → BitVec m)
    (affine : ∀ x y, encode (x ^^^ y) = encode x ^^^ encode y ^^^ encode 0)
    (decode : BitVec m → Bool) (reads : ∀ x, decode (encode x) = predicate x) : n ≤ m := by
  have injective (x y : BitVec n) (same : encode x = encode y) : x = y := by
    let delta := x ^^^ y
    have hidden : encode delta = encode 0 := by
      change encode (x ^^^ y) = encode 0
      rw [affine x y,same,BitVec.xor_self,BitVec.zero_xor]
    have unchanged (input : BitVec n) : predicate (input ^^^ delta) = predicate input := by
      rw [← reads,affine input delta,hidden,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero,reads]
    have gone := rigid delta unchanged
    exact (BitVec.xor_right_inj x).mp (BitVec.xor_self.trans gone.symm)
  let embed (i : Fin (2^n)) : Fin (2^m) := (encode (BitVec.ofFin i)).toFin
  have unique : ((List.finRange (2^n)).map embed).Nodup := by
    apply List.pairwise_map.mpr
    exact (finRange_distinct _).imp fun no eq => no (congrArg BitVec.toFin
      (injective _ _ (congrArg (fun i : Fin (2^m) => BitVec.ofFin i) eq)))
  have bound := nodup_length_of_subset _ (List.finRange (2^m)) unique (fun i _ => mem_finRange i)
  simp only [List.length_map,List.length_finRange] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

/-- Postprocessing any affine GF(2) sketch of an odd-support predicate
    requires at least one summary bit per original input bit. -/
theorem odd_support_affine_readout_lower {n m : Nat} (predicate : BitVec n → Bool)
    (odd : (acceptingInputs predicate).length % 2 = 1) (encode : BitVec n → BitVec m)
    (affine : ∀ x y, encode (x ^^^ y) = encode x ^^^ encode y ^^^ encode 0)
    (decode : BitVec m → Bool) (reads : ∀ x, decode (encode x) = predicate x) : n ≤ m :=
  no_period_affine_readout_lower predicate (no_period_of_odd_support predicate odd) encode affine decode reads

end CVLab

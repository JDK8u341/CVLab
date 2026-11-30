import CVLab.CornerObservations

namespace CVLab

open HighLifeAdjacentDriver (source states search)

private theorem full_window_cycle :
    source.wireEnds source.emit states [26,27] = [212] ∧
    source.wireEnds source.emit states [27] = [214,212] ∧
    source.wireFollow source.emit [212] 27 = [212] ∧
    source.wireFollow source.emit [214,212] 27 = [214,212] ∧
    source.wireFollow source.emit [212] 31 = [] ∧
    source.wireFollow source.emit [214,212] 31 = [246] := by decide +kernel

/-- Even the complete five-bit port output can require arbitrarily long history. -/
theorem adjacentHighLife_full_forbidden_words (extra : Nat) :
    let word : List (Fin 32) := [26,27] ++ List.replicate extra 27 ++ [31]
    ¬ source.WireAllowed source.emit states word ∧
      ∀ factor, factor <:+: word → factor.length < word.length → source.WireAllowed source.emit states factor := by
  obtain ⟨start, tail, loop, tailLoop, rejected, accepted⟩ := full_window_cycle
  have stay (known : List (Fin 256)) (fixed : source.wireFollow source.emit known 27 = known) (n : Nat) :
      (List.replicate n (27 : Fin 32)).foldl (source.wireFollow source.emit) known = known := by
    induction n with
    | zero => rfl
    | succ n ih => simpa only [List.replicate_succ, List.foldl_cons, fixed] using ih
  let middle : List (Fin 32) := [27] ++ List.replicate extra 27
  have before : source.wireEnds source.emit states (26 :: middle) = [212] := by
    change source.wireEnds source.emit states ([26,27] ++ List.replicate extra 27) = [212]
    rw [source.wireEnds_append _ _ _ _ (by simp), start]
    exact stay [212] loop extra
  have after : source.wireEnds source.emit states middle = [214,212] := by
    unfold middle
    rw [source.wireEnds_append _ _ _ _ (by simp), tail]
    exact stay [214,212] tailLoop extra
  change ¬ source.WireAllowed source.emit states ((26 :: middle) ++ [31]) ∧ _
  constructor
  · unfold BoundaryMachine.WireAllowed
    rw [source.wireEnds_append _ _ _ _ (by simp), before, List.foldl_cons, List.foldl_nil]
    exact fun illegal => illegal rejected
  · intro factor inside smaller
    apply source.wireAllowed_proper_factor source.emit (source.reachable_list_closed drivenSeeds states search)
      (first := 26) (middle := middle) (last := 31) ?_ ?_ inside smaller
    · unfold BoundaryMachine.WireAllowed
      rw [before]
      simp
    · unfold BoundaryMachine.WireAllowed
      rw [source.wireEnds_append _ _ middle [31] (by simp [middle]), after, List.foldl_cons, List.foldl_nil, accepted]
      simp

theorem adjacentHighLife_full_no_fixed_window (bound : Nat) :
    ¬ (∀ word : List (Fin 32), source.WireAllowed source.emit states word ↔
      ∀ factor, factor <:+: word → factor.length ≤ bound → source.WireAllowed source.emit states factor) := by
  intro check
  let word : List (Fin 32) := [26,27] ++ List.replicate bound 27 ++ [31]
  have long : bound < word.length := by simp [word]; omega
  obtain ⟨rejected, allProper⟩ := adjacentHighLife_full_forbidden_words bound
  exact rejected ((check word).mpr (fun factor inside small => allProper factor inside (Nat.lt_of_le_of_lt small long)))

end CVLab

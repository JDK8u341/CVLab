import CVLab.ReflectedRowParity

namespace CVLab.UniformRows.PackedParity

def distances (time : Nat) (skip : List Nat) : List Nat :=
  (List.range (time+1)).filter fun d => !skip.contains d

private def distance (time : Nat) (i : Fin (2*time+1)) : Nat := (windowAddress time i).natAbs

private theorem address_rev (time : Nat) (i : Fin (2*time+1)) :
    windowAddress time i.rev = -windowAddress time i := by
  unfold windowAddress
  rw [Fin.val_rev]
  have below := i.isLt
  omega

private theorem address_inj (time : Nat) (i j : Fin (2*time+1))
    (same : windowAddress time i = windowAddress time j) : i = j := by
  apply Fin.ext
  unfold windowAddress at same
  omega

private def selectDistance (time : Nat) (skip : List Nat) (i : Fin (2*time+1)) :
    Option (Fin (distances time skip).length) :=
  (distances time skip).findFinIdx? (fun d => d == distance time i)

def distanceCodec (time : Nat) (skip : List Nat) : ReflectionSlots time (distances time skip).length where
  select := selectDistance time skip
  mirror i := by simp only [selectDistance,distance,address_rev,Int.natAbs_neg]
  fibres i j slot left right := by
    have a := (List.findFinIdx?_eq_some_iff.mp left).1
    have b := (List.findFinIdx?_eq_some_iff.mp right).1
    have equal : distance time i = distance time j :=
      (beq_iff_eq.mp a).symm.trans (beq_iff_eq.mp b)
    rcases Int.natAbs_eq_natAbs_iff.mp equal with equal | flipped
    · exact Or.inl (address_inj time i j equal)
    · apply Or.inr
      apply address_inj time
      rw [address_rev,flipped,Int.neg_neg]
  reaches slot := by
    let keep := distances time skip
    let d : Nat := keep[slot]
    have listed : d ∈ keep := List.getElem_mem slot.isLt
    have fits := List.mem_range.mp (List.mem_filter.mp listed).1
    obtain ⟨i,atI⟩ := windowAddress_onto time (d : Int) (by omega) (by omega)
    refine ⟨i,?_⟩
    apply List.findFinIdx?_eq_some_iff.mpr
    have exactDistance : distance time i = d := by simp [distance,atI]
    refine ⟨beq_iff_eq.mpr exactDistance.symm,?_⟩
    intro j earlier
    have unique : keep.Nodup := List.nodup_range.filter _
    have different := List.pairwise_iff_getElem.mp unique j.val slot.val j.isLt slot.isLt earlier
    simpa only [exactDistance,beq_iff_eq] using different

def reflectedCoefficient (time : Nat) (skip : List Nat) : Bool :=
  certificate time (distances time skip).length (distanceCodec time skip).select

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem generation18_coefficients :
    reflectedCoefficient 18 [18] = false ∧
    reflectedCoefficient 18 [17] = false ∧
    reflectedCoefficient 18 [0,18] = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem generation23_coefficients :
    reflectedCoefficient 23 [23] = false ∧
    reflectedCoefficient 23 [22] = false ∧
    reflectedCoefficient 23 [0,22] = true := by
  decide +kernel

theorem generation18_degree_at_least_34 (degree : Nat) (small : degree < 34) :
    ¬ SlotDegree (State := fun _ : Fin (2*18+1) => Bool) degree (windowReadout true 18) := by
  have onlyThree : (omitted (distanceCodec 18 [0,18]).select).length = 3 := by decide +kernel
  exact lower_of_symmetric_certificate (distanceCodec 18 [0,18]) generation18_coefficients.2.2 degree
    (by rw [onlyThree]; omega)

theorem generation23_degree_at_least_44 (degree : Nat) (small : degree < 44) :
    ¬ SlotDegree (State := fun _ : Fin (2*23+1) => Bool) degree (windowReadout true 23) := by
  have onlyThree : (omitted (distanceCodec 23 [0,22]).select).length = 3 := by decide +kernel
  exact lower_of_symmetric_certificate (distanceCodec 23 [0,22]) generation23_coefficients.2.2 degree
    (by rw [onlyThree]; omega)

private def witnessRadius (time : Nat) : Nat :=
  if [8,9,10,14,15].contains time then time-1 else time

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem early_witnesses (index : Fin 13) :
    let time := index.val+5
    reflectedCoefficient time [witnessRadius time] = true ∧
      (omitted (distanceCodec time [witnessRadius time]).select).length = 2 := by
  revert index
  decide +kernel

theorem high_window_degree_through17 (time : Nat) (lo : 2 ≤ time) (hi : time ≤ 17) :
    BooleanInteraction.ExactDegree (2*time-1) (windowReadout true time) := by
  by_cases small : time ≤ 4
  · exact high_window_degree_small time lo small
  let index : Fin 13 := ⟨time-5,by omega⟩
  obtain ⟨odd,onlyTwo⟩ := early_witnesses index
  have clock : index.val+5 = time := by dsimp [index]; omega
  rw [clock] at odd onlyTwo
  refine ⟨high_window_degree_upper time lo,?_⟩
  intro degree below
  exact lower_of_symmetric_certificate (distanceCodec time [witnessRadius time]) odd degree
    (by rw [onlyTwo]; omega)

end CVLab.UniformRows.PackedParity

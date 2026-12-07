import CVLab.PeriodTwoReceiverPreimage

namespace CVLab.PeriodicColumns.ReceiverPreimage

/-- The two observations next to one another in the first two rows,
followed by the two lanes of the second row one generation later. -/
def fourRequests (omitted : Option (Fin 4)) : List (List (Reading 0)) :=
  let single (i : Fin 4) (q : Reading 0) := if omitted == some i then [] else [q]
  [single 0 ⟨0,0,0,false⟩,single 1 ⟨0,0,0,false⟩ ++ single 2 ⟨0,0,1,true⟩ ++ single 3 ⟨0,1,1,false⟩]

theorem four_requests_conflict : ¬ ∃ seed, Periodic 1 seed ∧ Fits 0 (fourRequests none) seed := by
  have rejects : (compile 0 0 (fourRequests none)).isSome = false := by decide +kernel
  intro witness
  have accepts := (compile_exact _ _ _).mpr witness
  rw [rejects] at accepts
  contradiction

theorem four_requests_deletion (omitted : Fin 4) :
    ∃ seed, Periodic 1 seed ∧ Fits 0 (fourRequests (some omitted)) seed := by
  apply (compile_exact _ _ _).mp
  exact (by decide +kernel : ∀ i : Fin 4, (compile 0 0 (fourRequests (some i))).isSome = true) omitted

end CVLab.PeriodicColumns.ReceiverPreimage

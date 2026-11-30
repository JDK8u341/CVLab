import CVLab.SpatialTemporal

namespace CVLab

def TileMove (rule : Rule) (west east : Fin 4 × Fin 6) (drive : Fin 2) (start finish : Fin 512) : Prop :=
  chainAdvance rule drive west.1 east.2 start = finish ∧
    east.1 = chainToEast start ∧ west.2 = seedWestMessage start

/-- Retain the hidden final state until the last step has been composed. -/
def TileEndState (rule : Rule) (seeded : Fin 512 → Prop) {steps : Nat}
    (west east : SpatialSeamHistory steps) (finish : Fin 512) : Prop :=
  ∃ states : Fin (steps + 1) → Fin 512, seeded (states 0) ∧ states (Fin.last steps) = finish ∧
    ∃ drives : Fin steps → Fin 2,
      ∀ t, TileMove rule (west t) (east t) (drives t) (states t.castSucc) (states t.succ)

theorem tileEndState_zero (rule : Rule) (seeded : Fin 512 → Prop)
    (west east : SpatialSeamHistory 0) (finish : Fin 512) :
    TileEndState rule seeded west east finish ↔ seeded finish := by
  constructor
  · rintro ⟨states,valid,ends,_⟩
    exact ends ▸ valid
  · intro valid
    exact ⟨fun _ => finish,valid,rfl,fun t => Fin.elim0 t,fun t => Fin.elim0 t⟩

theorem tileEndState_last (rule : Rule) (seeded : Fin 512 → Prop) {steps : Nat}
    (west east : SpatialSeamHistory (steps + 1)) (finish : Fin 512) :
    TileEndState rule seeded west east finish ↔
      ∃ state, TileEndState rule seeded (fun t : Fin steps => west t.castSucc) (fun t => east t.castSucc) state ∧
        ∃ drive, TileMove rule (west (Fin.last steps)) (east (Fin.last steps)) drive state finish := by
  constructor
  · rintro ⟨states,valid,ends,drives,each⟩
    refine ⟨states (Fin.last steps).castSucc,
      ⟨fun t => states t.castSucc,valid,rfl,fun t => drives t.castSucc,fun t => each t.castSucc⟩,
      drives (Fin.last steps),?_⟩
    rw [← ends]
    exact each (Fin.last steps)
  · rintro ⟨state,⟨states,valid,ends,drives,each⟩,drive,last⟩
    let newStates : Fin (steps + 2) → Fin 512 := Fin.lastCases finish states
    let newDrives : Fin (steps + 1) → Fin 2 := Fin.lastCases drive drives
    refine ⟨newStates,?_ ,by simp [newStates],newDrives,fun t => ?_⟩
    · change seeded (newStates (0 : Fin (steps + 1)).castSucc)
      simpa only [newStates, Fin.lastCases_castSucc] using valid
    · refine Fin.lastCases ?_ (fun i => ?_) t
      · change TileMove rule (west (Fin.last steps)) (east (Fin.last steps)) (newDrives (Fin.last steps))
          (newStates (Fin.last steps).castSucc) (newStates (Fin.last (steps + 1)))
        simpa only [newStates, newDrives, Fin.lastCases_castSucc, Fin.lastCases_last, ends] using last
      · change TileMove rule (west i.castSucc) (east i.castSucc) (newDrives i.castSucc)
          (newStates i.castSucc.castSucc) (newStates i.succ.castSucc)
        simpa only [newStates, newDrives, Fin.lastCases_castSucc] using each i

theorem tileEndState_single (rule : Rule) (seeded : Fin 512 → Prop)
    (west east : SpatialSeamHistory 1) (finish : Fin 512) :
    TileEndState rule seeded west east finish ↔ ∃ state, seeded state ∧
      ∃ drive, TileMove rule (west 0) (east 0) drive state finish := by
  rw [tileEndState_last]
  simp only [tileEndState_zero]
  rfl

private theorem tileEmit (rule : Rule) (state : Fin 512) :
    (fourSlotSource rule).emit state = tileSnapshot state :=
  (by decide +kernel : ∀ s : Fin 512, (fourSlotSource life).emit s = tileSnapshot s) state

theorem tileEndpoint_iff_endState (rule : Rule) (seeded : Fin 512 → Prop) {steps : Nat}
    (west east : SpatialSeamHistory steps) (label : Fin 128) :
    SpatialTileEndpoint rule seeded (fun _ _ => True) west east label ↔
      ∃ finish, TileEndState rule seeded west east finish ∧ tileSnapshot finish = label := by
  constructor
  · rintro ⟨states,valid,report,drives,each⟩
    exact ⟨states (Fin.last steps),⟨states,valid,rfl,drives,fun t => (each t).2⟩,
      (tileEmit rule _).symm.trans report⟩
  · rintro ⟨finish,⟨states,valid,ends,drives,each⟩,report⟩
    refine ⟨states,valid,?_ ,drives,fun t => ⟨trivial,each t⟩⟩
    rw [tileEmit, ends, report]

end CVLab

import CVLab.SynchronousHistory

namespace CVLab.BoundaryMachine

variable {State Input Output : Type}

/-- A tabulated state history checks the initial state, every transition, and every observation. -/
theorem outputHistory_iff_timeline (machine : BoundaryMachine State Input Output) {steps : Nat}
    (start : State) (commands : Fin steps → Input) (outputs : Fin (steps + 1) → Output) :
    machine.outputHistory start (List.ofFn commands) = List.ofFn outputs ↔
      ∃ states : Fin (steps + 1) → State, states 0 = start ∧
        (∀ i, machine.advance (commands i) (states i.castSucc) = states i.succ) ∧
        ∀ i, machine.emit (states i) = outputs i := by
  induction steps generalizing start with
  | zero =>
    constructor
    · intro equal
      have head : machine.emit start = outputs 0 := by
        simpa [List.ofFn_succ, outputHistory] using equal
      exact ⟨fun _ => start, rfl, fun i => Fin.elim0 i, fun i =>
        Fin.cases head (fun j => Fin.elim0 j) i⟩
    · rintro ⟨states, initial, _, reports⟩
      simpa [List.ofFn_succ, outputHistory, initial] using reports 0
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, outputHistory, List.cons.injEq, ih]
    constructor
    · rintro ⟨label, states, initial, advances, reports⟩
      let trajectory : Fin (n + 2) → State := Fin.cases start states
      refine ⟨trajectory, rfl, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact initial.symm
        · exact advances j
      · intro i
        refine Fin.cases label (fun j => ?_) i
        exact reports j
    · rintro ⟨states, initial, advances, reports⟩
      refine ⟨by simpa only [initial] using reports 0, fun i => states i.succ, ?_, ?_, fun i => reports i.succ⟩
      · have step := (advances 0).symm
        change states ((0 : Fin (n + 1)).succ) = machine.advance (commands 0) (states 0) at step
        rwa [initial] at step
      · intro i
        exact advances i.succ

theorem hasHistory_iff_timeline (machine : BoundaryMachine State Input Output) {steps : Nat}
    (starts : State → Prop) (commands : Fin steps → Input) (outputs : Fin (steps + 1) → Output) :
    machine.HasHistory starts (List.ofFn commands) (List.ofFn outputs) ↔
      ∃ states : Fin (steps + 1) → State, starts (states 0) ∧
        (∀ i, machine.advance (commands i) (states i.castSucc) = states i.succ) ∧
        ∀ i, machine.emit (states i) = outputs i := by
  unfold HasHistory
  simp only [machine.outputHistory_iff_timeline]
  constructor
  · rintro ⟨start, allowed, states, rfl, rest⟩
    exact ⟨states, allowed, rest⟩
  · rintro ⟨states, allowed, rest⟩
    exact ⟨states 0, allowed, states, rfl, rest⟩

end CVLab.BoundaryMachine

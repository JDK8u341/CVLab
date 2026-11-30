import CVLab.ColoredEndpointPaths

namespace CVLab

def PortEdge {ports : Nat} (table : PortTable) (label : Fin 128) (incoming outgoing : Fin ports) : Prop :=
  (readLabelMask (labelMasks (portColumn table incoming)) label).testBit outgoing.val = true

@[nospecialize] def portTargets {ports : Nat} (table : PortTable) (incoming : Fin ports) : Nat :=
  (portColumn table incoming).foldr (fun entry others => entry.2 ||| others) 0

theorem PortEdge.in_targets {ports : Nat} {table : PortTable} {label : Fin 128} {a b : Fin ports}
    (edge : PortEdge table label a b) : (portTargets table a).testBit b.val = true := by
  obtain ⟨mask,present,active⟩ := (labelMasks_member _ _ _).mp edge
  unfold portTargets
  generalize portColumn table a = column at present ⊢
  induction column with
  | nil => cases present
  | cons head tail ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp present with rfl | found
    · exact Or.inl active
    · exact Or.inr (ih found)

@[nospecialize] def checkForwardPort {ports : Nat} (table : PortTable) (forward : Nat) (a : Fin ports) : Bool :=
  !forward.testBit a.val || decide (forward &&& portTargets table a = portTargets table a)

@[nospecialize] def checkBackwardPort {ports : Nat} (table : PortTable) (backward : Nat) (a : Fin ports) : Bool :=
  backward.testBit a.val || decide (backward &&& portTargets table a = 0)

/-- Finite forward and backward invariants give a cover of every exact path, from both boundaries. -/
theorem colors_cover_paths {ports : Nat} (table : PortTable) (classes : Array Nat)
    (left right : Fin ports → Bool) (forward backward : Nat)
    (starts : ∀ a, right a = true → forward.testBit a.val = true)
    (ends : ∀ b, left b = true → backward.testBit b.val = true)
    (closedForward : ∀ a : Fin ports, checkForwardPort table forward a = true)
    (closedBackward : ∀ a : Fin ports, checkBackwardPort table backward a = true)
    (cover : ∀ p : Fin ports, forward.testBit p.val = true → backward.testBit p.val = true →
      ∃ code : Fin classes.size, (colorClass classes code).testBit p.val = true)
    {n : Nat} (path : Fin (n + 1) → Fin ports) (labels : Fin n → Fin 128)
    (atLeft : left (path 0) = true) (atRight : right (path (Fin.last n)) = true)
    (edges : ∀ i : Fin n, PortEdge table (labels i) (path i.succ) (path i.castSucc)) :
    ∀ i, ∃ code : Fin classes.size, (colorClass classes code).testBit (path i).val = true := by
  have fromRight : ∀ i, forward.testBit (path i).val = true :=
    Fin.reverseInduction (starts _ atRight) fun i reaches => by
      have checked := closedForward (path i.succ)
      simp only [checkForwardPort, reaches, Bool.not_true, Bool.false_or, decide_eq_true_eq] at checked
      have carries := congrArg (fun mask : Nat => mask.testBit (path i.castSucc).val) checked
      simp only [Nat.testBit_and, (edges i).in_targets, Bool.and_true] at carries
      exact carries
  have toLeft : ∀ i, backward.testBit (path i).val = true :=
    Fin.induction (ends _ atLeft) fun i extension => by
      cases inbound : backward.testBit (path i.succ).val
      · have checked := closedBackward (path i.succ)
        simp only [checkBackwardPort, inbound, Bool.false_or, decide_eq_true_eq] at checked
        have carries := congrArg (fun mask : Nat => mask.testBit (path i.castSucc).val) checked
        simp only [Nat.testBit_and, (edges i).in_targets, extension, Bool.true_and, Nat.zero_testBit] at carries
        contradiction
      · rfl
  exact fun i => cover _ (fromRight i) (toLeft i)

/-- An unselected seam requires identical raw histories. Both outer boundaries remain exact. -/
def PartialColorPath {ports : Nat} (table : PortTable) (classes : Array Nat)
    (left right : Fin ports → Bool) (word : List (Fin 128))
    (selected : Fin (word.reverse.length + 1) → Prop) : Prop :=
  ∃ incoming outgoing : Fin (word.reverse.length + 1) → Fin ports,
    left (outgoing 0) = true ∧ right (incoming (Fin.last word.reverse.length)) = true ∧
    (∀ i, ∃ code : Fin classes.size, (colorClass classes code).testBit (incoming i).val = true ∧
      (colorClass classes code).testBit (outgoing i).val = true ∧ (incoming i = outgoing i ∨ selected i)) ∧
    ∀ i : Fin word.reverse.length, PortEdge table word.reverse[i.val] (incoming i.succ) (outgoing i.castSucc)

theorem PartialColorPath.toColorPath {ports : Nat} {table : PortTable} {classes : Array Nat}
    (bounded : ∀ c : Fin classes.size, colorClass classes c < 2 ^ ports)
    {left right : Fin ports → Bool} {word : List (Fin 128)}
    {selected : Fin (word.reverse.length + 1) → Prop}
    (valid : PartialColorPath table classes left right word selected) :
    ColorPath table classes left right word := by
  rcases valid with ⟨incoming,outgoing,atLeft,atRight,colored,fits⟩
  let path (i : Fin (word.reverse.length + 1)) : Fin classes.size := (colored i).choose
  have members (i) := (colored i).choose_spec
  refine ⟨path, (coloredBoundary_exact classes bounded left _).mpr ⟨outgoing 0,(members 0).2.1,atLeft⟩,
    (coloredBoundary_exact classes bounded right _).mpr
      ⟨incoming _,(members _).1,atRight⟩, fun i => ?_⟩
  exact ⟨incoming i.succ,outgoing i.castSucc,(members i.succ).1,(members i.castSucc).2.1,fits i⟩

/-- The proof with all seams colored certifies any choice of colored seams once the cover is checked. -/
theorem partialColorPath_exact {ports : Nat} (table : PortTable) (classes : Array Nat)
    (bounded : ∀ c : Fin classes.size, colorClass classes c < 2 ^ ports)
    (left right : Fin ports → Bool) (forward backward : Nat)
    (starts : ∀ a, right a = true → forward.testBit a.val = true)
    (ends : ∀ b, left b = true → backward.testBit b.val = true)
    (closedForward : ∀ a : Fin ports, checkForwardPort table forward a = true)
    (closedBackward : ∀ a : Fin ports, checkBackwardPort table backward a = true)
    (cover : ∀ p : Fin ports, forward.testBit p.val = true → backward.testBit p.val = true →
      ∃ code : Fin classes.size, (colorClass classes code).testBit p.val = true)
    (word : List (Fin 128)) (selected : Fin (word.reverse.length + 1) → Prop)
    (sound : ColorPath table classes left right word →
      let machine := packedEndpointMachine ports table (packedEndpointBoundary ports left)
      machine.emit (machine.run (packedEndpointBoundary ports right) word) = true) :
    let machine := packedEndpointMachine ports table (packedEndpointBoundary ports left)
    machine.emit (machine.run (packedEndpointBoundary ports right) word) = true ↔
      PartialColorPath table classes left right word selected := by
  refine ⟨?_, fun valid => sound (valid.toColorPath bounded)⟩
  intro feasible
  obtain ⟨path,atLeft,atRight,edges⟩ := (packedEndpointMachine_exact table left right word).mp feasible
  have covered := colors_cover_paths table classes left right forward backward starts ends
    closedForward closedBackward cover path (fun i => word.reverse[i.val]) atLeft atRight edges
  exact ⟨path,path,atLeft,atRight,fun i => ⟨(covered i).choose,(covered i).choose_spec,
    (covered i).choose_spec,Or.inl rfl⟩,edges⟩

end CVLab

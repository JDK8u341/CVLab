import CVLab.HighLifeRowObservations

namespace CVLab.HighLifeRowBlocks

/-- A row fabric installs a pair of source positions for each constraint.
    Occurrences of the same graph vertex at distant positions use the same name. -/
structure Fabric (Name : Type) where
  fallback : Name
  clauses : Array (Clause Name)

def Fabric.name (fabric : Fabric Name) (i : Int) : Name :=
  if 0 ≤ i then
    match fabric.clauses[(i/2).toNat]? with
    | some c =>
      let keys := c.ports fabric.fallback
      if i%2 = 0 then keys.1 else keys.2
    | none => fabric.fallback
  else fabric.fallback

@[nospecialize] def Fabric.history (fabric : Fabric Name) : List Observation :=
  (List.finRange fabric.clauses.size).map fun i =>
    fabric.clauses[i].probe (2*(i.val : Int)+1)

private theorem Fabric.pair_at (fabric : Fabric Name) (i : Fin fabric.clauses.size) :
    fabric.name (2*(i.val : Int)) = (fabric.clauses[i].ports fabric.fallback).1 ∧
      fabric.name (2*(i.val : Int)+1) = (fabric.clauses[i].ports fabric.fallback).2 := by
  have first : (2*(i.val : Int))/2 = i.val ∧ (2*(i.val : Int))%2 = 0 := by omega
  have second : (2*(i.val : Int)+1)/2 = i.val ∧ (2*(i.val : Int)+1)%2 = 1 := by omega
  simp [Fabric.name,first.1,first.2,second.1,second.2,
    show 0 ≤ 2*(i.val : Int) by omega,show 0 ≤ 2*(i.val : Int)+1 by omega,i.isLt]

theorem Fabric.compile_exact (fabric : Fabric Name) :
    compileHistory fabric.name fabric.history = fabric.clauses.toList := by
  simp only [compileHistory,Fabric.history,List.flatMap_map]
  have one (i : Fin fabric.clauses.size) :
      ((Observation.compile fabric.name) ∘ (fun j : Fin fabric.clauses.size =>
          fabric.clauses[j].probe (2*(j.val : Int)+1))) i = [fabric.clauses[i]] := by
    have ⟨left,right⟩ := fabric.pair_at i
    apply Clause.probe_exact _ _ fabric.fallback _ _ right
    simpa only [Int.add_sub_cancel] using left
  have compiled : (fun i : Fin fabric.clauses.size =>
      (fabric.clauses[i].probe (2*(i.val : Int)+1)).compile fabric.name) =
      fun i => [fabric.clauses[i]] := funext one
  rw [compiled]
  change ((List.finRange fabric.clauses.size).flatMap fun i => [fabric.clauses[i]]) = _
  rw [← List.flatMap_map (f := fun (i : Fin fabric.clauses.size) => fabric.clauses[i])
    (g := fun c => [c]),List.flatMap_singleton']
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem_finRange]

theorem Fabric.accepts_exact (fabric : Fabric Name) (value : Name → Bool) :
    (fabric.history.all (fun obs => obs.accepts fabric.name value)) =
      fabric.clauses.toList.all (Clause.eval value) := by
  rw [← compileHistory_exact,fabric.compile_exact]

theorem Fabric.solve_exact (fabric : Fabric (Fin n)) :
    solveHistory fabric.name fabric.history = Clause.solve fabric.clauses.toList := by
  rw [solveHistory,fabric.compile_exact]

end CVLab.HighLifeRowBlocks

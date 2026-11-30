import CVLab.AffinePorts

namespace CVLab

abbrev AffineSeamTable (size : Nat) := Vector (AffinePort size) size

namespace AffineSeamTable

variable {size : Nat}

def row (table : AffineSeamTable size) (port : Fin size) : AffinePort size := table[port.val]

def reads (table : AffineSeamTable size) (names bits : Fin size → Bool) : Prop :=
  ∀ port, bits port = (table.row port).eval names

def realizable (table : AffineSeamTable size) (bits : Fin size → Bool) : Prop :=
  ∃ names, table.reads names bits

def initial (size : Nat) : AffineSeamTable size := Vector.ofFn AffinePort.coordinate

def impose (table : AffineSeamTable size) (equation : AffinePort size) : Option (AffineSeamTable size) :=
  let reduced := equation.subst table.row
  match reduced.pivot with
  | none => if reduced.offset then none else some table
  | some name => some (Vector.ofFn fun port => (table.row port).eliminating reduced name)

private theorem rescoped (table : AffineSeamTable size) (equation : AffinePort size)
    (names bits : Fin size → Bool) (agrees : table.reads names bits) :
    (equation.subst table.row).eval names = equation.eval bits := by
  rw [AffinePort.eval_subst,show (fun port => (table.row port).eval names) = bits from (funext agrees).symm]

/-- Refine the current parametrization by one affine equation. Every
    output of the result satisfies the equation, and every prior solution
    of the equation still has a witness. -/
theorem impose_iff (table : AffineSeamTable size) (equation : AffinePort size) (bits : Fin size → Bool) :
    (∃ next, table.impose equation = some next ∧ next.realizable bits) ↔
      table.realizable bits ∧ equation.eval bits = false := by
  let reduced := equation.subst table.row
  change (∃ next, (match reduced.pivot with
    | none => if reduced.offset then none else some table
    | some name => some (Vector.ofFn fun port => (table.row port).eliminating reduced name)) =
      some next ∧ next.realizable bits) ↔ _
  cases chosen : reduced.pivot with
  | none =>
    have value (names : Fin size → Bool) (fits : table.reads names bits) : equation.eval bits = reduced.offset :=
      (rescoped table equation names bits fits).symm.trans
        (reduced.eval_no_coeff names (AffinePort.pivot_none chosen))
    cases fixed : reduced.offset
    · simp only [Bool.false_eq_true,if_false]
      constructor
      · rintro ⟨next,same,⟨names,fits⟩⟩
        cases same
        exact ⟨⟨names,fits⟩,(value names fits).trans fixed⟩
      · rintro ⟨fits,_⟩
        exact ⟨table,rfl,fits⟩
    · simp only [if_true]
      constructor
      · rintro ⟨_,impossible,_⟩
        contradiction
      · rintro ⟨⟨names,fits⟩,falseOutput⟩
        have impossible : true = false := fixed.symm.trans ((value names fits).symm.trans falseOutput)
        contradiction
  | some name =>
    let next : AffineSeamTable size := Vector.ofFn fun port => (table.row port).eliminating reduced name
    have nextRow (port : Fin size) : (next : AffineSeamTable size).row port =
        (table.row port).eliminating reduced name := Vector.getElem_ofFn _
    have selected := AffinePort.pivot_some chosen
    constructor
    · rintro ⟨result,same,⟨names,fits⟩⟩
      cases same
      let former := reduced.zeroAt name names
      have formerReads : table.reads former bits := by
        intro port
        have atPort := fits port
        change bits port = (next.row port).eval names at atPort
        rw [nextRow,AffinePort.eliminating_eval] at atPort
        exact atPort
      exact ⟨⟨former,formerReads⟩,(rescoped table equation former bits formerReads).symm.trans
        (reduced.zeroAt_zero name names selected)⟩
    · rintro ⟨⟨names,fits⟩,zero⟩
      refine ⟨next,rfl,names,?_⟩
      intro port
      have zeroReduced : reduced.eval names = false := (rescoped table equation names bits fits).trans zero
      have noFlip : reduced.zeroAt name names = names := by simp [AffinePort.zeroAt,zeroReduced]
      rw [nextRow,AffinePort.eliminating_eval,noFlip]
      exact fits port

def imposeAll (table : AffineSeamTable size) (equations : List (AffinePort size)) :
    Option (AffineSeamTable size) :=
  equations.foldl (fun state equation => state.bind fun t => t.impose equation) (some table)

private theorem imposeAll_none (equations : List (AffinePort size)) :
    equations.foldl (fun state equation => state.bind fun (t : AffineSeamTable size) => t.impose equation)
      none = none := by
  induction equations with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem imposeAll_iff (table : AffineSeamTable size) (equations : List (AffinePort size)) (bits : Fin size → Bool) :
    (∃ next, table.imposeAll equations = some next ∧ next.realizable bits) ↔
      table.realizable bits ∧ ∀ equation ∈ equations, equation.eval bits = false := by
  induction equations generalizing table with
  | nil => simp [imposeAll]
  | cons head tail ih =>
    cases result : table.impose head with
    | none =>
      have empty : table.imposeAll (head :: tail) = none := by
        change tail.foldl _ (table.impose head) = none
        rw [result,imposeAll_none]
      rw [empty]
      constructor
      · rintro ⟨_,impossible,_⟩
        contradiction
      · rintro ⟨fits,zero⟩
        obtain ⟨_,impossible,_⟩ := (impose_iff table head bits).mpr ⟨fits,zero head List.mem_cons_self⟩
        rw [result] at impossible
        contradiction
    | some next =>
      have outcome : table.imposeAll (head :: tail) = next.imposeAll tail := by
        change tail.foldl _ (table.impose head) = tail.foldl _ (some next)
        rw [result]
      have step : next.realizable bits ↔ table.realizable bits ∧ head.eval bits = false := by
        simpa [result] using impose_iff table head bits
      rw [outcome,ih,step]
      simp [List.forall_mem_cons,and_assoc]

/-- Eliminate affine equations over the actual boundary variables. Each
    stored row has one coefficient bit per boundary name and one offset. -/
def solve (size : Nat) (equations : List (AffinePort size)) : Option (AffineSeamTable size) :=
  (initial size).imposeAll equations

theorem solve_iff (size : Nat) (equations : List (AffinePort size)) (bits : Fin size → Bool) :
    (∃ table, solve size equations = some table ∧ table.realizable bits) ↔
      ∀ equation ∈ equations, equation.eval bits = false := by
  unfold solve
  rw [imposeAll_iff]
  have all : (initial size).realizable bits := by
    refine ⟨bits,?_⟩
    intro port
    simp [initial,row,AffinePort.eval_variable]
  simp [all]

theorem solve_some_iff (size : Nat) (equations : List (AffinePort size)) :
    (solve size equations).isSome = true ↔
      ∃ bits : Fin size → Bool, ∀ equation ∈ equations, equation.eval bits = false := by
  constructor
  · intro accepted
    cases computed : solve size equations with
    | none => simp [computed] at accepted
    | some table =>
      let bits (port : Fin size) := (table.row port).eval (fun _ => false)
      exact ⟨bits,(solve_iff size equations bits).mp ⟨table,computed,fun _ => false,fun _ => rfl⟩⟩
  · rintro ⟨bits,solves⟩
    obtain ⟨table,computed,_⟩ := (solve_iff size equations bits).mpr solves
    simp [computed]

theorem solve_project_iff {Visible : Type} (size : Nat) (equations : List (AffinePort size))
    (expose : Visible → Fin size) (values : Visible → Bool) :
    (∃ table, solve size equations = some table ∧
      ∃ names : Fin size → Bool, ∀ port, ((table : AffineSeamTable size).row (expose port)).eval names = values port) ↔
    ∃ bits : Fin size → Bool, (∀ equation ∈ equations, equation.eval bits = false) ∧
      ∀ port, bits (expose port) = values port := by
  constructor
  · rintro ⟨table,compiles,names,reads⟩
    refine ⟨fun port => (table.row port).eval names,?_,reads⟩
    exact (solve_iff size equations _).mp ⟨table,compiles,names,fun _ => rfl⟩
  · rintro ⟨bits,valid,reads⟩
    obtain ⟨table,compiles,names,agrees⟩ := (solve_iff size equations bits).mpr valid
    exact ⟨table,compiles,names,fun port => (agrees (expose port)).symm.trans (reads port)⟩

end AffineSeamTable

end CVLab

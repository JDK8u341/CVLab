import CVLab.AffineSeamSolver

namespace CVLab

namespace AffineGate

variable {width names : Nat}

def readWord (word : BitVec width) (port : Fin width) : Bool :=
  word.getLsbD port.val

def readWordOf (bits : Fin width → Bool) : BitVec width :=
  (BitVec.ofBoolListLE (List.ofFn bits)).cast List.length_ofFn

@[simp] theorem readWord_readWordOf (bits : Fin width → Bool) : readWord (readWordOf bits) = bits := by
  funext port
  unfold readWord readWordOf
  rw [BitVec.getLsbD_cast,BitVec.getLsb_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos port.isLt]
  rfl

private theorem finRange_has {length : Nat} (index : Fin length) : index ∈ List.finRange length :=
  List.mem_ofFn.mpr ⟨index,rfl⟩

private def matchInputs (incoming : Fin width → AffinePort names) (word : BitVec width) : List (AffinePort names) :=
  (List.finRange width).map fun port => (incoming port).add (AffinePort.constant names (readWord word port))

@[nospecialize] def attainable (incoming : Fin width → AffinePort names) (word : BitVec width) : Bool :=
  (AffineSeamTable.solve names (matchInputs incoming word)).isSome

theorem attainable_iff (incoming : Fin width → AffinePort names) (word : BitVec width) :
    attainable incoming word = true ↔ ∃ env : Fin names → Bool,
      (fun port => (incoming port).eval env) = readWord word := by
  unfold attainable
  rw [AffineSeamTable.solve_some_iff]
  constructor
  · rintro ⟨env,satisfies⟩
    refine ⟨env,funext fun port => ?_⟩
    have query := satisfies _ (List.mem_map.mpr ⟨port,finRange_has port,rfl⟩)
    simp only [AffinePort.eval_add,AffinePort.eval_constant] at query
    have criterion : ∀ a b : Bool, Bool.xor a b = false → a = b := by decide
    exact criterion _ _ query
  · rintro ⟨env,reads⟩
    refine ⟨env,?_⟩
    intro eq member
    obtain ⟨port,_,rfl⟩ := List.mem_map.mp member
    simp only [AffinePort.eval_add,AffinePort.eval_constant,show (incoming port).eval env = readWord word port
      from congrFun reads port,Bool.xor_self]

private def readoutOf (solution : Fin (width+1) → Bool) : AffinePort width :=
  ⟨Vector.ofFn fun port => solution port.castSucc,solution (Fin.last width)⟩

private def outputEquation (input : Fin width → Bool) (target : Bool) : AffinePort (width+1) :=
  ⟨Vector.ofFn (Fin.lastCases true input),target⟩

private theorem outputEquation_eval (input : Fin width → Bool) (target : Bool) (solution : Fin (width+1) → Bool) :
    (outputEquation input target).eval solution = Bool.xor ((readoutOf solution).eval input) target := by
  unfold AffinePort.eval AffinePort.evalTerms
  rw [List.finRange_succ_last,List.foldr_append,List.foldr_map]
  have last : (outputEquation input target).coeff (Fin.last width) = true := by
    unfold outputEquation AffinePort.coeff
    rw [Vector.getElem_ofFn]
    exact Fin.lastCases_last
  have each (port : Fin width) :
      (outputEquation input target).coeff port.castSucc = input port := by
    unfold outputEquation AffinePort.coeff
    rw [Vector.getElem_ofFn]
    exact Fin.lastCases_castSucc port
  have targetOffset : (outputEquation input target).offset = target := rfl
  have outputOffset : (readoutOf solution).offset = solution (Fin.last width) := rfl
  simp only [List.foldr_cons,List.foldr_nil,last,Bool.true_and,targetOffset,outputOffset]
  have transform (ports : List (Fin width)) :
      ports.foldr (fun name rest => Bool.xor ((outputEquation input target).coeff name.castSucc &&
          solution name.castSucc) rest) (Bool.xor (solution (Fin.last width)) target) =
        Bool.xor (ports.foldr (fun name rest => Bool.xor ((readoutOf solution).coeff name && input name) rest)
          (solution (Fin.last width))) target := by
    induction ports with
    | nil => rfl
    | cons port tail ih =>
      have mask : (readoutOf solution).coeff port = solution port.castSucc := by
        simp [readoutOf,AffinePort.coeff]
      rw [List.foldr_cons,List.foldr_cons,each port,ih,mask,Bool.and_comm (solution port.castSucc),Bool.xor_assoc]
  exact transform _

private def candidateEquations (gate : (Fin width → Bool) → Bool) (incoming : Fin width → AffinePort names) :
    List (AffinePort (width+1)) :=
  (List.finRange (2^width)).filterMap fun pattern =>
    let word := BitVec.ofFin pattern
    if attainable incoming word then
      let input := readWord word
      some (outputEquation input (gate input))
    else none

private theorem equations_iff (gate : (Fin width → Bool) → Bool) (incoming : Fin width → AffinePort names)
    (solution : Fin (width+1) → Bool) :
    (∀ equation ∈ candidateEquations gate incoming, equation.eval solution = false) ↔
      ∀ env, (readoutOf solution).eval (fun port => (incoming port).eval env) =
        gate (fun port => (incoming port).eval env) := by
  have criterion : ∀ a b : Bool, Bool.xor a b = false ↔ a = b := by decide
  constructor
  · intro agrees env
    let input := fun port => (incoming port).eval env
    let word := readWordOf input
    have reachable : attainable incoming word = true := (attainable_iff ..).mpr ⟨env,(readWord_readWordOf input).symm⟩
    have member : outputEquation (readWord word) (gate (readWord word)) ∈ candidateEquations gate incoming := by
      unfold candidateEquations
      exact List.mem_filterMap.mpr ⟨word.toFin,finRange_has _,by simp only [reachable,if_true]⟩
    have satisfied := agrees _ member
    rw [outputEquation_eval,criterion] at satisfied
    rw [show readWord word = input from readWord_readWordOf input] at satisfied
    exact satisfied
  · intro agrees eq member
    obtain ⟨pattern,_,found⟩ := List.mem_filterMap.mp member
    change (if attainable incoming (BitVec.ofFin pattern) then
      some (outputEquation (readWord (BitVec.ofFin pattern)) (gate (readWord (BitVec.ofFin pattern))))
      else none) = some eq at found
    split at found
    · rename_i reachable
      cases found
      obtain ⟨env,exactInput⟩ := (attainable_iff ..).mp reachable
      rw [outputEquation_eval,criterion,← exactInput]
      exact agrees env
    · contradiction

/-- Fit an affine readout on the reachable local input patterns. The pattern
    loop depends on stencil width, independent of the boundary-state count. -/
@[nospecialize] def fit (gate : (Fin width → Bool) → Bool) (incoming : Fin width → AffinePort names) :
    Option (AffinePort width) :=
  (AffineSeamTable.solve (width+1) (candidateEquations gate incoming)).map fun table =>
    readoutOf (fun port => (table.row port).eval (fun _ => false))

theorem fit_sound (gate : (Fin width → Bool) → Bool) (incoming : Fin width → AffinePort names)
    {readout : AffinePort width} (found : fit gate incoming = some readout) :
    ∀ env, (readout.subst incoming).eval env = gate (fun port => (incoming port).eval env) := by
  unfold fit at found
  cases solved : AffineSeamTable.solve (width+1) (candidateEquations gate incoming) with
  | none => rw [solved] at found; contradiction
  | some table =>
    let solution (port : Fin (width+1)) := (table.row port).eval (fun _ => false)
    have actual : some (readoutOf solution) = some readout := by
      rw [solved] at found
      exact found
    cases actual
    have equations := (AffineSeamTable.solve_iff _ _ solution).mp ⟨table,solved,fun _ => false,fun _ => rfl⟩
    intro env
    rw [AffinePort.eval_subst]
    exact (equations_iff ..).mp equations env

theorem fit_complete (gate : (Fin width → Bool) → Bool) (incoming : Fin width → AffinePort names)
    (reading : AffinePort width) (works : ∀ env, (reading.subst incoming).eval env =
      gate (fun port => (incoming port).eval env)) :
    (fit gate incoming).isSome = true := by
  let solution : Fin (width+1) → Bool := Fin.lastCases reading.offset reading.coeff
  have recovers : readoutOf solution = reading := by
    unfold readoutOf
    cases reading with
    | mk mask offset =>
      congr 1
      · apply Vector.ext
        intro i bound
        rw [Vector.getElem_ofFn]
        change solution (Fin.castSucc (⟨i,bound⟩ : Fin width)) = _
        unfold solution
        rw [Fin.lastCases_castSucc]
        rfl
      · unfold solution
        exact Fin.lastCases_last
  have equations := (equations_iff gate incoming solution).mpr (fun env => by
    rw [recovers,← AffinePort.eval_subst]
    exact works env)
  have solved := (AffineSeamTable.solve_some_iff _ _).mpr ⟨solution,equations⟩
  unfold fit
  cases passed : AffineSeamTable.solve (width+1) (candidateEquations gate incoming) <;> simp_all

end AffineGate

end CVLab

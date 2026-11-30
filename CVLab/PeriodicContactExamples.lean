import CVLab.PeriodicContact
import CVLab.RepeatedGliderRelay

namespace CVLab.PeriodicContact

open RepeatedGliderRelay

private def offset (delta : Point) (cert : PeriodicPieceCertificate) : PeriodicPieceCertificate :=
  ⟨⟨cert.piece.cells.map (fun p => add p delta),cert.piece.drift⟩,
    fun phase => (cert.phaseCells phase).map (fun p => add p delta)⟩

private def outgoing := glider false
private def returning := offset (0,-5) (glider true)
private def initial : List Point := outgoing.piece.cells ++ returning.piece.cells
private def box : PlanarRaster := ⟨(-19,-18),52,57⟩

private def cells (cert : PeriodicPieceCertificate) (tick : Nat) : List Point :=
  (cert.phaseCells (tick%4)).map (PeriodicPiece.view cert.piece.drift (tick/4))

private theorem combined (a b : List Point) :
    finitePattern (a++b) = configOr (finitePattern a) (finitePattern b) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp [configOr,finitePattern,List.contains_iff_mem]

private theorem valid (high : Bool) :
    outgoing.checked box high 4 = true ∧ returning.checked box high 4 = true := by
  cases high <;> decide +kernel

theorem passing_axes : PeriodicPiece.movingApart 2 (0,0) (10,2) (1,1) (0,0) = false ∧
    firstPair (0,0) (10,2) (1,1) (0,0) = none := by decide +kernel

theorem distant_pair :
    firstPair (0,0) (1000000000000,1000000000000) (1,1) (-1,-1) = some 500000000000 := by
  decide +kernel

theorem diagonal_contact_clock : firstContact 4 outgoing returning = some 55 := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 24000 in
private theorem collision (high : Bool) :
    box.checksEvolution high 56 initial (cells outgoing 56 ++ cells returning 56) = true ∧
      box.checksReading high 57 initial (5,7) false = true ∧
      configOr (finitePattern (cells outgoing 57)) (finitePattern (cells returning 57)) (5,7) = true := by
  cases high <;> decide +kernel

/-- The first geometrically unsafe stencil in this example occurs at
    generation 55, and the first actual mixed update is at generation 57. -/
theorem diagonal_contact_first_mixed (high : Bool) :
    let rule := PlanarRaster.rasterRule high
    (∀ tick ≤ 56, evolve rule tick (finitePattern initial) =
      configOr (evolve rule tick (finitePattern outgoing.piece.cells))
        (evolve rule tick (finitePattern returning.piece.cells))) ∧
    (evolve rule 57 (finitePattern initial) (5,7) = false ∧
      configOr (evolve rule 57 (finitePattern outgoing.piece.cells))
        (evolve rule 57 (finitePattern returning.piece.cells)) (5,7) = true) := by
  have frameA (tick : Nat) := period_frame (valid high).1 (by decide : 0 < 4) tick
  have frameB (tick : Nat) := period_frame (valid high).2 (by decide : 0 < 4) tick
  refine ⟨?_,?_⟩
  · intro tick early
    by_cases initially : tick ≤ 55
    · rw [initial,combined]
      exact evolve_until_contact (valid high).1 (valid high).2 (by decide : 0 < 4) tick (fun limit hit => by
        rw [diagonal_contact_clock,Option.some.injEq] at hit
        omega)
    · have last : tick = 56 := by omega
      subst tick
      rw [frameA,frameB,← combined]
      exact PlanarRaster.checksEvolution_sound (collision high).1
  · refine ⟨PlanarRaster.checksReading_sound (collision high).2.1,?_⟩
    rw [frameA,frameB]
    exact (collision high).2.2

private def redirectedInput : PeriodicPieceCertificate := offset (0,-10) (glider true)
private def redirectedPair : List PeriodicPieceCertificate := [outgoing,redirectedInput]

private def reemitted : PeriodicPieceCertificate :=
  let a := [(7,3),(7,5),(8,4),(8,5),(9,4)]
  let b := [(7,5),(8,3),(8,5),(9,4),(9,5)]
  let c := [(7,4),(8,5),(8,6),(9,4),(9,5)]
  let d := [(7,5),(8,6),(9,4),(9,5),(9,6)]
  ⟨⟨a,(1,1)⟩,fun phase => [a,b,c,d][phase]?.getD []⟩

private def continuation : MovingCutCertificate := ⟨5,4,[reemitted]⟩

private theorem redirected_clock : firstGroup 4 redirectedPair = some 52 := by decide +kernel

private theorem redirected_valid (high : Bool) : ∀ a ∈ redirectedPair, a.checked box high 4 = true := by
  have all : outgoing.checked box high 4 = true ∧ redirectedInput.checked box high 4 = true := by
    cases high <;> decide +kernel
  intro part mem
  have whose : part = outgoing ∨ part = redirectedInput := by simpa [redirectedPair] using mem
  rcases whose with rfl | rfl
  · exact all.1
  · exact all.2

set_option maxRecDepth 24000 in
set_option maxHeartbeats 50000000 in
private theorem redirected_checked (high : Bool) :
    continuation.checked box high (cutCells 4 redirectedPair 52) = true := by
  cases high <;> decide +kernel

/-- After the scheduled contact, five local updates re-emit one glider.
    At every later phase its support is given by an integer translation. -/
theorem diagonal_contact_reemits (high : Bool) (cycle : Nat) (phase : Fin 4) :
    evolve (PlanarRaster.rasterRule high) (57+(4*cycle+phase))
      (overlay (redirectedPair.map fun part => finitePattern part.piece.cells)) =
      finitePattern ((reemitted.phaseCells phase).map (PeriodicPiece.view (1,1) cycle)) := by
  have elapsed : 57+(4*cycle+(phase : Nat)) = 52+(5+(4*cycle+(phase : Nat))) := by omega
  rw [elapsed,resume_after_contact redirectedPair (redirected_valid high) (by decide)
    redirected_clock continuation (redirected_checked high) (by decide)]
  have later : ¬ 5+(4*cycle+(phase : Nat)) < continuation.cut := by change ¬ 5+(4*cycle+(phase : Nat)) < 5; omega
  rw [MovingCutCertificate.frame,if_neg later]
  have age : 5+(4*cycle+(phase : Nat))-continuation.cut = 4*cycle+(phase : Nat) := by change 5+(4*cycle+(phase : Nat))-5 = 4*cycle+(phase : Nat); omega
  rw [age]
  have rounds : (4*cycle+(phase : Nat))/4 = cycle := by have h := phase.isLt; omega
  have index : (4*cycle+(phase : Nat))%4 = (phase : Nat) := by have h := phase.isLt; omega
  change finitePattern (continuation.translatedLayer _ _) = _
  rw [show continuation.period = 4 from rfl,rounds,index]
  simp [MovingCutCertificate.translatedLayer,continuation,reemitted]

end CVLab.PeriodicContact

import CVLab.LocalWidthQuotient
import CVLab.PeriodicConeWidths
import CVLab.PeriodicFifthThirdBatch

namespace CVLab.PeriodicColumns.FifthLocalQuotient

open TrailColumns (Gap)
open FifthInterfaces (Seam)
open FifthMixedInterfaces (label seamPulse)
open OrderedCycles.WithState (closingEdges)

abbrev Bits := Bool × Bool × Bool × Bool × Bool

/-- The five channels have a common dead anchor. -/
def replay (rule : Rule) (row : Int → Bool) (x : Int) : Bits :=
  let six := (fifthReplay rule row 6).2
  let seven := (fifthReplay rule row 7).2
  let eight := (fifthReplay rule row 8).2
  (six (x-1),six (x+1),seven (x-2),seven (x+2),eight (x+3))

def arcReads (a b c : Nat) : Bits :=
  let incoming := label a
  let middle := label b
  let outgoing := label c
  (FifthMixedInterfaces.read .firstAtSix incoming middle true,
    FifthMixedInterfaces.read .firstAtSix incoming middle false,
    FifthMixedInterfaces.read .secondAtSeven incoming middle true,
    FifthMixedInterfaces.read .secondAtSeven incoming middle false,
    FifthThirdBatch.readAtGaps b c (seamPulse incoming middle) (seamPulse middle outgoing))

theorem arcReads_exact (row : Row p) (high : Bool) (x : Int) (a b c : Gap p)
    (ab : a.stop = b.start) (bc : b.stop = c.start) (atAnchor : residue p x = b.start)
    (ca : a.Clear row) (cb : b.Clear row) (cc : c.Clear row) :
    arcReads a.width b.width c.width = replay (planarRule high) (fun z => row (residue p z)) x := by
  let left : Seam p := ⟨a,b,ab⟩
  let right : Seam p := ⟨b,c,bc⟩
  let seed := fun z => row (residue p z)
  let query : FifthCenterInverse.Request := ⟨x,false,false⟩
  have physical := FifthThirdBatch.readAtGaps_exact query row high b c atAnchor bc cb cc
  have start := FifthMixedInterfaces.seamPulse_exact left row x atAnchor ca cb
  have eight : FifthThirdBatch.readAtGaps b.width c.width (seamPulse (label a.width) (label b.width))
      (seamPulse (label b.width) (label c.width)) = (fifthReplay (planarRule high) seed 8).2 (x+3) := by
    change seamPulse (label a.width) (label b.width) = fifthPulse seed x at start
    rw [start]
    change (fifthReplay (planarRule high) seed 8).2 (x+3) =
      FifthThirdBatch.readAtGaps b.width c.width (fifthPulse seed x) (fifthPulse seed (x+6)) at physical
    by_cases six : b.width = 6
    · have stop := b.endpoint x atAnchor
      rw [six] at stop
      have bit := FifthMixedInterfaces.seamPulse_exact right row (x+6) (stop.trans bc) cb cc
      exact bit ▸ physical.symm
    · simpa [FifthThirdBatch.readAtGaps,six] using physical.symm
  have reads (q : FifthMixedInterfaces.Observation) (toLeft : Bool) :
      FifthMixedInterfaces.read q (label a.width) (label b.width) toLeft =
      (fifthReplay (planarRule high) seed q.age).2 (FifthEdgeInverse.toward x toLeft q.offset) :=
    FifthMixedInterfaces.read_exact q left row high x toLeft atAnchor ca cb
  unfold arcReads replay
  dsimp only
  rw [reads .firstAtSix true,reads .firstAtSix false,reads .secondAtSeven true,reads .secondAtSeven false,eight]
  rfl

/-- The full symmetric age-eight cone has radius eleven at the furthest channel. -/
abbrev widthCount : Nat := ConeWidths.requiredRadius 8 3 + 1
abbrev periodParameter : Nat := 3*widthCount
abbrev Width := Fin widthCount

private def width (i : Width) : Nat := i.val+1

private theorem width_bounds (i : Width) : 0 < width i ∧ width i ≤ widthCount := by
  have bound := i.isLt
  unfold width
  omega

private def leftEnd (a : Width) : Fin (periodParameter+1) :=
  ⟨periodParameter+1-width a,by have := width_bounds a; omega⟩

private def rightEnd (b : Width) : Fin (periodParameter+1) :=
  ⟨width b,by have := width_bounds b; change width b < 3*widthCount+1; omega⟩

private def farRight (b c : Width) : Fin (periodParameter+1) :=
  ⟨width b+width c,by have := width_bounds b; have := width_bounds c; change width b+width c < 3*widthCount+1; omega⟩

private def holes (a b c : Width) : List (Fin (periodParameter+1)) := [0,rightEnd b,farRight b c,leftEnd a]

def sample (a b c : Width) : Row periodParameter := fun i => !(holes a b c).contains i

private theorem sample_sparse (a b c : Width) : sample a b c = (SparseRow.ofZeros _ (holes a b c)).alive := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [SparseRow.ofZeros_alive]
  simp [sample,List.contains_iff_mem]

private theorem forwardWidth (a b : Fin (p+1)) (before : a.val < b.val) :
    (Gap.mk a b).width = b.val-a.val := by
  have distinct : a ≠ b := fun eq => Nat.ne_of_lt before (congrArg Fin.val eq)
  simp [Gap.width,distinct,TrailColumns.clockwise,Nat.le_of_lt before]

private theorem sample_gaps (a b c : Width) :
    let g₁ : Gap periodParameter := ⟨leftEnd a,0⟩
    let g₂ : Gap periodParameter := ⟨0,rightEnd b⟩
    let g₃ : Gap periodParameter := ⟨rightEnd b,farRight b c⟩
    g₁.Clear (sample a b c) ∧ g₂.Clear (sample a b c) ∧ g₃.Clear (sample a b c) ∧
      g₁.width = width a ∧ g₂.width = width b ∧ g₃.width = width c := by
  have ha := width_bounds a
  have hb := width_bounds b
  have hc := width_bounds c
  have period : periodParameter = 3*widthCount := rfl
  have sorted : (holes a b c).Pairwise (fun i j => i.val < j.val) := by
    simp [holes,leftEnd,rightEnd,farRight] <;> omega
  have cert (first last : Fin (periodParameter+1))
      (used : (first,last) ∈ closingEdges 0 0 [rightEnd b,farRight b c,leftEnd a]) :
      (Gap.mk first last).Clear (sample a b c) := by
    rw [sample_sparse]
    exact TrailColumns.ringGaps_clear (holes a b c) sorted _ (TrailColumns.closingEdges_mem_ringGaps _ _ _ _ used)
  have w₀ : (Gap.mk (leftEnd a) (0 : Fin (periodParameter+1))).width = width a := by
    have later : (0 : Fin (periodParameter+1)).val < (leftEnd a).val := by change 0 < periodParameter+1-width a; omega
    have unequal : leftEnd a ≠ 0 := fun same => Nat.ne_of_gt later (congrArg Fin.val same)
    simp only [Gap.width,if_neg unequal,TrailColumns.clockwise,if_neg (Nat.not_le_of_gt later)]
    change periodParameter+1+0-(periodParameter+1-width a) = width a
    omega
  have w₁ : (Gap.mk (0 : Fin (periodParameter+1)) (rightEnd b)).width = width b := by
    rw [forwardWidth _ _ (by change 0 < width b; omega)]
    simp [rightEnd]
  have w₂ : (Gap.mk (rightEnd b) (farRight b c)).width = width c := by
    rw [forwardWidth _ _ (by change width b < width b+width c; omega)]
    exact Nat.add_sub_cancel_left ..
  exact ⟨cert _ _ (by simp [closingEdges]),cert _ _ (by simp [closingEdges]),cert _ _ (by simp [closingEdges]),w₀,w₁,w₂⟩

/-- The executable source for the local quotient, computed by cone evaluation. -/
def direct (high : Bool) (a b c : Width) : Bits :=
  let seed := fun x => sample a b c (residue periodParameter x)
  let read (t : Nat) (x : Int) := (fifthCone (planarRule high) seed t x).fifth
  (read 6 (-1),read 6 1,read 7 (-2),read 7 2,read 8 3)

private def formula (a b c : Width) : Bits := arcReads (width a) (width b) (width c)

theorem direct_exact (high : Bool) (a b c : Width) : direct high a b c = formula a b c := by
  obtain ⟨g₁,g₂,g₃,w₁,w₂,w₃⟩ := sample_gaps a b c
  let first : Gap periodParameter := ⟨leftEnd a,0⟩
  let middle : Gap periodParameter := ⟨0,rightEnd b⟩
  let last : Gap periodParameter := ⟨rightEnd b,farRight b c⟩
  have same := arcReads_exact (sample a b c) high 0 first middle last rfl rfl rfl g₁ g₂ g₃
  change first.width = width a at w₁
  change middle.width = width b at w₂
  change last.width = width c at w₃
  rw [w₁,w₂,w₃] at same
  simpa only [direct,fifthCone_exact,FifthRows.column,replay,formula,Int.zero_sub,Int.zero_add] using same.symm

private def limit (w : Nat) : Nat := min widthCount w

def widthCode (w : Nat) : Width := ⟨limit w-1,by
  have bounded := Nat.min_le_left widthCount w
  have positive : 0 < widthCount := by decide
  unfold limit
  omega⟩

private theorem width_code (w : Nat) (positive : 0 < w) : width (widthCode w) = limit w := by
  have cap : 0 < widthCount := by decide
  change min widthCount w-1+1 = min widthCount w
  omega

private theorem label_limit (w : Nat) : label (limit w) = label w := by
  by_cases small : w ≤ widthCount
  · simp [limit,Nat.min_eq_right small]
  · have wide : 12 ≤ w := by change ¬ w ≤ 12 at small; omega
    change label (min 12 w) = label w
    simp [Nat.min_eq_left wide,label,show ¬ w<4 by omega,show ¬ w<6 by omega,
      show ¬ w<7 by omega,show ¬ w<8 by omega,show ¬ w<9 by omega]

private theorem limit_eq (w k : Nat) (small : k < widthCount) : limit w = k ↔ w = k := by
  unfold limit
  omega

private theorem arcReads_limit (a b c : Nat) : arcReads (limit a) (limit b) (limit c) = arcReads a b c := by
  have one := limit_eq b 1 (by decide)
  have six := limit_eq b 6 (by decide)
  have eight := limit_eq c 8 (by decide)
  have bit : (limit c == 8) = (c == 8) := Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using eight)
  simp only [arcReads,label_limit,FifthThirdBatch.readAtGaps,one,six,bit]

/-- The directly sampled table applies to any period and any three certified successive arcs. -/
theorem direct_periodic (row : Row p) (high : Bool) (x : Int) (a b c : Gap p)
    (ab : a.stop = b.start) (bc : b.stop = c.start) (atAnchor : residue p x = b.start)
    (ca : a.Clear row) (cb : b.Clear row) (cc : c.Clear row) :
    direct high (widthCode a.width) (widthCode b.width) (widthCode c.width) =
      replay (planarRule high) (fun z => row (residue p z)) x := by
  rw [direct_exact,formula,width_code _ a.width_bounds.1,width_code _ b.width_bounds.1,width_code _ c.width_bounds.1,arcReads_limit]
  exact arcReads_exact row high x a b c ab bc atAnchor ca cb cc

def ageEight (bits : Bits) : Bool := bits.2.2.2.2

/-- The width-six, width-two continuation separates the histories with prior
widths two and four on an actual planar cell under both rules. -/
theorem eighth_continuation_physical (high : Bool) :
    evolve (planarRule high) 8
      (rowSeed 0 (fun z => sample (widthCode 2) (widthCode 6) (widthCode 2) (residue periodParameter z))) (3,-4) = false ∧
    evolve (planarRule high) 8
      (rowSeed 0 (fun z => sample (widthCode 4) (widthCode 6) (widthCode 2) (residue periodParameter z))) (3,-4) = true := by
  let query : FifthCenterInverse.Request := ⟨0,false,false⟩
  have read (a b c : Width) : ageEight (direct high a b c) =
      evolve (planarRule high) 8 (rowSeed 0 (fun z => sample a b c (residue periodParameter z))) (3,-4) := by
    have exactSite : query.site 0 = (3,-4) := rfl
    rw [← exactSite,← FifthThird.physical query (sample a b c) 0 high]
    simp only [ageEight,direct,fifthCone_exact,FifthRows.column,FifthCenterInverse.Request.readFor,query,Int.zero_add]
  rw [← read,← read,direct_exact,direct_exact]
  decide +kernel

def fullTests (high : Bool) : List WidthPartitions.Atom := LocalWidthQuotient.tests (LocalWidthQuotient.cache (direct high)).read

def eighthTests (high : Bool) : List WidthPartitions.Atom :=
  let responses := LocalWidthQuotient.cache (direct high)
  LocalWidthQuotient.tests fun a b c => ageEight (responses.read a b c)

private theorem direct_table (high : Bool) : (LocalWidthQuotient.cache (direct high)).read = formula := by
  rw [LocalWidthQuotient.cache_exact]
  funext a b c
  exact direct_exact high a b c

private def expected : List WidthPartitions.Atom := [.below 2,.below 4,.below 6,.below 7,.below 8,.below 9]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem formula_tests : LocalWidthQuotient.tests formula = expected := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem eighth_formula_tests : LocalWidthQuotient.tests (fun a b c => ageEight (formula a b c)) = expected := by
  decide +kernel

theorem full_tests (high : Bool) : fullTests high = [.below 2,.below 4,.below 6,.below 7,.below 8,.below 9] := by
  rw [fullTests,direct_table,formula_tests]
  rfl

theorem eighth_tests (high : Bool) : eighthTests high = [.below 2,.below 4,.below 6,.below 7,.below 8,.below 9] := by
  unfold eighthTests
  dsimp only
  rw [direct_table,eighth_formula_tests]
  rfl

def fullRepresentatives (high : Bool) : List Width := LocalWidthQuotient.representatives (LocalWidthQuotient.cache (direct high)).read

def eighthRepresentative (high : Bool) (w : Width) : Width :=
  let responses := LocalWidthQuotient.cache (direct high)
  LocalWidthQuotient.representative (fun a b c => ageEight (responses.read a b c)) w

def eighthRepresentatives (high : Bool) : List Width :=
  let responses := LocalWidthQuotient.cache (direct high)
  LocalWidthQuotient.representatives fun a b c => ageEight (responses.read a b c)

def packFull (high : Bool) : LocalWidthQuotient.Packed (widthCount-1) Bits :=
  LocalWidthQuotient.pack (direct high)

def packEighth (high : Bool) : LocalWidthQuotient.Packed (widthCount-1) Bool :=
  LocalWidthQuotient.pack fun a b c => ageEight (direct high a b c)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
theorem full_representatives (high : Bool) : (fullRepresentatives high).map width = [1,2,4,6,7,8,9] := by
  rw [fullRepresentatives,direct_table]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
theorem eighth_representatives (high : Bool) : (eighthRepresentatives high).map width = [1,2,4,6,8] := by
  unfold eighthRepresentatives
  dsimp only
  rw [direct_table]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
theorem eighth_class_map (high : Bool) :
    (List.finRange widthCount).map (fun w => width (eighthRepresentative high w)) = [1,2,2,4,4,6,2,8,2,2,2,2] := by
  unfold eighthRepresentative
  dsimp only
  rw [direct_table]
  decide +kernel

private def solverRepresentative (code : Fin 5) : Nat :=
  ([2,4,6,8,1] : List Nat)[code.val]'code.isLt

private theorem solverRepresentative_inj : ∀ a b, solverRepresentative a = solverRepresentative b ↔ a = b := by
  decide +kernel

private theorem solver_finite_classes (high : Bool) (w : Width) :
    solverRepresentative (FifthThirdBatch.compactArc (FifthThirdBatch.arcLabel (width w))) =
      width (eighthRepresentative high w) := by
  have table : (List.finRange widthCount).map
      (fun w => solverRepresentative (FifthThirdBatch.compactArc (FifthThirdBatch.arcLabel (width w)))) =
      [1,2,2,4,4,6,2,8,2,2,2,2] := by decide +kernel
  have member : w ∈ List.finRange widthCount :=
    List.mem_iff_getElem.mpr ⟨w.val,by simp,by simp⟩
  exact List.map_inj_left.mp (table.trans (eighth_class_map high).symm) w member

private theorem arc_limit (w : Nat) :
    FifthThirdBatch.arcLabel (limit w) = FifthThirdBatch.arcLabel w := by
  simp only [FifthThirdBatch.arcLabel,limit_eq w 1 (by decide),label_limit]

/-- The executable interval index uses precisely the age-eight classes recovered from the cones,
even for unbounded positive widths. -/
theorem solver_classes (p : Nat) (high : Bool) (a b : Nat) (posA : 0 < a) (posB : 0 < b) :
    (FifthThirdBatch.compactLayout p).label a = (FifthThirdBatch.compactLayout p).label b ↔
      eighthRepresentative high (widthCode a) = eighthRepresentative high (widthCode b) := by
  have identify (w : Nat) (positive : 0 < w) :
      solverRepresentative ((FifthThirdBatch.compactLayout p).label w) =
        width (eighthRepresentative high (widthCode w)) := by
    rw [FifthThirdBatch.compactLayout_label p w positive,← arc_limit w,← width_code w positive]
    exact solver_finite_classes high _
  rw [← solverRepresentative_inj,identify a posA,identify b posB]
  exact ⟨fun eq => Fin.ext (Nat.add_right_cancel eq),congrArg width⟩

theorem pack_full_size (high : Bool) : (packFull high).size = 7 := by
  rw [packFull,LocalWidthQuotient.pack_size]
  simpa [fullRepresentatives,LocalWidthQuotient.cache_exact] using congrArg List.length (full_representatives high)

theorem pack_eighth_size (high : Bool) : (packEighth high).size = 5 := by
  have count := congrArg List.length (eighth_representatives high)
  exact (LocalWidthQuotient.pack_size _).trans (by simpa [eighthRepresentatives,LocalWidthQuotient.cache_exact] using count)

theorem eighth_code_exact (high : Bool) (a b : Width) :
    eighthRepresentative high a = eighthRepresentative high b ↔
      LocalWidthQuotient.Equivalent (fun x y z => ageEight (direct high x y z)) a b := by
  simp only [eighthRepresentative,LocalWidthQuotient.cache_exact,LocalWidthQuotient.representative_exact]

theorem eighth_code_sound (high : Bool) (a b c : Width) :
    ageEight (direct high (eighthRepresentative high a) (eighthRepresentative high b) (eighthRepresentative high c)) =
      ageEight (direct high a b c) := by
  let read : Width → Width → Width → Bool := fun x y z => ageEight (direct high x y z)
  have agrees := LocalWidthQuotient.read_congr (LocalWidthQuotient.representative_sound read a)
    (LocalWidthQuotient.representative_sound read b) (LocalWidthQuotient.representative_sound read c)
  simpa only [eighthRepresentative,LocalWidthQuotient.cache_exact,read] using agrees.symm

theorem eighth_merge_example (high : Bool) : eighthRepresentative high (widthCode 7) = eighthRepresentative high (widthCode 9) := by
  unfold eighthRepresentative
  dsimp only
  rw [direct_table]
  decide +kernel

theorem same_width_directory (high : Bool) : WidthPartitions.generate (fullTests high) = FifthThirdBatch.widthDirectory := by
  rw [full_tests]
  rfl

theorem eighth_intervals (high : Bool) : (WidthPartitions.generate (eighthTests high)).size = 7 := by
  rw [eighth_tests]
  decide +kernel

/-- Use the noncontiguous width representatives to answer a physical read. -/
theorem eighth_periodic (row : Row p) (high : Bool) (x : Int) (a b c : Gap p)
    (ab : a.stop = b.start) (bc : b.stop = c.start) (atAnchor : residue p x = b.start)
    (ca : a.Clear row) (cb : b.Clear row) (cc : c.Clear row) :
    ageEight (direct high (eighthRepresentative high (widthCode a.width))
      (eighthRepresentative high (widthCode b.width)) (eighthRepresentative high (widthCode c.width))) =
      (fifthReplay (planarRule high) (fun z => row (residue p z)) 8).2 (x+3) := by
  rw [eighth_code_sound,direct_periodic row high x a b c ab bc atAnchor ca cb cc]
  rfl

theorem packed_periodic (row : Row p) (high : Bool) (x : Int) (a b c : Gap p)
    (ab : a.stop = b.start) (bc : b.stop = c.start) (atAnchor : residue p x = b.start)
    (ca : a.Clear row) (cb : b.Clear row) (cc : c.Clear row) :
    (packFull high).read (widthCode a.width) (widthCode b.width) (widthCode c.width) =
      replay (planarRule high) (fun z => row (residue p z)) x := by
  rw [packFull,LocalWidthQuotient.pack_exact]
  exact direct_periodic row high x a b c ab bc atAnchor ca cb cc

theorem packed_eighth_periodic (row : Row p) (high : Bool) (x : Int) (a b c : Gap p)
    (ab : a.stop = b.start) (bc : b.stop = c.start) (atAnchor : residue p x = b.start)
    (ca : a.Clear row) (cb : b.Clear row) (cc : c.Clear row) :
    (packEighth high).read (widthCode a.width) (widthCode b.width) (widthCode c.width) =
      (fifthReplay (planarRule high) (fun z => row (residue p z)) 8).2 (x+3) := by
  rw [packEighth,LocalWidthQuotient.pack_exact]
  change ageEight (direct high (widthCode a.width) (widthCode b.width) (widthCode c.width)) = _
  rw [direct_periodic row high x a b c ab bc atAnchor ca cb cc]
  rfl

end CVLab.PeriodicColumns.FifthLocalQuotient

import CVLab.Certificates.FrontShortTailPhase0
import CVLab.Certificates.FrontShortTailPhase1
import CVLab.Certificates.FrontShortTailPhase2
import CVLab.Certificates.FrontShortTailPhase3
import CVLab.NamedTreeCounts

namespace CVLab.FrontSixth.History.ShortTailCount

open FrontFifth.History (ShortCode phaseOf OrdinalCode)
open FrontFifth.History.InteriorMixed (Prepared Shape)
open FrontFifth.History.ShortTail (Profile phasePrepared phaseResponses)

private theorem checkedRow_exact (high : Bool) (phase : Fin 4) (w : Fin 21) :
    checkedRow high phase w = replayWidth high phase w := by
  rcases phase_cases phase with rfl | rfl | rfl | rfl
  · exact phase0_rows high w
  · exact phase1_rows high w
  · exact phase2_rows high w
  · exact phase3_rows high w

private theorem checkedStamps_exact (high : Bool) (phase : Fin 4) :
    stamps high phase = stampCertificate high phase := by
  rcases phase_cases phase with rfl | rfl | rfl | rfl
  · cases high
    · exact phase0_stamps_false
    · exact phase0_stamps_true
  · cases high
    · exact phase1_stamps_false
    · exact phase1_stamps_true
  · cases high
    · exact phase2_stamps_false
    · exact phase2_stamps_true
  · cases high
    · exact phase3_stamps_false
    · exact phase3_stamps_true

private theorem checkedShapes (high : Bool) (phase : Fin 4) :
    (movingShapes (packedIndex high phase)).length = shapeCount high phase ∧
      (movingShapes (packedIndex high phase)).Nodup := by
  have verified := checkedStamps_exact high phase
  change (movingShapes (fingerprint ∘ packedIndex high phase)).map stamp = _ at verified
  rw [movingShapes_map fingerprint fingerprint_inj,List.map_map] at verified
  have props := stampCertificate_checked high phase
  rw [← verified,List.length_map] at props
  exact ⟨props.1,List.Pairwise.of_map (stamp ∘ Shape.map fingerprint)
    (fun _ _ ne eq => ne (congrArg (stamp ∘ Shape.map fingerprint) eq)) props.2⟩

private theorem prepare_packed (compiled : Compiled high phase) (shape : Profile) :
    (phasePrepared compiled.index shape).map compiled.entry =
      phasePrepared (packedIndex high phase) shape := by
  have eq : (phaseResponses compiled.index shape).map compiled.entry =
      phaseResponses (packedIndex high phase) shape := by
    apply Vector.ext
    intro j within
    simp only [phaseResponses,Vector.getElem_map,Vector.getElem_ofFn,packedIndex,compiled.entry_index,
      packedKey_exact high phase (checkedRow high phase) (checkedRow_exact high phase)]
  unfold phasePrepared
  rw [← eq,FrontFifth.History.InteriorMixed.prepareResponses_map compiled.entry
    (fun _ _ => compiled.entry_injective)]

private theorem movingProfiles_packed (compiled : Compiled high phase) :
    movingProfiles (packedIndex high phase) = movingProfiles compiled.index := by
  unfold movingProfiles
  apply List.filter_congr
  intro shape _
  rw [← prepare_packed compiled shape,Prepared.map_last]

private theorem movingShapes_packed (compiled : Compiled high phase) :
    movingShapes (packedIndex high phase) = (movingShapes compiled.index).map (Shape.map compiled.entry) := by
  unfold movingShapes
  rw [movingProfiles_packed compiled,List.map_map]
  apply List.map_congr_left
  intro shape _
  rw [← prepare_packed compiled shape,Prepared.map_shape]
  rfl

theorem movingProfiles_length (compiled : Compiled high phase) :
    (movingProfiles compiled.index).length = shapeCount high phase := by
  rw [← movingProfiles_packed compiled]
  exact (List.length_map (fun shape => (phasePrepared (packedIndex high phase) shape).shape)).symm.trans
    (checkedShapes high phase).1

theorem movingShapes_distinct (compiled : Compiled high phase) :
    (movingShapes compiled.index).Nodup := by
  have disjoint := (checkedShapes high phase).2
  rw [movingShapes_packed compiled] at disjoint
  exact List.Pairwise.of_map (Shape.map compiled.entry)
    (fun _ _ ne eq => ne (congrArg (Shape.map compiled.entry) eq)) disjoint

open FrontFifth.History
open FrontFifth.History.ShortTail (moving_key_iff)
open NamedTreeCounts (rankPair unrankPair rankPair_unrankPair unrankPair_rankPair)

/-- Embed a phase template into the short branch at the requested age. -/
private def template (compiled : Compiled high (phaseOf t)) (shape : Profile) :
    Prepared (CompactCode high t) :=
  (phasePrepared compiled.index shape).map Sum.inr

private theorem template_moving (compiled : Compiled high (phaseOf t)) (shape : Profile) :
    (template (t := t) compiled shape).lastInWindow.isSome =
      (phasePrepared compiled.index shape).lastInWindow.isSome := by
  simp only [template,Prepared.map_last]

private def leadingAt (late : 60 ≤ t) (i : Fin (2*t-29)) : InteriorMixed.Leading t :=
  ⟨7+i.val,by have := i.isLt; omega,by have := i.isLt; omega⟩

private def profileAt (compiled : Compiled high phase) (i : Fin (shapeCount high phase)) : Profile :=
  (movingProfiles compiled.index)[i.val]'(by rw [movingProfiles_length compiled]; exact i.isLt)

private theorem profileAt_moving (compiled : Compiled high phase) (i : Fin (shapeCount high phase)) :
    (phasePrepared compiled.index (profileAt compiled i)).lastInWindow.isSome = true :=
  (List.mem_filter.mp (List.getElem_mem (l := movingProfiles compiled.index) (n := i.val) (by
    rw [movingProfiles_length compiled]
    exact i.isLt))).2

private theorem profileAt_distinct (compiled : Compiled high phase)
    {a b : Fin (shapeCount high phase)}
    (same : (phasePrepared compiled.index (profileAt compiled a)).shape =
      (phasePrepared compiled.index (profileAt compiled b)).shape) : a = b := by
  have sized : (movingShapes compiled.index).length = shapeCount high phase := by
    simp only [movingShapes,List.length_map,movingProfiles_length compiled]
  have aFit : a.val < (movingShapes compiled.index).length := by rw [sized]; exact a.isLt
  have bFit : b.val < (movingShapes compiled.index).length := by rw [sized]; exact b.isLt
  have equal : (movingShapes compiled.index)[a.val] = (movingShapes compiled.index)[b.val] := by
    simp only [movingShapes,List.getElem_map]
    exact same
  apply Fin.ext
  have disjoint := List.pairwise_iff_getElem.mp (movingShapes_distinct compiled)
  by_cases lt : a.val < b.val
  · exact (disjoint _ _ aFit bFit lt equal).elim
  · by_cases gt : b.val < a.val
    · exact (disjoint _ _ bFit aFit gt equal.symm).elim
    · omega

/-- The catalog profile and the leading length index long-lived nonconstant keys. -/
def movingKey (program : BlockProgram high t) (late : 60 ≤ t)
    (i : Fin (shapeCount high (phaseOf t)*(2*t-29))) : InteriorMixed.Key (CompactCode high t) :=
  let (p,leading) := unrankPair i
  (template (t := t) program.catalog (profileAt program.catalog p)).atLeading (leadingAt late leading)

/-- Recover a physical prefix and short tail directly from an interior rank. -/
def movingInput (program : BlockProgram high t) (late : 60 ≤ t)
    (i : Fin (shapeCount high (phaseOf t)*(2*t-29))) :
    InteriorMixed.Leading t × List FrontStream.Block :=
  let (p,leading) := unrankPair i
  (leadingAt late leading,FrontFifth.History.Segment.bitBlocks (profileAt program.catalog p).bits)

theorem movingInput_key (program : BlockProgram high t) (late : 60 ≤ t)
    (i : Fin (shapeCount high (phaseOf t)*(2*t-29))) :
    InteriorMixed.compile (program.ordinal late) (movingInput program late i).1 (movingInput program late i).2 =
      movingKey program late i := by
  unfold movingInput movingKey
  generalize unrankPair i = pair
  obtain ⟨p,lead⟩ := pair
  dsimp only
  let shape := profileAt program.catalog p
  have short : shape.bits.length ≤ 6 := by rw [shape.bits_length]; exact Nat.le_of_lt_succ shape.1.isLt
  unfold InteriorMixed.compile
  rw [six_prepare program late shape.bits short,shape.realized]
  rfl

theorem movingKey_injective (program : BlockProgram high t) (late : 60 ≤ t)
    {a b : Fin (shapeCount high (phaseOf t)*(2*t-29))}
    (same : movingKey program late a = movingKey program late b) : a = b := by
  have shapes := congrArg (fun key : InteriorMixed.Key (CompactCode high t) => key.shape) same
  change Shape.map Sum.inr (phasePrepared program.catalog.index (profileAt program.catalog (unrankPair a).1)).shape =
    Shape.map Sum.inr (phasePrepared program.catalog.index (profileAt program.catalog (unrankPair b).1)).shape at shapes
  have familyEq := profileAt_distinct program.catalog
    (Shape.map_injective Sum.inr (fun _ _ => Sum.inr.inj) shapes)
  change (template (t := t) program.catalog (profileAt program.catalog (unrankPair a).1)).atLeading
      (leadingAt late (unrankPair a).2) =
    (template (t := t) program.catalog (profileAt program.catalog (unrankPair b).1)).atLeading
      (leadingAt late (unrankPair b).2) at same
  rw [← familyEq] at same
  have initialized := profileAt_moving program.catalog (unrankPair a).1
  have sameLead := Prepared.atLeading_injective _ (by rw [template_moving]; exact initialized) same
  have values := congrArg Subtype.val sameLead
  change 7+(unrankPair a).2.val = 7+(unrankPair b).2.val at values
  have pairEq : unrankPair a = unrankPair b := Prod.ext familyEq (Fin.ext (by omega))
  exact (rankPair_unrankPair a).symm.trans
    ((congrArg (fun p => rankPair p.1 p.2) pairEq).trans (rankPair_unrankPair b))

/-- The finite labels describe exactly the nonconstant interior actions at
    every valid age. Equal actions have equal canonical keys. -/
theorem movingKey_iff (program : BlockProgram high t) (late : 60 ≤ t)
    (key : InteriorMixed.Key (CompactCode high t)) :
    (∃ i, movingKey program late i = key) ↔
      key.lastChange.isSome = true ∧
      ∃ (leading : InteriorMixed.Leading t) (tail : List FrontStream.Block),
        InteriorMixed.compile (program.ordinal late) leading tail = key := by
  have verified := six_prepare program late
  constructor
  · rintro ⟨i,rfl⟩
    let shape := profileAt program.catalog (unrankPair i).1
    let leading := leadingAt late (unrankPair i).2
    have present : (movingKey program late i).lastChange.isSome = true := by
      change ((template (t := t) program.catalog shape).atLeading leading).lastChange.isSome = true
      rw [Prepared.atLeading_moving,template_moving]
      exact profileAt_moving program.catalog _
    refine ⟨present,?_⟩
    apply (moving_key_iff (program.ordinal late) (template program.catalog) verified _ present).mpr
    exact ⟨leading,shape,rfl⟩
  · rintro ⟨present,realized⟩
    obtain ⟨leading,shape,exactKey⟩ :=
      (moving_key_iff (program.ordinal late) (template program.catalog) verified key present).mp realized
    have appears : (phasePrepared program.catalog.index shape).lastInWindow.isSome = true := by
      have isSome := congrArg (fun k : InteriorMixed.Key (CompactCode high t) => k.lastChange.isSome) exactKey
      change ((template (t := t) program.catalog shape).atLeading leading).lastChange.isSome = key.lastChange.isSome at isSome
      rw [Prepared.atLeading_moving,template_moving,present] at isSome
      exact isSome
    have index : shape ∈ movingProfiles program.catalog.index :=
      List.mem_filter.mpr ⟨FrontFifth.History.ShortTail.profiles_complete shape,appears⟩
    obtain ⟨i,fit,selected⟩ := List.mem_iff_getElem.mp index
    let first : Fin (shapeCount high (phaseOf t)) := ⟨i,by simpa only [movingProfiles_length] using fit⟩
    have bounds := leading.property
    let second : Fin (2*t-29) := ⟨leading.val-7,by omega⟩
    refine ⟨rankPair first second,?_⟩
    unfold movingKey
    rw [unrankPair_rankPair]
    change (template (t := t) program.catalog (profileAt program.catalog first)).atLeading (leadingAt late second) = _
    have chosen : profileAt program.catalog first = shape := selected
    have placed : leadingAt late second = leading := Subtype.ext (by dsimp [leadingAt,second]; omega)
    rw [chosen,placed,exactKey]

/-- Distinct ranks denote actions distinguishable by at least one legal history. -/
theorem movingKey_extensional (program : BlockProgram high t) (late : 60 ≤ t)
    {a b : Fin (shapeCount high (phaseOf t)*(2*t-29))}
    (same : ∀ code, (movingKey program late a).run code = (movingKey program late b).run code) : a = b := by
  obtain ⟨_,left,tailA,eqA⟩ := (movingKey_iff program late _).mp ⟨a,rfl⟩
  obtain ⟨_,right,tailB,eqB⟩ := (movingKey_iff program late _).mp ⟨b,rfl⟩
  apply movingKey_injective program late
  rw [← eqA,← eqB]
  apply (InteriorMixed.compile_eq_iff (program.ordinal late) left right tailA tailB).mpr
  intro code
  rw [← InteriorMixed.compile_exact (program.ordinal late) left tailA code,
    ← InteriorMixed.compile_exact (program.ordinal late) right tailB code,eqA,eqB]
  exact same code

private def tryProfile? (program : BlockProgram high t) (late : 60 ≤ t)
    (target : OrdinalAction.Key (shortCount high (phaseOf t)) t)
    (lookup : Fin (shapeCount high (phaseOf t)) → Profile) (p : Fin (shapeCount high (phaseOf t))) :
    Option (Fin (shapeCount high (phaseOf t)*(2*t-29))) :=
  target.long.sparseLast.bind fun position =>
    let prepared := template (t := t) program.catalog (lookup p)
    (prepared.leadingAt (show 28 ≤ t by omega) position).bind fun leading =>
      if (prepared.atLeading leading).matchesOrdinal target then
        some (rankPair p ⟨leading.val-7,by have := leading.property; omega⟩)
      else none

private theorem tryProfile?_sound (program : BlockProgram high t) (late : 60 ≤ t)
    (target : OrdinalAction.Key (shortCount high (phaseOf t)) t)
    (p : Fin (shapeCount high (phaseOf t))) (i : Fin (shapeCount high (phaseOf t)*(2*t-29)))
    (hit : tryProfile? program late target (profileAt program.catalog) p = some i) :
    (movingKey program late i).matchesOrdinal target = true := by
  simp only [tryProfile?,Option.bind_eq_some] at hit
  obtain ⟨_,_,n,_,result⟩ := hit
  split at result
  · rename_i matched
    cases Option.some.inj result
    unfold movingKey
    rw [unrankPair_rankPair]
    have bounds := n.property
    have restored : leadingAt late ⟨n.val-7,by omega⟩ = n :=
      Subtype.ext (by dsimp only [leadingAt]; omega)
    dsimp only
    rw [restored]
    exact matched
  · exact Option.noConfusion result

private theorem tryProfile?_complete (program : BlockProgram high t) (late : 60 ≤ t)
    (target : OrdinalAction.Key (shortCount high (phaseOf t)) t)
    (i : Fin (shapeCount high (phaseOf t)*(2*t-29)))
    (eq : OrdinalAction.compile (program.ordinal late)
      (.mixed (movingInput program late i).1.val (movingInput program late i).2) = target) :
    tryProfile? program late target (profileAt program.catalog) (unrankPair i).1 = some i := by
  have anchor := InteriorMixed.compile_sparseLast (program.ordinal late)
    (movingInput program late i).1 (movingInput program late i).2
  rw [movingInput_key,eq] at anchor
  have present := ((movingKey_iff program late _).mp ⟨i,rfl⟩).1
  obtain ⟨position,placed⟩ := Option.isSome_iff_exists.mp present
  let prepared := template (t := t) program.catalog (profileAt program.catalog (unrankPair i).1)
  let n := leadingAt late (unrankPair i).2
  have feasible := (prepared.leadingAt_iff (show 28 ≤ t by omega) position n).mpr placed
  have matched := (InteriorMixed.compile_matchesOrdinal_iff (program.ordinal late) _ _ target).mpr eq
  rw [movingInput_key] at matched
  change (prepared.atLeading n).matchesOrdinal target = true at matched
  unfold tryProfile?
  rw [anchor,placed,Option.some_bind]
  dsimp only
  rw [feasible,Option.some_bind,if_pos matched]
  have lead : (⟨n.val-7,by have := n.property; omega⟩ : Fin (2*t-29)) = (unrankPair i).2 :=
    Fin.ext (by dsimp only [n,leadingAt]; omega)
  rw [lead,rankPair_unrankPair]

/-- Recover the interior rank by testing at most one placement per moving
    template. All tests share one catalog of moving profiles. -/
def findMoving? (program : BlockProgram high t) (late : 60 ≤ t)
    (target : OrdinalAction.Key (shortCount high (phaseOf t)) t) :
    Option (Fin (shapeCount high (phaseOf t)*(2*t-29))) :=
  let profiles := movingProfiles program.catalog.index
  let lookup := fun p : Fin (shapeCount high (phaseOf t)) =>
    profiles[p.val]'(by rw [show profiles.length = _ from movingProfiles_length program.catalog]; exact p.isLt)
  (List.finRange _).findSome? (tryProfile? program late target lookup)

theorem findMoving?_iff (program : BlockProgram high t) (late : 60 ≤ t)
    (target : OrdinalAction.Key (shortCount high (phaseOf t)) t)
    (i : Fin (shapeCount high (phaseOf t)*(2*t-29))) :
    findMoving? program late target = some i ↔ OrdinalAction.compile (program.ordinal late)
      (.mixed (movingInput program late i).1.val (movingInput program late i).2) = target := by
  let test := tryProfile? program late target (profileAt program.catalog)
  have sound (j : Fin (shapeCount high (phaseOf t)*(2*t-29)))
      (found : (List.finRange _).findSome? test = some j) :
      OrdinalAction.compile (program.ordinal late)
        (.mixed (movingInput program late j).1.val (movingInput program late j).2) = target := by
    obtain ⟨p,_,hit⟩ := List.exists_of_findSome?_eq_some found
    rw [← InteriorMixed.compile_matchesOrdinal_iff,movingInput_key]
    exact tryProfile?_sound program late target p j hit
  refine ⟨sound i,fun matched => ?_⟩
  change (List.finRange _).findSome? test = some i
  cases found : (List.finRange _).findSome? test with
  | none =>
    have miss := List.findSome?_eq_none_iff.mp found (unrankPair i).1 (mem_finRange _)
    exact False.elim (Option.noConfusion (miss.symm.trans (tryProfile?_complete program late target i matched)))
  | some j =>
    have eq := (sound j found).trans matched.symm
    apply congrArg some
    apply movingKey_extensional program late
    intro code
    rw [← movingInput_key,← movingInput_key,InteriorMixed.compile_exact,InteriorMixed.compile_exact,
      ← OrdinalAction.compile_exact,← OrdinalAction.compile_exact,eq]

end CVLab.FrontSixth.History.ShortTailCount

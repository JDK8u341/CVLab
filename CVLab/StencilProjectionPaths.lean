import CVLab.StencilOverlapProfile

namespace CVLab.StencilCompletion

private theorem packed_fragment (high : Bool) (word : List Row3)
    (input : BitVec (5*(word.length+2))) (accepts : packedSuccess high word input = true) :
    ∃ (entry exit : RowSeam) (fr : RowFragment high entry exit word),
      unpackRows (word.length+2) input = entry.1::entry.2::fr.fill := by
  unfold packedSuccess at accepts
  match ha : unpackRows (word.length+2) input with
  | [] => simp [ha] at accepts
  | [_] => simp [ha] at accepts
  | a::b::fill =>
    rw [ha] at accepts
    have actual : (playRows high (a,b) fill).1 = word := beq_iff_eq.mp accepts
    exact ⟨(a,b),(playRows high (a,b) fill).2,⟨fill,Prod.ext actual rfl⟩,rfl⟩

/-- Forward and backward seam reachability characterize exactly the triples
    occurring in some accepted input, at any specified cut. -/
theorem extendable_at_cut (high : Bool) (tables : Row3 → EdgeTable) (valid : ValidEdgeTables high tables)
    (before after : List Row3) (want : Row3) (triple : BitVec 15) :
    Extendable (fun input => packedSuccess high (before++want::after) input = true)
      (readLocalTriple (n := (before++want::after).length+2) before.length) triple ↔
    allowedProjection (tables want) (scanForward tables fullSeamSet before)
      (scanBackward tables fullSeamSet after) triple = true := by
  constructor
  · rintro ⟨input,accepts,position⟩
    obtain ⟨entry,exit,fr,unpacked⟩ := packed_fragment high _ input accepts
    obtain ⟨seam,left,right,split⟩ := fr.cut
    obtain ⟨c,tail,observed,first⟩ := right.uncons
    have atCut := localTriple_after high entry left.fill tail.fill c
    rw [left.checked,left.fill_length] at atCut
    unfold readLocalTriple at position
    rw [unpacked,split,first,atCut] at position
    rw [← position,allowedProjection_pack]
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact (scanForward_path high tables valid fullSeamSet before seam).mpr
        ⟨entry,fullSeamSet_has _,⟨left⟩⟩
    · rw [valid want,beq_iff_eq]
      exact observed
    · exact (scanBackward_path high tables valid fullSeamSet after (seam.2,c)).mpr
        ⟨exit,fullSeamSet_has _,⟨tail⟩⟩
  · obtain ⟨a,b,c,rfl⟩ := triple_surj triple
    rw [allowedProjection_pack,Bool.and_eq_true,Bool.and_eq_true]
    rintro ⟨⟨reached,edge⟩,continued⟩
    obtain ⟨entry,_,⟨left⟩⟩ := (scanForward_path high tables valid fullSeamSet before (a,b)).mp reached
    obtain ⟨exit,_,⟨right⟩⟩ := (scanBackward_path high tables valid fullSeamSet after (b,c)).mp continued
    rw [valid want,beq_iff_eq] at edge
    let one : RowFragment high (a,b) (b,c) [want] := ⟨[c],by simp only [playRows,edge]⟩
    let fragment : RowFragment high entry exit (before++want::after) := left.attach (one.attach right)
    let rows := entry.1 :: entry.2 :: fragment.fill
    have len : rows.length = (before++want::after).length+2 := by
      simp only [rows,List.length_cons,fragment.fill_length,Nat.add_assoc]
    let input := (packRowList rows).cast (congrArg (5 * ·) len)
    have unpacked := unpackRows_surj rows _ len
    refine ⟨input,?_,?_⟩
    · unfold packedSuccess
      change (match unpackRows _ input with
        | a::b::fill => (playRows high (a,b) fill).1 == before++want::after
        | _ => false) = true
      rw [show unpackRows _ input = rows from unpacked]
      change ((playRows high entry fragment.fill).1 == before++want::after) = true
      simp only [fragment.checked,beq_self_eq_true]
    · change localTriple (unpackRows _ input) before.length = packTriple a b c
      rw [show unpackRows _ input = rows from unpacked]
      change localTriple (entry.1::entry.2::(left.fill++c::right.fill)) before.length = _
      rw [← left.fill_length,localTriple_after high entry left.fill right.fill c,left.checked]

theorem zero_of_rigid_projection (high : Bool) (tables : Row3 → EdgeTable) (valid : ValidEdgeTables high tables)
    (word before after : List Row3) (want : Row3) (cut : word = before++want::after)
    (delta : BitVec (5*(word.length+2)))
    (invariant : ∀ input, packedSuccess high word (input ^^^ delta) = packedSuccess high word input)
    (checked : rigidProjection (tables want) (scanForward tables fullSeamSet before)
      (scanBackward tables fullSeamSet after)) :
    readLocalTriple (n := word.length+2) before.length delta = 0 := by
  subst word
  apply checked
  have restricted := (packedPeriod_iff high _ delta).mp invariant
  let i : Fin (before++want::after).length := ⟨before.length,by simp only [List.length_append,List.length_cons]; omega⟩
  intro triple present
  let projection := extendable_at_cut high tables valid before after want
  exact (projection _).mp (restricted i triple ((projection triple).mpr present))

private theorem unpackRows_zero (n : Nat) :
    unpackRows n (0#(5*n)) = List.replicate n (0 : Row5) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unpackRows]
    simp only [BitVec.extractLsb'_zero,ih,List.replicate_succ]
    rfl

/-- If every three-row restriction is zero and the output word is nonempty,
    all rows of the input are zero. -/
theorem zero_of_all_triples (length : Nat) (nonempty : 0 < length) (delta : BitVec (5*(length+2)))
    (cleared : ∀ i : Fin length, readLocalTriple (n := length+2) i.val delta = 0) :
    delta = 0 := by
  change delta = (0#(5*(length+2)))
  apply unpackRows_injective
  rw [unpackRows_zero]
  let rows := unpackRows (length+2) delta
  have len : rows.length = length+2 := unpackRows_length _ _
  change rows = List.replicate (length+2) (0 : Row5)
  apply List.ext_getElem (by simp [len])
  intro j inside _
  let i := min j (length-1)
  have rangeI : i < length := by dsimp [i]; have := Nat.min_le_right j (length-1); omega
  have rangeJ : j < length+2 := len ▸ inside
  have pick : j = i ∨ j = i+1 ∨ j = i+2 := by
    dsimp only [i]
    by_cases early : j ≤ length-1
    · simp [Nat.min_eq_left early]
    · rw [Nat.min_eq_right (by omega : length-1 ≤ j)]
      omega
  have same := cleared ⟨i,rangeI⟩
  have zero : (0 : BitVec 15) = packTriple 0 0 0 := by decide +kernel
  rw [zero] at same
  change packTriple (rows[i]?.getD 0) (rows[i+1]?.getD 0) (rows[i+2]?.getD 0) = _ at same
  have equal := congrArg (unpackRows 3) same
  rw [unpackRows_triple,unpackRows_triple] at equal
  obtain ⟨early,equal⟩ := List.cons.inj equal
  obtain ⟨middle,equal⟩ := List.cons.inj equal
  obtain ⟨late,_⟩ := List.cons.inj equal
  have value : rows[j]?.getD 0 = 0 := by
    rcases pick with near | near | near <;> rw [near]
    · exact early
    · exact middle
    · exact late
  simpa only [List.getElem_replicate,List.getElem?_eq_getElem inside,Option.getD_some] using value

end CVLab.StencilCompletion

import CVLab.FrontBoundaryPhase

namespace CVLab.FrontSixth.History.ActionRank

open FrontFifth.History (phaseOf SegmentForm advancePast)
open FrontFifth.History.OrdinalAction (compile compile_exact uniform uniform_run Certified)
open FrontFifth.History.BoundaryActions (novel)

abbrev Input := List FrontStream.Block

/-- Only canonical keys of physically realizable words can be ranked. -/
def Generated (program : BlockProgram high t) (late : 60 ≤ t) (key : Key high t) : Prop :=
  ∃ i, keyAt program late i = key

private def firstValue (late : 60 ≤ t) (key : Key high t) : CompactCode high t :=
  key.run (.inl ⟨0,by omega⟩)

private def liveCandidate (program : BlockProgram high t) (late : 60 ≤ t)
    (key : Key high t) : Fin (2*t) :=
  ⟨min (program.liveLength late key.run) (2*t-1),by omega⟩

private theorem liveCandidate_exact (program : BlockProgram high t) (late : 60 ≤ t)
    (i : Fin (2*t)) : liveCandidate program late (keyAt program late (liveRank program late i)) = i := by
  have run : (keyAt program late (liveRank program late i)).run =
      fun code => program.appendBlock late code true i.val := by
    funext code
    rw [keyAt_live,compile_exact]
    rfl
  apply Fin.ext
  simp only [liveCandidate,run,program.liveLength_exact late i]
  have := i.isLt
  omega

variable {program : BlockProgram high t} {late : 60 ≤ t}

private theorem remaining (dir : Directory program late) (key : Key high t)
    (valid : Generated program late key)
    (varies : uniform _ (firstValue late key) ≠ key)
    (mixed : compile (program.ordinal late) (.live (liveCandidate program late key).val) ≠ key)
    (outside : ShortTailCount.findMoving? program late key = none) :
    key ∈ dir.entries.toList := by
  rw [dir.contents]
  obtain ⟨i,rfl⟩ := valid
  induction i using rank_cases program late with
  | fixed value =>
    exfalso
    apply varies
    rw [keyAt_constant,firstValue,uniform_run]
  | live i =>
    exfalso
    apply mixed
    rw [liveCandidate_exact,keyAt_live]
  | inside i =>
    have found := (keyAt_interior_iff program late _ i).mp rfl
    rw [outside] at found
    contradiction
  | edge i =>
    rw [keyAt_boundary]
    exact List.getElem_mem i.isLt

private def Directory.boundaryIndex (dir : Directory program late) (key : Key high t)
    (found : key ∈ dir.entries.toList) :
    {i : Fin (count program late) // keyAt program late i = key} := by
  let keys := dir.entries.toList
  have ok : keys.idxOf key < keys.length := List.idxOf_lt_length found
  let j : Fin (boundarySize program late) := ⟨keys.idxOf key,by
    simpa only [keys,Vector.length_toList] using ok⟩
  refine ⟨boundaryRank program late j,?_⟩
  rw [keyAt_boundary]
  have matched : keys[j.val]'ok = key := FiniteContextQuotient.getElem_idxOf keys key found
  simpa only [keys,dir.contents] using matched

/-- Invert the four disjoint families without searching the growing
    range of shifts or interior placements. -/
def Directory.rank (dir : Directory program late) (key : Key high t)
    (valid : Generated program late key) :
    {i : Fin (count program late) // keyAt program late i = key} := by
  let value := firstValue late key
  if fixed : uniform _ value = key then
    exact ⟨constantRank program late value,(keyAt_constant program late value).trans fixed⟩
  else
    let n := liveCandidate program late key
    if live : compile (program.ordinal late) (.live n.val) = key then
      exact ⟨liveRank program late n,(keyAt_live program late n).trans live⟩
    else
      match found : ShortTailCount.findMoving? program late key with
      | some i => exact ⟨interiorRank program late i,(keyAt_interior_iff program late key i).mpr found⟩
      | none => exact dir.boundaryIndex key (remaining dir key valid fixed live found)

theorem Directory.rank_get (dir : Directory program late) (i : Fin (count program late)) :
    (dir.rank (dir.get i) ⟨i,(dir.get_exact i).symm⟩).val = i :=
  keyAt_injective program late ((dir.rank _ _).property.trans (dir.get_exact i))

/-- First compile an eight-guard summary. Repeated or long homogeneous
    input blocks do not expand to cells in this step. -/
def Directory.encode (dir : Directory program late) (input : Input) : Fin (count program late) :=
  let form := SegmentForm.ofSummary (FrontFifth.History.Segment.compile input)
  (dir.rank (compile (program.ordinal late) form) (keyAt_complete program late form)).val

theorem Directory.encode_exact (dir : Directory program late) (input : Input) (code : CompactCode high t) :
    (dir.get (dir.encode input)).run code = program.advance late code input := by
  let form := SegmentForm.ofSummary (FrontFifth.History.Segment.compile input)
  have eq : keyAt program late (dir.encode input) = compile (program.ordinal late) form :=
    (dir.rank _ (keyAt_complete program late form)).property
  rw [dir.get_exact,eq,compile_exact,SegmentForm.ofSummary_runWith]
  exact program.applySummary_compile late code input

theorem Directory.realized (dir : Directory program late) (i : Fin (count program late)) :
    ∃ input : Input, ∀ code, (dir.get i).run code = program.advance late code input := by
  obtain ⟨form,eq⟩ := keyAt_realized program late i
  refine ⟨form.blocks,fun code => ?_⟩
  rw [dir.get_exact,← eq,compile_exact]
  cases form <;> rfl

theorem Directory.extensional (dir : Directory program late) {i j : Fin (count program late)}
    (same : ∀ code, (dir.get i).run code = (dir.get j).run code) : i = j :=
  keyAt_extensional program late (by simpa only [dir.get_exact] using same)

theorem Directory.encode_surjective (dir : Directory program late) (i : Fin (count program late)) :
    ∃ input, dir.encode input = i := by
  obtain ⟨input,eq⟩ := dir.realized i
  exact ⟨input,dir.extensional fun code => (dir.encode_exact input code).trans (eq code).symm⟩

private def Directory.certify (dir : Directory program late) (i : Fin (count program late)) :
    Certified (shortCount high (phaseOf t)) t (by omega) :=
  ⟨dir.get i,by
    obtain ⟨form,eq⟩ := keyAt_realized program late i
    rw [dir.get_exact,← eq]
    exact FrontFifth.History.OrdinalAction.compile_normal (program.ordinal late) form⟩

private theorem Directory.composite_generated (dir : Directory program late) (i j : Fin (count program late)) :
    Generated program late ((dir.certify i).thenDo (dir.certify j)).key := by
  obtain ⟨left,readLeft⟩ := dir.realized i
  obtain ⟨right,readRight⟩ := dir.realized j
  let form := SegmentForm.ofBlocks (left ++ right)
  apply (keyAt_range program late _).mpr
  refine ⟨form,FrontFifth.History.OrdinalAction.Key.normal_ext (program.ordinal late).late
    (FrontFifth.History.OrdinalAction.compile_normal _ _) ((dir.certify i).thenDo (dir.certify j)).normal ?_⟩
  intro code
  rw [Certified.thenDo_exact,compile_exact,SegmentForm.ofBlocks_runWith]
  change program.advance late code (left ++ right) = (dir.get j).run ((dir.get i).run code)
  rw [readLeft,readRight,program.advance_append]

/-- Compose by canonical sparse keys, then recover the unique output rank.
    The two source words are used only in the proof of closure. -/
def Directory.compose (dir : Directory program late) (i j : Fin (count program late)) :
    Fin (count program late) :=
  (dir.rank _ (dir.composite_generated i j)).val

theorem Directory.compose_exact (dir : Directory program late) (i j : Fin (count program late))
    (code : CompactCode high t) :
    (dir.get (dir.compose i j)).run code = (dir.get j).run ((dir.get i).run code) := by
  rw [dir.get_exact (dir.compose i j),Directory.compose,(dir.rank _ (dir.composite_generated i j)).property]
  exact Certified.thenDo_exact _ _ _

theorem Directory.compose_assoc (dir : Directory program late) (i j k : Fin (count program late)) :
    dir.compose (dir.compose i j) k = dir.compose i (dir.compose j k) := by
  apply dir.extensional
  intro code
  simp only [dir.compose_exact]

theorem Directory.identity (dir : Directory program late) (i : Fin (count program late)) :
    dir.compose (dir.encode []) i = i ∧ dir.compose i (dir.encode []) = i := by
  constructor <;> apply dir.extensional <;> intro code <;> rw [dir.compose_exact,dir.encode_exact] <;> rfl

theorem Directory.encode_append (dir : Directory program late) (a b : Input) :
    dir.encode (a ++ b) = dir.compose (dir.encode a) (dir.encode b) := by
  apply dir.extensional
  intro code
  rw [dir.compose_exact,dir.encode_exact,dir.encode_exact,dir.encode_exact,program.advance_append]

/-- Physical six-line observation at the cut immediately after the input.
    The offset and future are measured relative to that cut. -/
def read (high : Bool) (t : Nat) (input : Input) (past future : Int → Bool) (offset : Nat) : Response :=
  Obs high t ((offset : Int)-t) (FrontPair.join (advancePast past input) future)

def Directory.decode (dir : Directory program late) (i : Fin (count program late))
    (past future : Int → Bool) (offset : Nat) : Response :=
  program.catalog.decode late ((dir.get i).run (program.catalog.encode past)) future offset

def Correct (high : Bool) (t : Nat) (encode : Input → α)
    (decode : α → (Int → Bool) → (Int → Bool) → Nat → Response) : Prop :=
  ∀ input past future offset, decode (encode input) past future offset = read high t input past future offset

theorem Directory.correct (dir : Directory program late) :
    Correct high t dir.encode dir.decode := by
  intro input past future offset
  rw [Directory.decode,dir.encode_exact,program.advance_encode,program.catalog.exact late]
  rfl

theorem Directory.encode_eq_iff (dir : Directory program late) (a b : Input) :
    dir.encode a = dir.encode b ↔
      ∀ past future offset, read high t a past future offset = read high t b past future offset := by
  constructor
  · intro same past future offset
    rw [← dir.correct a,← dir.correct b,same]
  · intro same
    apply dir.extensional
    intro code
    rw [dir.encode_exact,dir.encode_exact,← program.encode_witness late code,
      program.advance_encode,program.advance_encode,program.catalog.encode_eq_iff late]
    exact same _

/-- An arbitrary deterministic decoder must distinguish every action rank.
    There is no restriction on the choice of representation or on linearity. -/
theorem Directory.lower (dir : Directory program late) {α : Sort u} (encode : Input → α)
    (decode : α → (Int → Bool) → (Int → Bool) → Nat → Response)
    (valid : Correct high t encode decode) :
    ∃ embed : Fin (count program late) → α, ∀ a b, embed a = embed b → a = b := by
  let repr (i : Fin (count program late)) := Classical.choose (dir.encode_surjective i)
  have exactRank (i : Fin (count program late)) : dir.encode (repr i) = i :=
    Classical.choose_spec (dir.encode_surjective i)
  refine ⟨fun i => encode (repr i),?_⟩
  intro a b equal
  change encode (repr a) = encode (repr b) at equal
  refine (exactRank a).symm.trans (Eq.trans ?_ (exactRank b))
  apply (dir.encode_eq_iff _ _).mpr
  intro past future offset
  rw [← valid,← valid,equal]

theorem Directory.finite_lower (dir : Directory program late) (encode : Input → Fin q)
    (decode : Fin q → (Int → Bool) → (Int → Bool) → Nat → Response)
    (valid : Correct high t encode decode) : count program late ≤ q := by
  obtain ⟨embed,distinct⟩ := dir.lower encode decode valid
  have unique : ((List.finRange _).map embed).Nodup := by
    apply List.pairwise_map.mpr
    exact (finRange_distinct _).imp (fun away same => away (distinct _ _ same))
  simpa only [List.length_map,List.length_finRange] using
    nodup_length_of_subset _ (List.finRange q) unique (fun i _ => mem_finRange i)

end CVLab.FrontSixth.History.ActionRank

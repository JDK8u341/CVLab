import CVLab.FrontShortTailPhase
import CVLab.FrontActionSuffix

namespace CVLab.FrontFifth.History.BoundaryActions

open Segment (bitBlocks blockBits blockBits_length)
open ShortTail (Profile profiles)

abbrev Index := Fin 29 × Profile

/-- The seven short prefixes, followed by the twenty-two unsaturated
    prefixes beyond the full interior window. -/
def leading (t : Nat) (slot : Fin 29) : Nat :=
  if slot.val < 7 then slot.val else 2*t-22+(slot.val-7)

theorem leading_range (late : 28 ≤ t) (slot : Fin 29) :
    (leading t slot < 7 ∨ 2*t-23 < leading t slot) ∧ leading t slot < 2*t := by
  have := slot.isLt
  unfold leading
  split <;> omega

theorem leading_complete (late : 28 ≤ t) (n : Nat)
    (boundary : n < 7 ∨ 2*t-23 < n) (unsaturated : n < 2*t) :
    ∃ slot, leading t slot = n := by
  by_cases low : n < 7
  · exact ⟨⟨n,by omega⟩,if_pos low⟩
  · let slot : Fin 29 := ⟨n-(2*t-22)+7,by omega⟩
    exact ⟨slot,by unfold leading; rw [if_neg (by dsimp [slot]; omega)]; dsimp [slot]; omega⟩

def indices : List Index :=
  (List.finRange 29).flatMap (fun slot => profiles.map (slot, ·))

theorem indices_length : indices.length = 812 := by decide +kernel

theorem indices_complete (index : Index) : index ∈ indices := by
  rcases index with ⟨slot,shape⟩
  exact List.mem_flatMap.mpr ⟨slot,mem_finRange _,List.mem_map.mpr
    ⟨shape,ShortTail.profiles_complete shape,rfl⟩⟩

def form (t : Nat) (index : Index) : SegmentForm :=
  .mixed (leading t index.1) (bitBlocks index.2.bits)

def compile (ordinal : OrdinalAdvance s t) (index : Index) : OrdinalAction.Key s t :=
  OrdinalAction.compile ordinal (form t index)

def candidates (ordinal : OrdinalAdvance s t) : List (OrdinalAction.Key s t) :=
  indices.map (compile ordinal)

theorem candidates_length (ordinal : OrdinalAdvance s t) : (candidates ordinal).length = 812 := by
  rw [candidates,List.length_map,indices_length]

/-- The nonconstant actions of mixed words outside the interior window.
    The existential prefix can be arbitrarily long at the input. -/
def Nonconstant (key : OrdinalAction.Key s t) : Prop :=
  ¬ ∃ value, ∀ code, key.run code = value

def Realized (ordinal : OrdinalAdvance s t) (key : OrdinalAction.Key s t) : Prop :=
  ∃ (n : Nat) (tail : List FrontStream.Block), (n < 7 ∨ 2*t-23 < n) ∧
    OrdinalAction.compile ordinal (.mixed n tail) = key

/-- Canonical tail replacement at arbitrary prefix lengths. -/
def ProfilesExact (ordinal : OrdinalAdvance s t) : Prop :=
  ∀ n tail (short : FrontStream.span tail ≤ 6) code,
    let shape := ShortTail.profile (blockBits tail) (by rwa [blockBits_length])
    (SegmentForm.mixed n tail).runWith ordinal.machine code =
      (SegmentForm.mixed n (bitBlocks shape.bits)).runWith ordinal.machine code

theorem moving_short (ordinal : OrdinalAdvance s t) (n : Nat) (tail : List FrontStream.Block)
    {key : OrdinalAction.Key s t} (result : OrdinalAction.compile ordinal (.mixed n tail) = key)
    (moving : Nonconstant key) : FrontStream.span tail ≤ 6 := by
  by_cases long : 7 ≤ FrontStream.span tail
  · have late := ordinal.late
    let base : OrdinalCode s t := .inl ⟨0,by omega⟩
    exfalso
    apply moving
    refine ⟨(SegmentForm.mixed n tail).runWith ordinal.machine base,fun code => ?_⟩
    rw [← result,OrdinalAction.compile_exact]
    exact SegmentForm.long_tail_constant ordinal.machine n tail long code base
  · omega

theorem mem_candidates_iff (ordinal : OrdinalAdvance s t)
    (saturated : ∀ n, 2*t ≤ n → ∃ value, ∀ code, ordinal.machine.appendBlock code true n = value)
    (short_profile : ProfilesExact ordinal)
    (key : OrdinalAction.Key s t) (moving : Nonconstant key) :
    key ∈ candidates ordinal ↔ Realized ordinal key := by
  constructor
  · intro occurs
    obtain ⟨index,_,eq⟩ := List.mem_map.mp occurs
    exact ⟨_,_,(leading_range ordinal.late index.1).1,eq⟩
  · rintro ⟨n,tail,boundary,result⟩
    have limit : n < 2*t := by
      by_cases long : 2*t ≤ n
      · obtain ⟨value,same⟩ := saturated n long
        exfalso
        apply moving
        refine ⟨ordinal.machine.advance (ordinal.machine.appendBlock value false 1) tail,fun code => ?_⟩
        rw [← result,OrdinalAction.compile_exact,SegmentForm.runWith,same]
      · omega
    have late := ordinal.late
    have short := moving_short ordinal n tail result moving
    obtain ⟨slot,placement⟩ := leading_complete late n boundary limit
    let shape := ShortTail.profile (blockBits tail) (by rwa [blockBits_length])
    refine List.mem_map.mpr ⟨(slot,shape),indices_complete _,?_⟩
    rw [← result]
    unfold compile form
    dsimp only
    rw [placement]
    exact (OrdinalAction.compile_eq_iff ordinal _ _).mpr (fun code => (short_profile n tail short code).symm)

/-- Keys of physical mixed words in the full interior interval. -/
def Interior (ordinal : OrdinalAdvance s t) (key : OrdinalAction.Key s t) : Prop :=
  ∃ (n : InteriorMixed.Leading t) (tail : List FrontStream.Block),
    OrdinalAction.compile ordinal (.mixed n.val tail) = key

private def isMoving (ordinal : OrdinalAdvance s t) (key : OrdinalAction.Key s t) : Bool :=
  let base : OrdinalCode s t := .inl ⟨0,by have := ordinal.late; omega⟩
  decide (key ≠ OrdinalAction.uniform s (key.run base))

private theorem isMoving_compile (ordinal : OrdinalAdvance s t) (input : SegmentForm) :
    isMoving ordinal (OrdinalAction.compile ordinal input) = true ↔
      Nonconstant (OrdinalAction.compile ordinal input) := by
  rw [isMoving,decide_eq_true_eq,ne_eq,OrdinalAction.compile_uniform_iff]
  constructor
  · intro varies ⟨value,all⟩
    exact varies (fun code => (all code).trans (all _).symm)
  · intro varies all
    exact varies ⟨_,all⟩

private abbrev Template (s t : Nat) := Profile × InteriorMixed.Prepared (OrdinalCode s t)

private def templates (ordinal : OrdinalAdvance s t) : List (Template s t) :=
  profiles.map fun shape => (shape,InteriorMixed.prepare ordinal (bitBlocks shape.bits))

/-- Try at most one placement per template, by inverting the common
    rightmost breakpoint, then compare the full canonical action keys. -/
private def matchesInterior (ordinal : OrdinalAdvance s t) (cached : List (Template s t))
    (key : OrdinalAction.Key s t) : Bool :=
  match key.long.sparseLast with
  | none => false
  | some position => cached.any fun (_,prepared) =>
    match prepared.leadingAt ordinal.late position with
    | none => false
    | some n => (prepared.atLeading n).matchesOrdinal key

set_option maxHeartbeats 800000 in
private theorem matchesInterior_iff (ordinal : OrdinalAdvance s t) (exactProfile : ProfilesExact ordinal)
    (key : OrdinalAction.Key s t) (moving : Nonconstant key) :
    matchesInterior ordinal (templates ordinal) key = true ↔ Interior ordinal key := by
  constructor
  · unfold matchesInterior
    split
    · simp
    · rename_i position _
      intro matchAny
      obtain ⟨⟨shape,prepared⟩,member,hit⟩ := List.any_eq_true.mp matchAny
      dsimp only at hit
      cases lead : prepared.leadingAt ordinal.late position with
      | none => rw [lead] at hit; contradiction
      | some n =>
        rw [lead] at hit
        obtain ⟨profile,_,selected⟩ := List.mem_map.mp member
        have eqProfile : profile = shape := congrArg Prod.fst selected
        have eqPrepared := congrArg Prod.snd selected
        subst profile
        change InteriorMixed.prepare ordinal (bitBlocks shape.bits) = prepared at eqPrepared
        rw [← eqPrepared] at hit
        exact ⟨n,bitBlocks shape.bits,(InteriorMixed.compile_matchesOrdinal_iff ordinal n _ key).mp hit⟩
  · rintro ⟨n,tail,eq⟩
    have short := moving_short ordinal n.val tail eq moving
    let shape := ShortTail.profile (blockBits tail) (by rwa [blockBits_length])
    let blocks := bitBlocks shape.bits
    let prepared := InteriorMixed.prepare ordinal blocks
    have normalized : OrdinalAction.compile ordinal (.mixed n.val blocks) = key :=
      ((OrdinalAction.compile_eq_iff ordinal _ _).mpr (fun code => (exactProfile n.val tail short code).symm)).trans eq
    have anchor : key.long.sparseLast = (prepared.atLeading n).lastChange := by
      rw [← normalized,InteriorMixed.compile_sparseLast]
      rfl
    have present : ∃ position, key.long.sparseLast = some position := by
      cases last : key.long.sparseLast with
      | some position => exact ⟨position,rfl⟩
      | none =>
        have noneAt : prepared.lastInWindow = none := by
          cases win : prepared.lastInWindow with
          | none => rfl
          | some j => simp [InteriorMixed.Prepared.atLeading,win,last] at anchor
        obtain ⟨value,all⟩ := (InteriorMixed.constant_iff ordinal n blocks).mpr noneAt
        exact False.elim (moving ⟨value,fun code => by
          rw [← normalized,OrdinalAction.compile_exact,← InteriorMixed.compile_exact]
          exact all code⟩)
    obtain ⟨position,whereAt⟩ := present
    have inverse := (InteriorMixed.Prepared.leadingAt_iff prepared ordinal.late position n).mpr
      (anchor.symm.trans whereAt)
    unfold matchesInterior
    rw [whereAt]
    apply List.any_eq_true.mpr
    refine ⟨(shape,prepared),List.mem_map.mpr ⟨shape,ShortTail.profiles_complete shape,rfl⟩,?_⟩
    simp only [inverse]
    exact (InteriorMixed.compile_matchesOrdinal_iff ordinal n blocks key).mpr normalized

private instance : BEq (OrdinalAction.Key s t) where
  beq a b := decide (a = b)

private instance : LawfulBEq (OrdinalAction.Key s t) where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

/-- Exactly the extra nonconstant mixed actions contributed by the boundary.
    The interior templates are prepared once and reused across candidates. -/
def novel (ordinal : OrdinalAdvance s t) : List (OrdinalAction.Key s t) :=
  let cached := templates ordinal
  ((candidates ordinal).filter fun key => isMoving ordinal key && !matchesInterior ordinal cached key).eraseDups

theorem novel_as_filter (ordinal : OrdinalAdvance s t) :
    ∃ accept : OrdinalAction.Key s t → Bool, novel ordinal = ((candidates ordinal).filter accept).eraseDups :=
  ⟨fun key => isMoving ordinal key && !matchesInterior ordinal (templates ordinal) key,rfl⟩

theorem novel_nodup (ordinal : OrdinalAdvance s t) : (novel ordinal).Nodup :=
  eraseDupsLoop_distinct _ [] List.Pairwise.nil

private theorem eraseDupsLoop_length [BEq α] (entries seen : List α) :
    (List.eraseDups.loop entries seen).length ≤ entries.length+seen.length := by
  induction entries generalizing seen with
  | nil => simp [List.eraseDups.loop]
  | cons entry rest ih =>
    rw [List.eraseDups.loop,List.length_cons]
    split
    · have bound := ih seen
      omega
    · have bound := ih (entry :: seen)
      simp only [List.length_cons] at bound
      omega

theorem novel_length_le (ordinal : OrdinalAdvance s t) : (novel ordinal).length ≤ 812 := by
  unfold novel List.eraseDups
  apply Nat.le_trans (eraseDupsLoop_length _ [])
  simpa only [List.length_nil,Nat.add_zero,candidates_length] using
    (List.length_filter_le (p := fun key => isMoving ordinal key && !matchesInterior ordinal (templates ordinal) key)
      (l := candidates ordinal))

theorem mem_novel_iff (ordinal : OrdinalAdvance s t)
    (saturated : ∀ n, 2*t ≤ n → ∃ value, ∀ code, ordinal.machine.appendBlock code true n = value)
    (exactProfile : ProfilesExact ordinal) (key : OrdinalAction.Key s t) :
    key ∈ novel ordinal ↔ Nonconstant key ∧ Realized ordinal key ∧ ¬ Interior ordinal key := by
  simp only [novel,List.eraseDups,eraseDupsLoop_member,List.not_mem_nil,or_false,
    List.mem_filter,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨mem,moves,distinct⟩
    have moving : Nonconstant key := by
      obtain ⟨index,_,eq⟩ := List.mem_map.mp mem
      rw [← eq]
      exact (isMoving_compile ordinal (form t index)).mp (by rwa [eq] : isMoving ordinal (compile ordinal index) = true)
    exact ⟨moving,(mem_candidates_iff ordinal saturated exactProfile key moving).mp mem,fun internal =>
      Bool.noConfusion (distinct.symm.trans ((matchesInterior_iff ordinal exactProfile key moving).mpr internal))⟩
  · rintro ⟨moving,realized,distinct⟩
    have mem := (mem_candidates_iff ordinal saturated exactProfile key moving).mpr realized
    refine ⟨mem,?_,?_⟩
    · obtain ⟨index,_,eq⟩ := List.mem_map.mp mem
      rw [← eq]
      exact (isMoving_compile ordinal _).mpr (by rwa [eq] : Nonconstant (compile ordinal index))
    · cases tested : matchesInterior ordinal (templates ordinal) key with
      | false => rfl
      | true => exact False.elim (distinct ((matchesInterior_iff ordinal exactProfile key moving).mp tested))

theorem five_mem_novel_iff (program : BlockProgram high t) (late : 28 ≤ t)
    (key : OrdinalAction.Key (6+correction high (phaseOf t)) t) :
    key ∈ novel (fiveOrdinal program late) ↔
      Nonconstant key ∧ Realized (fiveOrdinal program late) key ∧ ¬ Interior (fiveOrdinal program late) key :=
  mem_novel_iff _ (fun n long => ⟨_,program.full_live_constant late n long⟩)
    (ShortTail.five_mixed_profile program late) key

theorem five_mem_candidates_iff (program : BlockProgram high t) (late : 28 ≤ t)
    (key : OrdinalAction.Key (6+correction high (phaseOf t)) t)
    (moving : Nonconstant key) :
    key ∈ candidates (fiveOrdinal program late) ↔ Realized (fiveOrdinal program late) key :=
  mem_candidates_iff _ (fun n long => ⟨_,program.full_live_constant late n long⟩)
    (ShortTail.five_mixed_profile program late) key moving

end CVLab.FrontFifth.History.BoundaryActions

namespace CVLab.FrontSixth.History

open FrontFifth.History (phaseOf)
open FrontFifth.History.BoundaryActions

theorem BoundaryActions.six_mem_candidates_iff (program : BlockProgram high t) (late : 60 ≤ t)
    (key : FrontFifth.History.OrdinalAction.Key (shortCount high (phaseOf t)) t)
    (moving : Nonconstant key) :
    key ∈ CVLab.FrontFifth.History.BoundaryActions.candidates (program.ordinal late) ↔ Realized (program.ordinal late) key :=
  mem_candidates_iff _ (fun n long => ⟨_,program.full_live_constant late n long⟩)
    (six_mixed_profile program late) key moving

theorem BoundaryActions.six_mem_novel_iff (program : BlockProgram high t) (late : 60 ≤ t)
    (key : FrontFifth.History.OrdinalAction.Key (shortCount high (phaseOf t)) t) :
    key ∈ novel (program.ordinal late) ↔
      Nonconstant key ∧ Realized (program.ordinal late) key ∧ ¬ Interior (program.ordinal late) key :=
  mem_novel_iff _ (fun n long => ⟨_,program.full_live_constant late n long⟩)
    (six_mixed_profile program late) key

end CVLab.FrontSixth.History

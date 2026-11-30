import CVLab.QuietVerticalInterfaceSize
import CVLab.QuietVerticalEndpoints
import CVLab.RelationQuotient

namespace CVLab

abbrev QuietVerticalSignatureClass (width : Nat) :=
  {profile : List Nat // profile ∈ quietVerticalSignatures width}

def quietVerticalSignatureEncode {width : Nat} (parent : QuietVerticalLegalParent width) :
    QuietVerticalSignatureClass width :=
  ⟨quietVerticalProfile parent.val,(quietVerticalSignatures_member _).mpr ⟨parent.val,parent.property,rfl⟩⟩

def quietVerticalSignatureEdge {width : Nat} (label : QuietVerticalLabel width)
    (a b : QuietVerticalSignatureClass width) : Bool :=
  (List.finRange width).all fun site =>
    (((a.val[site.val]?.getD 0) + (b.val[site.val]?.getD 0)) == 3) == label.val.testBit site.val

private theorem quietVerticalProfile_value {width : Nat} (parent : QuietVerticalParent width) (site : Fin width) :
    (quietVerticalProfile parent)[site.val]?.getD 0 = quietVerticalSignature parent site.val := by
  have bound : site.val < ((List.finRange width).map fun i => quietVerticalSignature parent i.val).length := by simp
  simp only [quietVerticalProfile,List.getElem?_eq_getElem bound,Option.getD_some,
    List.getElem_map,List.getElem_finRange]
  rfl

theorem quietVerticalSignatureEncode_edge {width : Nat} (label : QuietVerticalLabel width)
    (a b : QuietVerticalLegalParent width) :
    quietVerticalSignatureEdge label (quietVerticalSignatureEncode a) (quietVerticalSignatureEncode b) =
      quietVerticalEdge label a.val b.val := by
  simp only [quietVerticalSignatureEdge,quietVerticalSignatureEncode,quietVerticalProfile_value,quietVerticalEdge,
    a.property,b.property,Bool.true_and,quietVerticalCount_signatures]

/-- The same class code works for any pair of fixed neighbors and for any
    diagram of adjacent-row constraints, including arbitrary pinned slots. -/
def quietVerticalSignatureQuotient (width : Nat) :
    RelationalQuotient
      (fun (label : QuietVerticalLabel width) (a b : QuietVerticalLegalParent width) =>
        quietVerticalEdge label a.val b.val = true)
      (fun label a b => quietVerticalSignatureEdge label a b = true) where
  encode := quietVerticalSignatureEncode
  onto := by
    intro code
    obtain ⟨parent,quiet,profile⟩ := (quietVerticalSignatures_member code.val).mp code.property
    exact ⟨⟨parent,quiet⟩,Subtype.ext profile⟩
  edge label a b := by rw [quietVerticalSignatureEncode_edge]

private theorem quietVerticalLegalTrace_iff {width : Nat} (word : List (QuietVerticalLabel width))
    (a b : QuietVerticalLegalParent width) :
    relationTrace (fun l (p q : QuietVerticalLegalParent width) => quietVerticalEdge l p.val q.val = true) word a b ↔
      relationTrace (fun l p q => quietVerticalEdge l p q = true) word a.val b.val := by
  induction word generalizing a with
  | nil =>
    exact ⟨fun eq => congrArg Subtype.val eq,Subtype.ext⟩
  | cons label rest ih =>
    constructor
    · rintro ⟨middle,first,tail⟩
      exact ⟨middle.val,first,(ih middle).mp tail⟩
    · rintro ⟨middle,first,tail⟩
      let legal : QuietVerticalLegalParent width := ⟨middle,(quietVerticalEdge_quiet first).2⟩
      exact ⟨legal,first,(ih legal).mpr tail⟩

/-- A positive-height fragment with both parent rows pinned can be recognized
    by the compressed signature relation without introducing extra witnesses. -/
theorem quietVerticalFixedEndpoints_signature {width : Nat} (rule : Rule)
    (supported : rule = life ∨ rule = highLife) (word : List (QuietVerticalLabel width)) (nonempty : word ≠ [])
    (start finish : QuietVerticalLegalParent width) :
    (∃ assignment : Fin (word.length+1) → QuietVerticalParent width,
      assignment 0 = start.val ∧ assignment ⟨word.length,by omega⟩ = finish.val ∧
      QuietVerticalCrop rule word (quietVerticalRead ∘ assignment)) ↔
    relationTrace (fun l a b => quietVerticalSignatureEdge l a b = true) word
      (quietVerticalSignatureEncode start) (quietVerticalSignatureEncode finish) := by
  simp only [← quietVerticalTrace_iff_planar rule supported,← quietVerticalLegalTrace_iff word start finish,
    start.property,true_and]
  exact (quietVerticalSignatureQuotient width).trace_iff_nonempty nonempty

def quietVerticalSignatureStates (width : Nat) : List (QuietVerticalSignatureClass width) :=
  (quietVerticalSignatures width).attach

theorem quietVertical_signature_solver {width : Nat} (word : List (QuietVerticalLabel width)) :
    QuietVerticalAccepts word ↔
      ∃ finish, finish ∈ relationRun (quietVerticalSignatureStates width) quietVerticalSignatureEdge
        (quietVerticalSignatureStates width) word := by
  have complete (code : QuietVerticalSignatureClass width) : code ∈ quietVerticalSignatureStates width := by
    simp [quietVerticalSignatureStates]
  have atStart : QuietVerticalAccepts word ↔
      ∃ a b : QuietVerticalLegalParent width,
        relationTrace (fun l (p q : QuietVerticalLegalParent width) => quietVerticalEdge l p.val q.val = true) word a b := by
    constructor
    · rintro ⟨a,b,quietA,quietB,trace⟩
      exact ⟨⟨a,quietA⟩,⟨b,quietB⟩,(quietVerticalLegalTrace_iff _ _ _).mpr trace⟩
    · rintro ⟨a,b,trace⟩
      exact ⟨a.val,b.val,a.property,b.property,(quietVerticalLegalTrace_iff word a b).mp trace⟩
  rw [atStart,(quietVerticalSignatureQuotient width).trace_exists_iff word]
  constructor
  · rintro ⟨a,b,trace⟩
    exact ⟨b,(relationRun_member _ _ complete _ word b).mpr ⟨a,complete a,trace⟩⟩
  · rintro ⟨finish,found⟩
    obtain ⟨start,_,trace⟩ := (relationRun_member _ _ complete _ word finish).mp found
    exact ⟨start,finish,trace⟩

def quietVerticalSignatureSolve {width : Nat} (word : List (QuietVerticalLabel width)) : Bool :=
  !(relationRun (quietVerticalSignatureStates width) quietVerticalSignatureEdge
      (quietVerticalSignatureStates width) word).isEmpty

theorem quietVerticalSignatureSolve_exact {width : Nat} (word : List (QuietVerticalLabel width)) :
    quietVerticalSignatureSolve word = true ↔ QuietVerticalAccepts word := by
  rw [quietVertical_signature_solver]
  unfold quietVerticalSignatureSolve
  cases relationRun (quietVerticalSignatureStates width) quietVerticalSignatureEdge
      (quietVerticalSignatureStates width) word with
  | nil => simp
  | cons head rest => simp

/-- Matching all free continuations can still lose an anchored constraint.
    Already at width one, the same fixed neighboring row separates the two
    parents that allow exactly the same unanchored continuations. -/
theorem quietVerticalFreeFollowers_anchored_failure :
    QuietVerticalFollowerEquivalent (1 : QuietVerticalParent 1) (3 : QuietVerticalParent 1) ∧
      quietVerticalEdge (0 : QuietVerticalLabel 1) (1 : QuietVerticalParent 1) (1 : QuietVerticalParent 1) = true ∧
      quietVerticalEdge (0 : QuietVerticalLabel 1) (3 : QuietVerticalParent 1) (1 : QuietVerticalParent 1) = false := by
  let left : QuietVerticalLegalParent 1 := ⟨1,by decide⟩
  let right : QuietVerticalLegalParent 1 := ⟨3,by decide⟩
  exact ⟨(quietVerticalFollowerDescriptor_exact left right).mp (by decide +kernel),by decide,by decide⟩

/-- Each adjacency can observe its own horizontal window of the shared row. -/
structure QuietVerticalWindow (width : Nat) where
  offset : Nat
  span : Nat
  fits : offset+span ≤ width
  output : QuietVerticalLabel span

def QuietVerticalWindowRaw {width : Nat} (window : QuietVerticalWindow width)
    (a b : QuietVerticalLegalParent width) : Prop :=
  quietVerticalEdge window.output
    (quietVerticalSlice window.offset window.span a.val)
    (quietVerticalSlice window.offset window.span b.val) = true

def QuietVerticalWindowSignature {width : Nat} (window : QuietVerticalWindow width)
    (a b : QuietVerticalSignatureClass width) : Prop :=
  ∀ site : Fin window.span,
    ((a.val[window.offset+site.val]?.getD 0 + b.val[window.offset+site.val]?.getD 0) == 3) =
      window.output.val.testBit site.val

/-- The quotient also works when different constraints at the same slot
    inspect different windows. Each slot still receives one common parent. -/
def quietVerticalWindowQuotient (width : Nat) :
    RelationalQuotient (@QuietVerticalWindowRaw width) (@QuietVerticalWindowSignature width) where
  encode := quietVerticalSignatureEncode
  onto := (quietVerticalSignatureQuotient width).onto
  edge := by
    intro window a b
    have aQuiet := quietVerticalSlice_quiet window.offset window.span a.val a.property
    have bQuiet := quietVerticalSlice_quiet window.offset window.span b.val b.property
    simp only [QuietVerticalWindowRaw,quietVerticalEdge,aQuiet,bQuiet,Bool.true_and,List.all_eq_true,
      mem_finRange,true_implies,beq_iff_eq,QuietVerticalWindowSignature,quietVerticalSignatureEncode,
      quietVerticalCount_signatures]
    apply forall_congr'
    intro site
    let column : Fin width := ⟨window.offset+site.val,by have := window.fits; have := site.isLt; omega⟩
    rw [quietVerticalSignature_slice _ _ _ site,quietVerticalSignature_slice _ _ _ site,
      show window.offset+site.val = column.val from rfl,quietVerticalProfile_value a.val column,
      quietVerticalProfile_value b.val column]
    simp only [column,Int.natCast_add]

theorem quietVerticalWindowRaw_physical {width : Nat} (rule : Rule)
    (supported : rule = life ∨ rule = highLife) (window : QuietVerticalWindow width)
    (a b : QuietVerticalLegalParent width) :
    QuietVerticalWindowRaw window a b ↔
      ∀ site : Fin window.span,
        step rule (separatedRows (quietVerticalRead a.val) (quietVerticalRead b.val))
          ((window.offset : Int)+(site.val : Int),1) = window.output.val.testBit site.val := by
  have localReads := (quietVerticalEdge_iff rule supported (quietVerticalOutput a.val b.val) a.val b.val).mp
    (quietVerticalOutput_edge a.val b.val a.property b.property)
  rw [(quietVerticalWindowQuotient width).edge window a b]
  unfold QuietVerticalWindowSignature
  apply forall_congr'
  intro site
  let column : Fin width := ⟨window.offset+site.val,by have := window.fits; have := site.isLt; omega⟩
  have forward := localReads.2.2 column
  rw [quietVerticalOutput_bit,quietVerticalCount_signatures] at forward
  change ((quietVerticalProfile a.val)[window.offset+site.val]?.getD 0 +
      (quietVerticalProfile b.val)[window.offset+site.val]?.getD 0 == 3) =
        window.output.val.testBit site.val ↔ _
  rw [show window.offset+site.val = column.val from rfl,quietVerticalProfile_value a.val column,
    quietVerticalProfile_value b.val column]
  dsimp only [column] at forward ⊢
  simp only [Int.natCast_add] at forward ⊢
  rw [forward]

end CVLab

import CVLab.QuietVerticalFuture
import CVLab.Certificates.QuietWidthFive

namespace CVLab

set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 90000000

private abbrev Parent := QuietVerticalParent 5
private abbrev Label := QuietVerticalLabel 5

private def widthFiveRow (label : Label) (parent : Parent) : Nat :=
  (widthFiveTransitionBlocks label >>> (128*parent.val)) &&& (2^128-1)

private def widthFiveQuietBits (parent : Parent) : Bool :=
  (parent.val &&& (parent.val >>> 1) &&& (parent.val >>> 2)) == 0

private theorem widthFiveQuietBits_eq :
    ∀ parent : Parent, widthFiveQuietBits parent = quietVerticalQuiet parent := by
  decide +kernel

private def widthFiveLocalCount (parent : Parent) (x : Nat) : Nat :=
  bit (parent.val.testBit x) + bit (parent.val.testBit (x+1)) + bit (parent.val.testBit (x+2))

private theorem widthFiveLocalCount_eq (parent : Parent) (site : Fin 5) :
    widthFiveLocalCount parent site.val = quietVerticalSignature parent site.val := by
  have read (i : Nat) : quietVerticalRead parent ((i : Int)-1) = parent.val.testBit i := by
    simp only [quietVerticalRead,Int.sub_add_cancel,middleValue,readBits_nat]
  unfold widthFiveLocalCount quietVerticalSignature
  have middle : quietVerticalRead parent site.val = parent.val.testBit (site.val+1) := by
    simpa only [Int.natCast_succ,Int.add_sub_cancel] using read (site.val+1)
  have last : quietVerticalRead parent ((site.val : Int)+1) = parent.val.testBit (site.val+2) := by
    have index : ((site.val+2 : Nat) : Int)-1 = (site.val : Int)+1 := by omega
    simpa only [index] using read (site.val+2)
  rw [read,middle,last]

private def widthFiveEdgeBits (label : Label) (a b : Parent) : Bool :=
  widthFiveQuietBits a && widthFiveQuietBits b &&
    (List.finRange 5).all fun x => ((widthFiveLocalCount a x.val + widthFiveLocalCount b x.val) == 3) ==
      label.val.testBit x.val

private theorem widthFiveEdgeBits_eq (label : Label) (a b : Parent) :
    widthFiveEdgeBits label a b = quietVerticalEdge label a b := by
  simp only [widthFiveEdgeBits,quietVerticalEdge,widthFiveQuietBits_eq,quietVerticalCount_signatures,
    widthFiveLocalCount_eq]

private theorem widthFiveRow_00 :
    ∀ parent : Parent, widthFiveRow 0 parent = tabulate (widthFiveEdgeBits 0 parent) := by
  decide +kernel

private theorem widthFiveRow_01 :
    ∀ parent : Parent, widthFiveRow 1 parent = tabulate (widthFiveEdgeBits 1 parent) := by
  decide +kernel

private theorem widthFiveRow_02 :
    ∀ parent : Parent, widthFiveRow 2 parent = tabulate (widthFiveEdgeBits 2 parent) := by
  decide +kernel

private theorem widthFiveRow_03 :
    ∀ parent : Parent, widthFiveRow 3 parent = tabulate (widthFiveEdgeBits 3 parent) := by
  decide +kernel

private theorem widthFiveRow_04 :
    ∀ parent : Parent, widthFiveRow 4 parent = tabulate (widthFiveEdgeBits 4 parent) := by
  decide +kernel

private theorem widthFiveRow_05 :
    ∀ parent : Parent, widthFiveRow 5 parent = tabulate (widthFiveEdgeBits 5 parent) := by
  decide +kernel

private theorem widthFiveRow_06 :
    ∀ parent : Parent, widthFiveRow 6 parent = tabulate (widthFiveEdgeBits 6 parent) := by
  decide +kernel

private theorem widthFiveRow_07 :
    ∀ parent : Parent, widthFiveRow 7 parent = tabulate (widthFiveEdgeBits 7 parent) := by
  decide +kernel

private theorem widthFiveRow_08 :
    ∀ parent : Parent, widthFiveRow 8 parent = tabulate (widthFiveEdgeBits 8 parent) := by
  decide +kernel

private theorem widthFiveRow_09 :
    ∀ parent : Parent, widthFiveRow 9 parent = tabulate (widthFiveEdgeBits 9 parent) := by
  decide +kernel

private theorem widthFiveRow_10 :
    ∀ parent : Parent, widthFiveRow 10 parent = tabulate (widthFiveEdgeBits 10 parent) := by
  decide +kernel

private theorem widthFiveRow_11 :
    ∀ parent : Parent, widthFiveRow 11 parent = tabulate (widthFiveEdgeBits 11 parent) := by
  decide +kernel

private theorem widthFiveRow_12 :
    ∀ parent : Parent, widthFiveRow 12 parent = tabulate (widthFiveEdgeBits 12 parent) := by
  decide +kernel

private theorem widthFiveRow_13 :
    ∀ parent : Parent, widthFiveRow 13 parent = tabulate (widthFiveEdgeBits 13 parent) := by
  decide +kernel

private theorem widthFiveRow_14 :
    ∀ parent : Parent, widthFiveRow 14 parent = tabulate (widthFiveEdgeBits 14 parent) := by
  decide +kernel

private theorem widthFiveRow_15 :
    ∀ parent : Parent, widthFiveRow 15 parent = tabulate (widthFiveEdgeBits 15 parent) := by
  decide +kernel

private theorem widthFiveRow_16 :
    ∀ parent : Parent, widthFiveRow 16 parent = tabulate (widthFiveEdgeBits 16 parent) := by
  decide +kernel

private theorem widthFiveRow_17 :
    ∀ parent : Parent, widthFiveRow 17 parent = tabulate (widthFiveEdgeBits 17 parent) := by
  decide +kernel

private theorem widthFiveRow_18 :
    ∀ parent : Parent, widthFiveRow 18 parent = tabulate (widthFiveEdgeBits 18 parent) := by
  decide +kernel

private theorem widthFiveRow_19 :
    ∀ parent : Parent, widthFiveRow 19 parent = tabulate (widthFiveEdgeBits 19 parent) := by
  decide +kernel

private theorem widthFiveRow_20 :
    ∀ parent : Parent, widthFiveRow 20 parent = tabulate (widthFiveEdgeBits 20 parent) := by
  decide +kernel

private theorem widthFiveRow_21 :
    ∀ parent : Parent, widthFiveRow 21 parent = tabulate (widthFiveEdgeBits 21 parent) := by
  decide +kernel

private theorem widthFiveRow_22 :
    ∀ parent : Parent, widthFiveRow 22 parent = tabulate (widthFiveEdgeBits 22 parent) := by
  decide +kernel

private theorem widthFiveRow_23 :
    ∀ parent : Parent, widthFiveRow 23 parent = tabulate (widthFiveEdgeBits 23 parent) := by
  decide +kernel

private theorem widthFiveRow_24 :
    ∀ parent : Parent, widthFiveRow 24 parent = tabulate (widthFiveEdgeBits 24 parent) := by
  decide +kernel

private theorem widthFiveRow_25 :
    ∀ parent : Parent, widthFiveRow 25 parent = tabulate (widthFiveEdgeBits 25 parent) := by
  decide +kernel

private theorem widthFiveRow_26 :
    ∀ parent : Parent, widthFiveRow 26 parent = tabulate (widthFiveEdgeBits 26 parent) := by
  decide +kernel

private theorem widthFiveRow_27 :
    ∀ parent : Parent, widthFiveRow 27 parent = tabulate (widthFiveEdgeBits 27 parent) := by
  decide +kernel

private theorem widthFiveRow_28 :
    ∀ parent : Parent, widthFiveRow 28 parent = tabulate (widthFiveEdgeBits 28 parent) := by
  decide +kernel

private theorem widthFiveRow_29 :
    ∀ parent : Parent, widthFiveRow 29 parent = tabulate (widthFiveEdgeBits 29 parent) := by
  decide +kernel

private theorem widthFiveRow_30 :
    ∀ parent : Parent, widthFiveRow 30 parent = tabulate (widthFiveEdgeBits 30 parent) := by
  decide +kernel

private theorem widthFiveRow_31 :
    ∀ parent : Parent, widthFiveRow 31 parent = tabulate (widthFiveEdgeBits 31 parent) := by
  decide +kernel

private def widthFiveCheckedRows :
    List {label : Label // ∀ parent : Parent, widthFiveRow label parent = tabulate (widthFiveEdgeBits label parent)} :=
  [⟨0,widthFiveRow_00⟩, ⟨1,widthFiveRow_01⟩, ⟨2,widthFiveRow_02⟩, ⟨3,widthFiveRow_03⟩,
   ⟨4,widthFiveRow_04⟩, ⟨5,widthFiveRow_05⟩, ⟨6,widthFiveRow_06⟩, ⟨7,widthFiveRow_07⟩,
   ⟨8,widthFiveRow_08⟩, ⟨9,widthFiveRow_09⟩, ⟨10,widthFiveRow_10⟩, ⟨11,widthFiveRow_11⟩,
   ⟨12,widthFiveRow_12⟩, ⟨13,widthFiveRow_13⟩, ⟨14,widthFiveRow_14⟩, ⟨15,widthFiveRow_15⟩,
   ⟨16,widthFiveRow_16⟩, ⟨17,widthFiveRow_17⟩, ⟨18,widthFiveRow_18⟩, ⟨19,widthFiveRow_19⟩,
   ⟨20,widthFiveRow_20⟩, ⟨21,widthFiveRow_21⟩, ⟨22,widthFiveRow_22⟩, ⟨23,widthFiveRow_23⟩,
   ⟨24,widthFiveRow_24⟩, ⟨25,widthFiveRow_25⟩, ⟨26,widthFiveRow_26⟩, ⟨27,widthFiveRow_27⟩,
   ⟨28,widthFiveRow_28⟩, ⟨29,widthFiveRow_29⟩, ⟨30,widthFiveRow_30⟩, ⟨31,widthFiveRow_31⟩]

private theorem widthFiveRow_verified (label : Label) (parent : Parent) :
    widthFiveRow label parent = tabulate (quietVerticalEdge label parent) := by
  have listed := (by decide +kernel : ∀ letter : Label,
    letter ∈ widthFiveCheckedRows.map Subtype.val) label
  obtain ⟨⟨letter,checked⟩,_,rfl⟩ := List.mem_map.mp listed
  rw [checked parent]
  apply congrArg tabulate
  funext target
  exact widthFiveEdgeBits_eq letter parent target

theorem widthFiveInitial_verified : quietVerticalPackedInitial 5 = widthFiveInitialPool := by
  decide +kernel

def widthFiveAdvance (pool : Nat) (label : Label) : Nat :=
  selectMaskUnion (List.finRange 128) pool (widthFiveRow label)

theorem widthFiveAdvance_eq : widthFiveAdvance = @quietVerticalPackedAdvance 5 := by
  funext pool label
  change selectMaskUnion (List.finRange 128) pool (widthFiveRow label) =
    selectMaskUnion (List.finRange 128) pool (fun parent : Parent => tabulate (quietVerticalEdge label parent))
  apply congrArg (selectMaskUnion (List.finRange 128) pool)
  funext parent
  exact widthFiveRow_verified label parent

end CVLab

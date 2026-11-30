import CVLab.MaskSupportTests
import CVLab.QuietVerticalWidthFiveTable
import CVLab.JointQuietTransitions

namespace CVLab

/-- A low byte gives the length, followed by one byte per index. -/
def supportIndices (size : Nat) (code : Nat) : List (Fin (size+1)) :=
  (List.range (code % 256)).map fun i =>
    ⟨((code >>> (8*(i+1))) &&& 255) % (size+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def supportCertificateBank {size : Nat} (bank : Fin size → Nat) : List Nat :=
  (List.finRange size).map bank

def supportCertificateUnion {size : Nat} (bank : Fin (size+1) → Nat) (code : Nat) : Nat :=
  maskUnion ((supportIndices size code).map bank)

theorem supportCertificateUnion_cover {size : Nat} (bank : Fin (size+1) → Nat) (code : Nat) :
    MaskUnionOf (supportCertificateBank bank) (supportCertificateUnion bank code) := by
  refine ⟨_,?_,rfl⟩
  intro part present
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp present
  exact List.mem_map.mpr ⟨i,mem_finRange i,rfl⟩

def maskOfParents {size : Nat} (parents : List (Fin size)) : Nat :=
  maskUnion (parents.map fun p => 2^p.val)

theorem maskOfParents_bit {size : Nat} (parents : List (Fin size)) (p : Fin size) :
    (maskOfParents parents).testBit p.val = true ↔ p ∈ parents := by
  rw [maskOfParents,maskUnion_bit]
  constructor
  · rintro ⟨piece,present,on⟩
    obtain ⟨parent,listed,rfl⟩ := List.mem_map.mp present
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at on
    exact Fin.ext on ▸ listed
  · intro present
    exact ⟨2^p.val,List.mem_map.mpr ⟨p,present,rfl⟩,by simp [Nat.testBit_two_pow]⟩

theorem widthFiveAdvance_sparse (parents : List (Fin 128)) (label : Fin 32) :
    widthFiveAdvance (maskOfParents parents) label = maskUnion (parents.map (widthFiveRow label)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [widthFiveAdvance,selectMaskUnion_bit,maskUnion_bit]
  constructor
  · rintro ⟨parent,_,on,target⟩
    exact ⟨_,List.mem_map.mpr ⟨parent,(maskOfParents_bit _ _).mp on,rfl⟩,target⟩
  · rintro ⟨row,present,target⟩
    obtain ⟨parent,listed,rfl⟩ := List.mem_map.mp present
    exact ⟨parent,mem_finRange parent,(maskOfParents_bit _ _).mpr listed,target⟩

def supportPivotCheck {size : Nat} (bank : Fin size → Nat) (index : Fin size) (pivot : Nat) : Bool :=
  let support := bank index
  support.testBit pivot && (List.finRange size).all fun j =>
    let other := bank j
    other == support || !other.testBit pivot || (other &&& support != other)

theorem supportPivotCheck_sound {size : Nat} (bank : Fin size → Nat) (index : Fin size) (pivot : Nat)
    (passed : supportPivotCheck bank index pivot = true) :
    MaskSupportEssential (supportCertificateBank bank) (bank index) pivot := by
  obtain ⟨marked,checks⟩ := Bool.and_eq_true_iff.mp passed
  refine ⟨marked,?_⟩
  intro other available inside on
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp available
  have result := List.all_eq_true.mp checks j (mem_finRange j)
  simpa [(maskSubset_iff_and _ _).mp inside,on] using result

end CVLab

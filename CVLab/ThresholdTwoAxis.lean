import Lean

namespace CVLab.ThresholdSeamClosure.TwoAxis

/-- Bounds on two offsets, their sum, and their signed difference. -/
structure Bands where
  xLo : Int
  xHi : Int
  yLo : Int
  yHi : Int
  sumLo : Int
  sumHi : Int
  diffLo : Int
  diffHi : Int

def Bands.Holds (s : Bands) (x y : Int) : Prop :=
  (s.xLo ≤ x ∧ x ≤ s.xHi) ∧ (s.yLo ≤ y ∧ y ≤ s.yHi) ∧
    (s.sumLo ≤ x+y ∧ x+y ≤ s.sumHi) ∧ (s.diffLo ≤ x-y ∧ x-y ≤ s.diffHi)

def Bands.firstX (s : Bands) : Int :=
  max (max s.xLo (s.sumLo-s.yHi)) (max (s.yLo+s.diffLo) ((s.sumLo+s.diffLo+1)/2))

def Bands.lastX (s : Bands) : Int :=
  min (min s.xHi (s.sumHi-s.yLo)) (min (s.yHi+s.diffHi) ((s.sumHi+s.diffHi)/2))

def Bands.firstY (s : Bands) (x : Int) : Int := max s.yLo (max (s.sumLo-x) (x-s.diffHi))

def Bands.compatible (s : Bands) : Prop :=
  (s.yLo ≤ s.yHi ∧ s.sumLo ≤ s.sumHi ∧ s.diffLo ≤ s.diffHi) ∧ s.firstX ≤ s.lastX

instance (s : Bands) : Decidable s.compatible := by unfold Bands.compatible; infer_instance

def Bands.choose (s : Bands) : Option (Int × Int) :=
  if s.compatible then some (s.firstX,s.firstY s.firstX) else none

theorem Bands.project {s : Bands} {x y : Int} (fit : s.Holds x y) :
    (s.yLo ≤ s.yHi ∧ s.sumLo ≤ s.sumHi ∧ s.diffLo ≤ s.diffHi) ∧
      s.firstX ≤ x ∧ x ≤ s.lastX := by
  obtain ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩ := fit
  simp only [Bands.firstX,Bands.lastX,Int.max_le,Int.le_min]
  exact ⟨⟨by omega,by omega,by omega⟩,⟨⟨by omega,by omega⟩,by omega,by omega⟩,
    ⟨⟨by omega,by omega⟩,by omega,by omega⟩⟩

theorem Bands.lift {s : Bands} {x : Int}
    (shape : s.yLo ≤ s.yHi ∧ s.sumLo ≤ s.sumHi ∧ s.diffLo ≤ s.diffHi)
    (lower : s.firstX ≤ x) (upper : x ≤ s.lastX) : s.Holds x (s.firstY x) := by
  simp only [Bands.firstX,Int.max_le] at lower
  simp only [Bands.lastX,Int.le_min] at upper
  let y := s.firstY x
  change s.Holds x y
  have loY : s.yLo ≤ y := Int.le_max_left ..
  have loSum : s.sumLo-x ≤ y := Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)
  have loDiff : x-s.diffHi ≤ y := Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..)
  have hiY : y ≤ s.yHi := Int.max_le.mpr ⟨shape.1,Int.max_le.mpr ⟨by omega,by omega⟩⟩
  have hiSum : y ≤ s.sumHi-x := Int.max_le.mpr ⟨by omega,Int.max_le.mpr ⟨by omega,by omega⟩⟩
  have hiDiff : y ≤ x-s.diffLo := Int.max_le.mpr ⟨by omega,Int.max_le.mpr ⟨by omega,by omega⟩⟩
  exact ⟨⟨lower.1.1,upper.1.1⟩,⟨loY,hiY⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

theorem Bands.choose_exact (s : Bands) :
    match s.choose with
    | none => ¬ ∃ x y, s.Holds x y
    | some (x,y) => s.Holds x y := by
  unfold Bands.choose
  by_cases ok : s.compatible
  · rw [if_pos ok]
    exact s.lift ok.1 (Int.le_refl _) ok.2
  · rw [if_neg ok]
    rintro ⟨x,y,found⟩
    obtain ⟨shape,lo,hi⟩ := s.project found
    exact ok ⟨shape,Int.le_trans lo hi⟩

end CVLab.ThresholdSeamClosure.TwoAxis

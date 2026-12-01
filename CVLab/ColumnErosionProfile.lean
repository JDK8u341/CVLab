import CVLab.ShiftedExteriorBand

namespace CVLab.CausalColumnSeam.ExteriorCut.ColumnProfile

def erode (radius : Nat) (line : Int → Bool) (y : Int) : Bool :=
  (List.range (2*radius+1)).all fun j => line (y-(radius : Int)+(j : Int))

def dilate (radius : Nat) (line : Int → Bool) (y : Int) : Bool :=
  (List.range (2*radius+1)).any fun j => line (y-(radius : Int)+(j : Int))

theorem erode_exact (radius : Nat) (line : Int → Bool) (y : Int) :
    erode radius line y = true ↔
      ∀ j, y-(radius : Int) ≤ j → j ≤ y+(radius : Int) → line j = true := by
  rw [erode,List.all_eq_true]
  constructor
  · intro all j lo hi
    let offset := (j-y+(radius : Int)).toNat
    have address : y-(radius : Int)+(offset : Int) = j := by dsimp [offset]; omega
    have fits : offset < 2*radius+1 := by dsimp [offset]; omega
    simpa only [address] using all offset (List.mem_range.mpr fits)
  · intro all offset inside
    have bound := List.mem_range.mp inside
    exact all _ (by omega) (by omega)

theorem dilate_exact (radius : Nat) (line : Int → Bool) (y : Int) :
    dilate radius line y = true ↔
      ∃ j, y-(radius : Int) ≤ j ∧ j ≤ y+(radius : Int) ∧ line j = true := by
  rw [dilate,List.any_eq_true]
  constructor
  · rintro ⟨i,within,read⟩
    have fit := List.mem_range.mp within
    exact ⟨_,by omega,by omega,read⟩
  · rintro ⟨j,lo,hi,read⟩
    let offset := (j-y+(radius : Int)).toNat
    have address : y-(radius : Int)+(offset : Int) = j := by dsimp [offset]; omega
    have fits : offset < 2*radius+1 := by dsimp [offset]; omega
    exact ⟨offset,List.mem_range.mpr fits,by simpa only [address] using read⟩

/-- Between consecutive live rows, either there is no gap or the gap
    contains at least `minimum` zero rows. -/
def Spaced (minimum : Nat) (desired : Int → Bool) : Prop :=
  ∀ a b, a < b → desired a = true → desired b = true →
    (∀ i, a < i → i < b → desired i = false) → b = a+1 ∨ a+(minimum : Int) < b

theorem erode_spaced (radius : Nat) (input : Int → Bool) : Spaced (2*radius+1) (erode radius input) := by
  intro a b ordered aliveA aliveB empty
  by_cases next : b = a+1
  · exact .inl next
  · apply Or.inr
    apply Int.lt_of_not_ge
    intro close
    have left := (erode_exact radius input a).mp aliveA
    have right := (erode_exact radius input b).mp aliveB
    have middle : erode radius input (a+1) = true := by
      apply (erode_exact radius input (a+1)).mpr
      intro j withinLo withinHi
      by_cases before : j ≤ a+(radius : Int)
      · exact left j (by omega) before
      · exact right j (by omega) (by omega)
    rw [empty (a+1) (by omega) (by omega)] at middle
    contradiction

private theorem minimum_hit (test : Nat → Prop) (cap : Nat) (hit : ∃ i, i ≤ cap ∧ test i) :
    ∃ i, i ≤ cap ∧ test i ∧ ∀ j, j < i → ¬ test j := by
  classical
  induction cap with
  | zero =>
    obtain ⟨i,under,works⟩ := hit
    have first : i = 0 := by omega
    subst i
    exact ⟨0,Nat.le_refl _,works,fun j below => False.elim (by omega)⟩
  | succ cap prior =>
    by_cases sooner : ∃ i, i ≤ cap ∧ test i
    · obtain ⟨i,fit,works,first⟩ := prior sooner
      exact ⟨i,by omega,works,first⟩
    · obtain ⟨i,fit,works⟩ := hit
      have last : i = cap+1 := by
        by_cases small : i ≤ cap
        · exact False.elim (sooner ⟨i,small,works⟩)
        · omega
      refine ⟨i,fit,works,fun j earlier holds => ?_⟩
      exact sooner ⟨j,by omega,holds⟩

/-- Dilation is a constructive least preimage for every realizable
    output profile in the blank-context model. -/
theorem dilate_preimage (radius : Nat) (desired : Int → Bool)
    (spacing : Spaced (2*radius+1) desired) : erode radius (dilate radius desired) = desired := by
  funext y
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    cases center : desired y
    · exfalso
      have all := (erode_exact radius (dilate radius desired) y).mp yes
      have left := (dilate_exact radius desired (y-(radius : Int))).mp (all _ (Int.le_refl _) (by omega))
      have right := (dilate_exact radius desired (y+(radius : Int))).mp (all _ (by omega) (Int.le_refl _))
      obtain ⟨l,nearL,lo,litL⟩ := left
      obtain ⟨r,hi,nearR,litR⟩ := right
      have leftFits : l < y := by
        by_cases eq : l = y
        · rw [eq,center] at litL
          contradiction
        · omega
      have rightFits : y < r := by
        by_cases eq : r = y
        · rw [eq,center] at litR
          contradiction
        · omega
      have leftHit : ∃ d : Nat, d ≤ 2*radius ∧ desired (y-(d : Int)) = true := by
        refine ⟨(y-l).toNat,by omega,?_⟩
        simpa only [show y-((y-l).toNat : Int) = l by omega] using litL
      have rightHit : ∃ d : Nat, d ≤ 2*radius ∧ desired (y+(d : Int)) = true := by
        refine ⟨(r-y).toNat,by omega,?_⟩
        simpa only [show y+((r-y).toNat : Int) = r by omega] using litR
      obtain ⟨i,loFit,leftLit,leftNearest⟩ := minimum_hit _ _ leftHit
      obtain ⟨j,hiFit,rightLit,rightNearest⟩ := minimum_hit _ _ rightHit
      let a := y-(i : Int)
      let b := y+(j : Int)
      have leftLess : a < y := by
        change desired a = true at leftLit
        have distinct : a ≠ y := by intro eq; rw [eq,center] at leftLit; contradiction
        dsimp [a] at distinct ⊢
        omega
      have rightMore : y < b := by
        change desired b = true at rightLit
        have distinct : b ≠ y := by intro eq; rw [eq,center] at rightLit; contradiction
        dsimp [b] at distinct ⊢
        omega
      have gap (z : Int) (left : a < z) (right : z < b) : desired z = false := by
        by_cases lower : z ≤ y
        · have closer : (y-z).toNat < i := by dsimp [a] at left; omega
          have address : y-((y-z).toNat : Int) = z := by omega
          exact Bool.eq_false_iff.mpr (fun observed => leftNearest (y-z).toNat closer (by rwa [address]))
        · have closer : (z-y).toNat < j := by dsimp [b] at right; omega
          have address : y+((z-y).toNat : Int) = z := by omega
          exact Bool.eq_false_iff.mpr (fun observed => rightNearest (z-y).toNat closer (by rwa [address]))
      rcases spacing a b (by omega) leftLit rightLit gap with adjacent|far
      · omega
      · let z := b-(radius : Int)-1
        have bound : z ≤ y+(radius : Int) := by dsimp [z,b]; omega
        have after : y-(radius : Int) ≤ z := by dsimp [z]; omega
        obtain ⟨p,lo,hi,lit⟩ := (dilate_exact radius desired z).mp (all z after bound)
        rw [gap p (by dsimp [z] at lo; omega) (by dsimp [z] at hi; omega)] at lit
        contradiction
    · rfl
  · intro lit
    apply (erode_exact radius (dilate radius desired) y).mpr
    intro z left right
    exact (dilate_exact radius desired z).mpr ⟨y,by omega,by omega,lit⟩

theorem dilate_le_preimage (radius : Nat) (desired input : Int → Bool) (exact : erode radius input = desired)
    (y : Int) (lit : dilate radius desired y = true) : input y = true := by
  obtain ⟨x,left,right,used⟩ := (dilate_exact radius desired y).mp lit
  rw [← exact] at used
  exact (erode_exact radius input x).mp used y (by omega) (by omega)

theorem erosion_image (radius : Nat) (desired : Int → Bool) :
    (∃ input, erode radius input = desired) ↔ Spaced (2*radius+1) desired := by
  constructor
  · rintro ⟨input,rfl⟩
    exact erode_spaced radius input
  · intro fits
    exact ⟨dilate radius desired,dilate_preimage radius desired fits⟩

end CVLab.CausalColumnSeam.ExteriorCut.ColumnProfile

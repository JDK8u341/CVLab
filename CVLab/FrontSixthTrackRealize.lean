import CVLab.FrontSixthTracks
import CVLab.FrontSixthResetIndex

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

open FrontFifth.History.ShortTail (Profile profileNumber profileByNumber profileByNumber_number profileNumber_byNumber)

/-- The track key determines the interval. Only the second component
    varies with the shift count for a fixed active reset. -/
def slot (width : Nat) : Form → Track × Nat
  | .run n => (.run,width-n)
  | .tip _ s => (.tip,(profileNumber s).val)
  | .reset m s =>
    match Reset.index s.1 m with
    | none => (.dark,s.2.val)
    | some (i,a) =>
      (.flash s.1 ⟨s.2.val,by have := s.1.isLt; have := s.2.isLt; omega⟩ a,i)

/-- The triangular profile numbering puts exactly the admissible tips
    into an initial interval, including the empty interval at width zero. -/
private theorem tip_range (width : Nat) (i : Fin 28) :
    size width .tip ≤ 28 ∧
      (i.val < size width .tip ↔ (profileByNumber i).1.val < width) := by
  have table : ∀ h : Fin 8, ∀ j : Fin 28,
      h.val*(h.val+1)/2 ≤ 28 ∧
      (j.val < h.val*(h.val+1)/2 ↔ (profileByNumber j).1.val < h.val) := by decide +kernel
  have ok := table ⟨min width 7,by omega⟩ i
  have := (profileByNumber i).1.isLt
  simp only [size] at ok ⊢
  omega

theorem slot_valid (f : Form) (ok : f.Valid width) :
    (slot width f).1 ∈ tracks ∧ (slot width f).2 < size width (slot width f).1 := by
  cases f with
  | run n =>
    refine ⟨by simp [slot,tracks],?_⟩
    simp only [slot,size,Form.Valid] at ok ⊢
    omega
  | tip m s =>
    refine ⟨by simp [slot,tracks],?_⟩
    apply (tip_range width (profileNumber s)).2.mpr
    rw [profileByNumber_number]
    change m+1+s.1.val = width at ok
    omega
  | reset m s =>
    have last := s.2.isLt
    have short := s.1.isLt
    simp only [Form.Valid] at ok
    rw [slot]
    cases hit : Reset.index s.1 m with
    | none =>
      refine ⟨by simp [tracks],?_⟩
      simp only [size,if_pos (by omega : 8 ≤ width)]
      omega
    | some data =>
      obtain ⟨i,a⟩ := data
      obtain ⟨allowed,length,_,le,_⟩ := Reset.index_at hit
      simp only [flash_mem,size]
      exact ⟨⟨by omega,allowed⟩,by omega⟩

/-- Deterministic representatives. The truncations affect only
    out-of-range requests. -/
def realize (width : Nat) : Track × Nat → Form
  | (.run,i) => .run (width-i)
  | (.tip,i) =>
    let s := profileByNumber ⟨i%28,by omega⟩
    .tip (width-1-s.1.val) s
  | (.dark,i) => .reset 0 ⟨6,⟨i%7,Nat.mod_lt _ (by decide : 0 < 7)⟩⟩
  | (.flash h k a,i) =>
    .reset (8*i+a) ⟨h,⟨min k.val h.val,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩⟩

theorem realize_valid {width : Nat} (x : Track × Nat)
    (ok : x.1 ∈ tracks ∧ x.2 < size width x.1) :
    (realize width x).Valid width ∧ slot width (realize width x) = x := by
  obtain ⟨key,i⟩ := x
  cases key with
  | run =>
    simp only [size] at ok
    simp only [realize,Form.Valid,slot,Prod.mk.injEq,true_and]
    omega
  | tip =>
    let j : Fin 28 := ⟨i%28,by omega⟩
    obtain ⟨bound,inside⟩ := tip_range width j
    have lt : i < size width .tip := ok.2
    have original : j.val = i := Nat.mod_eq_of_lt (by omega)
    have fits := inside.mp (original.symm ▸ lt)
    change width-1-(profileByNumber j).1.val+1+(profileByNumber j).1.val = width ∧
      (Track.tip,(profileNumber (profileByNumber j)).val) = (.tip,i)
    rw [profileNumber_byNumber,original]
    exact ⟨by omega,rfl⟩
  | dark =>
    have bound : i < (if 8 ≤ width then 7 else 0) := ok.2
    have none : Reset.index 6 0 = none := by decide +kernel
    simp only [realize,Form.Valid,slot,none,Prod.mk.injEq,true_and]
    split at bound <;> omega
  | flash h k a =>
    simp only [size,flash_mem] at ok
    obtain ⟨⟨le,allowed⟩,lt⟩ := ok
    have hit := Reset.index_rep allowed i
    have lower := (Reset.index_at hit).2.2.2.2.1
    simp only [realize,Form.Valid,slot,hit,Nat.min_eq_left le,Fin.eta]
    exact ⟨⟨by omega,by omega⟩,trivial⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

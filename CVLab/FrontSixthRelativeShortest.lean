import CVLab.FrontSixthRelativeAction
import CVLab.FrontSixthRelativeOpen

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative

open FrontFifth.History.ShortTail (Profile)

/-- The smallest physical span of a realizable relative action. -/
def Key.minWidth : Key → Nat
  | .shift n => n
  | .suffix n => n+1
  | .tip m h _ => m+1+h
  | .reset _ none => 8
  | .reset _ (some (h,i,a)) => 8*i+a+h.val+2

private def shape (h : Fin 7) (k : Nat) : Profile :=
  ⟨h,⟨min k h.val,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩⟩

/-- A dark reset can use a single leading dead cell and seven more
    positions. An active reset uses its first possible leading length
    in the corresponding eight-cell band. -/
def Key.representative : Key → Form
  | .shift n | .suffix n => .run n
  | .tip m h k => .tip m (shape ⟨min h 6,by omega⟩ k)
  | .reset k none => .reset 0 (shape 6 k)
  | .reset k (some (h,i,a)) => .reset (8*i+a) (shape h k)

theorem minimum_spec (f : Form) (ok : f.Valid width) :
    let k := keyAt width f
    k.minWidth ≤ width ∧ k.representative.Valid k.minWidth ∧
      keyAt k.minWidth k.representative = k := by
  cases f with
  | run n =>
    simp only [keyAt,Form.Valid] at ok ⊢
    split
    · simp only [Key.minWidth,Key.representative,Form.Valid,keyAt,if_true]
      exact ⟨ok.1,⟨Nat.le_refl _,.inr trivial⟩,trivial⟩
    · simp only [Key.minWidth,Key.representative,Form.Valid,keyAt,if_neg (by omega : n ≠ n+1)]
      exact ⟨by omega,⟨by omega,.inl (by omega)⟩,trivial⟩
  | tip m s =>
    have small : s.1.val ≤ 6 := Nat.le_of_lt_succ s.1.isLt
    have last : s.2.val ≤ s.1.val := Nat.le_of_lt_succ s.2.isLt
    simp only [Form.Valid] at ok
    simp only [keyAt,Key.minWidth,Key.representative,Form.Valid,shape,Nat.min_eq_left small,
      Nat.min_eq_left last,ok,Nat.le_refl,and_self]
  | reset m s =>
    have small := s.1.isLt
    have last : s.2.val ≤ s.1.val := Nat.le_of_lt_succ s.2.isLt
    simp only [Form.Valid] at ok
    rw [keyAt,Reset.stamp]
    cases hit : Reset.index s.1 m with
    | none =>
      have dark : Reset.index 6 0 = none := by decide +kernel
      have last6 : s.2.val ≤ 6 := by omega
      simp only [Option.map,Key.minWidth,Key.representative,Form.Valid,keyAt,shape,Reset.stamp,dark]
      refine ⟨by omega,by decide,?_⟩
      exact congrArg (fun k => Key.reset k none) (Nat.min_eq_left last6)
    | some ix =>
      obtain ⟨i,a⟩ := ix
      obtain ⟨allowed,len,_,le,lo,_⟩ := Reset.index_at hit
      simp only [Option.map,Key.minWidth,Key.representative,Form.Valid,keyAt,shape,Reset.stamp,
        Reset.index_rep allowed i,Nat.min_eq_left last]
      exact ⟨by omega,⟨by omega,by omega⟩,trivial⟩

private def packForm (width : Nat) (f : Form) (ok : f.Valid width) : Word :=
  ⟨width,⟨number f,number_bound f ok⟩,by rw [unpack_number _ ok]; exact ok⟩

/-- Keep all cut-relative observations and discard unused displacement. -/
def shortest (a : Word) : Word :=
  packForm (name a).minWidth (name a).representative (minimum_spec a.form a.valid).2.1

theorem shortest_width (a : Word) : (shortest a).width = (name a).minWidth := rfl

theorem shortest_form (a : Word) : (shortest a).form = (name a).representative :=
  unpack_number _ (minimum_spec a.form a.valid).2.1

theorem name_shortest (a : Word) : name (shortest a) = name a := by
  rw [name,shortest_width,shortest_form]
  exact (minimum_spec a.form a.valid).2.2

theorem shortest_equiv (a : Word) : Equiv (shortest a) a :=
  (name_eq _ _).mp (name_shortest a)

theorem shortest_le (a : Word) : (shortest a).width ≤ a.width :=
  (minimum_spec a.form a.valid).1

theorem shortest_eq {a b : Word} : shortest a = shortest b ↔ Equiv a b := by
  rw [← name_eq]
  constructor
  · intro same
    rw [← name_shortest a,← name_shortest b,same]
  · intro same
    have pack_eq (k l : Key) (ok : k.representative.Valid k.minWidth)
        (valid : l.representative.Valid l.minWidth) (eq : k = l) :
        packForm k.minWidth k.representative ok = packForm l.minWidth l.representative valid := by
      subst l
      rfl
    exact pack_eq _ _ _ _ same

theorem shortest_min (same : Equiv a b) : (shortest a).width ≤ b.width := by
  rw [shortest_eq.mpr same]
  exact shortest_le b

theorem shortest_idempotent (a : Word) : shortest (shortest a) = shortest a :=
  shortest_eq.mpr (shortest_equiv a)

theorem shortest_append (a b : Word) :
    shortest ((shortest a).append (shortest b)) = shortest (a.append b) :=
  shortest_eq.mpr (Equiv.append (shortest_equiv a) (shortest_equiv b))

theorem shortest_power (a : Word) (n : Nat) :
    shortest ((shortest a).power n) = shortest (a.power n) :=
  shortest_eq.mpr (Equiv.power (shortest_equiv a) n)

/-- A shift or an open tip fixes the whole span. A terminal suffix or
    reset permits every larger placement. -/
def Key.Fits (w : Nat) (k : Key) : Prop :=
  match k with
  | .shift .. | .tip .. => k.minWidth = w
  | .suffix .. | .reset .. => k.minWidth ≤ w

instance (k : Key) (w : Nat) : Decidable (k.Fits w) := by
  cases k <;> unfold Key.Fits <;> infer_instance

theorem name_fits_iff (a : Word) (w : Nat) :
    (name a).Fits w ↔ (shortest a).width ≤ w ∧ (Open.IsOpen a.width a.form → w = a.width) := by
  rw [shortest_width,name]
  have valid : a.form.Valid a.width := a.valid
  generalize a.form = f at valid ⊢
  cases f with
  | run n =>
    by_cases full : n = a.width
    · simp only [keyAt,if_pos full,Key.Fits,Key.minWidth,Open.IsOpen]
      omega
    · simp only [keyAt,if_neg full,Key.Fits,Key.minWidth,Open.IsOpen]
      omega
  | tip m s =>
    change m+1+s.1.val = a.width at valid
    simp only [keyAt,Key.Fits,Key.minWidth,Open.IsOpen,true_implies]
    omega
  | reset => simp only [keyAt,Key.Fits,Open.IsOpen,false_implies,and_true]

theorem name_fits (a : Word) : (name a).Fits a.width :=
  (name_fits_iff a _).mpr ⟨shortest_le a,fun _ => rfl⟩

theorem representative_at (a : Word) {w : Nat} (fits : (name a).Fits w) :
    (name a).representative.Valid w ∧ keyAt w (name a).representative = name a := by
  have shortest : (name a).representative.Valid (name a).minWidth ∧
      keyAt (name a).minWidth (name a).representative = name a := (minimum_spec a.form a.valid).2
  generalize name a = k at fits shortest ⊢
  cases k with
  | shift n => exact (show (Key.shift n).minWidth = w from fits) ▸ shortest
  | tip m h k => exact (show (Key.tip m h k).minWidth = w from fits) ▸ shortest
  | suffix n =>
    change n+1 ≤ w at fits
    have ok : n ≤ n+1 ∧ (7 ≤ n ∨ n = n+1) := shortest.1
    refine ⟨⟨by omega,.inl (by omega)⟩,?_⟩
    exact if_neg (by omega : n ≠ w)
  | reset k tag =>
    cases tag with
    | none => exact ⟨⟨shortest.1.1,Nat.lt_of_lt_of_le shortest.1.2 fits⟩,shortest.2⟩
    | some data =>
      obtain ⟨h,i,x⟩ := data
      exact ⟨⟨shortest.1.1,Nat.lt_of_lt_of_le shortest.1.2 fits⟩,shortest.2⟩

/-- Realize a prescribed admissible span directly, without materializing
    a padding string or searching for an equivalent input. -/
def place (a : Word) (w : Nat) (fits : (name a).Fits w) : Word :=
  packForm w (name a).representative (representative_at a fits).1

theorem place_width (a : Word) (w : Nat) (fits : (name a).Fits w) :
    (place a w fits).width = w := rfl

theorem place_form (a : Word) (w : Nat) (fits : (name a).Fits w) :
    (place a w fits).form = (name a).representative :=
  unpack_number _ (representative_at a fits).1

theorem place_equiv (a : Word) (w : Nat) (fits : (name a).Fits w) :
    Equiv (place a w fits) a := by
  apply (name_eq _ _).mp
  rw [name,place_width,place_form]
  exact (representative_at a fits).2

/-- The feasible span set is exactly a singleton or an upper ray. -/
theorem realizable (a : Word) (w : Nat) :
    (∃ b : Word, b.width = w ∧ Equiv b a) ↔ (name a).Fits w := by
  constructor
  · rintro ⟨b,rfl,same⟩
    rw [← (name_eq b a).mpr same]
    exact name_fits b
  · intro fits
    exact ⟨place a w fits,rfl,place_equiv a w fits⟩

/-- The same criterion holds for actual finite inputs, even when
    arbitrarily many blocks are allowed in candidate realizations. -/
theorem realizable_input (input : Input) (w : Nat) :
    (∃ other : Input, FrontStream.span other = w ∧
      ∀ rule t, 60 ≤ t → ∀ past future j,
        read rule t other past future j = read rule t input past future j) ↔
      (name (encode input)).Fits w := by
  constructor
  · rintro ⟨other,len,same⟩
    exact (realizable (encode input) w).mp ⟨encode other,len,(inputs _ _).mpr same⟩
  · intro fits
    let a := place (encode input) w fits
    have replay : Equiv (encode a.replay) a := by
      intro rule t q late code
      change (encode a.replay).apply q late code = a.apply q late code
      rw [apply_encode,a.apply_replay]
    exact ⟨a.replay,a.span,(inputs _ _).mp (Equiv.trans replay (place_equiv _ _ fits))⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative

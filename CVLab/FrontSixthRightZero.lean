import CVLab.FrontSixthDisplacement

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal

/-- The cut after z forgets every prefix. -/
def RightZero (z : Nat) : Prop := ∀ x, append x z = z

theorem rightZero_ordinal (a : Word) :
    RightZero (ordinal a) ↔ ¬ Open.IsOpen a.width a.form := by
  constructor
  · intro zero opened
    let p := encode [⟨true,1⟩]
    have eq := zero (ordinal p)
    rw [append_ordinal,exact] at eq
    have len := congrArg Word.width (rigid (Equiv.symm eq) opened)
    rw [Word.append_width,show p.width = 1 from rfl] at len
    omega
  · intro closed x
    conv => lhs; arg 1; rw [← ordinal_restore x]
    rw [append_ordinal,exact]
    intro rule t q late code
    change ((restore x).append a).apply q late code = a.apply q late code
    rw [Word.apply_append]
    change a.form.effect q late a.width _ = a.form.effect q late a.width _
    generalize a.form = f at closed ⊢
    cases f with
    | run n =>
      change n ≠ a.width at closed
      simp only [Form.effect,if_neg closed]
    | tip => exact False.elim (closed trivial)
    | reset => rfl

theorem rightZero_iff (z : Nat) :
    RightZero z ↔ ¬ Open.IsOpen (restore z).width (restore z).form := by
  have h := rightZero_ordinal (restore z)
  rwa [ordinal_restore] at h

instance (z : Nat) : Decidable (RightZero z) :=
  decidable_of_iff _ (rightZero_iff z).symm

/-- The algebra alone determines which span sets are unbounded. -/
theorem lift_iff (z w : Nat) :
    (lift? z w).isSome ↔ if RightZero z then locate z ≤ w else w = locate z := by
  rw [lift_some_iff,name_fits_iff,shortest_width,restore_min]
  simp only [rightZero_iff,restore_width]
  by_cases h : Open.IsOpen (locate z) (restore z).form
  · simp only [h,not_true_eq_false,if_false,true_implies,restore_width]
    omega
  · simp [h,restore_width]

theorem rightZero_min (h : RightZero z) : 8 ≤ locate z := by
  have closed := (rightZero_iff _).mp h
  have ok : (restore z).form.Valid (restore z).width := (restore z).valid
  rw [restore_width] at closed ok
  generalize (restore z).form = f at closed ok
  cases f <;> simp only [Form.Valid,Open.IsOpen] at ok closed <;> first | omega | exact False.elim (closed trivial)

theorem rightZero_eight : ∃ z, RightZero z ∧ locate z = 8 := by
  let f := Form.reset 0 ⟨6,0⟩
  have ok : f.Valid 8 := by unfold f Form.Valid; decide
  let a : Word := ⟨8,⟨number f,number_bound _ ok⟩,by rw [unpack_number _ ok]; exact ok⟩
  have shape : a.form = f := unpack_number _ ok
  have h : RightZero (ordinal a) := by rw [rightZero_ordinal,shape]; exact id
  have lo := rightZero_min h
  have hi : locate (ordinal a) ≤ 8 := by rw [locate_ordinal]; exact shortest_le a
  exact ⟨_,h,Nat.le_antisymm hi lo⟩

/-- Any additive natural-valued invariant on relative actions vanishes. -/
theorem additive_trivial (d : Nat → Nat) (add : ∀ x y, d (append x y) = d x + d y) (x : Nat) :
    d x = 0 := by
  obtain ⟨z,h,_⟩ := rightZero_eight
  have e := add x z
  rw [h x] at e
  omega

/-- No choice of a placement for each relative code commutes with all appends. -/
theorem no_section :
    ¬ ∃ j : Nat → Nat, (∀ x, forget (j x) = x) ∧
      ∀ x y, j (append x y) = Dense.Layout.append (j x) (j y) := by
  rintro ⟨j,section',morphism⟩
  obtain ⟨z,_,len⟩ := rightZero_eight
  have vanished : distance (j z) = 0 :=
    additive_trivial (fun x => distance (j x)) (fun x y => by dsimp only; rw [morphism,distance_append]) z
  have lo := locate_le (j z)
  rw [section',len,vanished] at lo
  omega

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal

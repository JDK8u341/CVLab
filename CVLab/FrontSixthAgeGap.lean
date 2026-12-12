import CVLab.FrontSixthAgeTests

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

namespace Obstruction

private def realize (f : Form) (ok : f.Valid width) : Word :=
  ⟨width,⟨number f,number_bound _ ok⟩,by rw [unpack_number _ ok]; exact ok⟩

private theorem realize_form (ok : f.Valid width) : (realize f ok).form = f :=
  unpack_number f ok

private theorem distinguish (complete : Determines width tests)
    (ok : f.Valid width) (valid : g.Valid width)
    (distinct : Dense.slot width f ≠ Dense.slot width g)
    (early : ∀ rule t, 2*t < width → EqualAt width f g rule t) :
    ∃ t ∈ tests, 60 ≤ t ∧ width ≤ 2*t := by
  apply Classical.byContradiction
  intro missed
  have same : (realize f ok).Eqv (realize g valid) := by
    apply complete _ _ rfl rfl
    intro t mem rule q late past future offset
    have small : 2*t < width := Nat.lt_of_not_ge fun ge => missed ⟨t,mem,late,ge⟩
    rw [Word.decode,Word.decode,Word.apply,Word.apply,realize_form,realize_form]
    exact congrArg (fun c => q.catalog.decode late c future offset)
      (early rule t small q late _)
  have eq := ((Dense.eqv_slot _ _).mp same).2
  rw [realize_form,realize_form] at eq
  exact distinct eq

/-- A full live run and the same run with its first cell dead have
    already saturated whenever 2t < width. Their distinct slots force a
    further test outside all the required centers. Below width eight,
    any admissible age is already large enough. -/
theorem required_late (complete : Determines width tests) (pos : 0 < width) :
    ∃ t ∈ tests, 60 ≤ t ∧ width ≤ 2*t := by
  have full : (Form.run width).Valid width := ⟨Nat.le_refl _,Or.inr rfl⟩
  by_cases large : 8 ≤ width
  · have shorter : (Form.run (width-1)).Valid width := ⟨by omega,Or.inl (by omega)⟩
    apply distinguish complete full shorter
    · simp only [Dense.slot,ne_eq,Prod.mk.injEq]
      omega
    intro rule t small q late code
    rw [Form.effect,Form.effect,if_pos rfl,if_neg (by omega : width-1 ≠ width),
      q.full_live_constant late _ (by omega)]
    apply congrArg Sum.inl
    apply Fin.ext
    change 2*t-7 = min (2*t) (width-1)-7
    omega
  · have tip : (Form.tip (width-1) ⟨0,⟨0,by decide⟩⟩).Valid width := by
      change width-1+1+0 = width
      omega
    apply distinguish complete full tip (by simp [Dense.slot])
    intro rule t small q late
    omega

/-- The consecutive candidate ages start at 61. Every fourth age is
    skipped. Only centers satisfying the strict fit test are counted. -/
def centers (width : Nat) : Nat :=
  let k := (width-121)/2
  k-k/4

def centerAt (j : Nat) := center (j/3) ⟨j%3,Nat.mod_lt _ (by decide)⟩

theorem centers_exact (width j : Nat) : j < centers width ↔ 2*centerAt j < width := by
  simp only [centers,centerAt,center]
  omega

/-- Count all fitting centers, including an incomplete final triple,
    and one further late age. The tests may have duplicates. -/
theorem lower_late (complete : Determines width tests) (pos : 0 < width) :
    centers width + 1 ≤ tests.length := by
  obtain ⟨t,mem,_,high⟩ := required_late complete pos
  let xs := (List.range (centers width)).map centerAt
  have small : ∀ v ∈ xs, 2*v < width := by
    intro v member
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp member
    exact (centers_exact width j).mp (List.mem_range.mp hj)
  have unique : (t :: xs).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨fun h => (Nat.not_lt.mpr high) (small t h),List.pairwise_map.mpr ?_⟩
    apply List.nodup_range.imp
    intro i j ne eq
    apply ne
    change centerAt i = centerAt j at eq
    simp only [centerAt,center] at eq
    omega
  have members : ∀ v ∈ t :: xs, v ∈ tests := by
    intro v member
    rcases List.mem_cons.mp member with rfl | hv
    · exact mem
    have fits := small v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    exact required complete _ _ fits
  simpa only [xs,List.length_cons,List.length_map,List.length_range] using
    nodup_length_of_subset _ _ unique members

end Obstruction

/-- The width-only schedule uses at most six more list entries than
    any determining schedule of the same width, including width zero. -/
theorem Dense.schedule_gap (complete : Obstruction.Determines width times) :
    (schedule width).length ≤ times.length + 6 := by
  rw [schedule_length]
  by_cases pos : 0 < width
  · have bound := Obstruction.lower_late complete pos
    dsimp only [Obstruction.centers] at bound
    omega
  · omega

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

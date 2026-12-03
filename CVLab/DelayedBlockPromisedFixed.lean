import CVLab.DelayedBlockPromisedLower

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.ProbeComplexity

/-- A Boolean reading cannot distinguish three phases of one active name. -/
private theorem two_phases_agree (read : Fin 3 → Bool) :
    ∃ s t : Fin 3, s ≠ t ∧ read s = read t := by
  by_cases first : read 0 = read 1
  · exact ⟨0,1,by decide,first⟩
  by_cases second : read 0 = read 2
  · exact ⟨0,2,by decide,second⟩
  refine ⟨1,2,by decide,?_⟩
  cases h₀ : read 0 <;> cases h₁ : read 1 <;> cases h₂ : read 2 <;> simp_all

private theorem singleton_phases_distinct {high : Bool} (atlas : Atlas high) (i : Fin n)
    (s t : Fin 3) (different : s ≠ t) :
    renderRule atlas (singleton i) s.val ≠ renderRule atlas (singleton i) t.val := by
  intro same
  obtain clocks | dark := ((renderRule_crossTime_eq_iff atlas _ _ _ _).mp same).2
  · apply different
    apply Fin.ext
    have hs := s.isLt
    have ht := t.isLt
    omega
  · have lit := (member_singleton i i).mpr rfl
    rw [dark] at lit
    contradiction

/-- For every short fixed schedule, even the three phases of a single
    suitable active name cannot all be distinguished by its readings. -/
theorem short_fixed_singleton_phases {high : Bool} (atlas : Atlas high) (n : Nat) (qs : List Point)
    (short : qs.length < 2*n) : ∃ (i : Fin n) (s t : Fin 3),
      qs.map (renderRule atlas (singleton i) s.val) = qs.map (renderRule atlas (singleton i) t.val) ∧
      renderRule atlas (singleton i) s.val ≠ renderRule atlas (singleton i) t.val := by
  let owner := pointOwner high n
  obtain ⟨i,few⟩ := exists_sparse_owner owner 2 qs short
  have listed (p : Point) (mem : p ∈ qs) (owned : owner p = some i) :
      p ∈ qs.filter (fun q => decide (owner q = some i)) := List.mem_filter.mpr ⟨mem,by simp [owned]⟩
  have collide (s t : Fin 3) (different : s ≠ t)
      (ownedSame : ∀ p ∈ qs, owner p = some i →
        renderRule atlas (singleton i) s.val p = renderRule atlas (singleton i) t.val p) :
      qs.map (renderRule atlas (singleton i) s.val) = qs.map (renderRule atlas (singleton i) t.val) ∧
        renderRule atlas (singleton i) s.val ≠ renderRule atlas (singleton i) t.val := by
    refine ⟨List.map_congr_left fun p hp => ?_,singleton_phases_distinct atlas i s t different⟩
    by_cases h : owner p = some i
    · exact ownedSame p hp h
    · exact (singleton_dark_of_owner_ne atlas i s.val p h).trans (singleton_dark_of_owner_ne atlas i t.val p h).symm
  cases hits : qs.filter (fun p => decide (owner p = some i)) with
  | nil =>
    refine ⟨i,0,1,collide 0 1 (by decide) (fun p hp h => ?_)⟩
    have impossible := listed p hp h
    simp [hits] at impossible
  | cons q tail =>
    cases tail with
    | nil =>
      obtain ⟨s,t,different,same⟩ := two_phases_agree (fun u => renderRule atlas (singleton i) u.val q)
      refine ⟨i,s,t,collide s t different (fun p hp h => ?_)⟩
      have eq : p = q := by simpa [hits] using listed p hp h
      exact eq ▸ same
    | cons r rest =>
      simp [hits] at few
      omega

/-- Exact fixed-schedule budget even when promised at least one active
    name. The upper bound also handles the empty plane. -/
theorem promised_fixed_budget_iff {high : Bool} (atlas : Atlas high) (n budget : Nat) :
    (∃ qs : List Point, qs.length ≤ budget ∧ ∀ (a b : Slice n) (s t : Nat),
      (∃ i, member a i = true) → (∃ j, member b j = true) →
      qs.map (renderRule atlas a s) = qs.map (renderRule atlas b t) →
      renderRule atlas a s = renderRule atlas b t) ↔ 2*n ≤ budget := by
  constructor
  · rintro ⟨qs,size,separates⟩
    apply Nat.le_of_not_gt
    intro short
    obtain ⟨i,s,t,same,ne⟩ := short_fixed_singleton_phases atlas n qs (by omega)
    have nonempty : ∃ j, member (singleton i) j = true := ⟨i,(member_singleton i i).mpr rfl⟩
    exact ne (separates _ _ _ _ nonempty nonempty same)
  · intro enough
    exact ⟨probeSites high n,(probeSites_length high n).symm ▸ enough,
      fun a b s t _ _ => (probeSites_complete atlas a b s t).mp⟩

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.ProbeComplexity

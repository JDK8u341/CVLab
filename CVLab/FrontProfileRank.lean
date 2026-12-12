import CVLab.FrontShortTailPhase

namespace CVLab.FrontFifth.History.ShortTail

/-- Earlier elapsed lengths contribute 1 + 2 + ... + h profiles. -/
def profileNumber (p : Profile) : Fin 28 :=
  let h := p.1.val
  ⟨h*(h+1)/2+p.2.val,by
    have bound : ∀ elapsed : Fin 7, elapsed.val*(elapsed.val+1)/2+elapsed.val < 28 := by decide +kernel
    have := bound p.1
    have := p.2.isLt
    dsimp only [h]
    omega⟩

private def profileTable : Vector Profile 28 :=
  ⟨profiles.toArray,by rw [List.size_toArray,profiles_length]⟩

def profileByNumber (i : Fin 28) : Profile := profileTable[i.val]

theorem profileByNumber_number (p : Profile) : profileByNumber (profileNumber p) = p := by
  have roundtrip : ∀ h : Fin 7, ∀ k : Fin (h.val+1),
      let recovered := profileByNumber (profileNumber ⟨h,k⟩)
      recovered.1 = h ∧ recovered.2.val = k.val := by decide +kernel
  obtain ⟨h,k⟩ := p
  have same := roundtrip h k
  dsimp only at same
  generalize profileByNumber (profileNumber ⟨h,k⟩) = q at same ⊢
  obtain ⟨h',k'⟩ := q
  change h' = h ∧ k'.val = k.val at same
  obtain ⟨rfl,eq⟩ := same
  rw [Fin.ext eq]

theorem profileNumber_byNumber (i : Fin 28) : profileNumber (profileByNumber i) = i := by
  revert i
  decide +kernel

end CVLab.FrontFifth.History.ShortTail

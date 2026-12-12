import CVLab.FrontSixthResetClass
import CVLab.FrontSixthTipClass
import CVLab.FrontSixthTrackRealize

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

open FrontFifth.History (phaseOf)
open FrontFifth.History.ShortTail (Profile output profileByNumber_number)

theorem reset_at (late : 60 ≤ t) :
    EqualAt width (.reset m s) (.reset n u) rule t ↔ Reset.trace m s rule t = Reset.trace n u rule t := by
  constructor
  · intro same
    let q := BlockProgram.prepare (t := t) (Compiled.prepare rule (phaseOf t))
    have eq := same q late (.inl ⟨0,by omega⟩)
    rw [Form.effect,Form.effect] at eq
    have keys := congrArg q.catalog.entry (Sum.inr.inj eq)
    rw [q.catalog.entry_index,q.catalog.entry_index] at keys
    exact keys
  · intro same q _ code
    rw [Form.effect,Form.effect]
    apply congrArg Sum.inr
    apply q.catalog.entry_injective
    rw [q.catalog.entry_index,q.catalog.entry_index]
    exact same

theorem reset_slot (width m n : Nat) (s u : Profile) :
    slot width (.reset m s) = slot width (.reset n u) ↔
      s.2.val = u.2.val ∧ Reset.stamp s.1 m = Reset.stamp u.1 n := by
  unfold Reset.stamp
  rw [slot,slot]
  cases Reset.index s.1 m with
  | none => cases Reset.index u.1 n <;> simp
  | some p =>
    obtain ⟨i,a⟩ := p
    cases Reset.index u.1 n with
    | none => simp
    | some p =>
      obtain ⟨j,b⟩ := p
      simp only [Prod.mk.injEq,Track.flash.injEq,Fin.mk.injEq,Option.map,Option.some.injEq]
      constructor
      · rintro ⟨⟨h,k,d⟩,e⟩; exact ⟨k,h,e,d⟩
      · rintro ⟨k,h,e,d⟩; exact ⟨⟨h,k,d⟩,e⟩

private theorem run_tip (ok : (Form.run p).Valid width) (valid : (Form.tip m s).Valid width) :
    ¬ EqualAt width (.run p) (.tip m s) false (probeAge width) := by
  intro same
  have eq := same.last ok valid
  have := s.1.isLt
  have := s.2.isLt
  simp only [Form.Valid,Form.last] at eq ok valid
  omega

private theorem run_reset (ok : (Form.run p).Valid width) (valid : (Form.reset m s).Valid width) :
    ¬ EqualAt width (.run p) (.reset m s) false (probeAge width) := by
  intro same
  have eq := same.last ok valid
  have := s.1.isLt
  have := s.2.isLt
  simp only [Form.Valid,Form.last] at eq ok valid
  omega

/-- A single age for any pair involving a run or an open tip. For two
    resets choose the four ages of their later final window. -/
def tests (width : Nat) : Form → Form → List Nat
  | .reset m s,.reset n u =>
    (List.finRange 4).map fun r => 60+4*Reset.batch s.1 u.1 m n+r.val
  | _,_ => [probeAge width]

theorem tests_bound (width : Nat) (f g : Form) :
    (tests width f g).length ≤ 4 ∧ ∀ t ∈ tests width f g, 60 ≤ t := by
  have := (probeAge_large width).1
  cases f <;> cases g <;> simp [tests,this]
  intros
  omega

private theorem paired_resets
    (same : ∀ t ∈ tests width (.reset m s) (.reset n u), ∀ rule,
      EqualAt width (.reset m s) (.reset n u) rule t) :
    slot width (.reset m s) = slot width (.reset n u) := by
  let b := Reset.batch s.1 u.1 m n
  have joint (rule : Bool) (r : Fin 4) :
      Reset.trace m s rule (60+4*b+r.val) = Reset.trace n u rule (60+4*b+r.val) := by
    apply (reset_at (width := width) (by omega)).mp
    exact same _ (List.mem_map.mpr ⟨r,mem_finRange _,rfl⟩) rule
  apply (reset_slot _ _ _ _ _).mpr
  refine ⟨congrArg (fun sig : Signature => sig.1.val) (joint false 0),Reset.stamp_of_sample _ _ _ _ ?_⟩
  apply congrArg Reset.sample
  funext rule r
  have w := congrArg Prod.snd (joint rule r)
  rw [Reset.trace_window,Reset.trace_window] at w
  exact w

theorem slot_of_tests (ok : f.Valid width) (valid : g.Valid width)
    (same : ∀ t ∈ tests width f g, ∀ rule, EqualAt width f g rule t) :
    slot width f = slot width g := by
  cases f <;> cases g
  · have eq := (same _ List.mem_cons_self false).last ok valid
    simp only [Form.last] at eq
    rw [slot,slot,eq]
  · exact False.elim (run_tip ok valid (same _ List.mem_cons_self false))
  · exact False.elim (run_reset ok valid (same _ List.mem_cons_self false))
  · exact False.elim (run_tip valid ok (same _ List.mem_cons_self false).symm)
  · rw [slot,slot,tip_eq ok valid (same _ List.mem_cons_self false)]
  · exact False.elim (tip_ne_reset ok valid (same _ List.mem_cons_self false))
  · exact False.elim (run_reset valid ok (same _ List.mem_cons_self false).symm)
  · exact False.elim (tip_ne_reset valid ok (same _ List.mem_cons_self false).symm)
  · exact paired_resets same

theorem slot_sound (ok : f.Valid width) (valid : g.Valid width)
    (same : slot width f = slot width g) (rule : Bool) (t : Nat) : EqualAt width f g rule t := by
  cases f with
  | run p =>
    cases g with
    | run n =>
      simp only [Form.Valid,slot,Prod.mk.injEq] at ok valid same
      rw [show p = n by omega]
      exact fun _ _ _ => rfl
    | tip => simp [slot] at same
    | reset => rw [slot,slot] at same; split at same <;> simp at same
  | tip m s =>
    cases g with
    | run => simp [slot] at same
    | tip n u =>
      have profiles := congrArg Prod.snd same
      have equal : s = u := by
        rw [← profileByNumber_number s,← profileByNumber_number u]
        exact congrArg _ (Fin.ext profiles)
      subst u
      simp only [Form.Valid] at ok valid
      rw [show m = n by omega]
      exact fun _ _ _ => rfl
    | reset => rw [slot,slot] at same; split at same <;> simp at same
  | reset m s =>
    cases g with
    | run | tip => rw [slot,slot] at same; split at same <;> simp at same
    | reset n u =>
      intro q late code
      have eq := (Reset.trace_iff m n s u).mpr ((reset_slot _ _ _ _ _).mp same)
      exact (reset_at late).mpr (eq rule t late) q late code

/-- The dense slot is the exact observational quotient. -/
theorem eqv_slot (a b : Word) :
    a.Eqv b ↔ a.width = b.width ∧ slot a.width a.form = slot a.width b.form := by
  constructor
  · intro same
    have ok : b.form.Valid a.width := same.1.symm ▸ (show b.form.Valid b.width from b.valid)
    refine ⟨same.1,slot_of_tests a.valid ok ?_⟩
    intro t _ rule q late code
    have eq := same.2 q late code
    rw [Word.apply,Word.apply,← same.1] at eq
    exact eq
  · rintro ⟨width,same⟩
    have ok : b.form.Valid a.width := width.symm ▸ (show b.form.Valid b.width from b.valid)
    refine ⟨width,?_⟩
    intro rule t q late code
    rw [Word.apply,Word.apply,← width]
    exact slot_sound a.valid ok same rule t q late code

def equivalent (a b : Word) : Bool :=
  decide (a.width = b.width ∧ slot a.width a.form = slot a.width b.form)

theorem equivalent_iff (a b : Word) : equivalent a b = true ↔ a.Eqv b := by
  rw [equivalent,decide_eq_true_eq,eqv_slot]

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

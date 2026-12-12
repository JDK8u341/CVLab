import CVLab.FrontSixthAgeTests

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative

open FrontFifth.History (phaseOf SegmentForm)
open FrontFifth.History.ShortTail (Profile output)

/-- One common live suffix, chosen using only the left leading length
    modulo eight. Its length is in 104..111 at every supported age. -/
def align (m : Nat) := 111-m%8

def alignedCode (rule : Bool) (m : Nat) (late : 60 ≤ t) : CompactCode rule t :=
  .inl ⟨align m-7,by unfold align; omega⟩

/-- With this incoming code, either tip acts as a reset, even if their
    spans differ. Both tips use the same choice of m. -/
theorem aligned_effect (q : BlockProgram rule t) (late : 60 ≤ t) (w m n : Nat) (u : Profile) :
    (Form.tip n u).effect q late w (alignedCode rule m late) =
      .inr (q.catalog.index (output u (2*t-1-(align m+n)))) := by
  have short : u.bits.length ≤ 6 := by rw [u.bits_length]; exact Nat.le_of_lt_succ u.1.isLt
  let i : Fin (2*t-6) := ⟨align m-7,by unfold align; omega⟩
  have act := six_mixed_long_phase q late n u.bits short i
  rw [u.realized,show SegmentForm.center t n - i.val = 2*t-1-(align m+n) by
    dsimp only [i,SegmentForm.center,align]
    omega] at act
  exact act

/-- Length 111 is allowed for every elapsed tail and has no other
    preimage under normalization. This recovers the full leading length. -/
theorem stamp_111 (hit : k = 8*i+111) (same : Reset.stamp h k = Reset.stamp j l) :
    k = l ∧ h = j := by
  have all : ∀ x : Fin 7, Reset.allowed x 111 := by decide +kernel
  have left : Reset.index h k = some (i,111) := hit.symm ▸ Reset.index_rep (all h) i
  unfold Reset.stamp at same
  rw [left] at same
  cases right : Reset.index j l with
  | none => rw [right] at same; contradiction
  | some data =>
    obtain ⟨b,a⟩ := data
    simp only [right,Option.map,Option.some.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl⟩ := same
    obtain ⟨_,len,normal,_⟩ := Reset.index_at right
    unfold Reset.norm at normal
    exact ⟨by split at normal <;> omega,rfl⟩

theorem aligned_stamp (m n : Nat) (h j : Fin 7)
    (same : Reset.stamp h (align m+m) = Reset.stamp j (align m+n)) : m = n ∧ h = j := by
  have hit : align m+m = 8*(m/8)+111 := by unfold align; omega
  obtain ⟨len,eq⟩ := stamp_111 hit same
  exact ⟨Nat.add_left_cancel len,eq⟩

def tipBatch (m n : Nat) (s u : Profile) :=
  Reset.batch s.1 u.1 (align m+m) (align m+n)

/-- The same one of eight long histories suffices in the five
    rule/phase pairs of a single three-age test. The comparison places
    the cut at the end of each word, without a shared width parameter. -/
theorem tip_of_three (w v m n : Nat) (s u : Profile)
    (same : ∀ rule (r : Fin 4), 1 ≤ r.val → (r.val = 3 → rule = false) →
      ∀ (q : BlockProgram rule (60+4*tipBatch m n s u+r.val)) (late : 60 ≤ 60+4*tipBatch m n s u+r.val),
        (Form.tip m s).effect q late w (alignedCode rule m late) =
        (Form.tip n u).effect q late v (alignedCode rule m late)) :
    m = n ∧ s = u := by
  let b := tipBatch m n s u
  have trace (rule : Bool) (r : Fin 4) (pos : 1 ≤ r.val) (used : r.val = 3 → rule = false) :
      Reset.trace (align m+m) s rule (60+4*b+r.val) =
      Reset.trace (align m+n) u rule (60+4*b+r.val) := by
    let q := BlockProgram.prepare (t := 60+4*b+r.val) (Compiled.prepare rule (phaseOf (60+4*b+r.val)))
    have eq := same rule r pos used q (by omega)
    rw [aligned_effect,aligned_effect] at eq
    have keys := congrArg q.catalog.entry (Sum.inr.inj eq)
    rw [q.catalog.entry_index,q.catalog.entry_index] at keys
    exact keys
  have stamp : Reset.stamp s.1 (align m+m) = Reset.stamp u.1 (align m+n) := by
    apply Dense.three.exact
    apply Reset.sample3_eq
    intro rule r pos used
    have eq := congrArg Prod.snd (trace rule r pos used)
    rw [Reset.trace_window,Reset.trace_window] at eq
    exact eq
  obtain ⟨length,elapsed⟩ := aligned_stamp m n _ _ stamp
  have count : s.2.val = u.2.val :=
    congrArg (fun sig : Signature => sig.1.val) (trace false 1 (by decide) (by decide))
  refine ⟨length,?_⟩
  obtain ⟨h,k⟩ := s
  obtain ⟨j,l⟩ := u
  change h = j at elapsed
  subst j
  change k.val = l.val at count
  rw [Fin.ext count]

theorem tip_width (ok : (Form.tip m s).Valid w) (valid : (Form.tip n u).Valid v)
    (same : ∀ {rule t} (q : BlockProgram rule t) (late : 60 ≤ t) code,
      (Form.tip m s).effect q late w code = (Form.tip n u).effect q late v code) : w = v := by
  obtain ⟨rfl,rfl⟩ := tip_of_three w v m n s u (fun _ _ _ _ q late => same q late _)
  exact Eq.trans (Eq.symm ok) valid

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative

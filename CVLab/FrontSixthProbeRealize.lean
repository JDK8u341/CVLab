import CVLab.FrontSixthProbeLower
import CVLab.FrontSixthResetClass
import CVLab.FrontSixthTipBits
import CVLab.FrontSixthAllAges

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset.Probe

open FrontFifth.History (phaseOf)

/-- Length six puts the dark witness in the reset class, including at batch zero. -/
def leading (b : Nat) (s : Source) := if s = dark then 6 else 8*b+s.a

def form (b : Nat) (s : Source) : Form := .reset (leading b s) ⟨s.h,0⟩

def realize (width b : Nat) (s : Source) : Input := (form b s).replay width

private theorem bounds {s : Source} (hs : allowed s.h s.a) : 109 ≤ s.a ∧ s.a+s.h.val ≤ 125 := by
  have table : ∀ h : Fin 7, ∀ a ∈ bases h, 109 ≤ a ∧ a+h.val ≤ 125 := by decide +kernel
  exact table s.h s.a hs

theorem form_valid (room : 127+8*b ≤ width) (hs : Valid s) : (form b s).Valid width := by
  change 7 ≤ leading b s + 1 + s.h.val ∧ leading b s + 1 + s.h.val < width
  rcases hs with rfl|hs
  · change 7 ≤ 6+1+0 ∧ 6+1+0 < width
    omega
  · have bound := bounds hs
    have lit : s ≠ dark := by
      intro eq
      subst s
      exact (by decide : ¬ 109 ≤ dark.a) bound.1
    rw [leading,if_neg lit]
    omega

/-- The threshold is exact for this simultaneous construction. -/
theorem room_iff (width b : Nat) :
    (∀ s : Source, Valid s → (form b s).Valid width) ↔ 127+8*b ≤ width := by
  refine ⟨fun all => ?_,fun room _ hs => form_valid room hs⟩
  have large := (all ⟨5,120⟩ (.inr (by decide)))
  change 7 ≤ 8*b+120+1+5 ∧ 8*b+120+1+5 < width at large
  omega

theorem realize_span (room : 127+8*b ≤ width) (hs : Valid s) :
    FrontStream.span (realize width b s) = width :=
  (form b s).replay_span (form_valid room hs)

theorem realize_size (width b : Nat) (s : Source) : (realize width b s).length ≤ 9 :=
  (form b s).replay_size width

theorem realize_last (width b : Nat) (s : Source) : finalLive (realize width b s) = 0 :=
  (form b s).replay_last width

private theorem at_batch (b : Nat) (s : Source) (rule : Bool) (r : Fin 4) :
    window s.h (leading b s-8*b) rule r = window s.h s.a rule r := by
  unfold leading
  split
  · subst s
    change window 0 (6-8*b) rule r = window 0 0 rule r
    unfold window signal
    rw [output_cap ⟨0,0⟩ (119+2*r.val-(6-8*b)) (119+2*r.val-0) (by omega)]
  · rw [Nat.add_sub_cancel_left]

/-- Every one of the seven columns of the six-line window is available
    in arbitrary external streams on the same equal-width row. -/
theorem realize_read (room : 127+8*b ≤ width) (hs : Valid s)
    (past future : Int → Bool) (rule : Bool) (r : Fin 4) (i : Fin 7) :
    ActionRank.read rule (60+4*b+r.val) (realize width b s) past future i.val =
      (window s.h s.a rule r)[i.val] := by
  let q := BlockProgram.prepare (t := 60+4*b+r.val) (Compiled.prepare rule (phaseOf (60+4*b+r.val)))
  have late : 60 ≤ 60+4*b+r.val := by omega
  rw [← decode_encode q late,Word.decode,apply_encode,realize,
      Form.replay_effect q late _ (form_valid room hs),form,Form.effect,key_read]
  have eq := trace_window (leading b s) ⟨s.h,0⟩ rule b r
  exact congrArg (fun w : Vector Response 7 => w[i.val]) (eq.trans (at_batch b s rule r))

/-- One physically sampled cell, indexed from line zero. -/
def physical (input : Input) (b : Nat) (past future : Int → Bool) (p : Point) : Bool :=
  let x := ActionRank.read (rule p.slot) (60+4*b+(phase p.slot).val) input past future p.offset.val
  (#v[x.1.1.1.1.1,x.1.1.1.1.2,x.1.1.1.2,x.1.1.2,x.1.2,x.2] : Vector Bool 6)[p.line.val]

theorem physical_eq (room : 127+8*b ≤ width) (hs : Valid s)
    (past future : Int → Bool) (p : Point) :
    physical (realize width b s) b past future p = read s p := by
  rw [physical,realize_read room hs past future _ _ p.offset]
  rfl

theorem physical_of_eqv {a c : Input} (same : (encode a).Eqv (encode c))
    (b : Nat) (past future : Int → Bool) (p : Point) :
    physical a b past future p = physical c b past future p := by
  let t := 60+4*b+(phase p.slot).val
  let q := BlockProgram.prepare (t := t) (Compiled.prepare (rule p.slot) (phaseOf t))
  have late : 60 ≤ t := by unfold t; omega
  have eq := ((Word.eqv_iff _ _).mp same).2 _ _ q late past future p.offset.val
  rw [decode_encode,decode_encode] at eq
  rw [physical,physical,eq]

/-- Distinct sources induce pairwise inequivalent actions. -/
theorem realize_eqv (room : 127+8*b ≤ width) (hs : Valid s) (ht : Valid t) :
    (encode (realize width b s)).Eqv (encode (realize width b t)) ↔ s = t := by
  constructor
  · intro same
    apply upper s t hs ht
    intro p _
    have eq := physical_of_eqv same b (fun _ => false) (fun _ => false) p
    rwa [physical_eq room hs,physical_eq room ht] at eq
  · rintro rfl
    exact ⟨rfl,fun _ _ _ => rfl⟩

/-- A common fixed list of physical cells decides equality of all actions
    on the simultaneous family, using one fixed external context. -/
def PhysicalSeparates (width b : Nat) (past future : Int → Bool) (tests : List Point) : Prop :=
  ∀ s t : Source, Valid s → Valid t →
    (∀ p ∈ tests, physical (realize width b s) b past future p =
      physical (realize width b t) b past future p) →
    (encode (realize width b s)).Eqv (encode (realize width b t))

theorem physical_iff (room : 127+8*b ≤ width) (past future : Int → Bool) (tests : List Point) :
    PhysicalSeparates width b past future tests ↔ Separates tests := by
  constructor
  · intro sep s t hs ht eq
    apply (realize_eqv room hs ht).mp
    apply sep s t hs ht
    intro p hp
    rw [physical_eq room hs,physical_eq room ht]
    exact eq p hp
  · intro sep s t hs ht eq
    apply (realize_eqv room hs ht).mpr
    apply sep s t hs ht
    intro p hp
    simpa only [physical_eq room hs,physical_eq room ht] using eq p hp

theorem physical_optimal (room : 127+8*b ≤ width) (past future : Int → Bool) (n : Nat) :
    (∃ tests : List Point, PhysicalSeparates width b past future tests ∧ tests.length ≤ n) ↔
      12 ≤ n := by
  simp only [physical_iff room,optimal]

/-- Enumeration of the witnesses, independent of batch and width. -/
def sources : List Source :=
  dark :: (List.finRange 7).flatMap (fun h => (bases h).map (fun a => ⟨h,a⟩))

theorem sources_count : sources.length = 37 ∧ sources.Nodup := by decide +kernel

theorem mem_sources (s : Source) : s ∈ sources ↔ Valid s := by
  rw [sources,List.mem_cons,Valid]
  apply or_congr_right
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨h,_,hs⟩
    obtain ⟨a,ok,rfl⟩ := List.mem_map.mp hs
    exact ok
  · intro hs
    exact ⟨s.h,mem_finRange _,List.mem_map.mpr ⟨s.a,hs,rfl⟩⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset.Probe

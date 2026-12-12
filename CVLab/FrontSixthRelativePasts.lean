import CVLab.FrontSixthRelativeHistory

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative

open FrontFifth.History (canonical afterSegment blankFuture blank_stable)
open PeriodicColumns (liveInterval)

abbrev Past := Int → Bool

/-- The rightmost dead cell lies exactly P positions before the live suffix. -/
def Ends (past : Past) (P : Nat) :=
  past (-(P : Int)-1) = false ∧ ∀ z, -(P : Int) ≤ z → z < 0 → past z = true

def Full (past : Past) := ∀ z, z < 0 → past z = true

private theorem split_past (past : Past) : Full past ∨ ∃ P, Ends past P := by
  by_cases full : Full past
  · exact .inl full
  right
  have hole : ∃ P : Nat, past (-(P : Int)-1) = false := by
    apply Classical.byContradiction
    intro none
    apply full
    intro z neg
    have eq : -(((-z-1).toNat : Nat) : Int)-1 = z := by omega
    cases bit : past z with
    | true => rfl
    | false => exact False.elim (none ⟨(-z-1).toNat,eq.symm ▸ bit⟩)
  obtain ⟨P,dead⟩ := hole
  induction P using Nat.strongRecOn with
  | ind P ih =>
    by_cases live : ∀ z, -(P : Int) ≤ z → z < 0 → past z = true
    · exact ⟨P,dead,live⟩
    apply Classical.byContradiction
    intro none
    apply live
    intro z lo neg
    have eq : -(((-z-1).toNat : Nat) : Int)-1 = z := by omega
    cases bit : past z with
    | true => rfl
    | false => exact False.elim (none (ih (-z-1).toNat (by omega) (by rw [eq,bit])))

private theorem Ends.encoded (ends : Ends past P) (q : BlockProgram rule t) (late : 60 ≤ t) :
    ∃ code, q.catalog.encode past = q.appendBlock late (q.appendBlock late code false 1) true P := by
  refine ⟨q.catalog.encode (fun x => past (x-P-1)),?_⟩
  rw [q.appendBlock_encode,q.appendBlock_encode,q.catalog.encode_eq_iff late]
  intro future offset
  congr 1
  funext z
  by_cases neg : z < 0
  · simp only [FrontPair.join,if_pos neg,afterSegment,Int.natCast_one]
    split
    · split
      · rw [show 1+((P : Int)+z)-P-1 = z by omega]
      · rw [show z = -(P : Int)-1 by omega,ends.1]
    · exact ends.2 z (by omega) neg
  · simp only [FrontPair.join,if_neg neg]

private theorem ends_canonical (P : Nat) : Ends (canonical P) P := by
  unfold Ends canonical liveInterval
  exact ⟨decide_eq_false (by omega),fun _ _ _ => decide_eq_true (by omega)⟩

theorem Ends.forget (ends : Ends past P) (q : BlockProgram rule t) (late : 60 ≤ t)
    (tail : Input) (wide : 7 ≤ P+FrontStream.span tail) :
    q.advance late (q.catalog.encode past) tail =
      q.advance late (q.catalog.encode (canonical P)) tail := by
  obtain ⟨a,one⟩ := ends.encoded q late
  obtain ⟨b,two⟩ := (ends_canonical P).encoded q late
  rw [one,two]
  exact (q.guarded late).advance_dead_guard a b (⟨true,P⟩::tail) wide

theorem Full.encoded (all : Full past) (q : BlockProgram rule t) (late : 60 ≤ t) :
    q.catalog.encode past = q.catalog.encode (canonical (2*t)) := by
  have eq : q.catalog.encode past = q.appendBlock late (q.catalog.encode past) true (2*t) := by
    rw [q.appendBlock_encode,q.catalog.encode_eq_iff late]
    intro future offset
    congr 1
    funext z
    by_cases neg : z < 0
    · simp only [FrontPair.join,if_pos neg,all z neg,afterSegment]
      split
      · exact (all _ (by assumption)).symm
      · rfl
    · simp only [FrontPair.join,if_neg neg]
  rw [eq,canonical_action q late,q.full_live_constant late _ (Nat.le_refl _) _,
    q.full_live_constant late _ (Nat.le_refl _) _]

private theorem saturated_dark (r : Fin 8) (rule : Bool) (late : 60 ≤ t) :
    Reset.trace (2*t+r.val) silent rule t = Reset.trace 0 silent rule t := by
  have off : ¬ Reset.live 6 128 := by decide +kernel
  have sig := Reset.inactive 6 128 off rule (FrontFifth.History.phaseOf t)
  rw [Reset.window,show 119+2*(FrontFifth.History.phaseOf t).val-128 = 0 by omega] at sig
  rw [Reset.trace,Reset.trace,show 2*t-1-(2*t+r.val) = 0 by omega,
    output_cap silent (2*t-1-0) 15 (by omega)]
  exact Prod.ext rfl sig

/-- A full past is dark on all eight lower-bound witnesses. It is
    charged length zero. No effective search of an infinite past is assumed. -/
private theorem reduction (past : Past) : ∃ P, Ends past P ∨ Full past ∧ P = 0 := by
  rcases split_past past with full|⟨P,ends⟩
  · exact ⟨0,.inr ⟨full,rfl⟩⟩
  · exact ⟨P,.inl ends⟩

noncomputable def charge (past : Past) : Nat := Classical.choose (reduction past)

theorem charged (past : Past) : Ends past (charge past) ∨ Full past ∧ charge past = 0 :=
  Classical.choose_spec (reduction past)

theorem charge_long (past : Past) (long : 7 ≤ charge past) (q : BlockProgram rule t)
    (late : 60 ≤ t) : q.catalog.encode past = q.catalog.encode (canonical (charge past)) := by
  rcases charged past with ends|⟨_,zero⟩
  · exact ends.forget q late [] (by change 7 ≤ charge past + 0; omega)
  · omega

private theorem charged_tip (past : Past) (r : Fin 8) (q : BlockProgram rule t) (late : 60 ≤ t) :
    (Form.tip r.val silent).effect q late (r.val+7) (q.catalog.encode past) =
    (Form.tip r.val silent).effect q late (r.val+7) (q.catalog.encode (canonical (charge past))) := by
  rcases charged past with ends|⟨all,zero⟩
  · have ok : (Form.tip r.val silent).Valid (r.val+7) := rfl
    rw [← Form.replay_effect q late _ ok,← Form.replay_effect q late _ ok]
    exact ends.forget q late _ (by rw [Form.replay_span _ ok]; omega)
  · rw [all.encoded q late,zero,tip_effect,tip_effect]
    apply congrArg Sum.inr
    apply q.catalog.entry_injective
    rw [q.catalog.entry_index,q.catalog.entry_index]
    have dark := saturated_dark r rule late
    unfold Reset.trace at dark
    rw [output_cap silent (2*t-1-(0+r.val)) (2*t-1-0) (by omega)]
    exact dark

/-- Arbitrary fixed external streams are allowed, including infinite
    uninterrupted live histories. -/
def PastReads (pasts : List Past) (a b : Input) : Prop :=
  ∀ past ∈ pasts, ∀ rule t, 60 ≤ t → ∀ future j,
    read rule t a past future j = read rule t b past future j

def PastComplete (pasts : List Past) : Prop :=
  ∀ a b : Input, PastReads pasts a b → ∀ rule t, 60 ≤ t → ∀ past future j,
    read rule t a past future j = read rule t b past future j

theorem PastComplete.covers (full : PastComplete pasts) : Covers (pasts.map charge) := by
  intro r
  apply Classical.byContradiction
  intro missing
  have test := (blind_iff (pasts.map charge) r).mpr (fun P mem hit => missing ⟨P,mem,hit⟩)
  have ok : (Form.tip r.val silent).Valid (r.val+7) := rfl
  have valid : (Form.reset 0 silent).Valid 8 := ⟨by decide,by decide⟩
  have partialReads : PastReads pasts ((Form.tip r.val silent).replay (r.val+7))
      ((Form.reset 0 silent).replay 8) := by
    intro past mem rule t late
    let q := BlockProgram.prepare (t := t) (Compiled.prepare rule (FrontFifth.History.phaseOf t))
    have eq := (charged_tip past r q late).trans (test _ (List.mem_map.mpr ⟨past,mem,rfl⟩) q late)
    change (Form.tip r.val silent).effect q late (r.val+7) (q.catalog.encode past) =
      (Form.reset 0 silent).effect q late 8 (q.catalog.encode past) at eq
    rw [← Form.replay_effect q late _ ok,← Form.replay_effect q late _ valid,
      q.advance_encode,q.advance_encode,q.catalog.encode_eq_iff late] at eq
    exact eq
  have all := full _ _ partialReads
  apply Same.tip_reset _ ok valid
  apply (same_iff_tested ok valid).mpr
  apply (tested_reads ok valid).mpr
  exact fun P _ rule t late => all rule t late (canonical P)

theorem PastComplete.length (full : PastComplete pasts) : 8 ≤ pasts.length := by
  simpa only [List.length_map] using full.covers.bounds.1

/-- Only long suffixes are needed for the converse. At their cuts the
    canonical codes are already exact before either word is applied. -/
theorem past_complete_iff (pasts : List Past) : PastComplete pasts ↔ Covers (pasts.map charge) := by
  refine ⟨PastComplete.covers,?_⟩
  intro cover a b same
  let lengths := (pasts.map charge).filter (fun P => decide (7 ≤ P))
  have keep : Covers lengths := by
    intro r
    obtain ⟨P,hp,lo,mod⟩ := cover r
    exact ⟨P,List.mem_filter.mpr ⟨hp,decide_eq_true (by omega)⟩,lo,mod⟩
  apply (physical_complete_iff _).mpr keep a b
  intro P hp rule t late
  obtain ⟨mem,large⟩ := List.mem_filter.mp hp
  obtain ⟨past,member,rfl⟩ := List.mem_map.mp mem
  let q := BlockProgram.prepare (t := t) (Compiled.prepare rule (FrontFifth.History.phaseOf t))
  have eq := charge_long past (of_decide_eq_true large) q late
  intro future j
  rw [← decode_encode q late,← decode_encode q late,Word.decode,Word.decode,← eq]
  exact ((decode_encode q late a past future j).trans (same past member rule t late future j)).trans
    (decode_encode q late b past future j).symm

theorem canonical_complete : PastComplete (alignments.map canonical) := by
  intro a b same
  apply (physical_complete_iff _).mpr alignments_cover a b
  intro P mem
  exact same (canonical P) (List.mem_map.mpr ⟨P,mem,rfl⟩)

theorem past_optimal (n : Nat) :
    (∃ pasts : List Past, PastComplete pasts ∧ pasts.length ≤ n) ↔ 8 ≤ n := by
  refine ⟨fun ⟨_,full,le⟩ => Nat.le_trans full.length le,fun le => ?_⟩
  exact ⟨_,canonical_complete,by rw [List.length_map]; exact le⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative

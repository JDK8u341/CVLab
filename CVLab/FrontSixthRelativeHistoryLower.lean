import CVLab.FrontSixthRelativeBank

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative

open FrontFifth.History (phaseOf canonical)
open FrontFifth.History.ShortTail (Profile)

/-- For each leading length modulo eight, a fixed history must attain
    the first active length of an elapsed-six profile in that residue. -/
def Covers (lengths : List Nat) : Prop :=
  ∀ r : Fin 8, ∃ P ∈ lengths, 111-r.val ≤ P ∧ P%8 = 7-r.val

/-- Six dead cells after the first dead cell. At leading length zero,
    the corresponding reset has a dark signature at every age. -/
def silent : Profile := ⟨6,0⟩

private theorem silent_live (P : Nat) (r : Fin 8) :
    Reset.live 6 (P+r.val) ↔ 111-r.val ≤ P ∧ P%8 = 7-r.val := by
  change 111 ≤ P+r.val ∧ ((6:Nat) ≠ 6 ∨ (P+r.val)%8 = 7) ↔ _
  omega

/-- Even all rules and all admissible ages together cannot distinguish
    this pair at a history that misses the required length class. -/
theorem blind_iff (lengths : List Nat) (r : Fin 8) :
    Tested lengths (r.val+7) (.tip r.val silent) 8 (.reset 0 silent) ↔
      ∀ P ∈ lengths, ¬ (111-r.val ≤ P ∧ P%8 = 7-r.val) := by
  have dark (P : Nat) :
      (∀ rule t, 60 ≤ t → Reset.trace (P+r.val) silent rule t = Reset.trace 0 silent rule t) ↔
        ¬ (111-r.val ≤ P ∧ P%8 = 7-r.val) := by
    rw [Reset.trace_iff,← silent_live,← Reset.index_none]
    change _ ∧ Reset.stamp 6 (P+r.val) = Reset.stamp 6 0 ↔ _
    rw [show Reset.stamp 6 0 = none by rfl,Reset.stamp]
    cases Reset.index 6 (P+r.val) <;> simp
  constructor
  · intro same P mem
    apply (dark P).mp
    intro rule t late
    let q := BlockProgram.prepare (t := t) (Compiled.prepare rule (phaseOf t))
    have eq := same P mem q late
    rw [tip_effect,Form.effect] at eq
    have keys := congrArg q.catalog.entry (Sum.inr.inj eq)
    rw [q.catalog.entry_index,q.catalog.entry_index] at keys
    exact keys
  · intro none P mem rule t q late
    rw [tip_effect,Form.effect]
    apply congrArg Sum.inr
    apply q.catalog.entry_injective
    rw [q.catalog.entry_index,q.catalog.entry_index]
    exact (dark P).mpr (none P mem) rule t late

theorem Complete.covers (full : Complete lengths) : Covers lengths := by
  intro r
  apply Classical.byContradiction
  intro missing
  have same := (blind_iff lengths r).mpr (fun P mem hit => missing ⟨P,mem,hit⟩)
  have ok : (Form.tip r.val silent).Valid (r.val+7) := rfl
  have valid : (Form.reset 0 silent).Valid 8 := ⟨by decide,by decide⟩
  exact Same.tip_reset (full ok valid same) ok valid

private theorem perm_sum {xs ys : List Nat} (perm : xs.Perm ys) : xs.sum = ys.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

/-- Each residue is charged once. Removing a chosen length cannot
    destroy a witness for a different residue. -/
private theorem budget {lengths : List Nat} (need : List (Fin 8)) (unique : need.Nodup)
    (available : ∀ r ∈ need, ∃ P ∈ lengths, 111-r.val ≤ P ∧ P%8 = 7-r.val) :
    need.length ≤ lengths.length ∧ (need.map (fun r => 111-r.val)).sum ≤ lengths.sum ∧
    (need.length = lengths.length → (need.map (fun r => 111-r.val)).sum = lengths.sum →
      lengths.Perm (need.map (fun r => 111-r.val))) := by
  induction need generalizing lengths with
  | nil =>
    refine ⟨Nat.zero_le _,Nat.zero_le _,?_⟩
    intro size _
    rw [List.eq_nil_of_length_eq_zero size.symm]
    exact .refl _
  | cons r rs ih =>
    obtain ⟨P,mem,lo,residue⟩ := available r List.mem_cons_self
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    have rest : ∀ s ∈ rs, ∃ Q ∈ lengths.erase P, 111-s.val ≤ Q ∧ Q%8 = 7-s.val := by
      intro s present
      obtain ⟨Q,found,lower,eq⟩ := available s (List.mem_cons_of_mem _ present)
      have diff : r ≠ s := fun h => fresh (h.symm ▸ present)
      have ne : Q ≠ P := by omega
      exact ⟨Q,(List.mem_erase_of_ne ne).mpr found,lower,eq⟩
    obtain ⟨count,cost,opt⟩ := ih nd rest
    have perm := List.perm_cons_erase mem
    rw [perm.length_eq,perm_sum perm]
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    refine ⟨Nat.succ_le_succ count,Nat.add_le_add lo cost,?_⟩
    intro size total
    apply perm.trans
    have exactLength : 111-r.val = P := by omega
    rw [exactLength]
    exact .cons _ (opt (by omega) (by omega))

theorem Covers.bounds (cover : Covers lengths) : 8 ≤ lengths.length ∧ 860 ≤ lengths.sum := by
  obtain ⟨count,cost,_⟩ := budget (lengths := lengths) (List.finRange 8) (by decide) (fun r _ => cover r)
  exact ⟨count,cost⟩

theorem Complete.length (full : Complete lengths) : 8 ≤ lengths.length :=
  full.covers.bounds.1

/-- Total number of live sites if each suffix is supplied separately.
    This is not a bound on shared or compressed descriptions. -/
theorem Complete.sum (full : Complete lengths) : 860 ≤ lengths.sum :=
  full.covers.bounds.2

theorem Complete.longest (full : Complete lengths) : ∃ P ∈ lengths, 111 ≤ P := by
  obtain ⟨P,mem,lo,_⟩ := full.covers 0
  exact ⟨P,mem,lo⟩

/-- Simultaneous equality in both bounds fixes the complete list up to
    permutation. A zero-length extra entry would preserve only the sum. -/
theorem Complete.minimal (full : Complete lengths) (count : lengths.length = 8)
    (cost : lengths.sum = 860) : lengths.Perm alignments := by
  have opt := (budget (lengths := lengths) (List.finRange 8) (by decide)
    (fun r _ => full.covers r)).2.2
  exact opt count.symm cost.symm

/-- Testing the compact effects amounts to physical comparisons on the
    replayed inputs, with a common canonical past and arbitrary future. -/
theorem tested_reads (ok : Form.Valid w f) (valid : Form.Valid v g) :
    Tested lengths w f v g ↔ ∀ P ∈ lengths, ∀ rule t, 60 ≤ t → ∀ future j,
      read rule t (f.replay w) (canonical P) future j =
      read rule t (g.replay v) (canonical P) future j := by
  constructor
  · intro same P mem rule t late
    let q := BlockProgram.prepare (t := t) (Compiled.prepare rule (phaseOf t))
    have eq := same P mem q late
    rw [← Form.replay_effect q late f ok,← Form.replay_effect q late g valid,
      q.advance_encode,q.advance_encode,q.catalog.encode_eq_iff late] at eq
    exact eq
  · intro obs P mem rule t q late
    rw [← Form.replay_effect q late f ok,← Form.replay_effect q late g valid,
      q.advance_encode,q.advance_encode,q.catalog.encode_eq_iff late]
    exact obs P mem rule t late

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative

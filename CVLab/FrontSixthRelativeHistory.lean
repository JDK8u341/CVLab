import CVLab.FrontSixthRelativeHistoryLower
import CVLab.FrontSixthRelativeAction

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative

open FrontFifth.History (phaseOf canonical)
open FrontFifth.History.ShortTail (Profile output)

theorem Tested.symm (test : Tested lengths w f v g) : Tested lengths v g w f :=
  fun P hp {_ _} q late => (test P hp q late).symm

theorem Same.tested (same : Same w f v g) (lengths : List Nat) : Tested lengths w f v g :=
  fun _ _ {_ _} q late => same q late _

theorem alignments_cover : Covers alignments := by
  intro r
  refine ⟨align r.val,mem_alignments _,?_⟩
  unfold align
  omega

private theorem Covers.pair (cover : Covers lengths) :
    ∃ P ∈ lengths, ∃ Q ∈ lengths, 7 ≤ P ∧ 7 ≤ Q ∧ P ≠ Q := by
  obtain ⟨P,hp,loP,modP⟩ := cover 0
  obtain ⟨Q,hq,loQ,modQ⟩ := cover 1
  change 111-0 ≤ P at loP
  change 111-1 ≤ Q at loQ
  change P%8 = 7-0 at modP
  change Q%8 = 7-1 at modQ
  exact ⟨P,hp,Q,hq,by omega⟩

private theorem Covers.one (cover : Covers lengths) (m : Nat) :
    ∃ P ∈ lengths, ∃ i, P+m = 8*i+111 := by
  obtain ⟨P,hp,lo,mod⟩ := cover ⟨m%8,by omega⟩
  change 111-m%8 ≤ P at lo
  change P%8 = 7-m%8 at mod
  exact ⟨P,hp,(P+m-111)/8,by omega⟩

private def runValue (w m P : Nat) := if m = w then P+m else m

private theorem run_effect (q : BlockProgram rule t) (late : 60 ≤ t)
    (w m P : Nat) (long : 7 ≤ P) :
    (Form.run m).effect q late w (q.catalog.encode (canonical P)) =
      .inl ⟨min (2*t) (runValue w m P)-7,by omega⟩ := by
  unfold runValue
  by_cases full : m = w
  · simp only [Form.effect,if_pos full,append_canonical,canonical_long q late _ (by omega : 7 ≤ P+m)]
  · simp only [Form.effect,if_neg full]

private theorem Tested.runs (ok : (Form.run m).Valid w) (valid : (Form.run n).Valid v)
    (test : Tested lengths w (.run m) v (.run n)) (cover : Covers lengths) :
    keyAt w (.run m) = keyAt v (.run n) := by
  have equal (P : Nat) (hp : P ∈ lengths) (long : 7 ≤ P) :
      runValue w m P-7 = runValue v n P-7 := by
    let t := 60+P+m+n
    let q := BlockProgram.prepare (t := t) (Compiled.prepare false (phaseOf t))
    have same := test P hp q (by unfold t; omega)
    rw [run_effect _ _ _ _ _ long,run_effect _ _ _ _ _ long] at same
    have eq := congrArg Fin.val (Sum.inl.inj same)
    change min (2*t) (runValue w m P)-7 = min (2*t) (runValue v n P)-7 at eq
    have a : runValue w m P ≤ 2*t := by unfold runValue t; split <;> omega
    have b : runValue v n P ≤ 2*t := by unfold runValue t; split <;> omega
    rwa [Nat.min_eq_right a,Nat.min_eq_right b] at eq
  obtain ⟨P,hp,Q,hq,long,large,apart⟩ := cover.pair
  have left := equal P hp long
  have right := equal Q hq large
  simp only [runValue] at left right
  simp only [keyAt]
  simp only [Form.Valid] at ok valid
  by_cases a : m = w <;> by_cases b : n = v <;> simp [a,b] at left right ⊢ <;> omega

private theorem Tested.not_tip (test : Tested lengths w (.run m) v (.tip n s)) (cover : Covers lengths) :
    False := by
  obtain ⟨P,hp,_,_,long,_⟩ := cover.pair
  let q := BlockProgram.prepare (t := 60) (Compiled.prepare false (phaseOf 60))
  have same := test P hp q (by decide)
  rw [run_effect _ _ _ _ _ long,tip_effect] at same
  contradiction

private theorem Tested.not_reset (test : Tested lengths w (.run m) v (.reset n s)) (cover : Covers lengths) :
    False := by
  obtain ⟨P,hp,_,_,long,_⟩ := cover.pair
  let q := BlockProgram.prepare (t := 60) (Compiled.prepare false (phaseOf 60))
  have same := test P hp q (by decide)
  rw [run_effect _ _ _ _ _ long,Form.effect] at same
  contradiction

private theorem trace_inj (hit : k = 8*i+111)
    (eq : ∀ rule t, 60 ≤ t → Reset.trace k s rule t = Reset.trace l u rule t) :
    k = l ∧ s = u := by
  obtain ⟨count,same⟩ := (Reset.trace_iff _ _ _ _).mp eq
  obtain ⟨len,elapsed⟩ := stamp_111 hit same
  refine ⟨len,?_⟩
  obtain ⟨h,x⟩ := s
  obtain ⟨h',y⟩ := u
  change h = h' at elapsed
  subst h'
  change x.val = y.val at count
  rw [Fin.ext count]

private theorem Tested.tips (test : Tested lengths w (.tip m s) v (.tip n u))
    (cover : Covers lengths) : m = n ∧ s = u := by
  obtain ⟨P,hp,i,hit⟩ := cover.one m
  have same (rule : Bool) (t : Nat) (late : 60 ≤ t) :
      Reset.trace (P+m) s rule t = Reset.trace (P+n) u rule t := by
    let q := BlockProgram.prepare (t := t) (Compiled.prepare rule (phaseOf t))
    have eq := test P hp q late
    rw [tip_effect,tip_effect] at eq
    have keys := congrArg q.catalog.entry (Sum.inr.inj eq)
    rw [q.catalog.entry_index,q.catalog.entry_index] at keys
    exact keys
  obtain ⟨len,eq⟩ := trace_inj hit same
  exact ⟨by omega,eq⟩

private theorem Tested.tip_reset (test : Tested lengths w (.tip m s) v (.reset n u))
    (cover : Covers lengths) : False := by
  obtain ⟨P,hp,i,hit⟩ := cover.one m
  have fixed (Q : Nat) (hq : Q ∈ lengths) : P = Q := by
    have same (rule : Bool) (t : Nat) (late : 60 ≤ t) :
        Reset.trace (P+m) s rule t = Reset.trace (Q+m) s rule t := by
      let q := BlockProgram.prepare (t := t) (Compiled.prepare rule (phaseOf t))
      have left := test P hp q late
      have right := test Q hq q late
      rw [tip_effect,Form.effect] at left right
      have keys := congrArg q.catalog.entry (Sum.inr.inj (left.trans right.symm))
      rw [q.catalog.entry_index,q.catalog.entry_index] at keys
      exact keys
    exact Nat.add_right_cancel (trace_inj hit same).1
  obtain ⟨Q,hq,R,hr,_,_,apart⟩ := cover.pair
  exact apart ((fixed Q hq).symm.trans (fixed R hr))

/-- One sufficiently long live suffix from each required residue class
    tests the entire action across both rules and all supported ages. -/
theorem Covers.complete (cover : Covers lengths) : Complete lengths := by
  intro w v f g ok valid test
  cases f <;> cases g
  · exact (key_iff ok valid).mp (test.runs ok valid cover)
  · exact False.elim (test.not_tip cover)
  · exact False.elim (test.not_reset cover)
  · exact False.elim (test.symm.not_tip cover)
  · obtain ⟨rfl,rfl⟩ := test.tips cover
    exact fun _ _ _ => rfl
  · exact False.elim (test.tip_reset cover)
  · exact False.elim (test.symm.not_reset cover)
  · exact False.elim (test.symm.tip_reset cover)
  · obtain ⟨P,hp,_⟩ := cover.pair
    intro rule t q late _
    exact test P hp q late

theorem alignments_complete : Complete alignments := alignments_cover.complete

theorem same_iff_tested (ok : Form.Valid w f) (valid : Form.Valid v g) :
    Same w f v g ↔ Tested alignments w f v g :=
  ⟨fun same => same.tested _,alignments_complete ok valid⟩

theorem complete_iff (lengths : List Nat) : Complete lengths ↔ Covers lengths :=
  ⟨Complete.covers,Covers.complete⟩

/-- Direct physical condition on the original sparse inputs at their
    respective cuts. The supplied past is common to both sides. -/
def Reads (lengths : List Nat) (a b : Input) : Prop :=
  ∀ P ∈ lengths, ∀ rule t, 60 ≤ t → ∀ future j,
    read rule t a (canonical P) future j = read rule t b (canonical P) future j

theorem tested_inputs (lengths : List Nat) (a b : Input) :
    Tested lengths (encode a).width (encode a).form (encode b).width (encode b).form ↔
      Reads lengths a b := by
  have test (rule : Bool) (t : Nat) (q : BlockProgram rule t) (late : 60 ≤ t) (P : Nat) :
      (encode a).apply q late (q.catalog.encode (canonical P)) =
      (encode b).apply q late (q.catalog.encode (canonical P)) ↔
      ∀ future j, read rule t a (canonical P) future j = read rule t b (canonical P) future j := by
    rw [apply_encode,apply_encode,q.advance_encode,q.advance_encode,q.catalog.encode_eq_iff late]
    rfl
  constructor
  · intro eq P hp rule t late
    let q := BlockProgram.prepare (t := t) (Compiled.prepare rule (phaseOf t))
    exact (test _ _ q late P).mp (eq P hp q late)
  · intro same P hp rule t q late
    exact (test _ _ q late P).mpr (same P hp rule t late)

theorem alignments_inputs (a b : Input) : Equiv (encode a) (encode b) ↔ Reads alignments a b :=
  (same_iff_tested (encode a).valid (encode b).valid).trans (tested_inputs _ a b)

/-- Completeness quantifies over all sparse inputs, ages and futures.
    Only the set of incoming histories is restricted in the premise. -/
def PhysicalComplete (lengths : List Nat) : Prop :=
  ∀ a b : Input, Reads lengths a b → ∀ rule t, 60 ≤ t → ∀ past future j,
    read rule t a past future j = read rule t b past future j

theorem physical_complete_iff (lengths : List Nat) : PhysicalComplete lengths ↔ Covers lengths := by
  rw [← complete_iff]
  constructor
  · intro full w v f g ok valid test rule t q late code
    have same := full _ _ ((tested_reads ok valid).mp test) rule t late
    let dir := Directory.prepare q late
    have eq := (dir.encode_eq_iff _ _).mpr same
    rw [← Form.replay_effect q late _ ok,← Form.replay_effect q late _ valid,
      ← dir.encode_exact,← dir.encode_exact,eq]
  · intro full a b reads
    exact (inputs a b).mp (full (encode a).valid (encode b).valid ((tested_inputs _ _ _).mpr reads))

/-- All three budgets are simultaneously tight. The sum counts live
    sites when suffixes are supplied separately. -/
theorem physical_budgets (count total longest : Nat) :
    (∃ lengths : List Nat, PhysicalComplete lengths ∧ lengths.length ≤ count ∧
      lengths.sum ≤ total ∧ ∀ P ∈ lengths, P ≤ longest) ↔
      8 ≤ count ∧ 860 ≤ total ∧ 111 ≤ longest := by
  constructor
  · rintro ⟨lengths,full,size,cost,bound⟩
    have all : Complete lengths := ((physical_complete_iff _).mp full).complete
    obtain ⟨P,hp,lo⟩ := all.longest
    exact ⟨Nat.le_trans all.length size,Nat.le_trans all.sum cost,Nat.le_trans lo (bound _ hp)⟩
  · rintro ⟨size,cost,bound⟩
    refine ⟨alignments,(physical_complete_iff _).mpr alignments_cover,?_,?_,?_⟩
    · exact size
    · exact cost
    · intro P hp
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
      unfold align
      omega

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative

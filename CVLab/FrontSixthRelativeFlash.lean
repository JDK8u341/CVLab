import CVLab.FrontSixthRelativeBank

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Flash

open FrontFifth.History (phaseOf canonical)
open FrontFifth.History.ShortTail (Profile output)

/-- The only lit early sixth-line coordinate at offset parameter 14. -/
def site (h : Fin 7) : Fin 7 := ⟨6-h.val,by omega⟩

private def replay (h : Fin 7) (d : Nat) :=
  (packedKey 3 (fun w => (rows false 3)[w.val]) (output ⟨h,0⟩ d)).2

private theorem replay_exact (h : Fin 7) (d : Nat) :
    replay h d = Reset.signal h d false 3 := by
  unfold replay Reset.signal
  rw [packedKey_exact false 3 _ (fun w => by simp only [rows,Vector.getElem_ofFn])]

/-- Complete phase-three sixth-line rule for these early offsets.
    Only four values of the sum of elapsed length and offset can light. -/
def predict (h i : Fin 7) (d : Nat) : Bool :=
  let z := h.val+i.val
  decide ((d ≤ 6 ∧ z = 5) ∨ (d ≤ 5 ∧ z = 4) ∨ (d = 8 ∧ z = 3) ∨ (d = 14 ∧ z = 6))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table (h i : Fin 7) (d : Fin 16) :
    (replay h d.val)[i.val].2 = predict h i d.val := by
  revert h i d
  decide +kernel

theorem predict_exact (h i : Fin 7) (d : Nat) :
    (Reset.signal h d false 3)[i.val].2 = predict h i d := by
  have cap : Reset.signal h d false 3 = Reset.signal h (min 15 d) false 3 := by
    rw [Reset.signal,Reset.signal,output_cap ⟨h,0⟩ d (min 15 d) (by omega)]
  rw [cap,← replay_exact,table h i ⟨min 15 d,by omega⟩]
  apply decide_eq_decide.mpr
  dsimp only
  omega

theorem signal (h i : Fin 7) (d : Nat) (late : 14 ≤ d) :
    (Reset.signal h d false 3)[i.val].2 = decide (d = 14 ∧ i = site h) := by
  rw [predict_exact,predict]
  apply decide_eq_decide.mpr
  simp only [site,Fin.ext_iff]
  omega

/-- One Life age and a common live history for comparing a tip with a
    second form. The age depends on the larger of the two leading runs. -/
def age (m n : Nat) := 63+4*(max m n/8)

def history (m n : Nat) := 2*age m n-15-m

theorem late (m n : Nat) : 60 ≤ age m n := by unfold age; omega

theorem phase (m n : Nat) : phaseOf (age m n) = 3 := by
  apply Fin.ext
  change (age m n-28)%4 = 3
  unfold age
  omega

theorem aligned (m n : Nat) (le : n ≤ m) : history m n = align m := by
  unfold history age align
  omega

/-- Only one cell of the sixth line is requested. -/
def cell (m n : Nat) (h : Fin 7) (input : Input) (future : Int → Bool) : Bool :=
  (read false (age m n) input (canonical (history m n)) future (site h).val).2

private theorem raw (input : Input) (future : Int → Bool) (h : Fin 7)
    (q : BlockProgram false (age m n)) (P : Nat) (s : Profile) (d : Nat)
    (eq : (analyze input).effect q (late m n) (FrontStream.span input)
      (q.catalog.encode (canonical P)) = .inr (q.catalog.index (output s d))) :
    (read false (age m n) input (canonical P) future (site h).val).2 =
      (Reset.signal s.1 d false 3)[(site h).val].2 := by
  rw [← decode_encode q (late m n),Word.decode,Word.apply,form_encode,
    show (encode input).width = FrontStream.span input by rfl,eq,
    key_read,phase,profile_signal false 3 d s ⟨s.1,0⟩ rfl]
  rfl

private theorem site_eq (h j : Fin 7) : site h = site j ↔ h = j := by
  constructor
  · intro e
    have ee := congrArg Fin.val e
    simp only [site] at ee
    omega
  · exact fun e => congrArg site e

private theorem cell_of_effect (input : Input) (future : Int → Bool) (h : Fin 7)
    (q : BlockProgram false (age m n)) (s : Profile) (d : Nat) (large : 14 ≤ d)
    (eq : (analyze input).effect q (late m n) (FrontStream.span input)
      (q.catalog.encode (canonical (history m n))) = .inr (q.catalog.index (output s d))) :
    cell m n h input future = decide (d = 14 ∧ h = s.1) := by
  rw [cell,raw input future h q (history m n) s d eq]
  simp only [signal _ _ _ large,site_eq]

theorem tip (input : Input) (form : analyze input = .tip k s) (future : Int → Bool)
    (h : Fin 7) (m n : Nat) (le : k ≤ m) :
    cell m n h input future = decide (k = m ∧ h = s.1) := by
  let q := BlockProgram.prepare (t := age m n) (Compiled.prepare false (phaseOf (age m n)))
  let d := 2*age m n-1-(history m n+k)
  have big : 14 ≤ d := by unfold d history age; omega
  have eq : d = 14 ↔ k = m := by unfold d history age; omega
  rw [cell_of_effect input future h q s d big (by rw [form,tip_effect])]
  simp only [eq]

theorem reset (input : Input) (form : analyze input = .reset n u) (future : Int → Bool)
    (h : Fin 7) (m : Nat) : cell m n h input future = false := by
  let q := BlockProgram.prepare (t := age m n) (Compiled.prepare false (phaseOf (age m n)))
  let d := 2*age m n-1-n
  have big : 15 ≤ d := by unfold d age; omega
  rw [cell_of_effect input future h q u d (by omega) (by rw [form,Form.effect])]
  simp [show d ≠ 14 by omega]

/-- When the two leading lengths differ, put the longer one on the left.
    With equal leading lengths the same cell distinguishes elapsed lengths.
    The terminal live count remains a separate observation. -/
theorem tip_pair (a b : Input) (left : analyze a = .tip m s) (right : analyze b = .tip n u)
    (le : n ≤ m) (future : Int → Bool) :
    cell m n s.1 a future = true ∧
    cell m n s.1 b future = decide (n = m ∧ s.1 = u.1) := by
  rw [tip a left future _ _ _ (Nat.le_refl m),tip b right future _ _ _ le]
  simp

theorem tip_reset (a b : Input) (left : analyze a = .tip m s) (right : analyze b = .reset n u)
    (future : Int → Bool) : cell m n s.1 a future = true ∧ cell m n s.1 b future = false := by
  rw [tip a left future _ _ _ (Nat.le_refl m),reset b right]
  simp


/-- A single compact response also retains the terminal live count.
    Consequently it distinguishes all different tip parameters. -/
theorem tip_exact (w v : Nat) (s u : Profile) (le : n ≤ m)
    (q : BlockProgram false (age m n)) :
    let prior := q.catalog.encode (canonical (align m))
    (Form.tip m s).effect q (late m n) w prior =
      (Form.tip n u).effect q (late m n) v prior ↔ m = n ∧ s = u := by
  dsimp only
  rw [tip_effect,tip_effect]
  constructor
  · intro eq
    have keys := congrArg q.catalog.entry (Sum.inr.inj eq)
    rw [q.catalog.entry_index,q.catalog.entry_index,phase] at keys
    have count : s.2.val = u.2.val := congrArg (fun k : Signature => k.1.val) keys
    have a : 2*age m n-1-(align m+m) = 14 := by unfold age align; omega
    have b : 14 ≤ 2*age m n-1-(align m+n) := by unfold age align; omega
    have vec := congrArg Prod.snd keys
    rw [a,profile_signal false 3 _ s ⟨s.1,0⟩ rfl,
      profile_signal false 3 _ u ⟨u.1,0⟩ rfl] at vec
    change Reset.signal s.1 14 false 3 = Reset.signal u.1 (2*age m n-1-(align m+n)) false 3 at vec
    have point := congrArg (fun w : Vector Response 7 => w[(site s.1).val].2) vec
    dsimp only at point
    rw [signal _ _ _ (by decide),signal _ _ _ b] at point
    simp [site_eq] at point
    refine ⟨by unfold age align at *; omega,?_⟩
    obtain ⟨h,k⟩ := s
    obtain ⟨j,l⟩ := u
    have elapsed : h = j := point.2
    subst j
    change k.val = l.val at count
    rw [Fin.ext count]
  · rintro ⟨rfl,rfl⟩
    rfl

/-- An adjacent history among the eight fixed choices. -/
def adjacent (m : Nat) := if align m = 104 then 105 else align m-1

theorem adjacent_mem (m : Nat) : adjacent m ∈ alignments := by
  rw [alignments_eq]
  simp only [List.mem_cons,List.not_mem_nil,adjacent,align]
  split <;> omega

private theorem adjacent_dark (a : Input) (left : analyze a = .tip m s) (future : Int → Bool) :
    (read false (age m m) a (canonical (adjacent m)) future (site s.1).val).2 = false := by
  let q := BlockProgram.prepare (t := age m m) (Compiled.prepare false (phaseOf (age m m)))
  let d := 2*age m m-1-(adjacent m+m)
  rw [raw a future _ q (adjacent m) s d (by rw [left,tip_effect]),predict_exact,predict]
  have cases : d = 13 ∨ d = 15 := by unfold d adjacent age align; split <;> omega
  exact decide_eq_false (by omega)

/-- The reset bit alone determines which of two adjacent histories
    to use. The age for this variant does not depend on the reset length. -/
def choose (m n : Nat) (h j : Fin 7) :=
  if predict j (site h) (2*age m m-1-n) then adjacent m else align m

theorem choose_mem (m n : Nat) (h j : Fin 7) : choose m n h j ∈ alignments := by
  rw [choose]
  split
  · exact adjacent_mem m
  · exact mem_alignments m

theorem bounded_reset (a b : Input) (left : analyze a = .tip m s) (right : analyze b = .reset n u)
    (future : Int → Bool) :
    let P := choose m n s.1 u.1
    (read false (age m m) a (canonical P) future (site s.1).val).2 ≠
    (read false (age m m) b (canonical P) future (site s.1).val).2 := by
  let q := BlockProgram.prepare (t := age m m) (Compiled.prepare false (phaseOf (age m m)))
  have lit := tip a left future s.1 m m (Nat.le_refl m)
  rw [cell,aligned _ _ (Nat.le_refl m)] at lit
  dsimp only
  rw [raw b future _ q _ u (2*age m m-1-n) (by rw [right,Form.effect]),predict_exact,choose]
  split
  · rename_i on
    rw [adjacent_dark a left,on]
    decide
  · rename_i off
    rw [lit,Bool.eq_false_iff.mpr off]
    simp

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Flash

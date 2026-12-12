import CVLab.FrontSixthChecklist

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

open FrontFifth.History (canonical)

def lengths (width : Nat) := [0,124-width%8,118-width%8]

def horizon (width : Nat) := 63+4*(width/8)

def continuation (z : Int) : Bool := decide (0 ≤ z ∧ z < 120)

def Small (width : Nat) (p : Question) : Prop :=
  p.age ≤ horizon width ∧ p.offset < 120 ∧
    ∃ n ∈ lengths width, p.prior.representative p.age = canonical n

theorem lengths_bounded (member : n ∈ lengths width) :
    n = 0 ∨ 111 ≤ n ∧ n ≤ 124 := by
  simp only [lengths,List.mem_cons,List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | h <;> first | contradiction | omega

private theorem small_edge (pos : 0 < width) (i : Fin 5) :
    Small width (Question.edge width pos i) := by
  refine ⟨?_,?_,?_⟩
  · change probeAge width ≤ horizon width
    unfold probeAge horizon
    omega
  · simp only [Question.edge]; split <;> decide
  · let d := if i.val = 4 then 6 else 0
    let n := 2*probeAge width-8+1-width-d+7
    refine ⟨n,?_,rfl⟩
    simp only [lengths,List.mem_cons,List.not_mem_nil,n,probeAge,d]
    split <;> omega

private theorem small_threshold (positive : 0 < n) (fits : n ≤ width) :
    Small width (Question.threshold n) := by
  refine ⟨?_,?_,0,List.mem_cons_self,rfl⟩
  · change Question.thresholdAge n ≤ horizon width
    unfold Question.thresholdAge horizon
    omega
  · change 2*Question.thresholdAge n-n < 120
    unfold Question.thresholdAge
    omega

theorem checklist_small (mem : p ∈ checklist width) : Small width p := by
  rcases mem_checklist.mp mem with ⟨n,pos,fits,rfl⟩|⟨pos,i,rfl⟩|⟨b,fits,i,rfl⟩
  · exact small_threshold pos fits
  · exact small_edge pos i
  · refine ⟨?_,?_,0,List.mem_cons_self,rfl⟩
    · simp only [Question.pulse,horizon]
      have := (Reset.point3 i).2.1.isLt
      omega
    · change (Reset.point3 i).2.2.val < 120
      have := (Reset.point3 i).2.2.isLt
      omega

theorem separate_small (left : Form.Valid width f) (right : Form.Valid width g)
    (hit : separate width f g = some p) : Small width p :=
  checklist_small (separate_mem left right hit)

/-- Cutting the live continuation after its first 120 bits changes
    nothing inside any of the synthesized questions' causal cones. -/
theorem finite_read (input : Input) (past : Int → Bool) (rule : Bool) (t j : Nat)
    (small : j < 120) :
    read rule t input past (fun _ => true) j = read rule t input past continuation j := by
  let prior := FrontFifth.History.advancePast past input
  have same : ∀ z : Int, (j : Int)-t-t ≤ z → z ≤ (j : Int)-t+t →
      FrontPair.join prior (fun _ => true) z = FrontPair.join prior continuation z := by
    intro z _ hi
    by_cases neg : z < 0
    · simp only [FrontPair.join,if_pos neg]
    · simp only [FrontPair.join,if_neg neg,continuation,decide_eq_true (by omega : 0 ≤ z ∧ z < 120)]
  exact Prod.ext (FrontFifth.agrees rule t _ _ _ same) (FrontSixth.read_agrees rule t _ _ _ same)

def Fixed (width : Nat) (a b : Input) : Prop :=
  ∀ n ∈ lengths width, ∀ rule t, 60 ≤ t → t ≤ horizon width → ∀ j : Nat, j < 120 →
    ∀ line : Line, line.select (read rule t a (canonical n) continuation j) =
      line.select (read rule t b (canonical n) continuation j)

theorem token_reads (a b : Input) (len : FrontStream.span a = FrontStream.span b) :
    Token.compile a = Token.compile b ↔
      ∀ rule t, 60 ≤ t → ∀ past future j, read rule t a past future j = read rule t b past future j := by
  rw [Token.compile,Token.compile,Token.equal_iff,Word.eqv_iff]
  constructor
  · rintro ⟨_,same⟩ rule t late past future j
    let q := BlockProgram.prepare (t := t) (Compiled.prepare rule (FrontFifth.History.phaseOf t))
    rw [← decode_encode q late,← decode_encode q late,same rule t q late]
  · intro same
    refine ⟨len,?_⟩
    intro rule t q late past future j
    rw [decode_encode,decode_encode,same rule t late]

theorem input_none (a b : Input) (len : FrontStream.span a = FrontStream.span b) :
    separate (FrontStream.span a) (analyze a) (analyze b) = none ↔ Token.compile a = Token.compile b := by
  rw [← form_encode,← form_encode]
  exact separate_none (encode a) (encode b) len

/-- Three bounded pasts, one common finite right extension, three
    lines and a bounded range of ages suffice for every input pair. -/
theorem fixed_iff (a b : Input) (len : FrontStream.span a = FrontStream.span b) :
    Fixed (FrontStream.span a) a b ↔ Token.compile a = Token.compile b := by
  constructor
  · intro same
    rw [← input_none a b len]
    cases result : separate (FrontStream.span a) (analyze a) (analyze b) with
    | none => rfl
    | some p =>
      exfalso
      have valid : Form.Valid (FrontStream.span a) (analyze b) := len.symm ▸ analyze_valid b
      obtain ⟨bound,short,n,mem,hist⟩ := separate_small (analyze_valid a) valid result
      apply separate_physical a b len result
      rw [Question.physical,Question.physical,hist,finite_read _ _ _ _ _ short,finite_read _ _ _ _ _ short]
      exact same n mem p.rule p.age p.late bound p.offset short p.line
  · intro eq n _ rule t late _ j _ line
    exact congrArg line.select ((token_reads a b len).mp eq rule t late _ _ j)

/-- Each listed cell can also be read on the original sparse inputs
    with the same finite continuation of 120 live sites. -/
theorem checklist_physical (a b : Input) (len : FrontStream.span a = FrontStream.span b) :
    (∀ p ∈ checklist (FrontStream.span a),
      p.line.select (read p.rule p.age a (p.prior.representative p.age) continuation p.offset) =
      p.line.select (read p.rule p.age b (p.prior.representative p.age) continuation p.offset)) ↔
      Token.compile a = Token.compile b := by
  rw [Token.compile,Token.compile,Token.equal_iff,← checklist_iff (encode a) (encode b) len]
  have eq (p : Question) (mem : p ∈ checklist (FrontStream.span a)) (input : Input) :
      p.check (encode input) =
        p.line.select (read p.rule p.age input (p.prior.representative p.age) continuation p.offset) := by
    rw [Question.check_input,Question.physical,finite_read _ _ _ _ _ (checklist_small mem).2.1]
  constructor
  · intro agree p mem
    rw [eq p mem,eq p mem]
    exact agree p mem
  · intro agree p mem
    rw [← eq p mem,← eq p mem]
    exact agree p mem

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

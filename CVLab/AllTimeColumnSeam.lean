import CVLab.QuietSeamSynthesis
import CVLab.BlankColumnFront

namespace CVLab.CausalColumnSeam.QuietProbe

private theorem supported_rule (high : Bool) : probeRule high = life ∨ probeRule high = highLife := by
  cases high
  · exact .inl rfl
  · exact .inr rfl

/-- Once the three columns ahead have died, first-arrival propagation
    is the conjunction of all the first-step responses in the cone. -/
theorem quiet_readout (high : Bool) (delay : Nat) (y : Int) (line : Int → Bool) (rows : Int → Row)
    (clear : ∀ j, y-(delay : Int) ≤ j → j ≤ y+(delay : Int) →
      quiet high (rows (j-1)) (rows j) (rows (j+1)) = true) :
    readout (probeRule high) delay line (exterior rows) y = true ↔
      ∀ j, y-(delay : Int) ≤ j → j ≤ y+(delay : Int) →
        active high (rows (j-1)) (rows j) (rows (j+1)) 1 (verticalCount line j) = true := by
  let rule := probeRule high
  let start := ContiguousSeam.paste line (fun _ => false) (exterior rows)
  let front (j : Int) := active high (rows (j-1)) (rows j) (rows (j+1)) 1 (verticalCount line j)
  have same : readout rule delay line (exterior rows) y = evolve rule delay (shift (1,0) (columnOnly front)) ((delay : Int)+1,y) := by
    rw [← east_exact rule delay line (fun _ => false),show delay+1 = 1+delay by omega,evolve_add]
    change evolve rule delay (step rule start) ((delay : Int)+1,y) = _
    apply evolve_local rule delay
    intro p within
    by_cases on : p.1 = 1
    · have coord : (1,p.2) = p := Prod.ext on.symm rfl
      rw [← coord]
      simpa [shift,sub,columnOnly,front,start,rule] using first_active high line rows p.2
    · have enough : 2 ≤ p.1 := by omega
      have away : p.1-1 ≠ 0 := by omega
      have off := first_quiet high line rows p.1 p.2 enough (clear p.2 (by omega) (by omega))
      have pair : (p.1,p.2) = p := by cases p <;> rfl
      rw [pair] at off
      exact off.trans (by simp [shift,sub,columnOnly,away])
  rw [same,evolve_shift]
  have pos : sub ((delay : Int)+1,y) (1,0) = ((delay : Int),y) := by simp [sub]
  rw [show shift (1,0) (evolve rule delay (columnOnly front)) ((delay : Int)+1,y) =
    evolve rule delay (columnOnly front) (sub ((delay : Int)+1,y) (1,0)) from rfl,pos]
  exact blank_frontier_exact rule (supported_rule high) delay front y

private theorem verticalCount_small (line : Int → Bool) (y : Int) : verticalCount line y < 4 := by
  unfold verticalCount tripleCount
  generalize line (y-1) = a
  generalize line y = b
  generalize line (y+1) = c
  cases a <;> cases b <;> cases c <;> decide

/-- A physical exterior using only three columns distinguishes the two
    initial seams at the earliest arrival whenever one count differs. -/
theorem distinct_readout (high : Bool) (delay : Nat) (y : Int) (a b : Int → Bool)
    (mid : Int) (left : y-(delay : Int) ≤ mid) (right : mid ≤ y+(delay : Int))
    (different : verticalCount a mid ≠ verticalCount b mid) :
    ∃ rows : Int → Row, readout (probeRule high) delay a (exterior rows) y = true ∧
      readout (probeRule high) delay b (exterior rows) y = false := by
  let reject : Fin 4 := ⟨verticalCount b mid,verticalCount_small b mid⟩
  obtain ⟨rows,known,bad⟩ := isolate_count high a (y-(delay : Int)) mid (y+(delay : Int)) left right reject different.symm
  have clear : ∀ j, y-(delay : Int) ≤ j → j ≤ y+(delay : Int) →
      quiet high (rows (j-1)) (rows j) (rows (j+1)) = true := fun j l h =>
    (Bool.and_eq_true_iff.mp (known j l h)).1
  refine ⟨rows,(quiet_readout high delay y a rows clear).mpr (fun j l h => (Bool.and_eq_true_iff.mp (known j l h)).2),?_⟩
  apply Bool.eq_false_iff.mpr
  intro impossible
  have yes := (quiet_readout high delay y b rows clear).mp impossible mid left right
  exact Bool.noConfusion (yes.symm.trans bad)

private theorem exact_rule_code_iff (high : Bool) (delay : Nat) {height : Nat} (positive : 0 < height)
    {Code : Type} (encode : Port height delay → Code) :
    ExactCutCode (bankAccepts (probeRule high) delay) (bankAccepts (probeRule high) delay) encode ↔
      ∀ a b, encode a = encode b → ∀ i, ContiguousSeam.signature a i = ContiguousSeam.signature b i := by
  apply exact_of_row_separation _ _ _ positive encode
  intro a b same j
  let mid : Int := (j.val : Int)-(delay : Int)
  have fits := j.isLt
  have readA : verticalCount (signal (height := 1) (delay := delay) a) mid = ContiguousSeam.signature a j :=
    signature_at a j
  have readB : verticalCount (signal (height := 1) (delay := delay) b) mid = ContiguousSeam.signature b j :=
    signature_at b j
  apply Classical.byContradiction
  intro conflict
  have apart : verticalCount (signal (height := 1) (delay := delay) a) mid ≠
      verticalCount (signal (height := 1) (delay := delay) b) mid := by
    rwa [readA,readB]
  obtain ⟨rows,yes,no⟩ := distinct_readout high delay 0 _ _ mid (by dsimp [mid]; omega) (by dsimp [mid]; omega) apart
  have actual := same (exterior rows)
  rw [yes,no] at actual
  contradiction

end CVLab.CausalColumnSeam.QuietProbe

namespace CVLab.CausalColumnSeam

/-- At every positive observation time, the exact semantic quotient for
    the earliest-arrival column interface is the vector of triple counts. -/
theorem all_time_code_iff (rule : Rule) (supported : rule = life ∨ rule = highLife) (delay : Nat)
    {height : Nat} (positive : 0 < height) {Code : Type} (encode : Port height delay → Code) :
    ExactCutCode (bankAccepts rule delay) (bankAccepts rule delay) encode ↔
      ∀ a b, encode a = encode b → ∀ i, ContiguousSeam.signature a i = ContiguousSeam.signature b i := by
  rcases supported with rfl | rfl
  · exact QuietProbe.exact_rule_code_iff false delay positive encode
  · exact QuietProbe.exact_rule_code_iff true delay positive encode

theorem all_time_bits_lower (rule : Rule) (supported : rule = life ∨ rule = highLife) (height delay bits : Nat)
    (positive : 0 < height) (many : 2 ≤ height+2*delay) (encode : Port height delay → Fin (2^bits))
    (exact : ExactCutCode (bankAccepts rule delay) (bankAccepts rule delay) encode) :
    height+2*delay+2 ≤ bits :=
  ContiguousSeam.contiguous_bits_lower rule supported _ _ many encode
    ((ContiguousSeam.exact_code_iff rule supported _).mpr
      ((all_time_code_iff rule supported delay positive encode).mp exact))

def minimumBits (height delay : Nat) : Nat :=
  if height+2*delay = 1 then 2 else height+2*delay+2

theorem minimum_bits_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) (height delay : Nat)
    (positive : 0 < height) :
    (∃ encode : Port height delay → Fin (2^(minimumBits height delay)),
      ExactCutCode (bankAccepts rule delay) (bankAccepts rule delay) encode) ∧
    (∀ bits (encode : Port height delay → Fin (2^bits)),
      ExactCutCode (bankAccepts rule delay) (bankAccepts rule delay) encode →
        minimumBits height delay ≤ bits) := by
  by_cases small : height+2*delay = 1
  · have h : height = 1 := by omega
    have d : delay = 0 := by omega
    subst height
    subst delay
    change (∃ encode : Port 1 0 → Fin 4, ExactCutCode (bankAccepts rule 0) (bankAccepts rule 0) encode) ∧ _
    refine ⟨⟨ContiguousSeam.oneRowCode,?_⟩,fun bits encode valid => ?_⟩
    · apply (all_time_code_iff rule supported 0 (by decide) _).mpr
      exact (ContiguousSeam.exact_code_iff rule supported _).mp (ContiguousSeam.one_row_exact rule supported)
    · exact ContiguousSeam.one_row_bits_lower rule supported bits encode
        ((ContiguousSeam.exact_code_iff rule supported _).mpr
          ((all_time_code_iff rule supported 0 (by decide) encode).mp valid))
  · rw [minimumBits,if_neg small]
    refine ⟨⟨ContiguousSeam.toCode (height := height+2*delay),?_⟩,?_⟩
    · exact physical_code rule height delay
    · exact fun bits encode exact => all_time_bits_lower rule supported height delay bits positive (by omega) encode exact

end CVLab.CausalColumnSeam

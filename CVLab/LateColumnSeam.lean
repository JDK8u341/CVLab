import CVLab.ColumnSeamProbeCertificate

namespace CVLab.CausalColumnSeam

def lateReadout (rule : Rule) {height : Nat} (port : Port height 1)
    (outside : Config) (y : Int) : Bool :=
  columnReadout rule 1 1 (signal (height := height) (delay := 1) port) outside y

private def distinguishing : List Nat := [8195,1090,4352,224,4228,322,196]

private theorem distinguishing_verified (high : Bool) : checkColumnBits 1 1 high distinguishing = true := by
  cases high <;> decide +kernel

private def sparse : List Nat := 0 :: (List.range 20).map (2^·)

set_option maxRecDepth 5000 in
private theorem sparse_verified (high : Bool) : checkCountsSufficeFor 1 1 high sparse = true := by
  cases high <;> decide +kernel

/-- Every test using zero or one live cell in the exterior of the
    five-by-five cone preserves the triple-count equivalence. -/
theorem late_sparse_preserves (high : Bool) (a b : Port 1 1)
    (same : ∀ j, ContiguousSeam.signature a j = ContiguousSeam.signature b j)
    (mask : Nat) (sparseMask : mask = 0 ∨ ∃ i < 20, mask = 2^i) :
    lateReadout (probeRule high) a (sampleProbeAt 1 1 mask) 0 =
      lateReadout (probeRule high) b (sampleProbeAt 1 1 mask) 0 := by
  apply counts_suffice_for_probes 1 1 high sparse (sparse_verified high) a b same mask
  rcases sparseMask with rfl | ⟨i,bound,rfl⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr bound,rfl⟩)

/-- Two exterior cells suffice to separate equal signatures one step
    after the first possible arrival at the observation column. -/
theorem late_two_cell_counterexample (high : Bool) :
    (∀ j, ContiguousSeam.signature (13 : Port 1 1) j = ContiguousSeam.signature (22 : Port 1 1) j) ∧
    lateReadout (probeRule high) (13 : Port 1 1) (sampleProbeAt 1 1 5) 0 = false ∧
    lateReadout (probeRule high) (22 : Port 1 1) (sampleProbeAt 1 1 5) 0 = true := by
  have counts : ∀ j, ContiguousSeam.signature (13 : Port 1 1) j = ContiguousSeam.signature (22 : Port 1 1) j := by
    decide +kernel
  refine ⟨counts,?_,?_⟩
  · unfold lateReadout
    rw [← sampleLanesAt_exact]
    cases high <;> decide +kernel
  · unfold lateReadout
    rw [← sampleLanesAt_exact]
    cases high <;> decide +kernel

def columnPortReadout (rule : Rule) (delay column : Nat) {height : Nat} (port : Port height delay)
    (outside : Config) (y : Int) : Bool :=
  columnReadout rule delay column (signal (height := height) (delay := delay) port) outside y

private theorem columnPort_row {height : Nat} (rule : Rule) (delay column : Nat) (port : Port height delay)
    (row : Fin height) (outside : Config) :
    columnPortReadout rule delay column port (shift (0,row.val) outside) row.val =
      columnPortReadout rule delay column (rowPort delay port row) outside 0 := by
  unfold columnPortReadout columnReadout
  let shifted := selectSites (fun p => decide (p.1 = (column : Int)-1))
    (fun p => signal (height := height) (delay := delay) port (p.2+row.val)) outside
  have same : selectSites (fun p => decide (p.1 = (column : Int)-1))
      (fun p => signal (height := height) (delay := delay) port p.2)
      (shift (0,row.val) outside) = shift (0,row.val) shifted := by
    funext p
    simp [shift,sub,selectSites,shifted]
  change evolve rule (delay+1) (selectSites (fun p => decide (p.1 = (column : Int)-1))
    (fun p => signal (height := height) (delay := delay) port p.2)
    (shift (0,row.val) outside)) (delay,row.val) = _
  rw [same,evolve_shift]
  simp only [shift,sub,Int.sub_zero,Int.sub_self]
  apply evolve_local
  intro q near
  by_cases seam : q.1 = (column : Int)-1
  · simp only [shifted,selectSites,decide_eq_true seam,if_true]
    exact rowPort_reads delay port row q.2 (by omega) (by omega)
  · simp [shifted,selectSites,seam]

/-- A separating family for one row implies injectivity of every code
    preserving the column readouts at arbitrary height. -/
theorem column_code_of_probes {height : Nat} (positive : 0 < height) (delay column : Nat)
    (high : Bool) (patterns : List Nat) (checked : checkColumnBits delay column high patterns = true)
    {Code : Type} (encode : Port height delay → Code) :
    (∀ a b, encode a = encode b → ∀ outside (row : Fin height),
      columnPortReadout (probeRule high) delay column a outside row.val =
        columnPortReadout (probeRule high) delay column b outside row.val) ↔
    (∀ a b, encode a = encode b → a = b) := by
  constructor
  · intro keeps a b equal
    have slices (row : Fin height) : rowPort delay a row = rowPort delay b row := by
      apply column_bits_of_probes delay column high patterns checked
      intro mask _
      have observed := keeps a b equal (shift (0,row.val) (sampleProbeAt delay column mask)) row
      rwa [columnPort_row,columnPort_row] at observed
    apply BitVec.eq_of_getLsbD_eq
    intro i fits
    let row : Fin height := ⟨min i (height-1),by omega⟩
    have before : row.val ≤ i := by dsimp [row]; omega
    have offsetFits : i-row.val < 1+2*delay+2 := by dsimp [row]; omega
    have here := congrArg (fun w => w.getLsbD (i-row.val)) (slices row)
    have width : i-row.val < 1+(2*delay+2) := by omega
    simp only [rowPort,BitVec.getLsbD_extractLsb',width,offsetFits,decide_true,Bool.true_and,
      show row.val+(i-row.val)=i by omega] at here
    exact here
  · intro injective a b same outside row
    rw [injective a b same]

/-- Every physical bit of a contiguous column can be recovered from
    two-step readouts at distance one in common fixed exterior contexts. -/
theorem late_code_iff {height : Nat} (positive : 0 < height) (high : Bool) {Code : Type}
    (encode : Port height 1 → Code) :
    (∀ a b, encode a = encode b → ∀ outside (row : Fin height),
      lateReadout (probeRule high) a outside row.val = lateReadout (probeRule high) b outside row.val) ↔
      (∀ a b, encode a = encode b → a = b) :=
  column_code_of_probes positive 1 1 high distinguishing (distinguishing_verified high) encode

theorem column_bits_lower_of_injective (height delay bits : Nat) (encode : Port height delay → Fin (2^bits))
    (injective : ∀ a b, encode a = encode b → a = b) : height+2*delay+2 ≤ bits := by
  let codes := (List.finRange (2^(height+2*delay+2))).map (encode ∘ BitVec.ofFin)
  have distinct : codes.Nodup := by
    apply List.pairwise_map.mpr
    refine (finRange_distinct _).imp (fun separate collision => separate ?_)
    exact congrArg BitVec.toFin (injective _ _ collision)
  have count := nodup_length_of_subset codes (List.finRange (2^bits)) distinct (fun b _ => mem_finRange b)
  simp only [codes,List.length_map,List.length_finRange] at count
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp count

theorem late_bits_lower (height bits : Nat) (positive : 0 < height) (high : Bool)
    (encode : Port height 1 → Fin (2^bits))
    (keeps : ∀ a b, encode a = encode b → ∀ outside (row : Fin height),
      lateReadout (probeRule high) a outside row.val = lateReadout (probeRule high) b outside row.val) :
    height+4 ≤ bits :=
  column_bits_lower_of_injective height 1 bits encode ((late_code_iff positive high encode).mp keeps)

end CVLab.CausalColumnSeam

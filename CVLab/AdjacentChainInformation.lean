import CVLab.FourSlotChain
import CVLab.FiniteBehavior

namespace CVLab

open BoundaryMachine

def eastFromVisible (visible : Fin 128) : Fin 4 :=
  ⟨bit (visible.val.testBit 6) + 2 * bit (visible.val.testBit 4), by
    have bound : ∀ a b : Bool, bit a + 2 * bit b < 4 := by decide
    exact bound _ _⟩

private def tileWithHidden (tag : Fin 4) : Fin 512 := ⟨48 + tag.val, by have := tag.isLt; omega⟩

private def rawTag (tag : Fin 4) : Fin 8 := Fin.castLE (by decide) tag

theorem chainToEast_visible (rule : Rule) (state : Fin 512) :
    chainToEast state = eastFromVisible ((fourSlotSource rule).emit state) :=
  (by decide +kernel : ∀ s : Fin 512,
    chainToEast s = eastFromVisible ((fourSlotSource life).emit s)) state

private theorem tile_hidden_visible (rule : Rule) (tag : Fin 4) :
    (fourSlotSource rule).emit (tileWithHidden tag) = (fourSlotSource rule).emit 48 :=
  (by decide +kernel : ∀ tag : Fin 4,
    (fourSlotSource life).emit (tileWithHidden tag) = (fourSlotSource life).emit 48) tag

private theorem tile_hidden_raw (tag : Fin 4) : chainRawToWest (tileWithHidden tag) = rawTag tag :=
  (by decide +kernel : ∀ tag : Fin 4, chainRawToWest (tileWithHidden tag) = rawTag tag) tag

private theorem hidden_outside_west_column (tag : Fin 4) (p : Point) (east : 1 ≤ p.1) :
    tileInput (tileWithHidden tag) 0 p = tileInput 48 0 p := by
  unfold tileInput
  by_cases present : p ∈ fourSlotBoard.cells
  · have checked : fourSlotBoard.cells.all (fun q => decide (1 ≤ q.1 → ∀ tag : Fin 4,
        decodeSites fourSlotBoard.cells (tileWithHidden tag) q = decodeSites fourSlotBoard.cells 48 q)) = true := by
      decide +kernel
    rw [(of_decide_eq_true (List.all_eq_true.mp checked p present)) east tag]
  · rw [decodeSites_outside _ _ present, decodeSites_outside _ _ present]

private def seamResponse (rule : Rule) (tag : Fin 4) : Fin 4 :=
  chainToEast (chainRawAdvance rule 0 0 (rawTag tag) 48)

private theorem seam_advance_congr (rule : Rule) (driver : Fin 2) (a b : Fin 512)
    (westA westB : Fin 4) (east : Fin 8)
    (agrees : ∀ q : Point, 1 ≤ q.1 → tileInput a driver q = tileInput b driver q) :
    chainToEast (chainRawAdvance rule driver westA east a) = chainToEast (chainRawAdvance rule driver westB east b) := by
  unfold chainToEast
  apply encodeSites_congr
  intro p onSeam
  have owned : add p (3,0) ∈ fourSlotBoard.cells := by
    simp only [chainWestSites, List.mem_cons, List.not_mem_nil, or_false] at onSeam
    rcases onSeam with rfl | rfl <;> decide
  have rightColumn : (add p (3,0)).1 = 2 := by
    simp only [chainWestSites, List.mem_cons, List.not_mem_nil, or_false] at onSeam
    rcases onSeam with rfl | rfl <;> decide
  unfold chainRawAdvance
  rw [decodeSites_encode_at _ _ owned, decodeSites_encode_at _ _ owned]
  apply step_local
  intro q near
  have rightOwn : 1 ≤ q.1 := by omega
  have notWest : q.1 ≠ -1 := by omega
  simp [chainInputConfig, selectSites, notWest, agrees q rightOwn]

private theorem east_step_ignores_hidden (rule : Rule) (self east : Fin 4) (west : Fin 4) :
    chainToEast (chainRawAdvance rule 0 west (rawTag east) (tileWithHidden self)) = seamResponse rule east :=
  seam_advance_congr rule 0 _ _ west 0 _ (hidden_outside_west_column self)

private theorem seamResponse_injective (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ∀ a b : Fin 4, seamResponse rule a = seamResponse rule b → a = b := by
  rcases supported with rfl | rfl <;> decide +kernel

private def hiddenChain {seams : Nat} (tags : Fin seams → Fin 4) (i : Fin (seams + 1)) : Fin 512 :=
  tileWithHidden (if positive : 0 < i.val then tags ⟨i.val - 1, by omega⟩ else 0)

private theorem hiddenChain_same_visible {seams : Nat} (rule : Rule) (tags : Fin seams → Fin 4) :
    (placedFourSlotMachine (seams + 1) 3 rule).emit (hiddenChain tags) =
      fun _ => (fourSlotSource rule).emit 48 := by
  funext i
  rw [placedFourSlot_chain_emit]
  exact tile_hidden_visible _ _

/-- Read both seam cells on the left side after a zero-driver step. -/
def chainNextSeam {seams : Nat} (rule : Rule) (states : Fin (seams + 1) → Fin 512) (i : Fin seams) : Fin 4 :=
  eastFromVisible ((placedFourSlotMachine (seams + 1) 3 rule).emit
    ((placedFourSlotMachine (seams + 1) 3 rule).advance (fun _ => 0) states) i.castSucc)

private theorem hiddenChain_reports {seams : Nat} (rule : Rule) (tags : Fin seams → Fin 4) (i : Fin seams) :
    chainNextSeam rule (hiddenChain tags) i = seamResponse rule (tags i) := by
  unfold chainNextSeam
  rw [placedFourSlot_chain_emit, ← chainToEast_visible, placedFourSlot_raw_advance]
  have east : chainNext 0 (chainRawToWest ∘ hiddenChain tags) i.castSucc = rawTag (tags i) := by
    have within : i.castSucc.val + 1 < seams + 1 := Nat.succ_lt_succ i.isLt
    unfold chainNext
    rw [dif_pos within]
    change chainRawToWest (hiddenChain tags i.succ) = _
    unfold hiddenChain
    have positive : 0 < i.succ.val := Nat.zero_lt_succ i.val
    rw [dif_pos positive]
    exact tile_hidden_raw (tags i)
  rw [east]
  exact east_step_ignores_hidden _ _ _ _

private def hiddenDigits {seams : Nat} (word : Fin (4 ^ seams)) (i : Fin seams) : Fin 4 :=
  ⟨(word.val / 2 ^ (2 * i.val)) % 4, Nat.mod_lt _ (by decide)⟩

private theorem hiddenDigits_injective {seams : Nat} (a b : Fin (4 ^ seams))
    (equal : ∀ i, hiddenDigits a i = hiddenDigits b i) : a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases inside : k < 2 * seams
  · let i : Fin seams := ⟨k / 2, by omega⟩
    have lastBit := congrArg (fun (digit : Fin 4) => digit.val.testBit (k % 2)) (equal i)
    change ((a.val / 2 ^ (2 * (k / 2))) % 2^2).testBit (k % 2) =
      ((b.val / 2 ^ (2 * (k / 2))) % 2^2).testBit (k % 2) at lastBit
    have position : k % 2 + 2 * (k / 2) = k := by omega
    simpa only [Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt k (by decide : 0 < 2)),
      Bool.true_and, Nat.testBit_div_two_pow, position] using lastBit
  · have power : 4 ^ seams ≤ 2 ^ k := by
      rw [show (4 : Nat) ^ seams = 2 ^ (2 * seams) by rw [Nat.pow_mul]]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt inside)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt power),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt power)]

/-- Even with access to the entire public snapshot, predicting all next seam pairs requires four hidden classes per seam. -/
theorem adjacentChain_hidden_lower (rule : Rule) (supported : rule = life ∨ rule = highLife) (seams : Nat)
    {size : Nat} (summary : (Fin (seams + 1) → Fin 512) → Fin size)
    (sufficient : ∀ a b, (placedFourSlotMachine (seams + 1) 3 rule).emit a = (placedFourSlotMachine (seams + 1) 3 rule).emit b →
      summary a = summary b → ∀ i : Fin seams, chainNextSeam rule a i = chainNextSeam rule b i) :
    4 ^ seams ≤ size := by
  let code (word : Fin (4 ^ seams)) := summary (hiddenChain (hiddenDigits word))
  have injective (a b : Fin (4 ^ seams)) (equal : code a = code b) : a = b := by
    apply hiddenDigits_injective
    intro i
    have visible := (hiddenChain_same_visible rule (hiddenDigits a)).trans
      (hiddenChain_same_visible rule (hiddenDigits b)).symm
    have next := sufficient _ _ visible equal i
    rw [hiddenChain_reports, hiddenChain_reports] at next
    exact seamResponse_injective rule supported _ _ next
  let words := (List.finRange (4 ^ seams)).map code
  have distinct : words.Nodup := List.pairwise_map.mpr
    ((finRange_distinct (4 ^ seams)).imp fun different equal => different (injective _ _ equal))
  have count := nodup_length_of_subset words (List.finRange size) distinct (fun i _ => mem_finRange i)
  simpa [words] using count

private theorem east_own_sites_visible (p : Point) (owned : p ∈ fourSlotBoard.cells) (east : 1 ≤ p.1) :
    p ∈ fourSlotBoard.outlet := by
  have checked : fourSlotBoard.cells.all (fun q => decide (1 ≤ q.1 → q ∈ fourSlotBoard.outlet)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked p owned) east

private theorem visible_agrees_to_east (rule : Rule) (a b : Fin 512) (driver : Fin 2)
    (same : (fourSlotSource rule).emit a = (fourSlotSource rule).emit b) (p : Point) (east : 1 ≤ p.1) :
    tileInput a driver p = tileInput b driver p := by
  unfold tileInput
  by_cases owned : p ∈ fourSlotBoard.cells
  · have visible := east_own_sites_visible p owned east
    have measured := congrArg (fun bits => decodeSites fourSlotBoard.outlet bits p) same
    change decodeSites fourSlotBoard.outlet (encodeSites fourSlotBoard.outlet (decodeSites fourSlotBoard.cells a)) p =
      decodeSites fourSlotBoard.outlet (encodeSites fourSlotBoard.outlet (decodeSites fourSlotBoard.cells b)) p at measured
    rw [decodeSites_encode_at _ _ visible, decodeSites_encode_at _ _ visible] at measured
    rw [measured]
  · rw [decodeSites_outside _ _ owned, decodeSites_outside _ _ owned]

private theorem west_raw_visible_tag (rule : Rule) (state : Fin 512) :
    (chainRawToWest state).val = state.val % 4 + 4 * bit (((fourSlotSource rule).emit state).val.testBit 0) :=
  (by decide +kernel : ∀ s : Fin 512,
    (chainRawToWest s).val = s.val % 4 + 4 * bit (((fourSlotSource life).emit s).val.testBit 0)) state

private theorem baseFour (seams : Nat) : 4 ^ seams = 2 ^ (2 * seams) := by rw [Nat.pow_mul]

/-- The extra payload consists of two hidden bits in each tile to the right of a seam. -/
def adjacentChain_payload {seams : Nat} (states : Fin (seams + 1) → Fin 512) : Fin (4 ^ seams) :=
  let read := fun k : Nat => if inside : k / 2 < seams then (states ⟨k / 2 + 1, by omega⟩).val.testBit (k % 2) else false
  ⟨packBits read 0 (2 * seams), by rw [baseFour]; exact packBits_bound _ _⟩

private theorem payload_same_tag {seams : Nat} {a b : Fin (seams + 1) → Fin 512}
    (same : adjacentChain_payload a = adjacentChain_payload b) (i : Fin seams) :
    (a i.succ).val % 4 = (b i.succ).val % 4 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases small : k < 2
  · let position := 2 * i.val + k
    have near : position < 2 * seams := by have := i.isLt; omega
    have column : position / 2 = i.val := by dsimp [position]; omega
    have bitIndex : position % 2 = k := by dsimp [position]; omega
    have tag := congrArg (fun (code : Fin (4 ^ seams)) => code.val.testBit position) same
    simp only [adjacentChain_payload, testBit_packBits, Nat.zero_le, Nat.zero_add, true_and, if_pos near,
      column, dif_pos i.isLt, bitIndex] at tag
    change ((a i.succ).val % 2^2).testBit k = ((b i.succ).val % 2^2).testBit k
    simpa only [Nat.testBit_mod_two_pow, decide_eq_true small, Bool.true_and] using tag
  · simp only [show (4 : Nat) = 2^2 from rfl, Nat.testBit_mod_two_pow, decide_eq_false small, Bool.false_and]

theorem adjacentChain_payload_sufficient (rule : Rule) (seams : Nat)
    (a b : Fin (seams + 1) → Fin 512)
    (visible : (placedFourSlotMachine (seams + 1) 3 rule).emit a = (placedFourSlotMachine (seams + 1) 3 rule).emit b)
    (hidden : adjacentChain_payload a = adjacentChain_payload b) (i : Fin seams) :
    chainNextSeam rule a i = chainNextSeam rule b i := by
  have sameAt (j : Fin (seams + 1)) : (fourSlotSource rule).emit (a j) = (fourSlotSource rule).emit (b j) := by
    simpa only [placedFourSlot_chain_emit] using congrFun visible j
  have rawSame : chainRawToWest (a i.succ) = chainRawToWest (b i.succ) := by
    apply Fin.ext
    rw [west_raw_visible_tag rule, west_raw_visible_tag rule, payload_same_tag hidden i, sameAt i.succ]
  unfold chainNextSeam
  simp only [placedFourSlot_chain_emit, ← chainToEast_visible, placedFourSlot_raw_advance]
  have nextAt (states : Fin (seams + 1) → Fin 512) :
      chainNext 0 (chainRawToWest ∘ states) i.castSucc = chainRawToWest (states i.succ) := by
    have fits : i.castSucc.val + 1 < seams + 1 := Nat.succ_lt_succ i.isLt
    unfold chainNext
    rw [dif_pos fits]
    rfl
  rw [nextAt, nextAt, rawSame]
  exact seam_advance_congr rule 0 _ _ _ _ _ (visible_agrees_to_east rule _ _ 0 (sameAt i.castSucc))

end CVLab

import CVLab.OverlappingAffineReadout
import CVLab.StencilOverlapSharp

namespace CVLab.StencilCompletion

theorem unpackRows_at {n : Nat} (bits : BitVec (5*n)) (i : Nat) (inside : i < n) :
    rowWord ((unpackRows n bits)[i]'(by simpa only [unpackRows_length] using inside)) =
      bits.extractLsb' (5*i) 5 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      change rowWord (bits.extractLsb' 0 5).toFin = bits.extractLsb' 0 5
      exact BitVec.ofFin_toFin _
    | succ i =>
      have earlier := ih (bits.extractLsb' 5 (5*n)) i (by omega)
      rw [extract_nested bits 5 (5*n) (5*i) 5 (by omega),
        show 5+5*i = 5*(i+1) by omega] at earlier
      simpa only [unpackRows,List.getElem_cons_succ] using earlier

theorem RowFits.slice {seed : Config} {base : Int} {n : Nat} {bits : BitVec (5*n)}
    (fits : RowFits seed base (unpackRows n bits)) (start height : Nat) (inside : start+height ≤ n) :
    RowFits seed (base+(start : Int)) (unpackRows height (bits.extractLsb' (5*start) (5*height))) := by
  intro i
  have inSlice : i.val < height := by simpa only [unpackRows_length] using i.isLt
  have inWhole : start+i.val < n := by omega
  have src := fits ⟨start+i.val,by simpa only [unpackRows_length] using inWhole⟩
  rw [show base+(↑(start+i.val) : Int) = base+(start : Int)+(i.val : Int) by omega] at src
  rw [src]
  have before := unpackRows_at bits (start+i.val) inWhole
  have after := unpackRows_at (bits.extractLsb' (5*start) (5*height)) i.val inSlice
  rw [extract_nested bits (5*start) (5*height) (5*i.val) 5 (by omega),
    show 5*start+5*i.val = 5*(start+i.val) by omega] at after
  exact congrArg BitVec.toFin (before.trans after.symm)

private theorem playRows_top (high : Bool) (entry : RowSeam) (fill : List Row5) :
    (entry.1 :: entry.2 :: fill).getLast? = some (playRows high entry fill).2.2 := by
  induction fill generalizing entry with
  | nil => rfl
  | cons row rest ih =>
    rcases entry with ⟨a,b⟩
    simpa only [List.getLast?_cons_cons,playRows] using ih (b,row)

private theorem RowFragment.packEndpoints {high : Bool} {entry exit : RowSeam} {word : List Row3}
    (fr : RowFragment high entry exit word) :
    ∃ bits : BitVec (5*(word.length+2)), packedSuccess high word bits = true ∧
      bits.extractLsb' 0 5 = rowWord entry.1 ∧
      bits.extractLsb' (5*(word.length+2)-5) 5 = rowWord exit.2 := by
  let rows := entry.1 :: entry.2 :: fr.fill
  have length : rows.length = word.length+2 := by
    simp only [rows,List.length_cons,fr.fill_length,Nat.add_assoc]
  let bits := (packRowList rows).cast (congrArg (5 * ·) length)
  have unpacked : unpackRows (word.length+2) bits = rows := unpackRows_surj rows _ length
  refine ⟨bits,?_,?_,?_⟩
  · unfold packedSuccess
    rw [unpacked]
    change ((playRows high entry fr.fill).1 == word) = true
    simp only [fr.checked,beq_self_eq_true]
  · have reads := unpackRows_at bits 0 (by omega : 0 < word.length+2)
    have first : (unpackRows (word.length+2) bits)[0]? = some entry.1 := by rw [unpacked]; rfl
    have someRow := List.getElem?_eq_getElem (l := unpackRows (word.length+2) bits)
      (by simp only [unpackRows_length]; omega : 0 < (unpackRows (word.length+2) bits).length)
    rw [someRow] at first
    exact reads.symm.trans (congrArg rowWord (Option.some.inj first))
  · have last : rows.getLast? = some exit.2 := by
      have actual := playRows_top high entry fr.fill
      rw [fr.checked] at actual
      exact actual
    rw [← unpacked,List.getLast?_eq_getElem?,unpackRows_length] at last
    have index : word.length+2-1 < word.length+2 := by omega
    rw [List.getElem?_eq_getElem (by simpa only [unpackRows_length] using index)] at last
    rw [show 5*(word.length+2)-5 = 5*(word.length+2-1) by omega]
    exact (unpackRows_at bits _ index).symm.trans (congrArg rowWord (Option.some.inj last))

private theorem runEnds_of_resets (high : Bool) (tables : Row3 → EdgeTable)
    (valid : ValidEdgeTables high tables)
    (forwardReset : ∀ age, forwardRows freeRowEdges
      (blockForward tables (iterate (blockForward tables) age fullSeamSet)) = fullSeamSet)
    (backwardReset : ∀ age, backwardRows freeRowEdges
      (blockBackward tables (iterate (blockBackward tables) age fullSeamSet)) = fullSeamSet) (age : Nat) :
    CompleteEnds 5 (stripReadout high (age+1)) := by
  rw [stripReadout_transfer]
  constructor
  · intro port
    have full : backwardRows freeRowEdges
        (scanBackward tables fullSeamSet (overlapWord (age+1))) = fullSeamSet := by
      rw [scanBackward_repeat,iterate]
      exact backwardReset age
    obtain ⟨b,good⟩ := (looseSeam_backward _).mp full port.toFin
    obtain ⟨exit,_,⟨fr⟩⟩ :=
      (scanBackward_path high tables valid fullSeamSet _ (port.toFin,b)).mp good
    obtain ⟨bits,accepts,reads,_⟩ := fr.packEndpoints
    exact ⟨bits,accepts,reads.trans (BitVec.ofFin_toFin port)⟩
  · intro port
    have full : forwardRows freeRowEdges
        (scanForward tables fullSeamSet (overlapWord (age+1))) = fullSeamSet := by
      rw [scanForward_repeat,iterate]
      exact forwardReset age
    obtain ⟨a,good⟩ := (looseSeam_forward _).mp full port.toFin
    obtain ⟨entry,_,⟨fr⟩⟩ :=
      (scanForward_path high tables valid fullSeamSet _ (a,port.toFin)).mp good
    obtain ⟨bits,accepts,_,reads⟩ := fr.packEndpoints
    exact ⟨bits,accepts,reads.trans (BitVec.ofFin_toFin port)⟩

/-- The bottom row and the top row can each be prescribed freely at an
    outer port of a nonempty run. These are two single-port guarantees. -/
theorem stripReadout_completeEnds (high : Bool) (age : Nat) :
    CompleteEnds 5 (stripReadout high (age+1)) := by
  cases high
  · exact runEnds_of_resets false ProfilesLife.tables ProfilesLife.tables_valid
      ProfilesLife.front_reset ProfilesLife.back_reset age
  · exact runEnds_of_resets true ProfilesHighLife.tables ProfilesHighLife.tables_valid
      ProfilesHighLife.front_reset ProfilesHighLife.back_reset age

end CVLab.StencilCompletion

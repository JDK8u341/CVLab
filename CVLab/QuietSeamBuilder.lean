import CVLab.AllTimeColumnSeam
import CVLab.QuietSeamWidth

namespace CVLab.CausalColumnSeam.QuietProbe

private def compareAt (high : Bool) (a b : Int → Bool) (mark y : Int) : RowTest :=
  fun u v w => accepts high u v w (verticalCount a y) &&
    (if y = mark then !active high u v w 1 (verticalCount b y) else true)

private def compareRows (high : Bool) (a b : Int → Bool) (lo mark hi : Int) : List RowTest :=
  (List.range (hi-lo+1).toNat).map (fun i : Nat => compareAt high a b mark (lo+(i : Int)))

private theorem compare_length (high : Bool) (a b : Int → Bool) (lo mark hi : Int) :
    (compareRows high a b lo mark hi).length = (hi-lo+1).toNat := by
  simp [compareRows]

private theorem compare_get (high : Bool) (a b : Int → Bool) (lo mark hi : Int)
    (i : Fin (compareRows high a b lo mark hi).length) :
    (compareRows high a b lo mark hi)[i] = compareAt high a b mark (lo+(i.val : Int)) := by
  change ((List.range _).map _)[i.val]'i.isLt = _
  rw [List.getElem_map,List.getElem_range]

private def placedRows (lo : Int) (answer : Row × Row × List Row) : Int → Row :=
  let raster := (answer.1::answer.2.1::answer.2.2).toArray
  fun y => if lo-1 ≤ y then (raster[(y-lo+1).toNat]?).getD 0 else 0

private theorem placedRows_get (lo y : Int) (answer : Row × Row × List Row) (inside : lo-1 ≤ y) :
    placedRows lo answer y = (answer.1::answer.2.1::answer.2.2).getD ((y-lo+1).toNat) 0 := by
  simp only [placedRows,if_pos inside,List.getElem?_toArray,List.getD_eq_getElem?_getD]

/-- Compute a quiet three-column exterior, using only a fixed-size
    suffix table per row. -/
def findExterior (high : Bool) (a b : Int → Bool) (lo mark hi : Int) : Option (Int → Row) :=
  (witnessRows (compareRows high a b lo mark hi)).map (placedRows lo)

private theorem findExterior_sound (high : Bool) (a b : Int → Bool) (lo mark hi : Int) (rows : Int → Row)
    (found : findExterior high a b lo mark hi = some rows) :
    ∀ y, lo ≤ y → y ≤ hi → compareAt high a b mark y (rows (y-1)) (rows y) (rows (y+1)) = true := by
  unfold findExterior at found
  cases seed : witnessRows (compareRows high a b lo mark hi) with
  | none => simp [seed] at found
  | some answer =>
    rcases answer with ⟨p,q,suffix⟩
    rw [seed] at found
    have same : placedRows lo (p,q,suffix) = rows := Option.some.inj found
    rw [← same]
    intro y past before
    let i : Fin (compareRows high a b lo mark hi).length :=
      ⟨(y-lo).toNat,by rw [compare_length]; omega⟩
    have offset : lo+(i.val : Int) = y := by dsimp [i]; omega
    have good := fitsAt _ p q suffix (witnessRows_sound _ _ _ _ seed) i
    rw [compare_get,offset] at good
    rw [placedRows_get _ _ _ (by omega : lo-1 ≤ y-1),placedRows_get _ _ _ (by omega : lo-1 ≤ y),
      placedRows_get _ _ _ (by omega : lo-1 ≤ y+1)]
    change compareAt high a b mark y ((p::q::suffix).getD (y-1-lo+1).toNat 0)
      ((p::q::suffix).getD (y-lo+1).toNat 0) ((p::q::suffix).getD (y+1-lo+1).toNat 0) = true
    rw [show (y-1-lo+1).toNat = i.val by dsimp [i]; omega,
      show (y-lo+1).toNat = i.val+1 by dsimp [i]; omega,
      show (y+1-lo+1).toNat = i.val+2 by dsimp [i]; omega]
    exact good

theorem findExterior_supported (high : Bool) (a b : Int → Bool) (lo mark hi : Int) (rows : Int → Row)
    (ordered : lo ≤ hi) (found : findExterior high a b lo mark hi = some rows) :
    ∀ y, y < lo-1 ∨ hi+1 < y → rows y = 0 := by
  unfold findExterior at found
  cases source : witnessRows (compareRows high a b lo mark hi) with
  | none => simp [source] at found
  | some answer =>
    rcases answer with ⟨p,q,suffix⟩
    rw [source] at found
    have same : placedRows lo (p,q,suffix) = rows := Option.some.inj found
    rw [← same]
    rintro y (below | above)
    · exact if_neg (by omega)
    · have count := fitsRows_length _ _ _ _ (witnessRows_sound _ _ _ _ source)
      rw [compare_length] at count
      have beyond : (p::q::suffix).length ≤ (y-lo+1).toNat := by
        simp only [List.length_cons,count]
        omega
      rw [placedRows_get _ _ _ (by omega)]
      simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_none beyond,Option.getD_none]

theorem findExterior_complete (high : Bool) (a b : Int → Bool) (lo mark hi : Int)
    (first : lo ≤ mark) (last : mark ≤ hi) (different : verticalCount a mark ≠ verticalCount b mark) :
    ∃ rows, findExterior high a b lo mark hi = some rows := by
  have bounded (x y z : Bool) : tripleCount x y z < 4 := by
    cases x <;> cases y <;> cases z <;> decide
  let reject : Fin 4 := ⟨verticalCount b mark,bounded ..⟩
  obtain ⟨rows,valid,denied⟩ := isolate_count high a lo mark hi first last reject different.symm
  let stream (i : Nat) := rows (lo+(i : Int)-1)
  let tests := compareRows high a b lo mark hi
  have fits (i : Fin tests.length) :
      tests[i] (stream i.val) (stream (i.val+1)) (stream (i.val+2)) = true := by
    let y := lo+(i.val : Int)
    have available := i.isLt
    change i.val < (compareRows high a b lo mark hi).length at available
    have span := compare_length high a b lo mark hi
    have inRows : i.val < (hi-lo+1).toNat := by omega
    change (compareRows high a b lo mark hi)[i] (stream i.val) (stream (i.val+1)) (stream (i.val+2)) = true
    rw [compare_get]
    have middle : stream (i.val+1) = rows y := by
      simp only [stream,y,Int.natCast_add,Int.natCast_one,Int.add_sub_cancel]
      congr 1
      omega
    have right : stream (i.val+2) = rows (y+1) := by
      simp only [stream,y,Int.natCast_add]
      congr 1
      omega
    rw [middle,right]
    change compareAt high a b mark y (rows (y-1)) (rows y) (rows (y+1)) = true
    have yes := valid y (by dsimp [y]; omega) (by dsimp [y]; omega)
    by_cases atMark : y = mark
    · rw [atMark] at yes ⊢
      simp [compareAt,yes,denied,reject]
    · simp [compareAt,yes,atMark]
  obtain ⟨suffix,validWord⟩ := fitsFromStream tests stream fits
  obtain ⟨answer,checked⟩ := witnessRows_complete tests (stream 0) (stream 1) suffix validWord
  exact ⟨placedRows lo answer,by rw [findExterior,checked]; rfl⟩

/-- The returned exterior distinguishes the physical readouts at any
    positive time, with the selected count lying in the backward cone. -/
theorem findExterior_planar (high : Bool) (delay : Nat) (y mark : Int) (a b : Int → Bool)
    (left : y-(delay : Int) ≤ mark) (right : mark ≤ y+(delay : Int))
    (different : verticalCount a mark ≠ verticalCount b mark) :
    ∃ rows, findExterior high a b (y-(delay : Int)) mark (y+(delay : Int)) = some rows ∧
      readout (probeRule high) delay a (exterior rows) y = true ∧
      readout (probeRule high) delay b (exterior rows) y = false := by
  obtain ⟨rows,found⟩ := findExterior_complete high a b _ mark _ left right different
  have comp := findExterior_sound high a b _ mark _ rows found
  have yes (j : Int) (lo : y-(delay : Int) ≤ j) (hi : j ≤ y+(delay : Int)) :
      accepts high (rows (j-1)) (rows j) (rows (j+1)) (verticalCount a j) = true :=
    (Bool.and_eq_true_iff.mp (comp j lo hi)).1
  have quietAt (j : Int) (lo : y-(delay : Int) ≤ j) (hi : j ≤ y+(delay : Int)) :
      quiet high (rows (j-1)) (rows j) (rows (j+1)) = true :=
    (Bool.and_eq_true_iff.mp (yes j lo hi)).1
  refine ⟨rows,found,(quiet_readout high delay y a rows quietAt).mpr
    (fun j lo hi => (Bool.and_eq_true_iff.mp (yes j lo hi)).2),?_⟩
  apply Bool.eq_false_iff.mpr
  intro live
  have wanted := (Bool.and_eq_true_iff.mp (comp mark left right)).2
  rw [if_pos (show mark = mark from rfl)] at wanted
  simp only [Bool.not_eq_true'] at wanted
  have bad := (quiet_readout high delay y b rows quietAt).mp live mark left right
  exact Bool.noConfusion (bad.symm.trans wanted)

end CVLab.CausalColumnSeam.QuietProbe

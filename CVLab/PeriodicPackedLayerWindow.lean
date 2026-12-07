import CVLab.PeriodicLayerCone

namespace CVLab.PeriodicColumns

private def flattenLayer (columns : Vector (BitVec lanes) n) : BitVec (lanes*n) :=
  (List.finRange n).foldl (fun (all : BitVec (lanes*n)) i =>
    all ||| (BitVec.shiftLeft (columns[i.val].setWidth (lanes*n)) (lanes*i.val))) 0

private theorem flattenLayer_read (columns : Vector (BitVec lanes) n) (x : Fin n)
    (lane : Nat) (fits : lane < lanes) :
    (flattenLayer columns).getLsbD (lanes*x.val+lane) = columns[x.val].getLsbD lane := by
  let k := lanes*x.val+lane
  have bound : k < lanes*n := by
    have := Nat.mul_le_mul_left lanes (Nat.succ_le_of_lt x.isLt)
    rw [Nat.mul_succ] at this
    omega
  have bitAt (i : Fin n) : ((BitVec.shiftLeft (columns[i.val].setWidth (lanes*n)) (lanes*i.val))).getLsbD k =
      (if i = x then columns[x.val].getLsbD lane else false) := by
    change ((columns[i.val].setWidth (lanes*n)) <<< (lanes*i.val) : BitVec (lanes*n)).getLsbD k = _
    rw [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_setWidth]
    by_cases same : i = x
    · subst i
      have enough : ¬ k < lanes*x.val := by dsimp [k]; omega
      have difference : k-lanes*x.val = lane := by dsimp [k]; omega
      have inside : lane < lanes*n := by dsimp [k] at bound; omega
      simp [decide_eq_true bound,enough,difference,fits,inside]
    · have diff : i.val ≠ x.val := fun h => same (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne diff with prior | after
      · have prev := Nat.mul_le_mul_left lanes (Nat.succ_le_of_lt prior)
        rw [Nat.mul_succ] at prev
        have off : lanes ≤ k-lanes*i.val := by dsimp [k]; omega
        simp [same,BitVec.getLsbD_ge _ _ off]
      · have next := Nat.mul_le_mul_left lanes (Nat.succ_le_of_lt after)
        rw [Nat.mul_succ] at next
        have off : k < lanes*i.val := by dsimp [k]; omega
        simp [same,off]
  let bit := columns[x.val].getLsbD lane
  have fold (ys : List (Fin n)) (start : BitVec (lanes*n)) :
      (ys.foldl (fun (all : BitVec (lanes*n)) i => all ||| (BitVec.shiftLeft (columns[i.val].setWidth (lanes*n)) (lanes*i.val))) start).getLsbD k =
        (start.getLsbD k || (ys.contains x && bit)) := by
    induction ys generalizing start with
    | nil => simp
    | cons h rest ih =>
      rw [List.foldl_cons,ih,BitVec.getLsbD_or,bitAt,List.contains_cons]
      cases equal : h == x
      · have diff : h ≠ x := beq_eq_false_iff_ne.mp equal
        have opposite : (x == h) = false := beq_eq_false_iff_ne.mpr (Ne.symm diff)
        simp only [diff,if_false,Bool.or_false,opposite,Bool.false_or]
      · have same := beq_iff_eq.mp equal
        simp only [same,beq_self_eq_true,if_true,Bool.true_or,Bool.true_and]
        change ((start.getLsbD k || bit) || rest.contains x && bit) = (start.getLsbD k || bit)
        cases bit <;> cases start.getLsbD k <;> cases rest.contains x <;> rfl
  have member : x ∈ List.finRange n :=
    List.mem_iff_getElem.mpr ⟨x.val,by simp [List.finRange],by simp [List.finRange]⟩
  have present : (List.finRange n).contains x = true := List.contains_iff_mem.mpr member
  have empty : (0 : BitVec (lanes*n)).getLsbD k = false := BitVec.getLsbD_zero
  exact (fold (List.finRange n) 0).trans (by simp only [present,empty,bit,Bool.true_and,Bool.false_or])

private def flattenColumns (columns : Vector (Vector (BitVec lanes) depth) n) :
    Vector (BitVec (lanes*n)) depth :=
  Vector.ofFn fun i => flattenLayer (columns.map (fun column => column[i.val]))

private def columnSlice (lanes : Nat) (state : Vector (BitVec total) depth) (x : Nat) :
    Vector (BitVec lanes) depth :=
  state.map (fun word => word.extractLsb' (lanes*x) lanes)

private theorem columnSlice_flatten (columns : Vector (Vector (BitVec lanes) depth) n) (x : Fin n) :
    columnSlice lanes (flattenColumns columns) x.val = columns[x.val] := by
  apply Vector.ext
  intro i inside
  simp only [columnSlice,flattenColumns,Vector.getElem_map,Vector.getElem_ofFn]
  apply BitVec.eq_of_getLsbD_eq
  intro lane fits
  simp only [BitVec.getLsbD_extractLsb',decide_eq_true fits,Bool.true_and,
    flattenLayer_read _ x lane fits,Vector.getElem_map]

private def wideLayerStep (high : Bool) (lanes : Nat) (state : Vector (BitVec total) depth) :
    Vector (BitVec total) depth :=
  packedLayerStep high (state.map (fun (word : BitVec _) => word <<< lanes)) state (state.map (fun (word : BitVec _) => word >>> lanes))

private theorem columnSlice_step (high : Bool) (lanes n : Nat)
    (state : Vector (BitVec (lanes*n)) depth) (x : Nat) (left : 1 ≤ x) (right : x+1 < n) :
    columnSlice lanes (wideLayerStep high lanes state) x =
      packedLayerStep high (columnSlice lanes state (x-1)) (columnSlice lanes state x)
        (columnSlice lanes state (x+1)) := by
  apply Vector.ext
  intro i depthFits
  apply BitVec.eq_of_getLsbD_eq
  intro lane fits
  let k := lanes*x+lane
  have bound : k < lanes*n := by
    have := Nat.mul_le_mul_left lanes (show x+1 ≤ n by omega)
    rw [Nat.mul_succ] at this
    dsimp [k]
    omega
  have reset (word : BitVec (lanes*n)) (col : Nat) :
      (word.extractLsb' (lanes*col) lanes).getLsbD lane = word.getLsbD (lanes*col+lane) := by
    simp [fits]
  have middleAt : ((columnSlice lanes state x).map (·.getLsbD lane)) = state.map (·.getLsbD k) := by
    apply Vector.ext
    intro j hj
    simp only [columnSlice,Vector.getElem_map,reset,k]
  have leftAt : ((columnSlice lanes state (x-1)).map (·.getLsbD lane)) =
      (state.map (fun (word : BitVec _) => word <<< lanes)).map (·.getLsbD k) := by
    apply Vector.ext
    intro j hj
    have offset : k-lanes = lanes*(x-1)+lane := by
      have first : x-1+1 = x := by omega
      have mul := congrArg (fun y => lanes*y) first
      change lanes*(x-1+1) = lanes*x at mul
      rw [Nat.mul_succ] at mul
      dsimp only [k]
      omega
    have enough : ¬ k < lanes := by
      have := Nat.mul_le_mul_left lanes left
      simp only [Nat.mul_one] at this
      dsimp only [k]
      omega
    simp only [columnSlice,Vector.getElem_map,reset,BitVec.getLsbD_shiftLeft,
      decide_eq_true bound,decide_eq_false enough,Bool.not_false,Bool.true_and,offset]
  have rightAt : ((columnSlice lanes state (x+1)).map (·.getLsbD lane)) =
      (state.map (fun (word : BitVec _) => word >>> lanes)).map (·.getLsbD k) := by
    apply Vector.ext
    intro j hj
    have offset : k+lanes = lanes*(x+1)+lane := by simp [k,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    simp only [columnSlice,Vector.getElem_map,reset,BitVec.getLsbD_ushiftRight, Nat.add_comm lanes k,offset]
  simp only [columnSlice,Vector.getElem_map,reset]
  have u := congrArg (fun y : Vector Bool depth => y[i]) (packedLayerStep_read high k bound
    (state.map (fun (word : BitVec _) => word <<< lanes)) state (state.map (fun (word : BitVec _) => word >>> lanes)))
  have v := congrArg (fun y : Vector Bool depth => y[i]) (packedLayerStep_read high lane fits
    (columnSlice lanes state (x-1)) (columnSlice lanes state x) (columnSlice lanes state (x+1)))
  rw [leftAt,middleAt,rightAt] at v
  simpa only [wideLayerStep,Vector.getElem_map,k] using u.trans v.symm

set_option maxHeartbeats 1000000 in
private theorem wideWindow_exact (high : Bool) (lanes n width time a : Nat)
    (state : Vector (BitVec (lanes*n)) depth) (room : a+width+2*time ≤ n) :
    Vector.ofFn (fun j : Fin width =>
      columnSlice lanes (iterate (wideLayerStep high lanes) time state) (a+time+j.val)) =
      runColumnWindow (packedLayerStep high) width time
        (Vector.ofFn fun i => columnSlice lanes state (a+i.val)) := by
  induction time generalizing a state with
  | zero => simp [iterate,runColumnWindow]
  | succ t ih =>
    have reindex :
        (Vector.ofFn (fun i : Fin (width+2*t) =>
          columnSlice lanes (wideLayerStep high lanes state) (a+1+i.val))) =
        Vector.ofFn (fun i : Fin (width+2*t) =>
          packedLayerStep high (columnSlice lanes state (a+i.val))
            (columnSlice lanes state (a+i.val+1)) (columnSlice lanes state (a+i.val+2))) := by
      apply Vector.ext
      intro i inside
      simp only [Vector.getElem_ofFn]
      rw [columnSlice_step high lanes n _ _ (by omega) (by omega)]
      congr 2 <;> omega
    have aa := ih (a+1) (wideLayerStep high lanes state) (by omega)
    rw [reindex] at aa
    have clock : iterate (wideLayerStep high lanes) (t+1) state =
        iterate (wideLayerStep high lanes) t (wideLayerStep high lanes state) := by
      rw [show t+1 = 1+t by omega,iterate_split]
      rfl
    rw [clock,show a+(t+1) = a+1+t by omega,aa]
    rw [runColumnWindow_succ_ofFn (packedLayerStep high) width t (fun i => columnSlice lanes state (a+i))]
    apply congrArg (runColumnWindow (packedLayerStep high) width t)
    apply Vector.ext
    intro i inside
    simp only [Vector.getElem_ofFn,Nat.add_assoc]


/-- Run one bit plane per moving line, with horizontal columns in
consecutive blocks. Return the requested layer of the output window. -/
def packedLayerPlane (high : Bool) (width time : Nat)
    (columns : Vector (Vector (BitVec lanes) depth) (width+2*time)) (i : Fin depth) :
    BitVec (lanes*width) :=
  let state := iterate (wideLayerStep high lanes) time (flattenColumns columns)
  state[i.val].extractLsb' (lanes*time) (lanes*width)

theorem packedLayerPlane_read (high : Bool) (width time : Nat)
    (columns : Vector (Vector (BitVec lanes) depth) (width+2*time)) (i : Fin depth)
    (j : Fin width) (k : Nat) (fits : k < lanes) :
    (packedLayerPlane high width time columns i).getLsbD (lanes*j.val+k) =
      ((runColumnWindow (packedLayerStep high) width time columns)[j.val])[i.val].getLsbD k := by
  have exact := wideWindow_exact high lanes (width+2*time) width time 0
    (flattenColumns columns) (by omega)
  simp only [Nat.zero_add] at exact
  have read : (Vector.ofFn fun i : Fin (width+2*time) =>
      columnSlice lanes (flattenColumns columns) i.val) = columns := by
    apply Vector.ext
    intro i fits
    simpa only [Vector.getElem_ofFn] using columnSlice_flatten columns ⟨i,fits⟩
  rw [read] at exact
  have col := congrArg (fun v : Vector (Vector (BitVec lanes) depth) width => v[j.val]) exact
  simp only [Vector.getElem_ofFn] at col
  rw [← col]
  have loc : lanes*j.val+k < lanes*width := by
    have := Nat.mul_le_mul_left lanes (Nat.succ_le_of_lt j.isLt)
    rw [Nat.mul_succ] at this
    omega
  simp only [packedLayerPlane,columnSlice,Vector.getElem_map,BitVec.getLsbD_extractLsb',
    decide_eq_true loc,decide_eq_true fits,Bool.true_and]
  congr 1
  rw [Nat.mul_add,Nat.add_assoc]

end CVLab.PeriodicColumns

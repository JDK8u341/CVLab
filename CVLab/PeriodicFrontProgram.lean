import CVLab.PeriodicFront
import CVLab.PersistentRangeMaximum

namespace CVLab.PeriodicColumns

open PersistentRangeMaximum

private def ringDepth (p : Nat) : Nat := (p+1).log2+1

private theorem withinTree (i : Fin (p+1)) : i.val < 2^ringDepth p :=
  Nat.lt_trans i.isLt Nat.lt_log2_self

/-- A periodic row represented by a persistent range index of its dead cells.
The default cell is live. -/
structure SparseRow (p : Nat) where
  private zeros : Root (ringDepth p)

def SparseRow.full (p : Nat) : SparseRow p := ⟨Root.empty _⟩

def SparseRow.alive (row : SparseRow p) (i : Fin (p+1)) : Bool := row.zeros.get i.val == 0

def SparseRow.set (row : SparseRow p) (i : Fin (p+1)) (live : Bool) : SparseRow p :=
  ⟨row.zeros.modify i.val (fun _ => (!live).toNat)⟩

theorem SparseRow.alive_set (row : SparseRow p) (i j : Fin (p+1)) (live : Bool) :
    (row.set i live).alive j = if i = j then live else row.alive j := by
  rw [SparseRow.alive,SparseRow.set,Root.get_modify _ _ _ _ (withinTree i) (withinTree j)]
  by_cases same : i = j
  · subst j
    cases live <;> simp
  · have different : i.val ≠ j.val := fun h => same (Fin.ext h)
    simp [different,same,SparseRow.alive]

def SparseRow.ofZeros (p : Nat) (zeros : List (Fin (p+1))) : SparseRow p :=
  zeros.foldl (fun row i => row.set i false) (.full p)

theorem SparseRow.ofZeros_alive (p : Nat) (zeros : List (Fin (p+1))) (i : Fin (p+1)) :
    (SparseRow.ofZeros p zeros).alive i = true ↔ i ∉ zeros := by
  have exact (xs : List (Fin (p+1))) (row : SparseRow p) :
      (xs.foldl (fun row j => row.set j false) row).alive i = true ↔ row.alive i = true ∧ i ∉ xs := by
    induction xs generalizing row with
    | nil => simp
    | cons j rest ih =>
      rw [List.foldl_cons,ih,row.alive_set]
      by_cases same : j = i
      · subst j
        simp
      · simp [same,Ne.symm same]
  simpa [ofZeros,full,alive,Root.empty,Root.get,Tree.get] using exact zeros (.full p)

def SparseRow.encode (p : Nat) (row : Row p) : SparseRow p :=
  SparseRow.ofZeros p ((List.finRange (p+1)).filter fun i => !row i)

@[simp] theorem SparseRow.alive_encode (p : Nat) (row : Row p) (i : Fin (p+1)) :
    (SparseRow.encode p row).alive i = row i := by
  apply Bool.eq_iff_iff.mpr
  rw [encode,ofZeros_alive,List.mem_filter]
  simp [mem_finRange i]

private def SparseRow.clearRange (row : SparseRow p) (s e : Nat) : Bool :=
  row.zeros.query s e == 0

private theorem SparseRow.clearRange_iff (row : SparseRow p) (s e : Nat) (fits : e ≤ p+1) :
    row.clearRange s e = true ↔ ∀ i : Fin (p+1), s ≤ i.val → i.val < e → row.alive i = true := by
  simp only [clearRange,alive,beq_iff_eq]
  constructor
  · intro zero i begins ends
    have each := (row.zeros.query_le s e 0).mp (by omega) i.val (withinTree i) begins ends
    omega
  · intro each
    apply Nat.le_zero.mp
    apply (row.zeros.query_le s e 0).mpr
    intro j _ begins ends
    have zero := each ⟨j,by omega⟩ begins ends
    exact Nat.le_zero.mpr zero

private theorem residue_nat_value (p i : Nat) : (residue p (i : Int)).val = i%(p+1) := by
  have exact := residue_value p (i : Int)
  rw [← Int.ofNat_emod] at exact
  exact Int.ofNat.inj exact

private theorem translate_within_ring (start : Fin (p+1)) (j : Nat) (fits : j < p+1) :
    (translate p start j).val = if start.val+j < p+1 then start.val+j else start.val+j-(p+1) := by
  have startFits := start.isLt
  unfold translate
  rw [← Int.natCast_add,residue_nat_value]
  split <;> rename_i within
  · exact Nat.mod_eq_of_lt within
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

/-- Read a cyclic all-live window with at most two range-tree queries.
Additional turns around the ring repeat the same coordinates. -/
def SparseRow.clearCyclic (row : SparseRow p) (start : Fin (p+1)) (width : Nat) : Bool :=
  let length := min (p+1) width
  let stop := start.val+length
  if stop ≤ p+1 then row.clearRange start.val stop
  else row.clearRange start.val (p+1) && row.clearRange 0 (stop-(p+1))

theorem SparseRow.clearCyclic_iff (row : SparseRow p) (start : Fin (p+1)) (width : Nat) :
    row.clearCyclic start width = true ↔
      ∀ j < min (p+1) width, row.alive (translate p start j) = true := by
  let length := min (p+1) width
  let stop := start.val+length
  have starts := start.isLt
  have short : length ≤ p+1 := Nat.min_le_left ..
  change (if stop ≤ p+1 then row.clearRange start.val stop
    else row.clearRange start.val (p+1) && row.clearRange 0 (stop-(p+1))) = true ↔ _
  change _ ↔ ∀ j < length, row.alive (translate p start j) = true
  have coordinate (j : Nat) (inside : j < length) :=
    translate_within_ring start j (Nat.lt_of_lt_of_le inside short)
  by_cases one : stop ≤ p+1
  · rw [if_pos one,row.clearRange_iff _ _ one]
    constructor
    · intro all j inside
      have coord := coordinate j inside
      have before : start.val+j < p+1 := by dsimp [stop] at one; omega
      rw [if_pos before] at coord
      apply all
      · omega
      · dsimp [stop]; omega
    · intro all i lo hi
      have inside : i.val-start.val < length := by dsimp [stop] at hi; omega
      have coord := coordinate (i.val-start.val) inside
      have before : start.val+(i.val-start.val) < p+1 := by have := i.isLt; omega
      rw [if_pos before] at coord
      have atI : translate p start ((i.val-start.val : Nat) : Int) = i := Fin.ext (coord.trans (by omega))
      simpa only [atI] using all (i.val-start.val) inside
  · have backFits : stop-(p+1) ≤ p+1 := by dsimp [stop]; omega
    rw [if_neg one,Bool.and_eq_true,row.clearRange_iff _ _ (Nat.le_refl _),row.clearRange_iff _ _ backFits]
    constructor
    · rintro ⟨front,back⟩ j inside
      have coord := coordinate j inside
      by_cases before : start.val+j < p+1
      · rw [if_pos before] at coord
        exact front _ (by omega) (by omega)
      · rw [if_neg before] at coord
        exact back _ (by omega) (by dsimp [stop]; omega)
    · intro all
      constructor
      · intro i lo hi
        have room : i.val-start.val < length := by dsimp [stop] at one; omega
        have coord := coordinate (i.val-start.val) room
        have before : start.val+(i.val-start.val) < p+1 := by omega
        rw [if_pos before] at coord
        have atI : translate p start ((i.val-start.val : Nat) : Int) = i := Fin.ext (coord.trans (by omega))
        simpa only [atI] using all (i.val-start.val) room
      · intro i _ hi
        let j := i.val+(p+1)-start.val
        have room : j < length := by dsimp [j,stop] at *; omega
        have coord := coordinate j room
        have beyond : ¬ start.val+j < p+1 := by dsimp [j]; omega
        rw [if_neg beyond] at coord
        have atI : translate p start j = i := Fin.ext (coord.trans (by dsimp [j]; omega))
        simpa only [atI] using all j room

def SparseRow.front (row : SparseRow p) (t : Nat) (x : Int) : Bool :=
  row.clearCyclic (residue p (x-t)) (2*t+1)

theorem SparseRow.front_exact (row : SparseRow p) (t : Nat) (x : Int) :
    row.front t x = leadingRow row.alive t x := by
  apply Bool.eq_iff_iff.mpr
  rw [front,row.clearCyclic_iff,leadingRow,List.all_eq_true]
  constructor
  · intro all i listed
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp listed
    simpa only [translate_residue] using all j.val j.isLt
  · intro all j fits
    rw [translate_residue]
    exact all _ (List.mem_map.mpr ⟨⟨j,fits⟩,by simp [List.finRange],rfl⟩)

/-- A finite seed representation with a time parameter. Every point of the
resulting infinite periodic configuration has a total decoder. -/
structure FrontProgram (p : Nat) where
  row : SparseRow p
  origin : Int
  time : Nat := 0

def FrontProgram.advance (program : FrontProgram p) (delta : Nat) : FrontProgram p :=
  { program with time := program.time+delta }

theorem FrontProgram.advance_add (program : FrontProgram p) (a b : Nat) :
    (program.advance a).advance b = program.advance (a+b) := by simp [advance,Nat.add_assoc]

private def FrontProgram.seedRows (program : FrontProgram p) : Signal p :=
  fun y i => (y == program.origin) && program.row.alive i

def FrontProgram.initial (program : FrontProgram p) : Config :=
  rowSeed program.origin (fun x => program.row.alive (residue p x))

theorem FrontProgram.initial_periodic (program : FrontProgram p) : Periodic p program.initial :=
  place_periodic program.seedRows

private def FrontProgram.interior (program : FrontProgram p) (high : Bool) (site : Point) : Bool :=
  let grid := crop (site.2-program.time) (expandedHeight 1 program.time) program.seedRows
  ((runBand (encoding high) 1 program.time grid).get 0).get (residue p site.1)

/-- Fast readout at both arrival boundaries, with a local periodic-band
evaluation for sites strictly between them. -/
def FrontProgram.read (program : FrontProgram p) (high : Bool) (site : Point) : Bool :=
  let lo := program.origin-(program.time : Int)
  let hi := program.origin+(program.time : Int)
  if site.2 < lo ∨ hi < site.2 then false
  else if site.2 = lo ∨ site.2 = hi then program.row.front program.time site.1
  else program.interior high site

theorem FrontProgram.read_exact (program : FrontProgram p) (high : Bool) (site : Point) :
    program.read high site = evolve (planarRule high) program.time program.initial site := by
  have supported : planarRule high = life ∨ planarRule high = highLife := by
    cases high
    · exact .inl rfl
    · exact .inr rfl
  have quiet : planarRule high false 0 = false := by cases high <;> rfl
  unfold read
  dsimp only
  split
  · next outside =>
    rcases outside with below | above
    · exact (beforeFront _ quiet program.origin _ (by
        intro q low
        simp [initial,rowSeed,beq_eq_false_iff_ne.mpr (by omega : q.2 ≠ program.origin)])
        program.time site below).symm
    · unfold initial
      rw [rowSeed_evolve_reflect]
      exact (beforeFront _ quiet (-program.origin) _ (by
        intro q low
        simp [rowSeed,beq_eq_false_iff_ne.mpr (by omega : q.2 ≠ -program.origin)])
        program.time (site.1,-site.2) (by change -site.2 < -program.origin-program.time; omega)).symm
  · split
    · next edge =>
      rw [SparseRow.front_exact]
      rcases edge with bottom | top
      · have point : site = (site.1,program.origin-program.time) := Prod.ext rfl bottom
        exact (leadingRow_exact _ supported program.row.alive program.origin program.time site.1).trans
          (congrArg (evolve (planarRule high) program.time program.initial) point.symm)
      · have point : site = (site.1,program.origin+program.time) := Prod.ext rfl top
        exact (leadingRow_above_exact _ supported program.row.alive program.origin program.time site.1).trans
          (congrArg (evolve (planarRule high) program.time program.initial) point.symm)
    · unfold interior
      dsimp only
      rw [runBand_exact (encoding high) site.2 1 program.time program.seedRows]
      change ((crop site.2 1 (replay (encoding high) program.time program.seedRows))[0])[residue p site.1] = _
      simp only [crop,Vector.getElem_ofFn,Int.ofNat_zero,Int.add_zero]
      change (Vector.ofFn (fun i => replay (encoding high) program.time program.seedRows site.2 i))[
        (residue p site.1).val] = _
      rw [Vector.getElem_ofFn]
      exact congrFun (replay_exact (encoding high) program.time program.seedRows) site

theorem FrontProgram.advance_exact (program : FrontProgram p) (high : Bool) (delta : Nat) :
    (program.advance delta).read high = evolve (planarRule high) delta (program.read high) := by
  have current : program.read high = evolve (planarRule high) program.time program.initial :=
    funext (program.read_exact high)
  rw [current,← evolve_add]
  exact funext ((program.advance delta).read_exact high)

theorem FrontProgram.read_periodic (program : FrontProgram p) (high : Bool) : Periodic p (program.read high) := by
  rw [funext (program.read_exact high)]
  change Periodic p (evolve (planarRule high) program.time (place program.seedRows))
  rw [← replay_exact (encoding high) program.time program.seedRows]
  exact place_periodic _

def FrontProgram.leadingWindow (program : FrontProgram p) (start : Int) (width : Nat) : Vector Bool width :=
  Vector.ofFn fun i => program.row.front program.time (start+i.val)

theorem FrontProgram.leadingWindow_exact (program : FrontProgram p) (high : Bool)
    (start : Int) (width : Nat) (i : Fin width) :
    (program.leadingWindow start width).get i =
      evolve (planarRule high) program.time program.initial (start+(i.val : Int),program.origin-program.time) := by
  have supported : planarRule high = life ∨ planarRule high = highLife := by
    cases high
    · exact .inl rfl
    · exact .inr rfl
  change (program.leadingWindow start width)[i.val] = _
  rw [leadingWindow,Vector.getElem_ofFn,SparseRow.front_exact]
  exact leadingRow_exact _ supported program.row.alive program.origin program.time (start+i.val)

end CVLab.PeriodicColumns

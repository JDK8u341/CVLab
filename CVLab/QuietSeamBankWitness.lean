import CVLab.QuietSeamBankGrammar

namespace CVLab.CausalColumnSeam.QuietProbe

private inductive RankTrail : Nat → Type where
  | start : RankTrail 0
  | step (previous : RankTrail n) (state : RankMessage) : RankTrail (n+1)

private def RankTrail.table : RankTrail n → RankMessage
  | .start => startRanks
  | .step _ state => state

private def makeTrail (checks : Nat → MonitorRow) : (n : Nat) → RankTrail n
  | 0 => .start
  | n+1 =>
    let previous := makeTrail checks n
    .step previous (advanceRanks previous.table (checks n))

private theorem trail_scanned (checks : Nat → MonitorRow) (n : Nat) :
    (makeTrail checks n).table = scanRanks startRanks ((List.range n).map checks) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,scanRanks_append]
    change advanceRanks (makeTrail checks n).table (checks n) =
      advanceRanks (scanRanks startRanks ((List.range n).map checks)) (checks n)
    rw [ih]

private def reversedRows (checks : Nat → MonitorRow) : {n : Nat} → RankTrail n → Row → Row → List Row
  | _, .start, a, b => [b,a]
  | n+1, .step previous state, b, c =>
    let a := choosePredecessor previous.table state (checks n) b c
    c :: reversedRows checks previous a b

private theorem getD_before (rows extra : List Row) (i : Nat) (before : i < rows.length) :
    (rows ++ extra).getD i 0 = rows.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left before]

private theorem getD_last (rows : List Row) (last : Row) (i : Nat) (atLast : rows.length = i) :
    (rows ++ [last]).getD i 0 = last := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_of_eq atLast),atLast,Nat.sub_self]
  rfl

private theorem trail_rows (checks : Nat → MonitorRow) (n : Nat) (a b : Row)
    (positive : 0 < rankAt (makeTrail checks n).table a b) :
    let path := (reversedRows checks (makeTrail checks n) a b).reverse
    path.length = n+2 ∧ path.getD n 0 = a ∧ path.getD (n+1) 0 = b ∧
      runRows checks (fun i => path.getD i 0) n = rankAt (makeTrail checks n).table a b := by
  induction n generalizing a b with
  | zero => simp [makeTrail,reversedRows,runRows,RankTrail.table,startRanks]
  | succ n ih =>
    let old := (makeTrail checks n).table
    let next := advanceRanks old (checks n)
    let pred := choosePredecessor old next (checks n) a b
    have chosen : advanceRank (checks n) pred a b (rankAt old pred a) = rankAt next a b :=
      choosePredecessor_exact old (checks n) a b positive
    have prev : 0 < rankAt old pred a := by
      cases h : rankAt old pred a with
      | zero => rw [h,advanceRank_zero] at chosen; exact False.elim (Nat.ne_of_gt positive chosen.symm)
      | succ => omega
    let earlier := (reversedRows checks (makeTrail checks n) pred a).reverse
    obtain ⟨length,left,right,run⟩ := ih pred a prev
    have expanded : (reversedRows checks (makeTrail checks (n+1)) a b).reverse = earlier ++ [b] := by
      change (b :: reversedRows checks (makeTrail checks n) pred a).reverse = _
      rw [List.reverse_cons]
    dsimp only
    rw [expanded]
    change (earlier ++ [b]).length = n+1+2 ∧ (earlier ++ [b]).getD (n+1) 0 = a ∧
      (earlier ++ [b]).getD (n+1+1) 0 = b ∧ runRows checks (fun i => (earlier ++ [b]).getD i 0) (n+1) = rankAt next a b
    change earlier.length = n+2 at length
    have same i (inside : i ≤ n+1) : (earlier ++ [b]).getD i 0 = earlier.getD i 0 :=
      getD_before _ _ i (by omega)
    have endRow : (earlier ++ [b]).getD (n+2) 0 = b := getD_last earlier b _ length
    refine ⟨by simp only [List.length_append,length,List.length_cons,List.length_nil],
      (same (n+1) (by omega)).trans right,endRow,?_⟩
    rw [runRows,runRows_congr checks _ (fun i => earlier.getD i 0) n same,
      same n (by omega),same (n+1) (by omega),left,right,endRow,run]
    exact chosen

private def finalPairs : List (Row × Row) :=
  (List.finRange 8).flatMap fun a => (List.finRange 8).map fun b => (a,b)

private theorem mem_finalPairs (a b : Row) : (a,b) ∈ finalPairs := by
  exact List.mem_flatMap.mpr ⟨a,mem_finRange _,List.mem_map.mpr ⟨b,mem_finRange _,rfl⟩⟩

private def findEnd (state : RankMessage) : Option (Row × Row) :=
  finalPairs.find? fun p => decide (0 < rankAt state p.1 p.2)

private theorem findEnd_positive (state : RankMessage) (a b : Row) (hit : findEnd state = some (a,b)) :
    0 < rankAt state a b := by
  exact of_decide_eq_true (List.find?_some (p := fun (p : Row × Row) => decide (0 < rankAt state p.1 p.2)) hit)

private theorem findEnd_exists (state : RankMessage) (good : hasRank state = true) :
    ∃ a b, findEnd state = some (a,b) := by
  simp only [hasRank,List.any_eq_true,mem_finRange,true_and,decide_eq_true_eq] at good
  obtain ⟨a,b,positive⟩ := good
  cases hit : findEnd state with
  | none =>
    have no := (List.find?_eq_none.mp hit) (a,b) (mem_finalPairs a b)
    exact False.elim (no (decide_eq_true positive))
  | some pair =>
    rcases pair with ⟨u,v⟩
    exact ⟨u,v,rfl⟩

/-- Reconstruct one valid stream by retaining the rank table for each cut
    and backtracking one maximizing predecessor per row. -/
def findBankWord (checks : Nat → MonitorRow) (n : Nat) : Option (List Row) :=
  let trail := makeTrail checks n
  (findEnd trail.table).map fun p => (reversedRows checks trail p.1 p.2).reverse

theorem findBankWord_sound (checks : Nat → MonitorRow) (n : Nat) (word : List Row)
    (found : findBankWord checks n = some word) :
    word.length = n+2 ∧ 0 < runRows checks (fun i => word.getD i 0) n := by
  cases endAt : findEnd (makeTrail checks n).table with
  | none => simp [findBankWord,endAt] at found
  | some pair =>
    rcases pair with ⟨a,b⟩
    have wordEq : (reversedRows checks (makeTrail checks n) a b).reverse = word := by
      simpa [findBankWord,endAt] using found
    have positive := findEnd_positive _ _ _ endAt
    obtain ⟨length,_,_,rankEq⟩ := trail_rows checks n a b positive
    rw [wordEq] at length rankEq
    exact ⟨length,rankEq.symm ▸ positive⟩

theorem findBankWord_complete (checks : Nat → MonitorRow) (n : Nat)
    (accepts : hasRank (scanRanks startRanks ((List.range n).map checks)) = true) :
    ∃ word, findBankWord checks n = some word := by
  rw [← trail_scanned] at accepts
  obtain ⟨a,b,hit⟩ := findEnd_exists _ accepts
  exact ⟨(reversedRows checks (makeTrail checks n) a b).reverse,by simp [findBankWord,hit]⟩

private def exteriorFromWord (origin : Int) (span : Nat) (word : List Row) : Int → Row :=
  let raster := word.toArray
  placeBankRows origin span fun i => (raster[i]?).getD 0

def findPlanarBank (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (Observation span)) :
    Option (Int → Row) :=
  (findBankWord (bankMonitor high (seamCounts origin line) queries) span).map (exteriorFromWord origin span)

theorem findPlanarBank_sound (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (Observation span))
    (rows : Int → Row) (found : findPlanarBank high origin line queries = some rows) :
    ∀ q ∈ queries, q.physical high origin line rows := by
  cases h : findBankWord (bankMonitor high (seamCounts origin line) queries) span with
  | none => simp [findPlanarBank,h] at found
  | some word =>
    have same : exteriorFromWord origin span word = rows := by simpa [findPlanarBank,h] using found
    have ran := (findBankWord_sound _ _ _ h).2
    have valid := (bankMonitor_exact high (seamCounts origin line) queries _).mp ran
    rw [← same]
    unfold exteriorFromWord
    simp only [List.getElem?_toArray,← List.getD_eq_getElem?_getD]
    exact (bank_place_exact high origin line queries _).mpr valid

theorem findPlanarBank_complete (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (Observation span))
    (realizable : ∃ rows, ∀ q ∈ queries, q.physical high origin line rows) :
    ∃ rows, findPlanarBank high origin line queries = some rows := by
  have yes := (solvePlanarBank_exact high origin line queries).mpr realizable
  obtain ⟨word,found⟩ := findBankWord_complete (bankMonitor high (seamCounts origin line) queries) span yes
  exact ⟨exteriorFromWord origin span word,by simp [findPlanarBank,found]⟩

theorem findPlanarBank_supported (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (Observation span))
    (rows : Int → Row) (found : findPlanarBank high origin line queries = some rows) :
    ∀ y, y < origin-1 ∨ origin+(span : Int) < y → rows y = 0 := by
  cases h : findBankWord (bankMonitor high (seamCounts origin line) queries) span with
  | none => simp [findPlanarBank,h] at found
  | some word =>
    have same : exteriorFromWord origin span word = rows := by simpa [findPlanarBank,h] using found
    intro y outside
    rw [← same]
    simp only [exteriorFromWord,placeBankRows,if_neg (by omega : ¬ (origin-1 ≤ y ∧ y ≤ origin+(span : Int)))]

def BankForm.findExterior (form : BankForm Slot span) (bindings : ∀ {n}, Slot n → List (Observation n))
    (high : Bool) (origin : Int) (line : Int → Bool) : Option (Int → Row) :=
  findPlanarBank high origin line (form.compile bindings)

theorem BankForm.findExterior_sound (form : BankForm Slot span) (bindings : ∀ {n}, Slot n → List (Observation n))
    (high : Bool) (origin : Int) (line : Int → Bool) (rows : Int → Row)
    (found : form.findExterior bindings high origin line = some rows) : form.Holds bindings high line rows origin :=
  (form.compile_physical bindings high line rows origin).mp (findPlanarBank_sound high origin line _ rows found)

theorem BankForm.findExterior_complete (form : BankForm Slot span) (bindings : ∀ {n}, Slot n → List (Observation n))
    (high : Bool) (origin : Int) (line : Int → Bool) (realizable : ∃ rows, form.Holds bindings high line rows origin) :
    ∃ rows, form.findExterior bindings high origin line = some rows :=
  findPlanarBank_complete high origin line _ (realizable.imp fun rows =>
    (form.compile_physical bindings high line rows origin).mpr)

end CVLab.CausalColumnSeam.QuietProbe

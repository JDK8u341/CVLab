import CVLab.OneColumnRunCompiler

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse

abbrev Observation := Bool × Bool
abbrev Check := Observation → Bool

def dark : Observation := (false,false)

def seen (tracks : Line × Line) (row : Int) : Observation :=
  (tracks.1 row,tracks.2 row)

def checkRows (tracks : Line × Line) (origin : Int) (requests : List Check) : Bool :=
  match requests with
  | [] => true
  | check::rest => check (seen tracks origin) && checkRows tracks (origin+1) rest

theorem checkRows_eq (requests : List Check) (first second : Line × Line) (origin : Int)
    (equal : ∀ y, origin ≤ y → y < origin+(requests.length : Int) → seen first y = seen second y) :
    checkRows first origin requests = checkRows second origin requests := by
  induction requests generalizing origin with
  | nil => rfl
  | cons check rest prior =>
    simp only [checkRows]
    rw [equal origin (by omega) (by simp; omega),prior (origin+1)]
    intro y lower upper
    exact equal y (by omega) (by simp only [List.length_cons,Int.natCast_add,Int.natCast_one]; omega)

theorem checkRows_append (first second : List Check) (tracks : Line × Line) (origin : Int) :
    checkRows tracks origin (first++second) =
      (checkRows tracks origin first && checkRows tracks (origin+(first.length : Int)) second) := by
  induction first generalizing origin with
  | nil => simp [checkRows]
  | cons check first prior =>
    simp only [List.cons_append,checkRows,prior,List.length_cons,Int.natCast_add,Int.natCast_one,Bool.and_assoc]
    rw [show origin+1+(first.length : Int) = origin+((first.length : Int)+1) by omega]

def permitsRun (time : Nat) (count : Nat) (requests : List Check) : Bool :=
  checkRows (phasePredict time 0 ((count : Int)-1)) 0 requests

theorem interval_translate (origin endRow : Int) :
    interval origin (origin+endRow) = translate origin (interval 0 endRow) := by
  funext y
  have same : (origin ≤ y ∧ y ≤ origin+endRow) ↔ (0 ≤ y-origin ∧ y-origin ≤ endRow) := by omega
  simp only [interval,translate,same]

theorem permitsRun_at (time : Nat) (count : Nat) (requests : List Check) (origin : Int) :
    permitsRun time count requests =
      checkRows (run time empty (interval origin (origin+(count : Int)-1))) origin requests := by
  unfold permitsRun
  rw [phasePredict_exact,show origin+(count : Int)-1 = origin+((count : Int)-1) by omega,interval_translate]
  have translatedEmpty : translate origin empty = empty := rfl
  rw [← translatedEmpty,run_translate]
  simp only [translatedEmpty]
  generalize run time empty (interval 0 ((count : Int)-1)) = tracks
  have shift (position : Int) :
      checkRows (translate origin tracks.1,translate origin tracks.2) (position+origin) requests =
        checkRows tracks position requests := by
    induction requests generalizing position with
    | nil => rfl
    | cons check rest prior =>
      simp only [checkRows,seen,translate]
      rw [show position+origin-origin = position by omega,
        show position+origin+1 = (position+1)+origin by omega,prior]
  simpa only [Int.zero_add] using (shift 0).symm

theorem tape_get (origin y : Int) (bits : List Bool) :
    tape origin bits y =
      if origin ≤ y then (bits[(y-origin).toNat]?).getD false else false := by
  induction bits generalizing origin with
  | nil => simp [tape,empty]
  | cons head tail prior =>
    simp only [tape]
    by_cases before : y < origin
    · rw [if_neg (by omega),if_neg (by omega),prior,if_neg (by omega)]
    · by_cases here : y = origin
      · subst y
        simp
      · have after : origin+1 ≤ y := by omega
        rw [if_neg here,prior,if_pos after,if_pos (by omega)]
        have step : (y-origin).toNat = (y-(origin+1)).toNat+1 := by omega
        rw [step,List.getElem?_cons_succ]

private theorem allLive_inside (origin y : Int) (count : Nat) (rest : List Bool)
    (lower : origin ≤ y) (upper : y < origin+(count : Int)) :
    tape origin (List.replicate count true ++ rest) y = true := by
  rw [tape_get,if_pos lower,List.getElem?_append_left (by simp; omega),List.getElem?_replicate,if_pos (by omega)]
  rfl

private theorem allLive_after (origin y : Int) (count : Nat) (rest : List Bool)
    (after : origin+(count : Int) ≤ y) :
    tape origin (List.replicate count true ++ rest) y = tape (origin+(count : Int)) rest y := by
  rw [tape_get,tape_get,if_pos (by omega),if_pos after,List.getElem?_append_right (by simp; omega)]
  rw [List.length_replicate,show (y-origin).toNat-count = (y-(origin+(count : Int))).toNat by omega]

private theorem tape_before (origin y : Int) (bits : List Bool) (before : y < origin) :
    tape origin bits y = false := by rw [tape_get,if_neg (by omega)]

theorem tape_dead_head (origin : Int) (rest : List Bool) : tape origin (false::rest) origin = false := by
  simp [tape]

private theorem tape_dead_tail (origin y : Int) (rest : List Bool) (after : origin < y) :
    tape origin (false::rest) y = tape (origin+1) rest y := by simp [tape,show y ≠ origin by omega]

private theorem tape_after_end (origin y : Int) (bits : List Bool) (after : origin+(bits.length : Int) ≤ y) :
    tape origin bits y = false := by
  rw [tape_get,if_pos (by omega),List.getElem?_eq_none (by omega)]
  rfl

/-- A run ending at a dead guard has the same local observations as an isolated interval. -/
theorem chunk_seen (time : Nat) (origin : Int) (count : Nat) (rest : List Bool)
    (gap : rest = [] ∨ ∃ tail, rest = false::tail) (y : Int)
    (lower : origin ≤ y) (upper : y < origin+(count : Int)) :
    seen (run time empty (tape origin (List.replicate count true ++ rest))) y =
      seen (run time empty (interval origin (origin+(count : Int)-1))) y := by
  let signal := tape origin (List.replicate count true ++ rest)
  have upperDark : signal (origin+(count : Int)) = false := by
    dsimp [signal]
    rw [allLive_after origin _ _ _ (by omega)]
    rcases gap with rfl|⟨extra,rfl⟩
    · rfl
    · exact tape_dead_head _ _
  have boundary : origin+(count : Int)-1+1 = origin+(count : Int) := by omega
  have same := isolateRun_exact signal origin (origin+(count : Int)-1)
    (fun row lo hi => allLive_inside origin row _ _ lo (by omega))
    (tape_before _ _ _ (by omega))
    (by rw [boundary]; exact upperDark) time y lower (by omega)
  exact Prod.ext same.1 same.2

private theorem chunk_check (time : Nat) (origin : Int) (head : List Check) (rest : List Bool)
    (gap : rest = [] ∨ ∃ tail, rest = false::tail) :
    checkRows (run time empty (tape origin (List.replicate head.length true ++ rest))) origin head =
      permitsRun time head.length head := by
  rw [permitsRun_at time head.length head origin]
  exact checkRows_eq _ _ _ origin (chunk_seen time origin head.length rest gap)

theorem after_dead_seen (time : Nat) (origin : Int) (input : List Bool) (y : Int) (after : origin+1 ≤ y) :
    seen (run time empty (tape origin (false::input))) y =
      seen (run time empty (tape (origin+1) input)) y := by
  have same := barrier false (tape origin (false::input)) (tape (origin+1) input) origin
    (tape_dead_head _ _) (tape_before _ _ _ (by omega))
    (by
      intro j within
      change origin ≤ j at within
      by_cases exactRow : j = origin
      · subst j
        rw [tape_dead_head,tape_before _ _ _ (by omega)]
      · exact tape_dead_tail origin j input (by omega)) time y (by change origin ≤ y; omega)
  exact Prod.ext same.1 same.2

theorem after_run_seen (time : Nat) (origin : Int) (count : Nat) (input : List Bool)
    (y : Int) (after : origin+(count : Int)+1 ≤ y) :
    seen (run time empty (tape origin (List.replicate count true ++ false::input))) y =
      seen (run time empty (tape (origin+(count : Int)+1) input)) y := by
  let cut := origin+(count : Int)
  have equal (j : Int) (within : cut ≤ j) :
      tape origin (List.replicate count true ++ false::input) j = tape cut (false::input) j :=
    allLive_after origin j count _ within
  have zero := tape_dead_head cut input
  have same := barrier false (tape origin (List.replicate count true ++ false::input)) (tape cut (false::input)) cut
    ((equal cut (by omega)).trans zero) zero equal time y (by change cut ≤ y; dsimp [cut]; omega)
  exact (Prod.ext same.1 same.2 : seen (run time empty (tape origin (List.replicate count true ++ false::input))) y =
    seen (run time empty (tape cut (false::input))) y).trans (after_dead_seen time cut input y after)

theorem run_guard_dark (origin : Int) (count : Nat) (input : List Bool) :
    tape origin (List.replicate count true ++ false::input) (origin+(count : Int)) = false := by
  rw [allLive_after _ _ _ _ (by omega),tape_dead_head]

private theorem tail_after_dead (time : Nat) (origin : Int) (input : List Bool) (requests : List Check) :
    checkRows (run time empty (tape origin (false::input))) (origin+1) requests =
      checkRows (run time empty (tape (origin+1) input)) (origin+1) requests :=
  checkRows_eq _ _ _ _ (fun y after _ => after_dead_seen time origin input y after)

private theorem tail_after_run (time : Nat) (origin : Int) (count : Nat) (input : List Bool) (requests : List Check) :
    checkRows (run time empty (tape origin (List.replicate count true ++ false::input)))
      (origin+(count : Int)+1) requests =
        checkRows (run time empty (tape (origin+(count : Int)+1) input))
          (origin+(count : Int)+1) requests :=
  checkRows_eq _ _ _ _ (fun y after _ => after_run_seen time origin count input y after)

theorem deadCons_check (time : Nat) (origin : Int) (check : Check) (rest : List Check) (input : List Bool) :
    checkRows (run time empty (tape origin (false::input))) origin (check::rest) =
      (check dark && checkRows (run time empty (tape (origin+1) input)) (origin+1) rest) := by
  simp only [checkRows,tail_after_dead]
  have space := dead_row _ origin (tape_dead_head origin input) time
  simp only [seen,dark,space.1,space.2]

theorem finalRun_check (time : Nat) (origin : Int) (head : List Check) :
    checkRows (run time empty (tape origin (List.replicate head.length true))) origin head =
      permitsRun time head.length head := by
  simpa only [List.append_nil] using chunk_check time origin head [] (.inl rfl)

theorem runCons_check (time : Nat) (origin : Int) (head : List Check) (gap : Check) (rest : List Check)
    (input : List Bool) :
    checkRows (run time empty (tape origin (List.replicate head.length true ++ false::input)))
      origin (head ++ gap::rest) =
      (permitsRun time head.length head && gap dark &&
        checkRows (run time empty (tape (origin+(head.length : Int)+1) input)) (origin+(head.length : Int)+1) rest) := by
  rw [checkRows_append,chunk_check _ _ head _ (.inr ⟨input,rfl⟩)]
  simp only [checkRows,tail_after_run,Bool.and_assoc]
  have space := dead_row _ _ (run_guard_dark origin head.length input) time
  simp only [seen,dark,space.1,space.2]

end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse

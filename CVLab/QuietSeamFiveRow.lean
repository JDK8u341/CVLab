import CVLab.QuietSeamSecondStep
import CVLab.QuietSeamRankFunction
import CVLab.QuietSeamMonitorPaths

namespace CVLab.CausalColumnSeam.SecondCut

open QuietProbe (MonitorRow advanceRank advanceRank_mono advanceRank_zero)
open QuietProbe.RankFunction (le_foldMax)

abbrev Boundary := Row × Row × Row × Row

abbrev Scores := Vector (Vector (Vector (Vector Nat 4) 4) 4) 4

def boundary (rows : Nat → Row) (i : Nat) : Boundary := (rows i,rows (i+1),rows (i+2),rows (i+3))

def history (head : Row) (next : Boundary) : Boundary := (head,next.1,next.2.1,next.2.2.1)

def frame (head : Row) (next : Boundary) (i : Fin 5) : Row :=
  (#v[head,next.1,next.2.1,next.2.2.1,next.2.2.2]).get i

def streamFrame (rows : Nat → Row) (i : Nat) (j : Fin 5) : Row := rows (i+j.val)

theorem five_ext {A : Type} {f g : Fin 5 → A} (a : f 0 = g 0) (b : f 1 = g 1)
    (c : f 2 = g 2) (d : f 3 = g 3) (e : f 4 = g 4) : f = g := by
  funext i
  have fits := i.isLt
  have kind : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
  rcases kind with h|h|h|h|h
  · exact (show i = 0 from Fin.ext h).symm ▸ a
  · exact (show i = 1 from Fin.ext h).symm ▸ b
  · exact (show i = 2 from Fin.ext h).symm ▸ c
  · exact (show i = 3 from Fin.ext h).symm ▸ d
  · exact (show i = 4 from Fin.ext h).symm ▸ e

theorem frame_reads (rows : Nat → Row) (i : Nat) : frame (rows i) (boundary rows (i+1)) = streamFrame rows i := by
  apply five_ext <;> rfl

theorem history_reads (rows : Nat → Row) (i : Nat) : history (rows i) (boundary rows (i+1)) = boundary rows i := rfl

structure Check where
  test : (Fin 5 → Row) → Option Bool
  stamp : Nat
  deadline : Nat

def Check.monitor (check : Check) (rows : Fin 5 → Row) : MonitorRow :=
  ⟨fun _ _ _ => check.test rows,check.stamp,check.deadline⟩

def Check.advance (check : Check) (rows : Fin 5 → Row) (rank : Nat) : Nat :=
  advanceRank (check.monitor rows) 0 0 0 rank

theorem Check.advance_mono (check : Check) (rows : Fin 5 → Row) {a b : Nat} (ordered : a ≤ b) :
    check.advance rows a ≤ check.advance rows b := advanceRank_mono _ _ _ _ ordered

@[simp] theorem Check.advance_zero (check : Check) (rows : Fin 5 → Row) : check.advance rows 0 = 0 :=
  advanceRank_zero _ _ _ _

def scoreAt (scores : Scores) (p : Boundary) : Nat :=
  (((scores.get p.1).get p.2.1).get p.2.2.1).get p.2.2.2

def scoreTable (f : Boundary → Nat) : Scores := .ofFn fun a => .ofFn fun b => .ofFn fun c => .ofFn fun d => f (a,b,c,d)

@[simp] theorem scoreAt_table (f : Boundary → Nat) (p : Boundary) : scoreAt (scoreTable f) p = f p := by
  rcases p with ⟨a,b,c,d⟩
  change (scoreTable f)[a.val][b.val][c.val][d.val] = _
  simp only [scoreTable,Vector.getElem_ofFn]

def advanceScores (prev : Scores) (check : Check) : Scores := scoreTable fun next =>
  ((List.finRange 4).map fun a => check.advance (frame a next) (scoreAt prev (history a next))).foldr max 0

theorem advanceScores_exact (prev : Scores) (check : Check) (next : Boundary) (k : Nat) (positive : 0 < k) :
    k ≤ scoreAt (advanceScores prev check) next ↔
      ∃ a : Row, k ≤ check.advance (frame a next) (scoreAt prev (history a next)) := by
  rw [advanceScores,scoreAt_table,le_foldMax _ _ positive]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_,⟨a,_,rfl⟩,valid⟩
    exact ⟨a,valid⟩
  · rintro ⟨a,valid⟩
    exact ⟨_,⟨a,mem_finRange _,rfl⟩,valid⟩

def scan (checks : Nat → Check) : Nat → Scores
  | 0 => scoreTable (fun _ => 1)
  | i+1 => advanceScores (scan checks i) (checks i)

def run (checks : Nat → Check) (rows : Nat → Row) : Nat → Nat
  | 0 => 1
  | i+1 => (checks i).advance (streamFrame rows i) (run checks rows i)

theorem run_eq_monitor (checks : Nat → Check) (rows : Nat → Row) (n : Nat) :
    run checks rows n = QuietProbe.runRows (fun i => (checks i).monitor (streamFrame rows i)) (fun _ => 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run,QuietProbe.runRows,ih,Check.advance]

theorem run_congr (checks : Nat → Check) (n : Nat) (first second : Nat → Row)
    (same : ∀ k, k ≤ n+3 → first k = second k) : run checks first n = run checks second n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,run,ih (fun k bound => same k (by omega))]
    have frames : streamFrame first n = streamFrame second n := by
      funext j
      have bound := j.isLt
      exact same _ (by omega)
    rw [frames]

private def prefixRows (p : Boundary) : Nat → Row
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | _+3 => p.2.2.2

private theorem extendRows (rows : Nat → Row) (n : Nat) (a : Row) (target : Boundary)
    (start : boundary rows n = history a target) :
    ∃ next, (∀ j, j ≤ n+3 → next j = rows j) ∧ boundary next (n+1) = target ∧ streamFrame next n = frame a target := by
  rcases target with ⟨b,c,d,e⟩
  have first : rows n = a := congrArg Prod.fst start
  have second : rows (n+1) = b := congrArg (fun p : Boundary => p.2.1) start
  have third : rows (n+2) = c := congrArg (fun p : Boundary => p.2.2.1) start
  have fourth : rows (n+3) = d := congrArg (fun p : Boundary => p.2.2.2) start
  let next (j : Nat) := if j = n+4 then e else rows j
  have keeps (j : Nat) (past : j ≤ n+3) : next j = rows j := if_neg (by omega)
  have last : next (n+4) = e := if_pos rfl
  refine ⟨next,keeps,?_,?_⟩
  · change (next (n+1),next (n+2),next (n+3),next (n+4)) = _
    rw [keeps _ (by omega),keeps _ (by omega),keeps _ (by omega),second,third,fourth,last]
  · apply five_ext
    · exact (keeps n (by omega)).trans first
    · exact (keeps (n+1) (by omega)).trans second
    · exact (keeps (n+2) (by omega)).trans third
    · exact (keeps (n+3) (by omega)).trans fourth
    · exact last

theorem scan_exact (checks : Nat → Check) (n : Nat) (target : Boundary) (k : Nat) (positive : 0 < k) :
    k ≤ scoreAt (scan checks n) target ↔ ∃ rows : Nat → Row, boundary rows n = target ∧ k ≤ run checks rows n := by
  induction n generalizing target k with
  | zero =>
    rw [scan,scoreAt_table]
    constructor
    · intro fits
      refine ⟨prefixRows target,?_,fits⟩
      rcases target with ⟨a,b,c,d⟩
      rfl
    · rintro ⟨_,_,fits⟩
      exact fits
  | succ n ih =>
    rw [scan,advanceScores_exact _ _ _ _ positive]
    constructor
    · rintro ⟨a,ok⟩
      let prev := scoreAt (scan checks n) (history a target)
      have works : 0 < prev := by
        change k ≤ (checks n).advance (frame a target) prev at ok
        by_cases zero : prev = 0
        · rw [zero,Check.advance_zero] at ok
          omega
        · omega
      obtain ⟨rows,left,larger⟩ := (ih (history a target) prev works).mp (Nat.le_refl _)
      obtain ⟨next,agrees,finish,frames⟩ := extendRows rows n a target left
      refine ⟨next,finish,?_⟩
      rw [run,frames,run_congr checks n next rows agrees]
      exact Nat.le_trans ok ((checks n).advance_mono (frame a target) larger)
    · rintro ⟨rows,rfl,ok⟩
      rw [run] at ok
      have works : 0 < run checks rows n := by
        by_cases zero : run checks rows n = 0
        · rw [zero,Check.advance_zero] at ok
          omega
        · omega
      have older := (ih (boundary rows n) (run checks rows n) works).mpr ⟨rows,rfl,Nat.le_refl _⟩
      refine ⟨rows n,?_⟩
      rw [frame_reads,history_reads]
      exact Nat.le_trans ok ((checks n).advance_mono _ older)

def hasScore (state : Scores) : Bool := (List.finRange 4).any fun a => (List.finRange 4).any fun b =>
  (List.finRange 4).any fun c => (List.finRange 4).any fun d => 0 < scoreAt state (a,b,c,d)

theorem hasScore_scan (checks : Nat → Check) (n : Nat) :
    hasScore (scan checks n) = true ↔ ∃ rows, 0 < run checks rows n := by
  simp only [hasScore,List.any_eq_true,mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c,d,good⟩
    obtain ⟨rows,_,positive⟩ := (scan_exact checks n (a,b,c,d) 1 (by decide)).mp good
    exact ⟨rows,positive⟩
  · rintro ⟨rows,positive⟩
    rcases finish : boundary rows n with ⟨a,b,c,d⟩
    exact ⟨a,b,c,d,(scan_exact checks n (a,b,c,d) 1 (by decide)).mpr ⟨rows,finish,positive⟩⟩

end CVLab.CausalColumnSeam.SecondCut

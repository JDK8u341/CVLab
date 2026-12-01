import CVLab.QuietSeamFiveRow

namespace CVLab.CausalColumnSeam.SecondCut

open QuietProbe (advanceRank advanceRank_max)
open QuietProbe.RankFunction (le_foldMax eq_of_positive_le)

/-- The smallest incoming rank which leaves a live path and reaches
    the requested output rank. `none` rejects the local geometry. -/
def Check.cutoff (check : Check) (rows : Fin 5 → Row) (out : Nat) : Option Nat :=
  let need := max 1 (max check.deadline out)
  match check.test rows with
  | none => none
  | some live => some (if !live && decide (need ≤ check.stamp) then 1 else need)

theorem Check.cutoff_exact (check : Check) (rows : Fin 5 → Row) (out rank : Nat) :
    (0 < check.advance rows rank ∧ out ≤ check.advance rows rank) ↔
      ∃ need, check.cutoff rows out = some need ∧ need ≤ rank := by
  cases hit : check.test rows with
  | none => simp [Check.advance,advanceRank,Check.monitor,Check.cutoff,hit]
  | some live =>
    let need := max 1 (max check.deadline out)
    cases live
    · simp only [Check.advance,advanceRank,Check.monitor,Check.cutoff,hit,Bool.false_eq_true,if_false,
        Bool.not_false,Bool.true_and,decide_eq_true_eq,Option.some.injEq,exists_eq_left']
      change (0 < (if 0 < rank ∧ check.deadline ≤ max rank check.stamp then max rank check.stamp else 0) ∧
        out ≤ (if 0 < rank ∧ check.deadline ≤ max rank check.stamp then max rank check.stamp else 0)) ↔
        (if need ≤ check.stamp then 1 else need) ≤ rank
      by_cases guard : 0 < rank ∧ check.deadline ≤ max rank check.stamp <;>
        by_cases floor : need ≤ check.stamp <;>
        simp only [guard,floor,true_and,and_true,false_and,and_false,if_true,if_false] <;>
        dsimp only [need] at floor ⊢ <;> omega
    · simp only [Check.advance,advanceRank,Check.monitor,Check.cutoff,hit,if_true,Bool.not_true,
        Bool.false_and,Bool.false_eq_true,if_false,Option.some.injEq,exists_eq_left']
      by_cases guard : 0 < rank ∧ check.deadline ≤ rank <;>
        simp only [guard,true_and,and_true,false_and,and_false,if_true,if_false] <;> omega

private theorem Check.advance_bound (check : Check) (rows : Fin 5 → Row) (rank : Nat) :
    check.advance rows rank ≤ max rank check.stamp := by
  cases hit : check.test rows with
  | none => simp [Check.advance,advanceRank,Check.monitor,hit]
  | some live =>
    cases live <;> simp only [Check.advance,advanceRank,Check.monitor,hit,if_true,Bool.false_eq_true,if_false] <;>
      split <;> omega

theorem run_rank_bound (checks : Nat → Check) (rows : Nat → Row) (n cap : Nat) (positive : 1 < cap)
    (stamps : ∀ i, i < n → (checks i).stamp < cap) : run checks rows n < cap := by
  induction n with
  | zero => exact positive
  | succ n ih =>
    rw [run]
    have older := ih (fun i h => stamps i (by omega))
    have current := stamps n (by omega)
    have upper := (checks n).advance_bound (streamFrame rows n) (run checks rows n)
    omega

structure JointCheck where
  early : Check
  late : Check

/-- Each entry gives the largest late rank attained at the indicated
    geometric boundary among paths passing the early threshold. -/
abbrev JointScores (cap : Nat) := Vector (Vector (Vector (Vector (Vector Nat cap) 4) 4) 4) 4

def jointTable {cap : Nat} (f : Boundary → Fin cap → Nat) : JointScores cap :=
  .ofFn fun a => .ofFn fun b => .ofFn fun c => .ofFn fun d => .ofFn fun k => f (a,b,c,d) k

def jointRead {cap : Nat} (table : JointScores cap) (p : Boundary) (k : Nat) : Nat :=
  if bound : k < cap then ((((table.get p.1).get p.2.1).get p.2.2.1).get p.2.2.2).get ⟨k,bound⟩ else 0

@[simp] theorem jointRead_outside {cap : Nat} (table : JointScores cap) (p : Boundary) (k : Nat) (bound : ¬ k < cap) :
    jointRead table p k = 0 := dif_neg bound

theorem jointRead_table {cap : Nat} (f : Boundary → Fin cap → Nat) (p : Boundary) (k : Nat) (bound : k < cap) :
    jointRead (jointTable f) p k = f p ⟨k,bound⟩ := by
  rcases p with ⟨a,b,c,d⟩
  rw [jointRead,dif_pos bound]
  change (jointTable f)[a.val][b.val][c.val][d.val][k] = _
  simp only [jointTable,Vector.getElem_ofFn]

private def contribution {cap : Nat} (table : JointScores cap) (check : JointCheck) (target : Boundary)
    (k : Nat) (a : Row) : Nat :=
  let w := frame a target
  match check.early.cutoff w k with
  | none => 0
  | some need => check.late.advance w (jointRead table (history a target) need)

def advanceJoint {cap : Nat} (previous : JointScores cap) (check : JointCheck) : JointScores cap :=
  jointTable fun target k => ((List.finRange 4).map (contribution previous check target k.val)).foldr max 0

private theorem advanceJoint_exact {cap : Nat} (prev : JointScores cap) (check : JointCheck) (target : Boundary)
    (k rank : Nat) (bound : k < cap) (positive : 0 < rank) :
    rank ≤ jointRead (advanceJoint prev check) target k ↔
      ∃ a need, check.early.cutoff (frame a target) k = some need ∧
        rank ≤ check.late.advance (frame a target) (jointRead prev (history a target) need) := by
  rw [advanceJoint,jointRead_table _ _ _ bound,le_foldMax _ _ positive]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_,⟨a,_,rfl⟩,good⟩
    cases picked : check.early.cutoff (frame a target) k with
    | none => simp only [contribution,picked] at good; omega
    | some cutoff => exact ⟨a,cutoff,picked,by simpa only [contribution,picked] using good⟩
  · rintro ⟨a,cutoff,picked,good⟩
    exact ⟨_,⟨a,mem_finRange _,rfl⟩,by simpa only [contribution,picked] using good⟩

def scanJoint (checks : Nat → JointCheck) (cap : Nat) : Nat → JointScores cap
  | 0 => jointTable (fun _ k => if k.val ≤ 1 then 1 else 0)
  | n+1 => advanceJoint (scanJoint checks cap n) (checks n)

theorem scanJoint_exact (checks : Nat → JointCheck) (cap n : Nat) (room : 1 < cap)
    (stamps : ∀ i, i < n → (checks i).early.stamp < cap) (target : Boundary) (k rank : Nat) (positive : 0 < rank) :
    rank ≤ jointRead (scanJoint checks cap n) target k ↔
      ∃ rows : Nat → Row, boundary rows n = target ∧
        0 < run (fun i => (checks i).early) rows n ∧ k ≤ run (fun i => (checks i).early) rows n ∧
        rank ≤ run (fun i => (checks i).late) rows n := by
  by_cases outside : ¬ k < cap
  · rw [jointRead_outside _ _ _ outside]
    constructor
    · omega
    · rintro ⟨rows,_,_,must,_⟩
      have safe := run_rank_bound (fun i => (checks i).early) rows n cap room stamps
      omega
  have bound : k < cap := by omega
  clear outside
  induction n generalizing target k rank with
  | zero =>
    rw [scanJoint,jointRead_table _ _ _ bound]
    constructor
    · intro allowed
      have small : k ≤ 1 := by
        by_cases small : k ≤ 1
        · exact small
        · simp only [if_neg small] at allowed
          omega
      refine ⟨prefixRows target,?_,show 0 < 1 by decide,small,?_⟩
      · rcases target with ⟨a,b,c,d⟩; rfl
      · simpa only [if_pos small,run] using allowed
    · rintro ⟨_,_,_,small,good⟩
      change k ≤ 1 at small
      rw [if_pos small]
      exact good
  | succ n ih =>
    rw [scanJoint,advanceJoint_exact _ _ _ _ _ bound positive]
    have earlier : ∀ i, i < n → (checks i).early.stamp < cap := fun i h => stamps i (by omega)
    let early := fun i => (checks i).early
    let late := fun i => (checks i).late
    constructor
    · rintro ⟨a,cutoff,selected,good⟩
      let old := jointRead (scanJoint checks cap n) (history a target) cutoff
      have alive : 0 < old := by
        change rank ≤ (checks n).late.advance (frame a target) old at good
        by_cases gone : old = 0
        · rw [gone,Check.advance_zero] at good
          omega
        · omega
      have inside : cutoff < cap := by
        by_cases fits : cutoff < cap
        · exact fits
        · have empty : old = 0 := jointRead_outside _ _ _ fits
          omega
      obtain ⟨rows,start,_,earlyFits,lateFits⟩ := (ih earlier _ _ _ alive inside).mp (Nat.le_refl _)
      obtain ⟨next,agrees,finish,frames⟩ := extendRows rows n a target start
      have forward := ((checks n).early.cutoff_exact (frame a target) k (run early rows n)).mpr ⟨cutoff,selected,earlyFits⟩
      have later := (checks n).late.advance_mono (frame a target) lateFits
      change (∃ rows, boundary rows (n+1) = target ∧ 0 < run early rows (n+1) ∧ k ≤ run early rows (n+1) ∧
        rank ≤ run late rows (n+1))
      refine ⟨next,finish,?_,?_,?_⟩
      · rw [run,frames,run_congr early n next rows agrees]
        exact forward.1
      · rw [run,frames,run_congr early n next rows agrees]
        exact forward.2
      · rw [run,frames,run_congr late n next rows agrees]
        exact Nat.le_trans good later
    · rintro ⟨rows,rfl,ap,atLeast,good⟩
      have earlyNext : 0 < (checks n).early.advance (streamFrame rows n) (run early rows n) ∧
          k ≤ (checks n).early.advance (streamFrame rows n) (run early rows n) := ⟨ap,atLeast⟩
      obtain ⟨cutoff,selected,sounds⟩ := ((checks n).early.cutoff_exact (streamFrame rows n) k (run early rows n)).mp earlyNext
      have ep : 0 < run early rows n := by
        by_cases dead : run early rows n = 0
        · rw [dead,Check.advance_zero] at earlyNext
          omega
        · omega
      have lp : 0 < run late rows n := by
        change rank ≤ (checks n).late.advance (streamFrame rows n) (run late rows n) at good
        by_cases dead : run late rows n = 0
        · rw [dead,Check.advance_zero] at good
          omega
        · omega
      have fits := run_rank_bound early rows n cap room earlier
      have old := (ih earlier (boundary rows n) cutoff (run late rows n) lp (by omega)).mpr
        ⟨rows,rfl,ep,sounds,Nat.le_refl _⟩
      refine ⟨rows n,cutoff,?_,?_⟩
      · rwa [frame_reads]
      · rw [frame_reads,history_reads]
        exact Nat.le_trans good ((checks n).late.advance_mono (streamFrame rows n) old)

def hasJoint {cap : Nat} (table : JointScores cap) : Bool := (List.finRange 4).any fun a =>
  (List.finRange 4).any fun b => (List.finRange 4).any fun c => (List.finRange 4).any fun d =>
    0 < jointRead table (a,b,c,d) 1

theorem hasJoint_exact (checks : Nat → JointCheck) (n cap : Nat) (room : 1 < cap)
    (stamps : ∀ i, i < n → (checks i).early.stamp < cap) : hasJoint (scanJoint checks cap n) = true ↔
      ∃ rows : Nat → Row, 0 < run (fun i => (checks i).early) rows n ∧ 0 < run (fun i => (checks i).late) rows n := by
  simp only [hasJoint,List.any_eq_true,mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c,d,good⟩
    obtain ⟨rows,_,first,_,last⟩ := (scanJoint_exact checks _ _ room stamps (a,b,c,d) 1 1 (by decide)).mp good
    exact ⟨rows,first,last⟩
  · rintro ⟨rows,first,last⟩
    rcases e : boundary rows n with ⟨a,b,c,d⟩
    exact ⟨a,b,c,d,(scanJoint_exact checks _ _ room stamps (a,b,c,d) 1 1 (by decide)).mpr ⟨rows,e,first,first,last⟩⟩

theorem scanJoint_antitone (checks : Nat → JointCheck) (cap n : Nat) (room : 1 < cap)
    (stamps : ∀ i, i < n → (checks i).early.stamp < cap) (target : Boundary) {low high : Nat} (order : low ≤ high) :
    jointRead (scanJoint checks cap n) target high ≤ jointRead (scanJoint checks cap n) target low := by
  by_cases empty : jointRead (scanJoint checks cap n) target high = 0
  · simp [empty]
  · have positive : 0 < jointRead (scanJoint checks cap n) target high := by omega
    obtain ⟨rows,endAt,early,reach,late⟩ := (scanJoint_exact checks cap n room stamps target high _ positive).mp
      (Nat.le_refl _)
    exact (scanJoint_exact checks cap n room stamps target low _ positive).mpr ⟨rows,endAt,early,Nat.le_trans order reach,late⟩

def jointJoin {cap : Nat} (a b : JointScores cap) : JointScores cap :=
  jointTable fun p k => max (jointRead a p k.val) (jointRead b p k.val)

theorem jointRead_join {cap : Nat} (a b : JointScores cap) (p : Boundary) (k : Nat) :
    jointRead (jointJoin a b) p k = max (jointRead a p k) (jointRead b p k) := by
  by_cases fits : k < cap
  · rw [jointJoin,jointRead_table _ _ _ fits]
  · simp only [jointRead_outside _ _ _ fits,Nat.max_self]

private theorem jointScores_ext {cap : Nat} {a b : JointScores cap}
    (same : ∀ p (k : Fin cap), jointRead a p k = jointRead b p k) : a = b := by
  apply Vector.ext
  intro i it
  apply Vector.ext
  intro j jt
  apply Vector.ext
  intro k kt
  apply Vector.ext
  intro l lt
  apply Vector.ext
  intro h ht
  have reads := same (⟨i,it⟩,⟨j,jt⟩,⟨k,kt⟩,⟨l,lt⟩) ⟨h,ht⟩
  simpa only [jointRead,dif_pos ht] using reads

/-- Union of alternative incoming row histories is represented by
    pointwise maximum of their conditional envelopes. Each row gate
    distributes over this join. -/
theorem advanceJoint_join {cap : Nat} (a b : JointScores cap) (check : JointCheck) :
    advanceJoint (jointJoin a b) check = jointJoin (advanceJoint a check) (advanceJoint b check) := by
  apply jointScores_ext
  intro p k
  rw [jointRead_join]
  apply eq_of_positive_le
  intro r positive
  have splitMax (x y : Nat) : r ≤ max x y ↔ r ≤ x ∨ r ≤ y := by omega
  rw [splitMax]
  simp only [advanceJoint_exact _ _ _ _ _ k.isLt positive,jointRead_join,Check.advance,advanceRank_max,
    splitMax,and_or_left,exists_or]

def executeJoint {cap : Nat} (source : JointScores cap) (script : List JointCheck) : JointScores cap :=
  script.foldl advanceJoint source

theorem executeJoint_append {cap : Nat} (source : JointScores cap) (first last : List JointCheck) :
    executeJoint source (first++last) = executeJoint (executeJoint source first) last := List.foldl_append

theorem executeJoint_join {cap : Nat} (a b : JointScores cap) (script : List JointCheck) :
    executeJoint (jointJoin a b) script = jointJoin (executeJoint a script) (executeJoint b script) := by
  induction script generalizing a b with
  | nil => rfl
  | cons check rest next =>
    simp only [executeJoint,List.foldl_cons,advanceJoint_join] at next ⊢
    exact next _ _

theorem scanJoint_execute (checks : Nat → JointCheck) (cap n : Nat) :
    scanJoint checks cap n = executeJoint (scanJoint checks cap 0) ((List.range n).map checks) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,executeJoint_append,← ih]
    rfl

end CVLab.CausalColumnSeam.SecondCut

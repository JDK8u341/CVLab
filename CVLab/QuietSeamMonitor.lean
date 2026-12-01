import CVLab.QuietSeamLocal

namespace CVLab.CausalColumnSeam.QuietProbe

/-- One row of a seam monitor. `none` rejects the geometric transition.
    `some false` records a dead first-step cell. `deadline` bounds the
    most recent dead row at the end of this transition. -/
structure MonitorRow where
  test : Row → Row → Row → Option Bool
  stamp : Nat
  deadline : Nat

/-- Rank zero is unreachable. Rank one records a reachable path with
    no dead row. A dead row can raise the rank to its position plus two. -/
def advanceRank (check : MonitorRow) (a b c : Row) (rank : Nat) : Nat :=
  match check.test a b c with
  | none => 0
  | some live =>
    let next := if live then rank else max rank check.stamp
    if 0 < rank ∧ check.deadline ≤ next then next else 0

@[simp] theorem advanceRank_zero (check : MonitorRow) (a b c : Row) :
    advanceRank check a b c 0 = 0 := by
  cases h : check.test a b c <;> simp [advanceRank,h]

theorem advanceRank_mono (check : MonitorRow) (a b c : Row) {first last : Nat}
    (ordered : first ≤ last) : advanceRank check a b c first ≤ advanceRank check a b c last := by
  cases h : check.test a b c with
  | none => simp [advanceRank,h]
  | some live =>
    let old := if live then first else max first check.stamp
    let newer := if live then last else max last check.stamp
    have compare : old ≤ newer := by
      cases live <;> dsimp [old,newer] <;> omega
    simp only [advanceRank,h]
    change (if 0 < first ∧ check.deadline ≤ old then old else 0) ≤
      (if 0 < last ∧ check.deadline ≤ newer then newer else 0)
    by_cases valid : 0 < first ∧ check.deadline ≤ old
    · rw [if_pos valid,if_pos ⟨by omega,Nat.le_trans valid.2 compare⟩]
      exact compare
    · rw [if_neg valid]
      exact Nat.zero_le _

theorem advanceRank_max (check : MonitorRow) (a b c : Row) (left right : Nat) :
    advanceRank check a b c (max left right) =
      max (advanceRank check a b c left) (advanceRank check a b c right) := by
  cases Nat.le_total left right with
  | inl le => rw [Nat.max_eq_right le,Nat.max_eq_right (advanceRank_mono check a b c le)]
  | inr le => rw [Nat.max_eq_left le,Nat.max_eq_left (advanceRank_mono check a b c le)]

abbrev RankMessage := Vector (Vector Nat 8) 8

def rankAt (state : RankMessage) (a b : Row) : Nat := (state.get a).get b

def rankTable (value : Row → Row → Nat) : RankMessage := .ofFn fun a => .ofFn fun b => value a b

@[simp] theorem rankAt_table (value : Row → Row → Nat) (a b : Row) :
    rankAt (rankTable value) a b = value a b := by
  change (Vector.ofFn fun i : Row => Vector.ofFn (value i))[a.val][b.val] = _
  simp only [Vector.getElem_ofFn]

theorem rankMessage_ext (left right : RankMessage) (equal : ∀ a b, rankAt left a b = rankAt right a b) :
    left = right := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  exact equal ⟨i,hi⟩ ⟨j,hj⟩

private def maxOver (value : Row → Nat) : Nat :=
  ((List.finRange 8).map value).foldr max 0

private theorem atMost_maxOver (value : Row → Nat) (lower : Nat) (positive : 0 < lower) :
    lower ≤ maxOver value ↔ ∃ a, lower ≤ value a := by
  have fold_max (xs : List Nat) : lower ≤ xs.foldr max 0 ↔ ∃ x ∈ xs, lower ≤ x := by
    induction xs with
    | nil => simp [Nat.not_le.mpr positive]
    | cons x rest ih =>
      have split : lower ≤ max x (rest.foldr max 0) ↔ lower ≤ x ∨ lower ≤ rest.foldr max 0 := by omega
      simp only [List.foldr_cons,split,ih,List.mem_cons]
      constructor
      · rintro (head | ⟨v,inTail,bound⟩)
        · exact ⟨x,.inl rfl,head⟩
        · exact ⟨v,.inr inTail,bound⟩
      · rintro ⟨v,(rfl | inTail),bound⟩
        · exact .inl bound
        · exact .inr ⟨v,inTail,bound⟩
  rw [maxOver,fold_max]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_,⟨a,_,rfl⟩,bound⟩
    exact ⟨a,bound⟩
  · rintro ⟨a,bound⟩
    exact ⟨value a,⟨a,mem_finRange _,rfl⟩,bound⟩

private theorem maxOver_union (f g : Row → Nat) :
    maxOver (fun i => max (f i) (g i)) = max (maxOver f) (maxOver g) := by
  have split (k a b : Nat) : k ≤ max a b ↔ k ≤ a ∨ k ≤ b := by omega
  have equivalence (k : Nat) (positive : 0 < k) :
      k ≤ maxOver (fun i => max (f i) (g i)) ↔ k ≤ max (maxOver f) (maxOver g) := by
    rw [atMost_maxOver _ _ positive,split k (maxOver f),atMost_maxOver _ _ positive,atMost_maxOver _ _ positive]
    simp only [split]
    constructor
    · rintro ⟨a,left | right⟩
      · exact .inl ⟨a,left⟩
      · exact .inr ⟨a,right⟩
    · rintro (⟨a,left⟩ | ⟨a,right⟩)
      · exact ⟨a,.inl left⟩
      · exact ⟨a,.inr right⟩
  apply Nat.le_antisymm
  · by_cases empty : maxOver (fun i => max (f i) (g i)) = 0
    · omega
    · exact (equivalence _ (by omega)).mp (Nat.le_refl _)
  · by_cases empty : max (maxOver f) (maxOver g) = 0
    · omega
    · exact (equivalence _ (by omega)).mpr (Nat.le_refl _)

def startRanks : RankMessage := rankTable (fun _ _ => 1)

/-- Each successor pair checks the eight possible preceding rows. -/
def advanceRanks (state : RankMessage) (check : MonitorRow) : RankMessage :=
  rankTable fun b c => maxOver fun a => advanceRank check a b c (rankAt state a b)

/-- Union of alternative prefixes, preserving only the dominating rank
    at each geometric boundary state. -/
def rankUnion (left right : RankMessage) : RankMessage :=
  rankTable fun a b => max (rankAt left a b) (rankAt right a b)

theorem advanceRanks_union (left right : RankMessage) (check : MonitorRow) :
    advanceRanks (rankUnion left right) check = rankUnion (advanceRanks left check) (advanceRanks right check) := by
  apply rankMessage_ext
  intro b c
  simp only [advanceRanks,rankUnion,rankAt_table,advanceRank_max,maxOver_union]

def choosePredecessor (state next : RankMessage) (check : MonitorRow) (b c : Row) : Row :=
  ((List.finRange 8).find? fun a => advanceRank check a b c (rankAt state a b) == rankAt next b c).getD 0

theorem choosePredecessor_exact (state : RankMessage) (check : MonitorRow) (b c : Row)
    (positive : 0 < rankAt (advanceRanks state check) b c) :
    let a := choosePredecessor state (advanceRanks state check) check b c
    advanceRank check a b c (rankAt state a b) = rankAt (advanceRanks state check) b c := by
  let top := rankAt (advanceRanks state check) b c
  let value := fun a => advanceRank check a b c (rankAt state a b)
  have best : top = maxOver value := by simp [top,advanceRanks,value]
  have achievable := (atMost_maxOver value top positive).mp (Nat.le_of_eq best)
  obtain ⟨a,lower⟩ := achievable
  have upper : value a ≤ top := by
    rw [best]
    exact (atMost_maxOver value (value a) (by omega)).mpr ⟨a,Nat.le_refl _⟩
  have reached : value a = top := Nat.le_antisymm upper lower
  change value (((List.finRange 8).find? fun a => value a == top).getD 0) = top
  cases selected : (List.finRange 8).find? (fun a => value a == top) with
  | none =>
    have no := List.find?_eq_none.mp selected a (mem_finRange _)
    simp [reached] at no
  | some witness =>
    rw [Option.getD_some]
    have found := List.find?_some (p := fun x => value x == top) selected
    exact beq_iff_eq.mp found

def scanRanks (state : RankMessage) (checks : List MonitorRow) : RankMessage :=
  checks.foldl advanceRanks state

theorem scanRanks_append (state : RankMessage) (left right : List MonitorRow) :
    scanRanks state (left ++ right) = scanRanks (scanRanks state left) right := by
  simp only [scanRanks,List.foldl_append]

private theorem scanRanks_cons (state : RankMessage) (check : MonitorRow) (tail : List MonitorRow) :
    scanRanks state (check::tail) = scanRanks (advanceRanks state check) tail := by
  simp only [scanRanks,List.foldl_cons]

theorem scanRanks_union (left right : RankMessage) (checks : List MonitorRow) :
    scanRanks (rankUnion left right) checks = rankUnion (scanRanks left checks) (scanRanks right checks) := by
  induction checks generalizing left right with
  | nil => rfl
  | cons check tail ih => simp only [scanRanks_cons,advanceRanks_union,ih]

def hasRank (state : RankMessage) : Bool :=
  (List.finRange 8).any fun a => (List.finRange 8).any fun b => 0 < rankAt state a b

def RankPaths := Row → Row → Nat → Prop

def advancePaths (prev : RankPaths) (check : MonitorRow) : RankPaths :=
  fun b c k => 0 < k ∧ ∃ a rank, prev a b rank ∧ advanceRank check a b c rank = k

def scanPaths (first : RankPaths) (checks : List MonitorRow) : RankPaths :=
  checks.foldl advancePaths first

def RepresentsRanks (state : RankMessage) (paths : RankPaths) : Prop :=
  ∀ a b k, 0 < k → (k ≤ rankAt state a b ↔ ∃ rank, paths a b rank ∧ k ≤ rank)

theorem startRanks_exact : RepresentsRanks startRanks (fun _ _ rank => rank = 1) := by
  intro a b k _
  simp [startRanks]

theorem advanceRanks_exact {state : RankMessage} {paths : RankPaths}
    (rep : RepresentsRanks state paths) (check : MonitorRow) :
    RepresentsRanks (advanceRanks state check) (advancePaths paths check) := by
  intro b c k positive
  rw [advanceRanks,rankAt_table,atMost_maxOver _ _ positive]
  constructor
  · rintro ⟨a,good⟩
    have nonzero : 0 < rankAt state a b := by
      cases empty : rankAt state a b with
      | zero => rw [empty,advanceRank_zero] at good; omega
      | succ => omega
    obtain ⟨prev,path,dominates⟩ := (rep a b _ nonzero).mp (Nat.le_refl _)
    have enough := Nat.le_trans good (advanceRank_mono check a b c dominates)
    exact ⟨_,⟨by omega,⟨a,prev,path,rfl⟩⟩,enough⟩
  · rintro ⟨next,⟨nonzero,a,prev,path,rfl⟩,enough⟩
    have used : 0 < prev := by
      cases prev with
      | zero => simp at nonzero
      | succ => exact Nat.zero_lt_succ _
    have bound := (rep a b _ used).mpr ⟨prev,path,Nat.le_refl _⟩
    exact ⟨a,Nat.le_trans enough (advanceRank_mono check a b c bound)⟩

theorem scanRanks_exact {state : RankMessage} {paths : RankPaths}
    (rep : RepresentsRanks state paths) (checks : List MonitorRow) :
    RepresentsRanks (scanRanks state checks) (scanPaths paths checks) := by
  induction checks generalizing state paths with
  | nil => exact rep
  | cons check tail ih => exact ih (advanceRanks_exact rep check)

theorem hasRank_exact {state : RankMessage} {paths : RankPaths}
    (rep : RepresentsRanks state paths) :
    hasRank state = true ↔ ∃ a b rank, paths a b rank ∧ 0 < rank := by
  simp only [hasRank,List.any_eq_true,mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,good⟩
    obtain ⟨rank,path,positive⟩ := (rep a b 1 (by decide)).mp good
    exact ⟨a,b,rank,path,positive⟩
  · rintro ⟨a,b,rank,path,positive⟩
    exact ⟨a,b,(rep a b 1 (by decide)).mpr ⟨rank,path,positive⟩⟩

end CVLab.CausalColumnSeam.QuietProbe

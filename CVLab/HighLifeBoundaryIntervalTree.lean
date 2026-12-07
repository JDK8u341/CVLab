import CVLab.HighLifeBoundaryIntervals

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

variable {k w n m start length : Nat}
variable {base : ClosedView k} {classify : Fin k → Nat}
variable {p : ClassDirectory.History base classify w}

/-- A hierarchy of adjacent compiled blocks. Internal nodes retain both children and their join. -/
inductive ClassDirectory.History.IntervalTree (p : History base classify w) : Nat → Nat → Type
  | leaf {start length : Nat} (interval : p.Interval start length) : IntervalTree p start length
  | branch {start n m : Nat} (interval : p.Interval start (n+m)) (left : IntervalTree p start n)
      (right : IntervalTree p (start+n) m) : IntervalTree p start (n+m)

namespace ClassDirectory.History.IntervalTree

def interval : p.IntervalTree start length → p.Interval start length
  | .leaf compiled => compiled
  | .branch compiled _ _ => compiled

def height : {start length : Nat} → p.IntervalTree start length → Nat
  | _, _, .leaf _ => 0
  | _, _, .branch _ left right => max left.height right.height+1

def maxLeaf : {start length : Nat} → p.IntervalTree start length → Nat
  | _, length, .leaf _ => length
  | _, _, .branch _ left right => max left.maxLeaf right.maxLeaf

private theorem maxLeaf_cast {count : Nat} (same : length = count) (tree : p.IntervalTree start length) :
    (cast (congrArg (p.IntervalTree start) same) tree).maxLeaf = tree.maxLeaf := by
  cases same
  rfl

private theorem height_cast {count : Nat} (same : length = count) (tree : p.IntervalTree start length) :
    (cast (congrArg (p.IntervalTree start) same) tree).height = tree.height := by
  cases same
  rfl

/-- The counts record newly scheduled work, excluding the old payloads referenced by a query. -/
structure Work where
  visits : Nat := 0
  reusedNodes : Nat := 0
  reusedOccurrences : Nat := 0
  replayed : Nat := 0
  joins : Nat := 0
  localSamples : Nat := 0
  baseReads : Nat := 0
  bridgeBits : Nat := 0

private def Work.plus (left right : Work) : Work :=
  ⟨left.visits+right.visits,left.reusedNodes+right.reusedNodes,
    left.reusedOccurrences+right.reusedOccurrences,left.replayed+right.replayed,
    left.joins+right.joins,left.localSamples+right.localSamples,left.baseReads+right.baseReads,
    left.bridgeBits+right.bridgeBits⟩

private def Work.addJoin (work : Work) (reads linkBits : Nat) : Work :=
  { work with joins := work.joins+1, baseReads := work.baseReads+reads, bridgeBits := work.bridgeBits+linkBits }

structure Build (p : History base classify w) (chunk start length : Nat) where
  tree : p.IntervalTree start length
  next : BridgeMemo base
  work : Work
  balanced : ∀ h, length ≤ 2^h → tree.height ≤ h
  capped : tree.maxLeaf ≤ max 1 chunk

/-- Bisect until each leaf is at most the selected positive chunk size. -/
def build (p : History base classify w) (chunk : Nat) (stays : base.PreservesClasses classify)
    (start length : Nat) (within : start+length ≤ w) (memo : BridgeMemo base) :
    Build p chunk start length :=
  if small : length ≤ max 1 chunk then
    let leaf := p.compileInterval start length within stays memo
    ⟨.leaf leaf.interval,leaf.next,
      { replayed := length, localSamples := leaf.scheduled, baseReads := leaf.reads },
      (fun _ _ => Nat.zero_le _),small⟩
  else
    let l := length/2
    let r := length-l
    have leftBound : start+l ≤ w := by dsimp [l]; omega
    have rightBound : start+l+r ≤ w := by dsimp [r,l]; omega
    let a := build p chunk stays start l leftBound memo
    let b := build p chunk stays (start+l) r rightBound a.next
    let joined := a.tree.interval.join b.tree.interval stays b.next
    let branch := IntervalTree.branch joined.interval a.tree b.tree
    have total : l+r = length := by dsimp [r,l]; omega
    ⟨cast (congrArg (p.IntervalTree start) total) branch,joined.next,
      (a.work.plus b.work).addJoin joined.reads joined.linkBits,
      fun h bound => by
        rw [height_cast total branch]
        cases h with
        | zero =>
          have nontrivial : 1 < length := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_not_ge small)
          simp at bound
          omega
        | succ h =>
          simp only [Nat.pow_succ] at bound
          have lSmall : l ≤ 2^h := by dsimp [l]; omega
          have rSmall : r ≤ 2^h := by dsimp [r,l]; omega
          exact Nat.succ_le_succ (Nat.max_le.mpr ⟨a.balanced h lSmall,b.balanced h rSmall⟩),
      by
        rw [maxLeaf_cast total branch]
        exact Nat.max_le.mpr ⟨a.capped,b.capped⟩⟩
termination_by length
decreasing_by
  · have nontrivial : 1 < length := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_not_ge small)
    omega
  · have nontrivial : 1 < length := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_not_ge small)
    omega

structure Query (p : History base classify w) (start length : Nat) where
  interval : p.Interval start length
  next : BridgeMemo base
  work : Work
  covers : work.reusedOccurrences+work.replayed = length

private def Query.retag {a b : Nat} (startEq : start = a) (lengthEq : length = b)
    (result : Query p start length) : Query p a b := by
  cases startEq
  cases lengthEq
  exact result

private def Query.step (result : Query p start length) : Query p start length :=
  { result with work := { result.work with visits := result.work.visits+1 } }

private def Query.cached (compiled : p.Interval start length) (memo : BridgeMemo base) :
    Query p start length :=
  ⟨compiled,memo,{visits := 1,reusedNodes := 1,reusedOccurrences := length},Nat.add_zero _⟩

private def Query.replay (p : History base classify w) (start length : Nat) (within : start+length ≤ w)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) : Query p start length :=
  let built := p.compileInterval start length within stays memo
  ⟨built.interval,built.next,{visits := 1,replayed := length,localSamples := built.scheduled,baseReads := built.reads},
    Nat.zero_add _⟩

private def Query.stitch (left : Query p start n) (right : Query p (start+n) m)
    (stays : base.PreservesClasses classify) : Query p start (n+m) :=
  let joined := left.interval.join right.interval stays right.next
  let work := (left.work.plus right.work).addJoin joined.reads joined.linkBits
  ⟨joined.interval,joined.next,work,by
    have l := left.covers
    have r := right.covers
    simp only [work,Work.plus,Work.addJoin]
    omega⟩

/-- Select a range in a compiled tree. A covered node is returned directly. At a crossing,
the two requested fragments are adjacent and can use the certified bridge join. -/
def query (stays : base.PreservesClasses classify) :
    {start length : Nat} → (tree : p.IntervalTree start length) →
    (offset count : Nat) → offset+count ≤ length → BridgeMemo base → Query p (start+offset) count
  | start, length, tree, offset, count, within, memo =>
    if entire : offset = 0 ∧ count = length then
      (Query.cached tree.interval memo).retag (by omega) entire.2.symm
    else if empty : count = 0 then
      Query.replay p (start+offset) count (by have inside := tree.interval.within; omega) stays memo
    else
      match tree with
      | .leaf compiled =>
        Query.replay p (start+offset) count (by have inside := compiled.within; omega) stays memo
      | .branch (n := l) (m := r) _ left right =>
        if fitsLeft : offset+count ≤ l then
          (query stays left offset count fitsLeft memo).step
        else if fitsRight : l ≤ offset then
          ((query stays right (offset-l) count (by omega) memo).retag (by omega) rfl).step
        else
          let a := l-offset
          let b := count-a
          let first := query stays left offset a (by dsimp [a]; omega) memo
          let second := query stays right 0 b (by dsimp [b,a]; omega) first.next
          let second := second.retag (by dsimp [a]; omega) rfl
          ((first.stitch second stays).retag rfl (by dsimp [a,b]; omega)).step
termination_by structural _ _ tree => tree

/-- A complete-node hit keeps its directory and physical cache and performs no joins or replay. -/
theorem query_whole (stays : base.PreservesClasses classify) (tree : p.IntervalTree start length)
    (memo : BridgeMemo base) :
    let result := tree.query stays 0 length (by simp) memo
    result.work = {visits := 1,reusedNodes := 1,reusedOccurrences := length} ∧ result.next = memo := by
  simp [query,Query.retag,Query.cached]

/-- The selected cover agrees with a fresh ordered replay of the same requested range. -/
theorem query_exact (stays : base.PreservesClasses classify) (tree : p.IntervalTree start length)
    (offset count : Nat) (within : offset+count ≤ length) (memo : BridgeMemo base) :
    let direct := p.compileInterval (start+offset) count
      (by have bound := tree.interval.within; omega) stays memo
    (tree.query stays offset count within memo).interval.block.closure.reaches =
      direct.interval.block.closure.reaches := by
  exact (tree.query stays offset count within memo).interval.sameRange _

private def fringes (length offset count : Nat) : Nat :=
  (if offset = 0 then 0 else 1) + (if offset+count = length then 0 else 1)

private theorem positive_fringe (proper : ¬ (offset = 0 ∧ count = length)) :
    0 < fringes length offset count := by
  unfold fringes
  by_cases first : offset = 0 <;> by_cases last : offset+count = length <;> simp_all

private theorem fringes_left {l r offset count : Nat} (inside : offset+count ≤ l) :
    fringes l offset count ≤ fringes (l+r) offset count := by
  unfold fringes
  apply Nat.add_le_add_left
  by_cases ends : offset+count = l
  · simp [ends]
  · have openRight : offset+count ≠ l+r := by omega
    simp [ends,openRight]

private theorem fringes_right {l r offset count : Nat} (inside : l ≤ offset) :
    fringes r (offset-l) count ≤ fringes (l+r) offset count := by
  have ends : offset-l+count = r ↔ offset+count = l+r := by omega
  unfold fringes
  simp only [ends]
  apply Nat.add_le_add_right
  by_cases first : offset = 0
  · have lo : l = 0 := by omega
    simp [first,lo]
  · simp only [first,if_false]
    split <;> decide

private theorem fringes_cross {l r offset count : Nat} (starts : offset < l) (crosses : l < offset+count) :
    fringes l offset (l-offset) + fringes r 0 (count-(l-offset)) = fringes (l+r) offset count := by
  have leftEnd : offset+(l-offset) = l := by omega
  have rightEnd : count-(l-offset) = r ↔ offset+count = l+r := by omega
  simp [fringes,leftEnd,rightEnd]

private theorem Query.retag_work {a b : Nat} (lo : start = a) (width : length = b) (result : Query p start length) :
    (result.retag lo width).work = result.work := by
  cases lo
  cases width
  rfl

private theorem visits_one_child {steps h f H F : Nat} (sub : h ≤ H) (fringe : f ≤ F) (positive : 0 < F)
    (calls : steps ≤ 1+2*h*f) : steps+1 ≤ 1+2*(H+1)*F := by
  have bound : 2*h*f ≤ 2*H*F := Nat.mul_le_mul (Nat.mul_le_mul_left _ sub) fringe
  have expansion : 2*(H+1)*F = 2*H*F+2*F := by rw [Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

private theorem visits_two_children {u v hl hr f g : Nat}
    (left : u ≤ 1+2*hl*f) (right : v ≤ 1+2*hr*g) (positive : 0 < f+g) :
    u+v+1 ≤ 1+2*(max hl hr+1)*(f+g) := by
  let H := max hl hr
  have lBound : 2*hl*f ≤ 2*H*f := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
  have rBound : 2*hr*g ≤ 2*H*g := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
  have union : 2*H*(f+g) = 2*H*f+2*H*g := Nat.mul_add _ _ _
  have expansion : 2*(H+1)*(f+g) = 2*H*(f+g)+2*(f+g) := by
    have factor : 2*(H+1) = 2*H+2 := by omega
    rw [factor,Nat.add_mul]
  change u+v+1 ≤ 1+2*(H+1)*(f+g)
  omega

/-- The open ends bound both the search work and the occurrences replayed at fringe leaves. -/
private theorem query_fringe_bounds (stays : base.PreservesClasses classify) (tree : p.IntervalTree start length)
    (offset count : Nat) (within : offset+count ≤ length) (memo : BridgeMemo base) :
    let work := (tree.query stays offset count within memo).work
    work.visits ≤ 1+2*tree.height*fringes length offset count ∧
      work.replayed ≤ tree.maxLeaf*fringes length offset count := by
  induction tree generalizing offset count memo with
  | leaf compiled =>
    simp only [query.eq_1]
    split
    · simp [Query.retag_work,Query.cached,height]
    · rename_i proper
      split <;> simp only [Query.replay,height,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,maxLeaf,
        Nat.le_refl,true_and]
      · rename_i empty
        simp [empty]
      · exact Nat.le_trans (by omega) (Nat.mul_le_mul_left _ (positive_fringe proper))
  | @branch lo l r compiled left right il ir =>
    rw [query.eq_1]
    split
    · simp [Query.retag_work,Query.cached]
    · rename_i proper
      have hasFringe := positive_fringe proper
      split
      · rename_i empty
        simp [Query.replay,empty]
      · dsimp only
        split
        · rename_i fit
          have shorter := il offset count fit memo
          have fringe := fringes_left (r := r) fit
          simp only [Query.step,height,maxLeaf]
          exact ⟨visits_one_child (Nat.le_max_left _ _) fringe hasFringe shorter.1,
            Nat.le_trans shorter.2 (Nat.mul_le_mul (Nat.le_max_left _ _) fringe)⟩
        · rename_i crossesLeft
          split
          · rename_i fit
            have shorter := ir (offset-l) count (by omega) memo
            have fringe := fringes_right (r := r) (count := count) fit
            simp only [Query.step,Query.retag_work,height,maxLeaf]
            exact ⟨visits_one_child (Nat.le_max_right _ _) fringe hasFringe shorter.1,
              Nat.le_trans shorter.2 (Nat.mul_le_mul (Nat.le_max_right _ _) fringe)⟩
          · rename_i startsLeft
            have callsLeft := il offset (l-offset) (by omega) memo
            have callsRight := ir 0 (count-(l-offset)) (by omega)
              (left.query stays offset (l-offset) (by omega) memo).next
            have same := fringes_cross (r := r) (show offset < l by omega) (show l < offset+count by omega)
            have positive : 0 < fringes l offset (l-offset) + fringes r 0 (count-(l-offset)) := by
              rw [same]
              exact hasFringe
            simp only [Query.step,Query.retag_work,Query.stitch,Work.plus,Work.addJoin,height,maxLeaf]
            rw [← same]
            refine ⟨visits_two_children callsLeft.1 callsRight.1 positive,?_⟩
            rw [Nat.mul_add]
            exact Nat.add_le_add
              (Nat.le_trans callsLeft.2 (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))
              (Nat.le_trans callsRight.2 (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))

private theorem fringes_le_two (length offset count : Nat) : fringes length offset count ≤ 2 := by
  unfold fringes
  split <;> split <;> decide

/-- A query visits at most four nodes per level and one at the root. -/
theorem query_visits_le (stays : base.PreservesClasses classify) (tree : p.IntervalTree start length)
    (offset count : Nat) (within : offset+count ≤ length) (memo : BridgeMemo base) :
    (tree.query stays offset count within memo).work.visits ≤ 1+4*tree.height := by
  apply Nat.le_trans (query_fringe_bounds stays tree offset count within memo).1
  apply Nat.add_le_add_left
  calc 2*tree.height*fringes length offset count ≤ (2*tree.height)*2 :=
        Nat.mul_le_mul_left _ (fringes_le_two _ _ _)
    _ = 4*tree.height := by omega

/-- At most two fringe leaves contribute fresh occurrences. -/
theorem query_replayed_le (stays : base.PreservesClasses classify) (tree : p.IntervalTree start length)
    (offset count : Nat) (within : offset+count ≤ length) (memo : BridgeMemo base) :
    (tree.query stays offset count within memo).work.replayed ≤ 2*tree.maxLeaf := by
  have upper := Nat.mul_le_mul_left tree.maxLeaf (fringes_le_two length offset count)
  rw [Nat.mul_comm 2 tree.maxLeaf]
  exact Nat.le_trans (query_fringe_bounds stays tree offset count within memo).2 upper

end ClassDirectory.History.IntervalTree

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

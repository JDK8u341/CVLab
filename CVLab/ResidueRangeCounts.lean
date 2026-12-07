import CVLab.PackedPrefixRanks

namespace CVLab.ResidueRangeCounts

def lowBit (x : Int) : Bool := x%2 == 1

private def follows (bit : Bool) (x : Int) : Bool := lowBit x == bit

private def childKeys (xs : List Int) (bit : Bool) : List Int :=
  (xs.filter (follows bit)).map (·/2)

/-- A half-open window in the ordered input, retaining repeated entries. -/
def window (xs : List α) (lo hi : Nat) : List α := (xs.take hi).drop lo

theorem window_length (xs : List α) (lo hi : Nat) (fits : hi ≤ xs.length) :
    (window xs lo hi).length = hi-lo := by
  simp [window,List.length_take_of_le fits]

private theorem filter_take (p : α → Bool) (xs : List α) (n : Nat) :
    (xs.filter p).take ((xs.take n).countP p) = (xs.take n).filter p := by
  have divided : xs.filter p = (xs.take n).filter p ++ (xs.drop n).filter p := by
    rw [← List.filter_append,List.take_append_drop]
  rw [List.countP_eq_length_filter,divided,List.take_left]

theorem filter_drop (p : α → Bool) (xs : List α) (n : Nat) :
    (xs.filter p).drop ((xs.take n).countP p) = (xs.drop n).filter p := by
  have divided : xs.filter p = (xs.take n).filter p ++ (xs.drop n).filter p := by
    rw [← List.filter_append,List.take_append_drop]
  rw [List.countP_eq_length_filter,divided,List.drop_left]

private theorem window_child (xs : List Int) (bit : Bool) (lo hi : Nat) (ordered : lo ≤ hi) :
    window (childKeys xs bit) ((xs.take lo).countP (follows bit)) ((xs.take hi).countP (follows bit)) =
      childKeys (window xs lo hi) bit := by
  simp only [window,childKeys,← List.map_take,← List.map_drop,filter_take]
  rw [← show (xs.take hi).take lo = xs.take lo by rw [List.take_take,Nat.min_eq_left ordered]]
  rw [filter_drop]

private def marks (xs : List Int) (i : Nat) : Bool := lowBit (xs[i]?.getD 0)

private theorem count_ones (xs : List Int) (n : Nat) (within : n ≤ xs.length) :
    IntervalMarkCounts.count (marks xs) 0 n = (xs.take n).countP lowBit := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have atN : n < xs.length := by omega
    rw [IntervalMarkCounts.count,ih (by omega),List.take_succ_eq_append_getElem atN,List.countP_append]
    simp only [Nat.zero_add,marks,List.getElem?_eq_getElem atN,Option.getD_some,List.countP_cons,List.countP_nil]
    cases lowBit xs[n] <;> rfl

private theorem count_zeroes (xs : List Int) :
    xs.countP (follows false) + xs.countP lowBit = xs.length := by
  induction xs with
  | nil => rfl
  | cons e tail ih =>
    cases bit : lowBit e <;> simp [List.countP_cons,follows,bit] <;> omega

private theorem childKeys_length (xs : List Int) :
    (childKeys xs false).length+(childKeys xs true).length = xs.length := by
  simp only [childKeys,List.length_map,← List.countP_eq_length_filter]
  have same : (follows true) = lowBit := by
    funext e
    cases h : lowBit e <;> simp [follows,h]
  rw [same,count_zeroes]

private def project (ranks : PackedPrefixRanks.Table) (bit : Bool) (i : Nat) : Nat :=
  let ones := PackedPrefixRanks.rank ranks i
  if bit then ones else i-ones

private theorem project_exact (valid : PackedPrefixRanks.Valid (marks xs) xs.length ranks)
    (bit : Bool) (i : Nat) (fits : i ≤ xs.length) :
    project ranks bit i = (xs.take i).countP (follows bit) := by
  simp only [project,PackedPrefixRanks.rank_exact valid i fits,count_ones xs i fits]
  cases bit with
  | false =>
    have sizes := count_zeroes (xs.take i)
    rw [List.length_take_of_le fits] at sizes
    simp only [Bool.false_eq_true,if_false]
    omega
  | true =>
    simp only [if_true]
    apply List.countP_congr
    intro e _
    simp [follows]

private theorem project_window (valid : PackedPrefixRanks.Valid (marks xs) xs.length ranks)
    (bit : Bool) (lo hi : Nat)
    (ordered : lo ≤ hi) (fits : hi ≤ xs.length) :
    project ranks bit lo ≤ project ranks bit hi ∧
      project ranks bit hi ≤ (childKeys xs bit).length ∧
      window (childKeys xs bit) (project ranks bit lo) (project ranks bit hi) =
        childKeys (window xs lo hi) bit := by
  rw [project_exact valid _ _ (Nat.le_trans ordered fits),project_exact valid _ _ fits]
  refine ⟨?_,?_,window_child xs bit lo hi ordered⟩
  · have split : xs.take lo <+: xs.take hi := by
      rw [← show (xs.take hi).take lo = xs.take lo by rw [List.take_take,Nat.min_eq_left ordered]]
      exact List.take_prefix _ _
    exact split.countP_le
  · simpa only [childKeys,List.length_map,← List.countP_eq_length_filter] using
      (List.take_prefix hi xs).countP_le (p := follows bit)

/-- Runtime trie. Coordinates and validity witnesses do not occur in
its constructors. Each split stores a packed rank table and two links. -/
inductive Trie where
  | empty
  | limit
  | split (ranks : PackedPrefixRanks.Table) (left right : Trie)

inductive Trie.Valid : (depth : Nat) → (keys : List Int) → Trie → Prop where
  | empty : Valid depth [] .empty
  | limit : Valid 0 keys .limit
  | split (nonempty : keys ≠ []) (packed : PackedPrefixRanks.Valid (marks keys) keys.length ranks)
      (left : Valid depth (childKeys keys false) lhs)
      (right : Valid depth (childKeys keys true) rhs) :
      Valid (depth+1) keys (.split ranks lhs rhs)

private def buildRanks (keys : List Int) : {ranks : PackedPrefixRanks.Table //
    PackedPrefixRanks.Valid (marks keys) keys.length ranks} :=
  let array := keys.toArray
  let mark := fun i => lowBit (array[i]?.getD 0)
  have same : mark = marks keys := by funext i; simp [mark,array,marks]
  have len : array.size = keys.length := by simp [array]
  let packed := PackedPrefixRanks.build mark array.size
  ⟨packed.val,by simpa only [same,len] using packed.property⟩

def Trie.build : Nat → List Int → Trie
  | _, [] => .empty
  | 0, _:: _ => .limit
  | depth+1, x::xs =>
    let keys := x::xs
    .split (buildRanks keys).val
      (build depth (childKeys keys false)) (build depth (childKeys keys true))

theorem Trie.build_valid (depth : Nat) (keys : List Int) : (build depth keys).Valid depth keys := by
  induction depth generalizing keys with
  | zero => cases keys <;> first | exact .empty | exact .limit
  | succ depth ih =>
    cases keys with
    | nil => exact .empty
    | cons x xs => exact .split (List.cons_ne_nil _ _) (buildRanks (x::xs)).property (ih _) (ih _)

def Trie.rankBlocks : Trie → Nat
  | .empty | .limit => 0
  | .split ranks left right => ranks.size+left.rankBlocks+right.rankBlocks

def Trie.splitCount : Trie → Nat
  | .empty | .limit => 0
  | .split _ left right => 1+left.splitCount+right.splitCount

theorem Trie.splitCount_bound {trie : Trie} (valid : trie.Valid depth xs) :
    trie.splitCount ≤ min (depth*xs.length) (2^depth-1) := by
  induction valid with
  | empty => exact Nat.zero_le _
  | limit => exact Nat.zero_le _
  | @split xs ranks depth lhs rhs nonempty packed left right leftBound rightBound =>
    have nonzero : 0 < xs.length := by cases xs <;> simp_all
    have total : depth*(childKeys xs false).length+depth*(childKeys xs true).length = depth*xs.length := by
      rw [← Nat.mul_add,childKeys_length]
    have cap := Nat.two_pow_pos depth
    have leftSize := Nat.le_trans leftBound (Nat.min_le_left _ _)
    have rightSize := Nat.le_trans rightBound (Nat.min_le_left _ _)
    have leftTree := Nat.le_trans leftBound (Nat.min_le_right _ _)
    have rightTree := Nat.le_trans rightBound (Nat.min_le_right _ _)
    rw [splitCount,Nat.le_min,Nat.succ_mul,Nat.pow_succ]
    omega

/-- Each split contributes at most one partial block in addition to the
full words charged to actual endpoint occurrences at each level. -/
theorem Trie.rankBlocks_bound {trie : Trie} (valid : trie.Valid depth xs) :
    trie.rankBlocks ≤ (depth*xs.length)/32+trie.splitCount := by
  induction valid with
  | empty => exact Nat.zero_le _
  | limit => exact Nat.zero_le _
  | @split xs ranks depth lhs rhs _ packed left right leftBound rightBound =>
    have balance := childKeys_length xs
    have same : depth*(childKeys xs false).length+depth*(childKeys xs true).length = depth*xs.length := by
      rw [← Nat.mul_add,balance]
    have total : xs.length+depth*(childKeys xs false).length+depth*(childKeys xs true).length =
        (depth+1)*xs.length := by
      rw [Nat.add_assoc,same,Nat.succ_mul,Nat.add_comm]
    rw [rankBlocks,splitCount,packed.size,← total]
    omega

/-- Membership count and number of prefix reads. A query carries only
an ordinal interval and the remaining bits of the residue. -/
def Trie.query : Trie → Nat → Nat → Nat → Int → Nat × Nat
  | .empty, _, _, _, _ => (0,0)
  | .limit, _, lo, hi, _ => (hi-lo,0)
  | .split _ _ _, 0, lo, hi, _ => (hi-lo,0)
  | .split ranks left right, bits+1, lo, hi, r =>
    let bit := lowBit r
    let first := project ranks bit lo
    let last := project ranks bit hi
    let result := if bit then right.query bits first last (r/2) else left.query bits first last (r/2)
    (result.1,result.2+2)

theorem Trie.query_reads (trie : Trie) (bits lo hi : Nat) (r : Int) :
    (trie.query bits lo hi r).2 ≤ 2*bits := by
  induction trie generalizing bits lo hi r with
  | empty => exact Nat.zero_le _
  | limit => exact Nat.zero_le _
  | split ranks left right ihL ihR =>
    cases bits with
    | zero => exact Nat.le_refl _
    | succ bits =>
      simp only [query]
      split
      · have bound := ihR bits (project ranks (lowBit r) lo) (project ranks (lowBit r) hi) (r/2)
        omega
      · have bound := ihL bits (project ranks (lowBit r) lo) (project ranks (lowBit r) hi) (r/2)
        omega

private theorem lowBit_same (x r : Int) : lowBit x = lowBit r ↔ x%2 = r%2 := by
  have bx := Int.emod_nonneg x (by decide : (2 : Int) ≠ 0)
  have br := Int.emod_nonneg r (by decide : (2 : Int) ≠ 0)
  have tx := Int.emod_lt_of_pos x (by decide : (0 : Int) < 2)
  have tr := Int.emod_lt_of_pos r (by decide : (0 : Int) < 2)
  by_cases same : x%2 = r%2
  · simp [lowBit,same]
  · rcases (show (x%2 = 1 ∧ r%2 ≠ 1) ∨ (x%2 ≠ 1 ∧ r%2 = 1) by omega) with ⟨a,b⟩ | ⟨a,b⟩
    · simp only [lowBit,beq_iff_eq.mpr a,beq_eq_false_iff_ne.mpr b,Bool.true_eq_false,same]
    · simp only [lowBit,beq_eq_false_iff_ne.mpr a,beq_iff_eq.mpr b,Bool.false_eq_true,same]

private theorem twice_remainder (x p : Int) (positive : 0 < p) :
    x%(2*p) = x%2+2*(x/2%p) := by
  have form : x = (x%2+2*(x/2%p))+(2*p)*(x/2/p) := by
    calc
      x = x%2+2*(x/2) := (Int.emod_add_ediv x 2).symm
      _ = x%2+2*(x/2%p+p*(x/2/p)) :=
        congrArg (fun q => x%2+2*q) (Int.emod_add_ediv (x/2) p).symm
      _ = _ := by rw [Int.mul_add,← Int.mul_assoc,← Int.add_assoc]
  have v := congrArg (fun a => a%(2*p)) form
  dsimp only at v
  rw [Int.add_mul_emod_self_left] at v
  have bx := Int.emod_nonneg x (by decide : (2 : Int) ≠ 0)
  have tx := Int.emod_lt_of_pos x (by decide : (0 : Int) < 2)
  have bp := Int.emod_nonneg (x/2) (Int.ne_of_gt positive)
  have tp := Int.emod_lt_of_pos (x/2) positive
  exact v.trans (Int.emod_eq_of_lt (by omega) (by omega))

theorem residue_split (x r : Int) (bits : Nat) :
    x%(2^(bits+1) : Nat) = r%(2^(bits+1) : Nat) ↔
      lowBit x = lowBit r ∧ x/2%(2^bits : Nat) = r/2%(2^bits : Nat) := by
  let p : Int := (2^bits : Nat)
  have positive : 0 < p := by
    change (0 : Int) < ((2^bits : Nat) : Int)
    exact_mod_cast Nat.two_pow_pos bits
  have modulus : ((2^(bits+1) : Nat) : Int) = 2*p := by
    rw [Nat.pow_succ,Int.natCast_mul,Int.mul_comm]
    rfl
  rw [modulus,twice_remainder x p positive,twice_remainder r p positive,lowBit_same]
  change _ ↔ x%2 = r%2 ∧ x/2%p = r/2%p
  have bx := Int.emod_nonneg x (by decide : (2 : Int) ≠ 0)
  have br := Int.emod_nonneg r (by decide : (2 : Int) ≠ 0)
  have tx := Int.emod_lt_of_pos x (by decide : (0 : Int) < 2)
  have tr := Int.emod_lt_of_pos r (by decide : (0 : Int) < 2)
  omega

theorem quotient_split (x : Int) (bits : Nat) : x/2/(2^bits : Nat) = x/(2^(bits+1) : Nat) := by
  let p : Int := (2^bits : Nat)
  have positive : 0 < p := by
    change (0 : Int) < ((2^bits : Nat) : Int)
    exact_mod_cast Nat.two_pow_pos bits
  have modulus : ((2^(bits+1) : Nat) : Int) = 2*p := by
    rw [Nat.pow_succ,Int.natCast_mul,Int.mul_comm]
    rfl
  rw [modulus,eq_comm]
  change x/(2*p) = x/2/p
  apply (Int.ediv_eq_iff_of_pos (by omega)).mpr
  have form : x = (x/2/p)*(2*p)+(x%2+2*(x/2%p)) := by
    calc
      x = x%2+2*(x/2) := (Int.emod_add_ediv x 2).symm
      _ = x%2+2*(x/2%p+p*(x/2/p)) :=
        congrArg (fun q => x%2+2*q) (Int.emod_add_ediv (x/2) p).symm
      _ = _ := by rw [Int.mul_add]; ac_rfl
  have bx := Int.emod_nonneg x (by decide : (2 : Int) ≠ 0)
  have tx := Int.emod_lt_of_pos x (by decide : (0 : Int) < 2)
  have bp := Int.emod_nonneg (x/2) (Int.ne_of_gt positive)
  have tp := Int.emod_lt_of_pos (x/2) positive
  omega

private theorem child_count (xs : List Int) (bits : Nat) (r : Int) :
    (childKeys xs (lowBit r)).countP (fun e => decide (e%(2^bits : Nat) = r/2%(2^bits : Nat))) =
      xs.countP (fun e => decide (e%(2^(bits+1) : Nat) = r%(2^(bits+1) : Nat))) := by
  rw [childKeys,List.countP_map,List.countP_filter]
  apply List.countP_congr
  intro e _
  simp only [Function.comp_apply,follows,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact and_comm.trans (residue_split e r bits).symm

/-- Successive prefix projections preserve the exact residue count in
the original window, including signed keys and repeated occurrences. -/
theorem Trie.query_exact {trie : Trie} (valid : trie.Valid depth xs) (bits lo hi : Nat) (r : Int)
    (covered : bits ≤ depth) (ordered : lo ≤ hi) (fits : hi ≤ xs.length) :
    (trie.query bits lo hi r).1 =
      (window xs lo hi).countP (fun e => decide (e%(2^bits : Nat) = r%(2^bits : Nat))) := by
  induction valid generalizing bits lo hi r with
  | empty => simp [query,window]
  | limit =>
    have zero : bits = 0 := by omega
    subst bits
    simp [query,window_length _ _ _ fits]
  | @split xs ranks depth lhs rhs _ packed left right ihL ihR =>
    cases bits with
    | zero => simp [query,window_length _ _ _ fits]
    | succ bits =>
      have deeper : bits ≤ depth := by omega
      rw [query]
      have readChild (bit : Bool) (trie : Trie)
          (same : lowBit r = bit)
          (ih : ∀ b l h v, b ≤ depth → l ≤ h → h ≤ (childKeys xs bit).length →
            (trie.query b l h v).1 = (window (childKeys xs bit) l h).countP
              (fun e => decide (e%(2^b : Nat) = v%(2^b : Nat)))) :
          (trie.query bits (project ranks bit lo) (project ranks bit hi) (r/2)).1 =
            (window xs lo hi).countP (fun e => decide (e%(2^(bits+1) : Nat) = r%(2^(bits+1) : Nat))) := by
        obtain ⟨orderChild,fitsChild,windowChild⟩ := project_window packed bit lo hi ordered fits
        rw [ih _ _ _ _ deeper orderChild fitsChild,windowChild,← same,child_count]
      cases chosen : lowBit r
      · simpa only [chosen,Bool.false_eq_true,if_false] using readChild false lhs chosen ihL
      · simpa only [chosen,if_true] using readChild true rhs chosen ihR

end CVLab.ResidueRangeCounts

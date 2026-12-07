import Std

namespace CVLab.PersistentEndpointParity.Compressed

/-- Each internal node branches at one address bit. Addresses stored
below it share the prefix above that bit. Unary paths have no nodes. -/
inductive Trie where
  | leaf (key : Nat)
  | fork (bit label : Nat) (left right : Trie) (odd : Bool)

def Trie.width : Trie → Nat
  | .leaf _ => 0
  | .fork bit _ _ _ _ => bit+1

def Trie.stem : Trie → Nat
  | .leaf key => key
  | .fork _ label _ _ _ => label

def Trie.total : Trie → Bool
  | .leaf _ => true
  | .fork _ _ _ _ odd => odd

def Trie.anchor (trie : Trie) : Nat := trie.stem <<< trie.width

def Trie.covers (trie : Trie) (i : Nat) : Prop := i >>> trie.width = trie.stem

instance (trie : Trie) (i : Nat) : Decidable (trie.covers i) := inferInstanceAs (Decidable (_ = _))

theorem Trie.covers_anchor (trie : Trie) : trie.covers trie.anchor := by
  exact Nat.shiftLeft_shiftRight _ _

/-- A child lies wholly within the specified dyadic prefix. -/
def Trie.Within (trie : Trie) (width label : Nat) : Prop :=
  trie.width ≤ width ∧ trie.anchor >>> width = label

private theorem shift_extend {x y low high : Nat} (ordered : low ≤ high)
    (same : x >>> low = y >>> low) : x >>> high = y >>> high := by
  have address : high = low+(high-low) := by omega
  rw [address,Nat.shiftRight_add,Nat.shiftRight_add,same]

theorem Trie.Within.covers {trie : Trie} {width label i : Nat}
    (within : trie.Within width label) (inside : trie.covers i) : i >>> width = label := by
  exact (shift_extend within.1 (inside.trans trie.covers_anchor.symm)).trans within.2

private theorem Trie.within_of_cover (trie : Trie) (width label i : Nat) (height : trie.width ≤ width)
    (inside : trie.covers i) (larger : i >>> width = label) : trie.Within width label := by
  exact ⟨height,(shift_extend height (trie.covers_anchor.trans inside.symm)).trans larger⟩

private theorem Trie.Within.parent {trie : Trie} {bit label : Nat} (side : Nat) (digit : side < 2)
    (inside : trie.Within bit (2*label+side)) : trie.Within (bit+1) label := by
  refine ⟨by have := inside.1; omega,?_⟩
  rw [Nat.shiftRight_succ,inside.2]
  omega

inductive Trie.Valid : Trie → Prop where
  | leaf (key : Nat) : Valid (.leaf key)
  | fork (a : left.Valid) (b : right.Valid) (lo : left.Within bit (2*label))
      (hi : right.Within bit (2*label+1)) : Valid (.fork bit label left right (Bool.xor left.total right.total))

private def Trie.branch (bit label : Nat) (left right : Trie) : Trie :=
  .fork bit label left right (Bool.xor left.total right.total)

private def xor_zero_iff (x y : Nat) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro together
    have opposite := congrArg (· ^^^ y) together
    change (x ^^^ y) ^^^ y = 0 ^^^ y at opposite
    rwa [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.xor_comm 0,Nat.xor_zero] at opposite
  · rintro rfl
    exact Nat.xor_self _

private def divergence (x y : Nat) : Nat := (x ^^^ y).log2

private theorem divergence_lt {x y h : Nat} (different : x ≠ y) :
    divergence x y < h ↔ x >>> h = y >>> h := by
  have nonzero : x ^^^ y ≠ 0 := fun gone => different ((xor_zero_iff _ _).mp gone)
  change (x ^^^ y).log2 < h ↔ x >>> h = y >>> h
  rw [Nat.log2_lt nonzero,← xor_zero_iff (x >>> h),← Nat.shiftRight_xor_distrib,Nat.shiftRight_eq_div_pow]
  constructor
  · exact Nat.div_eq_of_lt
  · intro clear
    apply Nat.lt_of_not_ge
    intro large
    have := Nat.div_pos large (Nat.two_pow_pos h)
    omega

private def goesRight (i bit : Nat) : Bool := (i >>> bit)%2 == 1

private theorem cover_side {i bit label : Nat} (inside : i >>> (bit+1) = label) :
    i >>> bit = if goesRight i bit then 2*label+1 else 2*label := by
  rw [Nat.shiftRight_succ] at inside
  by_cases side : (i >>> bit)%2 = 1 <;> simp [goesRight,side] <;> omega

private theorem opposite_sides {i x : Nat} (different : i ≠ x) :
    let bit := divergence i x
    let label := i >>> (bit+1)
    (i >>> bit = if goesRight i bit then 2*label+1 else 2*label) ∧
    (x >>> bit = if goesRight i bit then 2*label else 2*label+1) := by
  dsimp only
  have right := cover_side (i := i) (bit := divergence i x) (label := i >>> (divergence i x+1)) rfl
  have together := (divergence_lt different).mp (Nat.lt_succ_self (divergence i x))
  have apart : i >>> divergence i x ≠ x >>> divergence i x := fun same =>
    (Nat.lt_irrefl _) ((divergence_lt different).mpr same)
  rw [Nat.shiftRight_succ,Nat.shiftRight_succ] at together
  refine ⟨right,?_⟩
  by_cases side : goesRight i (divergence i x) = true <;> simp only [side,Bool.false_eq_true,if_true,if_false] at right ⊢ <;>
    rw [Nat.shiftRight_succ] <;> omega

private def graft (trie : Trie) (i : Nat) : Trie :=
  let bit := divergence i trie.anchor
  let label := i >>> (bit+1)
  if goesRight i bit then Trie.branch bit label trie (.leaf i) else Trie.branch bit label (.leaf i) trie

private theorem graft_valid (trie : Trie) (i : Nat) (valid : trie.Valid) (outside : ¬ trie.covers i) :
    (graft trie i).Valid := by
  have apart : i ≠ trie.anchor := fun same => outside (same ▸ trie.covers_anchor)
  let bit := divergence i trie.anchor
  have stays : trie.width ≤ bit := by
    apply Nat.le_of_not_gt
    intro earlier
    exact outside (((divergence_lt apart).mp earlier).trans trie.covers_anchor)
  obtain ⟨newSide,rootSide⟩ := opposite_sides apart
  unfold graft
  dsimp only
  split
  · rename_i goes
    rw [if_pos goes] at newSide rootSide
    exact .fork valid (.leaf i) ⟨stays,rootSide⟩ ⟨Nat.zero_le _,by simpa [Trie.anchor,Trie.stem,Trie.width] using newSide⟩
  · rename_i goes
    rw [if_neg goes] at newSide rootSide
    exact .fork (.leaf i) valid ⟨Nat.zero_le _,by simpa [Trie.anchor,Trie.stem,Trie.width] using newSide⟩ ⟨stays,rootSide⟩

private theorem graft_cover (trie : Trie) (i : Nat) : (graft trie i).covers i := by
  unfold graft
  dsimp only
  split <;> rfl

private theorem graft_within (trie : Trie) (i outer label : Nat) (within : trie.Within outer label)
    (inside : i >>> outer = label) (outside : ¬ trie.covers i) : (graft trie i).Within outer label := by
  have different : i ≠ trie.anchor := fun same => outside (same ▸ trie.covers_anchor)
  apply (graft trie i).within_of_cover outer label i _ (graft_cover trie i) inside
  have smaller := (divergence_lt different).mpr (inside.trans within.2.symm)
  unfold graft
  dsimp only
  split <;> exact Nat.succ_le_of_lt smaller

private theorem Trie.Within.extend {trie parent : Trie} {width label : Nat}
    (inner : trie.Within parent.width parent.stem) (outer : parent.Within width label) : trie.Within width label :=
  ⟨Nat.le_trans inner.1 outer.1,
    (shift_extend outer.1 (inner.2.trans parent.covers_anchor.symm)).trans outer.2⟩

abbrev Slots := Option Trie

private def Slots.Each (property : Trie → Prop) : Slots → Prop
  | none => True
  | some trie => property trie

private theorem Slots.imp {state : Slots} {p q : Trie → Prop} (holds : state.Each p)
    (le : ∀ trie, p trie → q trie) : state.Each q := by
  cases state with
  | none => exact True.intro
  | some trie => exact le trie holds

private def Slots.join (bit label : Nat) : Slots → Slots → Slots
  | none,right => right
  | left,none => left
  | some left,some right => some (Trie.branch bit label left right)

private theorem Slots.join_valid (bit label : Nat) (left right : Slots) (a : left.Each Trie.Valid)
    (b : right.Each Trie.Valid) (lo : left.Each (·.Within bit (2*label)))
    (hi : right.Each (·.Within bit (2*label+1))) :
    (left.join bit label right).Each Trie.Valid ∧ (left.join bit label right).Each (·.Within (bit+1) label) := by
  cases left with
  | none =>
    have parent := Slots.imp (state := right) hi (fun _ within => within.parent 1 (by decide))
    cases right <;> exact ⟨b,parent⟩
  | some left =>
    cases right with
    | none => exact ⟨a,(Slots.imp (state := some left) lo (fun _ within => within.parent 0 (by decide)))⟩
    | some right => exact ⟨.fork a b lo hi,⟨Nat.le_refl _, (Trie.branch bit label left right).covers_anchor⟩⟩

/-- The counter records inspected existing nodes. Inserting outside a
prefix allocates a new fork and leaf in one step. -/
def Trie.toggle (trie : Trie) (i : Nat) : Slots × Nat :=
  if trie.covers i then
    match trie with
    | .leaf _ => (none,1)
    | .fork bit label left right _ =>
      if goesRight i bit then
        let next := right.toggle i
        (Slots.join bit label (some left) next.1,next.2+1)
      else
        let next := left.toggle i
        (Slots.join bit label next.1 (some right),next.2+1)
  else (some (graft trie i),1)
termination_by structural trie

private theorem Trie.toggle_valid (trie : Trie) (i : Nat) (valid : trie.Valid) :
    (trie.toggle i).1.Each Trie.Valid ∧
      ∀ width label, trie.Within width label → i >>> width = label →
        (trie.toggle i).1.Each (·.Within width label) := by
  induction valid with
  | leaf key =>
    by_cases inside : (Trie.leaf key).covers i
    · simp [toggle,inside,Slots.Each]
    · simp only [toggle,if_neg inside,Slots.Each]
      exact ⟨graft_valid _ _ (.leaf key) inside,fun _ _ within covers => graft_within _ _ _ _ within covers inside⟩
  | @fork bit label left right a b lo hi leftIH rightIH =>
    let trie := Trie.branch bit label left right
    change (trie.toggle i).1.Each Trie.Valid ∧
      ∀ width label, trie.Within width label → i >>> width = label → (trie.toggle i).1.Each (·.Within width label)
    have step : trie.toggle i =
        if trie.covers i then
          if goesRight i bit then (Slots.join bit label (some left) (right.toggle i).1,(right.toggle i).2+1)
          else (Slots.join bit label (left.toggle i).1 (some right),(left.toggle i).2+1)
        else (some (graft trie i),1) := by
      rw [toggle.eq_def]
      rfl
    by_cases inside : trie.covers i
    · have side := cover_side (i := i) (bit := bit) (label := label) inside
      rw [step,if_pos inside]
      by_cases goes : goesRight i bit = true
      · simp only [goes,if_true] at side ⊢
        obtain ⟨valid,inside⟩ := Slots.join_valid bit label (some left) (right.toggle i).1 a rightIH.1 lo
          (rightIH.2 bit (2*label+1) hi side)
        exact ⟨valid,fun _ _ outer _ => Slots.imp inside fun _ inner => inner.extend (parent := trie) outer⟩
      · simp only [goes,if_false] at side ⊢
        obtain ⟨valid,inside⟩ := Slots.join_valid bit label (left.toggle i).1 (some right) leftIH.1 b
          (leftIH.2 bit (2*label) lo side) hi
        exact ⟨valid,fun _ _ outer _ => Slots.imp inside fun _ inner => inner.extend (parent := trie) outer⟩
    · rw [step,if_neg inside]
      exact ⟨graft_valid _ _ (.fork a b lo hi) inside,fun _ _ within covers => graft_within _ _ _ _ within covers inside⟩

def Trie.fold : Trie → (Nat → Bool) → Bool
  | .leaf key,read => read key
  | .fork _ _ left right _,read => Bool.xor (left.fold read) (right.fold read)

def Slots.fold (trie : Slots) (read : Nat → Bool) : Bool :=
  match trie with
  | none => false
  | some root => root.fold read

private theorem Slots.fold_join (bit label : Nat) (left right : Slots) (read : Nat → Bool) :
    (left.join bit label right).fold read = Bool.xor (left.fold read) (right.fold read) := by
  cases left <;> cases right <;> simp [join,fold,Trie.branch,Trie.fold]

private theorem graft_fold (trie : Trie) (i : Nat) (read : Nat → Bool) :
    (graft trie i).fold read = Bool.xor (trie.fold read) (read i) := by
  unfold graft
  dsimp only
  split <;> simp [Trie.branch,Trie.fold,Bool.xor_comm]

theorem Trie.toggle_fold (trie : Trie) (i : Nat) (read : Nat → Bool) :
    (trie.toggle i).1.fold read = Bool.xor (trie.fold read) (read i) := by
  induction trie with
  | leaf key =>
    by_cases inside : (Trie.leaf key).covers i
    · have same : i = key := by simpa [covers,width,stem] using inside
      simp [toggle,inside,same,fold,Slots.fold,Bool.xor_self,covers,width,stem]
    · simp [toggle,inside,Slots.fold,graft_fold]
  | fork bit label left right odd leftIH rightIH =>
    rw [toggle]
    split
    · split
      · rw [Slots.fold_join,rightIH]
        simp only [Slots.fold,fold,Bool.xor_assoc]
      · rw [Slots.fold_join,leftIH]
        simp only [Slots.fold,fold]
        rw [Bool.xor_assoc,Bool.xor_comm (read i),← Bool.xor_assoc]
    · exact graft_fold _ _ _

private theorem Trie.fold_false (trie : Trie) : trie.fold (fun _ => false) = false := by
  induction trie with
  | leaf => rfl
  | fork _ _ _ _ _ left right => simp [fold,left,right]

private theorem Trie.Valid.fold_true {trie : Trie} (valid : trie.Valid) : trie.fold (fun _ => true) = trie.total := by
  induction valid with
  | leaf => rfl
  | fork _ _ _ _ left right => simp [fold,total,left,right]

private theorem Trie.Valid.fold_congr {trie : Trie} (valid : trie.Valid) (a b : Nat → Bool)
    (agree : ∀ i, trie.covers i → a i = b i) : trie.fold a = trie.fold b := by
  induction valid with
  | leaf key => exact agree key (by simp [covers,width,stem])
  | fork _ _ lo hi left right =>
    simp only [fold]
    rw [left (fun i within => agree i ((lo.parent 0 (by decide)).covers within)),
      right (fun i within => agree i ((hi.parent 1 (by decide)).covers within))]

private theorem shift_bounds {i bit label : Nat} (inside : i >>> bit = label) :
    label <<< bit ≤ i ∧ i < (label+1) <<< bit := by
  have bounds := (Nat.div_eq_iff (Nat.two_pow_pos bit)).mp (by
    simpa only [Nat.shiftRight_eq_div_pow] using inside)
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.add_mul,Nat.one_mul]
  have pos := Nat.two_pow_pos bit
  omega

/-- A strict coordinate prefix. The counter counts occupied nodes on
one compressed search path, reusing cached parity on the other side. -/
def Trie.beforeWithWork : Trie → Nat → Bool × Nat
  | .leaf key,stop => (decide (key < stop),1)
  | .fork bit label left right _,stop =>
    if stop ≤ (2*label+1) <<< bit then
      let part := left.beforeWithWork stop
      (part.1,part.2+1)
    else
      let part := right.beforeWithWork stop
      (Bool.xor left.total part.1,part.2+1)

theorem Trie.Valid.before_exact {trie : Trie} (valid : trie.Valid) (stop : Nat) :
    (trie.beforeWithWork stop).1 = trie.fold (fun i => decide (i < stop)) := by
  induction valid with
  | leaf => rfl
  | @fork bit label left right a b lo hi leftIH rightIH =>
    rw [beforeWithWork,fold]
    split
    · rename_i staysLeft
      have clear : right.fold (fun i => decide (i < stop)) = false := by
        rw [b.fold_congr _ (fun _ => false),fold_false]
        intro i hit
        have bound := (shift_bounds (hi.covers hit)).1
        exact decide_eq_false (by omega)
      rw [leftIH,clear,Bool.xor_false]
    · rename_i crosses
      have complete : left.fold (fun i => decide (i < stop)) = left.total := by
        rw [a.fold_congr _ (fun _ => true),a.fold_true]
        intro i hit
        have bound := (shift_bounds (lo.covers hit)).2
        exact decide_eq_true (by omega)
      dsimp only
      rw [rightIH,complete]

def Trie.height : Trie → Nat
  | .leaf _ => 1
  | .fork _ _ left right _ => max left.height right.height+1

theorem Trie.before_work_le (trie : Trie) (stop : Nat) : (trie.beforeWithWork stop).2 ≤ trie.height := by
  induction trie with
  | leaf => simp [height,beforeWithWork]
  | fork _ _ left right _ a b =>
    simp only [height,beforeWithWork]
    split
    · exact Nat.succ_le_succ (Nat.le_trans a (Nat.le_max_left _ _))
    · exact Nat.succ_le_succ (Nat.le_trans b (Nat.le_max_right _ _))

theorem Trie.toggle_work_le (trie : Trie) (i : Nat) : (trie.toggle i).2 ≤ trie.height := by
  induction trie with
  | leaf => rw [toggle.eq_def]; split <;> exact Nat.le_refl _
  | fork _ _ left right _ a b =>
    rw [toggle]
    split
    · split
      · exact Nat.succ_le_succ (Nat.le_trans b (Nat.le_max_right _ _))
      · exact Nat.succ_le_succ (Nat.le_trans a (Nat.le_max_left _ _))
    · simp [height]

theorem Trie.Valid.height_le {trie : Trie} (valid : trie.Valid) : trie.height ≤ trie.width+1 := by
  induction valid with
  | leaf => exact Nat.le_refl _
  | fork _ _ lo hi a b =>
    have left := lo.1
    have right := hi.1
    simp only [height,width]
    omega

def Trie.nodeCount : Trie → Nat
  | .leaf _ => 1
  | .fork _ _ left right _ => left.nodeCount+right.nodeCount+1

def Trie.leafCount : Trie → Nat
  | .leaf _ => 1
  | .fork _ _ left right _ => left.leafCount+right.leafCount

theorem Trie.nodeCount_exact (trie : Trie) : trie.nodeCount+1 = 2*trie.leafCount := by
  induction trie with
  | leaf => rfl
  | fork _ _ _ _ _ left right => simp only [nodeCount,leafCount]; omega

private theorem Trie.leafCount_pos (trie : Trie) : 0 < trie.leafCount := by
  induction trie with
  | leaf => exact Nat.zero_lt_succ 0
  | fork _ _ _ _ _ left right => simp only [leafCount]; omega

theorem Trie.height_le_leaves (trie : Trie) : trie.height ≤ trie.leafCount := by
  induction trie with
  | leaf => exact Nat.le_refl _
  | fork _ _ left right _ a b =>
    have pl := left.leafCount_pos
    have pr := right.leafCount_pos
    simp only [height,leafCount]
    omega

def Trie.keys : Trie → List Nat
  | .leaf key => [key]
  | .fork _ _ left right _ => left.keys++right.keys

theorem Trie.leafCount_keys (trie : Trie) : trie.keys.length = trie.leafCount := by
  induction trie with
  | leaf => rfl
  | fork _ _ _ _ _ a b => simp [keys,leafCount,a,b]

private theorem Trie.Valid.key_covered {trie : Trie} (valid : trie.Valid) (i : Nat) (listed : i ∈ trie.keys) : trie.covers i := by
  induction valid with
  | leaf key => simpa [keys,covers,width,stem] using listed
  | fork _ _ lo hi a b =>
    rcases List.mem_append.mp listed with left | right
    · exact (lo.parent 0 (by decide)).covers (a left)
    · exact (hi.parent 1 (by decide)).covers (b right)

/-- Occupied leaves have distinct, increasing keys. The leaf count
therefore charges actual endpoint coordinates. -/
theorem Trie.Valid.keys_ordered {trie : Trie} (valid : trie.Valid) : trie.keys.Pairwise (· < ·) := by
  induction valid with
  | leaf => simp [keys]
  | fork a b lo hi left right =>
    rw [keys,List.pairwise_append]
    refine ⟨left,right,fun i il j jr => ?_⟩
    have left := (shift_bounds (lo.covers (a.key_covered i il))).2
    have right := (shift_bounds (hi.covers (b.key_covered j jr))).1
    omega

/-- A closed compressed index, with its ordering and parity certificate
erased at runtime. -/
structure Index where
  slots : Slots
  valid : slots.Each Trie.Valid

def Index.empty : Index := ⟨none,True.intro⟩

def Index.toggle : Index → Nat → Index × Nat
  | ⟨none,_⟩,i => (⟨some (.leaf i),.leaf i⟩,1)
  | ⟨some trie,valid⟩,i =>
    let result := trie.toggle i
    (⟨result.1,(trie.toggle_valid i valid).1⟩,result.2)

def Index.fold (index : Index) (read : Nat → Bool) : Bool := index.slots.fold read

def Index.beforeWithWork (index : Index) (stop : Nat) : Bool × Nat :=
  match index.slots with
  | none => (false,0)
  | some trie => trie.beforeWithWork stop

def Index.total (index : Index) : Bool :=
  match index.slots with
  | none => false
  | some trie => trie.total

def Index.nodeCount (index : Index) : Nat := index.slots.elim 0 Trie.nodeCount

def Index.leafCount (index : Index) : Nat := index.slots.elim 0 Trie.leafCount

def Index.height (index : Index) : Nat := index.slots.elim 0 Trie.height

def Index.Within (index : Index) (width label : Nat) : Prop := index.slots.Each (·.Within width label)

theorem Index.empty_within (width label : Nat) : empty.Within width label := True.intro

theorem Index.widen (index : Index) (old next : Nat) (inside : index.Within old 0) (enough : old ≤ next) :
    index.Within next 0 := by
  obtain ⟨data,valid⟩ := index
  cases data with
  | none => exact True.intro
  | some trie =>
    have known : trie.Within old 0 := inside
    have zero : trie.anchor >>> old = (0 : Nat) >>> old := by rw [known.2,Nat.zero_shiftRight]
    exact ⟨Nat.le_trans known.1 enough,(shift_extend enough zero).trans (Nat.zero_shiftRight _)⟩

theorem Index.toggle_within (index : Index) (i width label : Nat) (inside : index.Within width label)
    (address : i >>> width = label) : (index.toggle i).1.Within width label := by
  obtain ⟨data,valid⟩ := index
  cases data with
  | none =>
    refine ⟨Nat.zero_le _,?_⟩
    simpa [Trie.anchor,Trie.stem,Trie.width] using address
  | some trie => exact (trie.toggle_valid i valid).2 width label inside address

theorem Index.height_le_width (index : Index) (width label : Nat) (inside : index.Within width label) :
    index.height ≤ width+1 := by
  obtain ⟨data,valid⟩ := index
  cases data with
  | none => exact Nat.zero_le _
  | some trie =>
    have within : trie.Within width label := inside
    exact Nat.le_trans (Trie.Valid.height_le valid) (Nat.succ_le_succ within.1)

theorem Index.height_le_leaves (index : Index) : index.height ≤ index.leafCount := by
  obtain ⟨data,valid⟩ := index
  cases data with
  | none => exact Nat.le_refl _
  | some trie => exact trie.height_le_leaves

theorem Index.toggle_fold (index : Index) (i : Nat) (read : Nat → Bool) :
    (index.toggle i).1.fold read = Bool.xor (index.fold read) (read i) := by
  obtain ⟨data,valid⟩ := index
  cases data with
  | none => simp [toggle,fold,Slots.fold,Trie.fold]
  | some trie => exact trie.toggle_fold i read

theorem Index.before_exact (index : Index) (stop : Nat) :
    (index.beforeWithWork stop).1 = index.fold (fun i => decide (i < stop)) := by
  obtain ⟨data,valid⟩ := index
  cases data with
  | none => rfl
  | some trie => exact Trie.Valid.before_exact valid stop

theorem Index.total_exact (index : Index) : index.total = index.fold (fun _ => true) := by
  obtain ⟨data,valid⟩ := index
  cases data with
  | none => rfl
  | some trie => exact (Trie.Valid.fold_true valid).symm

theorem Index.toggle_before (index : Index) (i stop : Nat) :
    ((index.toggle i).1.beforeWithWork stop).1 =
      Bool.xor (index.beforeWithWork stop).1 (decide (i < stop)) := by
  rw [before_exact,before_exact,toggle_fold]

theorem Index.toggle_total (index : Index) (i : Nat) : (index.toggle i).1.total = !index.total := by
  rw [total_exact,total_exact,toggle_fold,Bool.xor_true]

theorem Index.before_work_le (index : Index) (stop : Nat) : (index.beforeWithWork stop).2 ≤ index.height := by
  obtain ⟨data,valid⟩ := index
  cases data with
  | none => exact Nat.le_refl _
  | some trie => exact trie.before_work_le stop

theorem Index.toggle_work_le (index : Index) (i : Nat) : (index.toggle i).2 ≤ max 1 index.height := by
  obtain ⟨data,valid⟩ := index
  cases data with
  | none => exact Nat.le_max_left _ _
  | some trie => exact Nat.le_trans (trie.toggle_work_le i) (Nat.le_max_right _ _)

theorem Index.nodeCount_exact (index : Index) : index.nodeCount = 2*index.leafCount-1 := by
  obtain ⟨data,valid⟩ := index
  cases data with
  | none => rfl
  | some trie => have bound := trie.nodeCount_exact; change trie.nodeCount = 2*trie.leafCount-1; omega

end CVLab.PersistentEndpointParity.Compressed

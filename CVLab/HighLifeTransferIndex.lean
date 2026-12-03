import CVLab.HighLifeWitnessTransfer

namespace CVLab.HighLifeRowBlocks.Clause

variable {width : Nat → Nat}

/-- An ordered, perfectly balanced tree of transfers between typed cuts. -/
inductive TransferIndex (width : Nat → Nat) : Nat → Nat → Nat → Type where
  | leaf (pos : Nat) (transfer : WitnessTransfer (width pos) (width (pos+1))) : TransferIndex width pos (pos+1) 0
  | node (middle : Nat) (left : TransferIndex width start middle depth) (right : TransferIndex width middle stop depth)
      (cached : WitnessTransfer (width start) (width stop)) : TransferIndex width start stop (depth+1)

def TransferIndex.total : TransferIndex width start stop depth → WitnessTransfer (width start) (width stop)
  | .leaf _ transfer => transfer
  | .node _ _ _ cached => cached

def TransferIndex.join (middle : Nat) (left : TransferIndex width start middle depth)
    (right : TransferIndex width middle stop depth) : TransferIndex width start stop (depth+1) :=
  .node middle left right (left.total.compose right.total)

def TransferIndex.Valid : TransferIndex width start stop depth → Prop
  | .leaf _ _ => True
  | .node _ left right cached => left.Valid ∧ right.Valid ∧ cached = left.total.compose right.total

theorem TransferIndex.join_valid (middle : Nat) {left : TransferIndex width start middle depth}
    {right : TransferIndex width middle stop depth} (l : left.Valid) (r : right.Valid) : (join middle left right).Valid :=
  ⟨l,r,rfl⟩

theorem TransferIndex.span (tree : TransferIndex width start stop depth) : stop = start+2^depth := by
  induction tree with
  | leaf => rfl
  | node _ _ _ _ l r => rw [r,l,Nat.pow_succ]; omega

theorem TransferIndex.ordered (tree : TransferIndex width start stop depth) : start ≤ stop := by
  rw [tree.span]
  exact Nat.le_add_right ..

def TransferIndex.build (edge : (j : Nat) → WitnessTransfer (width j) (width (j+1))) :
    (start depth : Nat) → (stop : Nat) × TransferIndex width start stop depth
  | start, 0 => ⟨start+1,.leaf start (edge start)⟩
  | start, depth+1 =>
    let ⟨middle,left⟩ := build edge start depth
    let ⟨stop,right⟩ := build edge middle depth
    ⟨stop,join middle left right⟩

theorem TransferIndex.build_valid (edge : (j : Nat) → WitnessTransfer (width j) (width (j+1))) (start depth : Nat) :
    (build edge start depth).2.Valid := by
  induction depth generalizing start with
  | zero => trivial
  | succ depth ih => exact join_valid _ (ih start) (ih (build edge start depth).1)

def TransferIndex.edgeAt (j : Nat) : TransferIndex width start stop depth → WitnessTransfer (width j) (width (j+1)) →
    WitnessTransfer (width j) (width (j+1))
  | .leaf a transfer, fallback => if same : a = j then same ▸ transfer else fallback
  | .node middle left right _, fallback =>
    if j < middle then left.edgeAt j fallback else right.edgeAt j fallback

theorem TransferIndex.build_edge (edge : (j : Nat) → WitnessTransfer (width j) (width (j+1)))
    (start depth j : Nat) (low : start ≤ j) (high : j < (build edge start depth).1) (fallback : WitnessTransfer (width j) (width (j+1))) :
    (build edge start depth).2.edgeAt j fallback = edge j := by
  induction depth generalizing start with
  | zero =>
    change j < start+1 at high
    have same : start = j := by omega
    subst j
    simp [build,edgeAt]
  | succ depth ih =>
    let left := build edge start depth
    let right := build edge left.1 depth
    change j < right.1 at high
    change (if j < left.1 then left.2.edgeAt j fallback else right.2.edgeAt j fallback) = _
    by_cases prior : j < left.1
    · exact (if_pos prior).trans (ih start low prior)
    · exact (if_neg prior).trans (ih left.1 (Nat.le_of_not_gt prior) high)

/-- Rebuild exactly one root-to-leaf path, counting actual compositions. -/
def TransferIndex.replace (j : Nat) (next : WitnessTransfer (width j) (width (j+1))) :
    TransferIndex width start stop depth → TransferIndex width start stop depth × Nat
  | .leaf a previous => if same : j = a then (.leaf a (same ▸ next),0) else (.leaf a previous,0)
  | .node middle left right _ =>
    if j < middle then
      let (changed,rebuilds) := left.replace j next
      (join middle changed right,rebuilds+1)
    else
      let (changed,rebuilds) := right.replace j next
      (join middle left changed,rebuilds+1)

theorem TransferIndex.replace_valid (tree : TransferIndex width start stop depth) (valid : tree.Valid)
    (j : Nat) (next : WitnessTransfer (width j) (width (j+1))) : (tree.replace j next).1.Valid := by
  induction tree with
  | leaf a transfer => simp only [replace]; split <;> trivial
  | node middle left right _ l r =>
    simp only [replace]
    split
    · exact join_valid _ (l valid.1) valid.2.1
    · exact join_valid _ valid.1 (r valid.2.1)

theorem TransferIndex.replace_count (tree : TransferIndex width start stop depth)
    (j : Nat) (next : WitnessTransfer (width j) (width (j+1))) : (tree.replace j next).2 = depth := by
  induction tree with
  | leaf a transfer => simp only [replace]; split <;> rfl
  | node middle left right _ l r => simp [replace,l,r]; split <;> rfl

theorem TransferIndex.replace_edge (tree : TransferIndex width start stop depth) (j x : Nat)
    (next : WitnessTransfer (width j) (width (j+1))) (fallback : WitnessTransfer (width x) (width (x+1)))
    (lo : start ≤ x) (hi : x < stop) :
    (tree.replace j next).1.edgeAt x fallback = if eq : j = x then eq ▸ next else tree.edgeAt x fallback := by
  induction tree with
  | leaf a transfer =>
    have same : a = x := by omega
    subst x
    simp only [replace,edgeAt]
    split <;> simp_all [edgeAt]
  | node middle left right cached l r =>
    by_cases cut : x < middle <;> by_cases touched : j < middle
    · simpa [replace,join,edgeAt,cut,touched] using l lo cut
    · have different : j ≠ x := by omega
      simp [replace,join,edgeAt,cut,touched,different]
    · have different : j ≠ x := by omega
      simp [replace,join,edgeAt,cut,touched,different]
    · have after : middle ≤ x := by omega
      simpa [replace,join,edgeAt,cut,touched] using r after hi

/-- A prefix query returns an ordered product and the number of cached factors used.
    Each recursive call further restricts the terminal cut. -/
def TransferIndex.toCut (cut : Nat) : TransferIndex width start stop depth → start ≤ cut → cut ≤ stop →
    WitnessTransfer (width start) (width cut) × Nat
  | .leaf a transfer, lo, hi =>
    if beginning : a = cut then (beginning ▸ WitnessTransfer.identity (width a),0)
    else
      have ending : a+1 = cut := by omega
      (ending ▸ transfer,1)
  | .node (start := start) (stop := stop) middle left right cached, lo, hi =>
    if beginning : start = cut then (beginning ▸ WitnessTransfer.identity (width start),0)
    else if ending : stop = cut then (ending ▸ cached,1)
    else
      if before : cut ≤ middle then left.toCut cut lo before
      else
        let (tail,factors) := right.toCut cut (by omega) hi
        (left.total.compose tail,factors+1)

theorem TransferIndex.prefix_count (tree : TransferIndex width start stop depth) (cut : Nat)
    (lo : start ≤ cut) (hi : cut ≤ stop) : (tree.toCut cut lo hi).2 ≤ depth+1 := by
  induction tree with
  | leaf a transfer =>
    by_cases eq : a = cut
    · simp [toCut,eq]
    · have atEnd : a+1 = cut := by omega
      simp [toCut,eq,atEnd]
  | node middle left right cached l r =>
    unfold toCut
    split
    · exact Nat.zero_le _
    split
    · exact Nat.le_add_left _ _
    split
    · exact Nat.le_trans (l _ _) (Nat.le_succ _)
    · exact Nat.succ_le_succ (r _ _)

/-- The unindexed meaning traverses the selected local steps, in order. -/
def TransferIndex.replay : TransferIndex width start stop depth → (cut : Nat) → start ≤ cut → cut ≤ stop →
    (Fin (width start) → Bool) → Fin (width cut) → Bool
  | .leaf a transfer, cut, lo, hi, v =>
    if beginning : a = cut then beginning ▸ v else
      have ending : a+1 = cut := by omega
      ending ▸ transfer.run v
  | .node middle left right _, cut, lo, hi, v =>
    if before : cut ≤ middle then left.replay cut lo before v
    else right.replay cut (by omega) hi (left.replay middle left.ordered (Nat.le_refl _) v)

theorem TransferIndex.replay_start (tree : TransferIndex width start stop depth) (v : Fin (width start) → Bool) :
    tree.replay start (Nat.le_refl _) tree.ordered v = v := by
  induction tree with
  | leaf => simp [replay]
  | @node a d b middle left right _ ih _ =>
    simp [replay,left.ordered,ih]

theorem TransferIndex.replay_total (tree : TransferIndex width start stop depth) (valid : tree.Valid)
    (v : Fin (width start) → Bool) :
    tree.replay stop tree.ordered (Nat.le_refl _) v = tree.total.run v := by
  induction tree with
  | leaf a transfer => simp [replay,total,show ¬a = a+1 by omega]
  | @node a d b middle left right cached l r =>
    have past : ¬b ≤ middle := by have := right.span; have positive := Nat.two_pow_pos d; omega
    rw [replay,dif_neg past,l valid.1,r valid.2.1,total,valid.2.2,WitnessTransfer.run_compose]

theorem TransferIndex.prefix_exact (tree : TransferIndex width start stop depth) (valid : tree.Valid)
    (cut : Nat) (lo : start ≤ cut) (hi : cut ≤ stop) (v : Fin (width start) → Bool) :
    (tree.toCut cut lo hi).1.run v = tree.replay cut lo hi v := by
  induction tree with
  | leaf a transfer =>
    by_cases eq : a = cut
    · subst cut; simp [toCut,replay,WitnessTransfer.run_identity]
    · have atEnd : a+1 = cut := by omega
      subst cut
      simp [toCut,replay,total,eq]
  | @node a d b middle left right cached l r =>
    by_cases eq : a = cut
    · subst cut
      simp only [toCut,dif_pos (True.intro),WitnessTransfer.run_identity]
      exact (replay_start _ _).symm
    · by_cases last : b = cut
      · subst cut
        simp only [toCut,dif_neg eq,dif_pos rfl]
        exact (replay_total _ valid v).symm
      · by_cases prior : cut ≤ middle
        · simpa only [toCut,replay,dif_neg eq,dif_neg last,dif_pos prior] using l valid.1 lo prior v
        · have order : middle ≤ cut := by omega
          simpa only [toCut,replay,dif_neg eq,dif_neg last,dif_neg prior,WitnessTransfer.run_compose,left.replay_total valid.1] using
            r valid.2.1 order hi (left.total.run v)

/-- Materialize each intermediate value once when evaluating a prefix.
    This route avoids forming a new matrix for a single boundary request. -/
def TransferIndex.readCutCounted (cut : Nat) : TransferIndex width start stop depth → start ≤ cut → cut ≤ stop →
    (Fin (width start) → Bool) → Vector Bool (width cut) × Nat
  | .leaf a transfer, lo, hi, v =>
    if beginning : a = cut then (beginning ▸ Vector.ofFn v,0) else
      have last : a+1 = cut := by omega
      (last ▸ Vector.ofFn (transfer.run v),1)
  | .node (start := start) (stop := stop) middle left right cached, lo, hi, v =>
    if beginning : start = cut then (beginning ▸ Vector.ofFn v,0)
    else if last : stop = cut then (last ▸ Vector.ofFn (cached.run v),1)
    else if before : cut ≤ middle then left.readCutCounted cut lo before v
    else
      let incoming := Vector.ofFn (left.total.run v)
      let out := right.readCutCounted cut (by omega) hi incoming.get
      (out.1,out.2+1)

def TransferIndex.readCut (cut : Nat) (tree : TransferIndex width start stop depth) (lo : start ≤ cut) (hi : cut ≤ stop)
    (v : Fin (width start) → Bool) : Vector Bool (width cut) := (tree.readCutCounted cut lo hi v).1

theorem TransferIndex.readCut_exact (tree : TransferIndex width start stop depth) (cut : Nat)
    (lo : start ≤ cut) (hi : cut ≤ stop) (v : Fin (width start) → Bool) :
    (tree.readCut cut lo hi v).get = (tree.toCut cut lo hi).1.run v := by
  simp only [readCut]
  have get {k : Nat} (f : Fin k → Bool) : (Vector.ofFn f).get = f := funext (fun i => Vector.getElem_ofFn i.isLt)
  induction tree with
  | leaf a transfer =>
    by_cases eq : a = cut
    · subst cut; simp [readCutCounted,toCut,get,WitnessTransfer.run_identity]
    · have atEnd : a+1 = cut := by omega
      subst cut
      simp [readCutCounted,toCut,eq,get]
  | @node a d b middle left right cached l r =>
    by_cases eq : a = cut
    · subst cut; simp only [readCutCounted,toCut,dif_pos True.intro,get,WitnessTransfer.run_identity]
    · by_cases last : b = cut
      · subst cut; simp only [readCutCounted,toCut,dif_neg eq,dif_pos True.intro,get]
      · by_cases prior : cut ≤ middle
        · simpa only [readCutCounted,toCut,dif_neg eq,dif_neg last,dif_pos prior] using l lo prior v
        · simpa only [readCutCounted,toCut,dif_neg eq,dif_neg last,dif_neg prior,get,WitnessTransfer.run_compose] using
            r (by omega) hi (left.total.run v)

theorem TransferIndex.readCut_count (tree : TransferIndex width start stop depth) (cut : Nat)
    (lo : start ≤ cut) (hi : cut ≤ stop) (v : Fin (width start) → Bool) :
    (tree.readCutCounted cut lo hi v).2 = (tree.toCut cut lo hi).2 := by
  induction tree with
  | leaf => simp only [readCutCounted,toCut]; split <;> rfl
  | node _ _ _ _ l r =>
    simp only [readCutCounted,toCut]
    split
    · rfl
    split
    · rfl
    split
    · exact l _ _ _
    · exact congrArg Nat.succ (r _ _ _)

/-- A serial run steps across individual cuts and carries the full typed interface. -/
inductive TransferRun (edge : (j : Nat) → WitnessTransfer (width j) (width (j+1))) (start : Nat)
    (input : Fin (width start) → Bool) : (stop : Nat) → (Fin (width stop) → Bool) → Prop where
  | here : TransferRun edge start input start input
  | step (past : TransferRun edge start input j v) : TransferRun edge start input (j+1) ((edge j).run v)

theorem TransferRun.append {edge : (j : Nat) → WitnessTransfer (width j) (width (j+1))}
    {input : Fin (width start) → Bool} {middleValue : Fin (width middle) → Bool} {output : Fin (width stop) → Bool}
    (first : TransferRun edge start input middle middleValue) (second : TransferRun edge middle middleValue stop output) :
    TransferRun edge start input stop output := by
  induction second with
  | here => exact first
  | step _ ih => exact .step ih

theorem TransferRun.unique {edge : (j : Nat) → WitnessTransfer (width j) (width (j+1))}
    {input : Fin (width start) → Bool} {one two : Fin (width stop) → Bool}
    (first : TransferRun edge start input stop one) (second : TransferRun edge start input stop two) : one = two := by
  have ordered {i : Nat} {value : Fin (width i) → Bool} (r : TransferRun edge start input i value) : start ≤ i := by
    induction r with
    | here => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_succ _)
  induction first with
  | here =>
    cases second with
    | here => rfl
    | step p => have := ordered p; omega
  | step p ih =>
    cases second with
    | here => have := ordered p; omega
    | step q => rw [ih q]

theorem TransferIndex.replay_order (tree : TransferIndex width start stop depth)
    (edge : (j : Nat) → WitnessTransfer (width j) (width (j+1)))
    (agrees : ∀ j, start ≤ j → j < stop → tree.edgeAt j (edge j) = edge j)
    (cut : Nat) (lo : start ≤ cut) (hi : cut ≤ stop) (v : Fin (width start) → Bool) :
    TransferRun edge start v cut (tree.replay cut lo hi v) := by
  induction tree generalizing cut with
  | leaf a transfer =>
    by_cases eq : a = cut
    · subst cut; simpa [replay] using (TransferRun.here (edge := edge) (start := a) (input := v))
    · have atEnd : a+1 = cut := by omega
      subst cut
      have matchEdge : transfer = edge a := by simpa [edgeAt] using agrees a (Nat.le_refl _) (Nat.lt_succ_self _)
      simpa [replay,eq,matchEdge] using (TransferRun.step (TransferRun.here (edge := edge) (start := a) (input := v)))
  | @node a d b middle left right cached l r =>
    have leftOK (j : Nat) (low : a ≤ j) (high : j < middle) : left.edgeAt j (edge j) = edge j := by
      simpa [edgeAt,high] using agrees j low (Nat.lt_of_lt_of_le high right.ordered)
    have rightOK (j : Nat) (low : middle ≤ j) (high : j < b) : right.edgeAt j (edge j) = edge j := by
      simpa [edgeAt,Nat.not_lt_of_ge low] using agrees j (Nat.le_trans left.ordered low) high
    by_cases prior : cut ≤ middle
    · simpa only [replay,dif_pos prior] using l leftOK cut lo prior v
    · have first := l leftOK middle left.ordered (Nat.le_refl _) v
      have second := r rightOK cut (Nat.le_of_not_ge prior) hi (left.replay middle left.ordered (Nat.le_refl _) v)
      simpa only [replay,dif_neg prior] using first.append second

end CVLab.HighLifeRowBlocks.Clause

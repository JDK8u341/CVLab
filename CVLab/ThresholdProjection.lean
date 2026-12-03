import CVLab.ThresholdSeamClosure

namespace CVLab.ThresholdSeamClosure.Projection

variable {m : Nat} {widths : Fin m → Nat}

structure Range where
  lo : Nat
  hi : Nat
  deriving Inhabited, Repr, BEq, DecidableEq

def Range.Has (r : Range) (x : Nat) : Prop := r.lo ≤ x ∧ x < r.hi

def Range.contains (r : Range) (x : Nat) : Bool := decide (r.lo ≤ x ∧ x < r.hi)

@[simp] theorem Range.contains_exact (r : Range) (x : Nat) : r.contains x = true ↔ r.Has x := by
  simp [Range.contains,Range.Has]

private def split (lo hi : Nat) : List Nat → List Range
  | [] => [⟨lo,hi⟩]
  | x :: rest => ⟨lo,x⟩ :: split x hi rest

private theorem split_length (lo hi : Nat) (cuts : List Nat) : (split lo hi cuts).length = cuts.length+1 := by
  induction cuts generalizing lo <;> simp_all [split]

private theorem split_local (cuts : List Nat) (lo hi : Nat) (sorted : cuts.Pairwise (· ≤ ·))
    (inside : ∀ x ∈ cuts, lo ≤ x ∧ x ≤ hi) (order : lo ≤ hi) (r : Range) (used : r ∈ split lo hi cuts) :
    lo ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ hi ∧ ∀ x ∈ cuts, x ≤ r.lo ∨ r.hi ≤ x := by
  induction cuts generalizing lo with
  | nil =>
    have eq : r = ⟨lo,hi⟩ := by simpa [split] using used
    subst r
    simp [order]
  | cons a rest ih =>
    obtain ⟨before,sorted⟩ := List.pairwise_cons.mp sorted
    have atHead := inside a (by simp)
    rcases List.mem_cons.mp used with rfl | later
    · refine ⟨Nat.le_refl _,atHead.1,atHead.2,fun x occurs => ?_⟩
      exact Or.inr (List.mem_cons.mp occurs |>.elim (fun eq => eq ▸ Nat.le_refl a) (before x))
    · obtain ⟨lower,valid,upper,gap⟩ := ih a sorted
        (fun x hx => ⟨before x hx,(inside x (List.mem_cons_of_mem _ hx)).2⟩) atHead.2 later
      refine ⟨Nat.le_trans atHead.1 lower,valid,upper,fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | tail
      · exact Or.inl lower
      · exact gap x tail

private theorem split_covers (cuts : List Nat) (lo hi x : Nat) (within : lo ≤ x ∧ x < hi) :
    ∃ r ∈ split lo hi cuts, r.Has x := by
  induction cuts generalizing lo with
  | nil => exact ⟨⟨lo,hi⟩,by simp [split],within⟩
  | cons a rest ih =>
    by_cases left : x < a
    · exact ⟨⟨lo,a⟩,by simp [split],⟨within.1,left⟩⟩
    · obtain ⟨r,member,fits⟩ := ih a ⟨Nat.le_of_not_gt left,within.2⟩
      exact ⟨r,List.mem_cons_of_mem _ member,fits⟩

private theorem split_ordered (cuts : List Nat) (lo hi : Nat) (sorted : cuts.Pairwise (· ≤ ·))
    (inside : ∀ x ∈ cuts, lo ≤ x ∧ x ≤ hi) (valid : lo ≤ hi) :
    (split lo hi cuts).Pairwise (fun a b => a.hi ≤ b.lo) := by
  induction cuts generalizing lo with
  | nil => simp [split]
  | cons a rest ih =>
    obtain ⟨ahead,next⟩ := List.pairwise_cons.mp sorted
    have cap := (inside a (by simp)).2
    have validTail (x : Nat) (hx : x ∈ rest) : a ≤ x ∧ x ≤ hi :=
      ⟨ahead x hx,(inside x (List.mem_cons_of_mem _ hx)).2⟩
    apply List.pairwise_cons.mpr
    exact ⟨fun r used => (split_local rest a hi next validTail cap r used).1,ih a next validTail cap⟩

private def fromSeam (lane : Fin m) (e : Seam widths) : List Nat :=
  (if e.src = lane then [e.trigger.val+1] else []) ++ (if e.dst = lane then [e.target.val+1] else [])

def cuts (seams : List (Seam widths)) (lane : Fin m) (lo hi : Nat) : List Nat :=
  ((seams.flatMap (fromSeam lane)).filter (fun x => decide (lo < x ∧ x < hi))).mergeSort

private theorem cut_sorted (seams : List (Seam widths)) (lane : Fin m) (lo hi : Nat) :
    (cuts seams lane lo hi).Pairwise (· ≤ ·) := by
  unfold cuts
  apply (List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b)) ?_ ?_ _).imp
  · intro a b h
    exact of_decide_eq_true h
  · simp only [decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  · intro a b
    simp only [decide_eq_true_eq,Bool.or_eq_true]
    exact Nat.le_total a b

private theorem cut_inside {seams : List (Seam widths)} {lane : Fin m} {lo hi x : Nat}
    (used : x ∈ cuts seams lane lo hi) : lo ≤ x ∧ x ≤ hi := by
  have interior := of_decide_eq_true (List.mem_filter.mp (List.mem_mergeSort.mp used)).2
  omega

private theorem cut_length (seams : List (Seam widths)) (lane : Fin m) (lo hi : Nat) :
    (cuts seams lane lo hi).length ≤ 2*seams.length := by
  have bound : (seams.flatMap (fromSeam lane)).length ≤ 2*seams.length := by
    induction seams with
    | nil => simp
    | cons e rest ih =>
      have single : (fromSeam lane e).length ≤ 2 := by
        unfold fromSeam
        split <;> split <;> simp
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  unfold cuts
  rw [(List.mergeSort_perm ..).length_eq]
  exact Nat.le_trans (List.length_filter_le ..) bound

private def replace (lane : Fin m) (next : Nat) (values : Fin m → Nat) : Fin m → Nat :=
  fun i => if i = lane then next else values i

def Witness (seams : List (Seam widths)) (lo hi : Fin m → Nat) (lane : Fin m) (x : Nat) : Prop :=
  ∃ values : Fin m → Nat,
    (∀ i, lo i ≤ values i ∧ values i ≤ hi i) ∧ (∀ e ∈ seams, e.fits values) ∧ values lane = x

def test (seams : List (Seam widths)) (lo hi : Fin m → Nat) (lane : Fin m) (x : Nat) : Bool :=
  feasible seams (replace lane (max (lo lane) x) lo) (replace lane (min (hi lane) x) hi)

theorem test_exact (seams : List (Seam widths)) (lo hi : Fin m → Nat) (lane : Fin m) (x : Nat) :
    test seams lo hi lane x = true ↔ Witness seams lo hi lane x := by
  rw [test,feasible_exact]
  constructor
  · rintro ⟨values,within,fits⟩
    have hit := within lane
    simp [replace,Nat.max_le,Nat.le_min] at hit
    refine ⟨values,fun i => ?_,fits,by omega⟩
    by_cases eq : i = lane
    · subst i
      exact ⟨hit.1.1,hit.2.1⟩
    · simpa [replace,eq] using within i
  · rintro ⟨values,within,fits,atLane⟩
    refine ⟨values,fun i => ?_,fits⟩
    by_cases eq : i = lane
    · subst i
      simpa [replace,Nat.max_le,Nat.le_min,atLane] using within lane
    · simpa [replace,eq] using within i

private theorem same_side (seams : List (Seam widths)) (lane : Fin m) (lo hi : Nat) (r : Range)
    (left : lo ≤ r.lo) (right : r.hi ≤ hi)
    (gap : ∀ k ∈ cuts seams lane lo hi, k ≤ r.lo ∨ r.hi ≤ k)
    (x y : Nat) (atX : r.Has x) (atY : r.Has y) (k : Nat) (used : k+1 ∈ seams.flatMap (fromSeam lane)) :
    x ≤ k ↔ y ≤ k := by
  have ⟨lx,hx⟩ := atX
  have ⟨ly,hy⟩ := atY
  by_cases interior : lo < k+1 ∧ k+1 < hi
  · have member : k+1 ∈ cuts seams lane lo hi := List.mem_mergeSort.mpr
      (List.mem_filter.mpr ⟨used,decide_eq_true interior⟩)
    rcases gap (k+1) member with h | h <;> omega
  · omega

/-- All pieces of the threshold axis after cutting at seam endpoints. -/
def segments (seams : List (Seam widths)) (lane : Fin m) (lo hi : Nat) : List Range :=
  split lo hi (cuts seams lane lo hi)

theorem segments_cover (seams : List (Seam widths)) (lane : Fin m) {lo hi x : Nat}
    (within : lo ≤ x ∧ x < hi) : ∃ r ∈ segments seams lane lo hi, r.Has x :=
  split_covers _ _ _ _ within

theorem segments_ordered (seams : List (Seam widths)) (lane : Fin m) {lo hi : Nat} (within : lo ≤ hi) :
    (segments seams lane lo hi).Pairwise (fun a b => a.hi ≤ b.lo) :=
  split_ordered _ _ _ (cut_sorted ..) (fun _ used => cut_inside used) within

theorem segments_range (seams : List (Seam widths)) (lane : Fin m) {lo hi : Nat} (within : lo ≤ hi)
    {r : Range} (member : r ∈ segments seams lane lo hi) : lo ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ hi :=
  let bounds := split_local _ _ _ (cut_sorted ..) (fun _ used => cut_inside used) within r member
  ⟨bounds.1,bounds.2.1,bounds.2.2.1⟩

theorem segments_same_side (seams : List (Seam widths)) (lane : Fin m) {lo hi : Nat} (within : lo ≤ hi)
    {r : Range} (member : r ∈ segments seams lane lo hi) {x y : Nat} (atX : r.Has x) (atY : r.Has y)
    {e : Seam widths} (used : e ∈ seams) :
    (e.src = lane → (x ≤ e.trigger.val ↔ y ≤ e.trigger.val)) ∧
    (e.dst = lane → (x ≤ e.target.val ↔ y ≤ e.target.val)) := by
  obtain ⟨lower,_,upper,gap⟩ := split_local _ _ _ (cut_sorted ..) (fun _ used => cut_inside used) within r member
  exact ⟨fun eq => same_side seams lane lo hi r lower upper gap x y atX atY _
    (List.mem_flatMap.mpr ⟨e,used,by simp [fromSeam,eq]⟩),fun eq =>
    same_side seams lane lo hi r lower upper gap x y atX atY _
      (List.mem_flatMap.mpr ⟨e,used,by simp [fromSeam,eq]⟩)⟩

private theorem split_ends (cuts : List Nat) (lo hi : Nat) {r : Range} (member : r ∈ split lo hi cuts) :
    (r.lo = lo ∨ r.lo ∈ cuts) ∧ (r.hi = hi ∨ r.hi ∈ cuts) := by
  induction cuts generalizing lo with
  | nil =>
    have equal : r = ⟨lo,hi⟩ := by simpa [split] using member
    subst r
    simp
  | cons current rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · simp
    · obtain ⟨left,right⟩ := ih current later
      exact ⟨.inr (List.mem_cons.mpr left),right.imp_right (List.mem_cons_of_mem _)⟩

theorem segments_ends (seams : List (Seam widths)) (lane : Fin m) {lo hi : Nat}
    {r : Range} (member : r ∈ segments seams lane lo hi) :
    (r.lo = lo ∨ r.lo ∈ cuts seams lane lo hi) ∧ (r.hi = hi ∨ r.hi ∈ cuts seams lane lo hi) :=
  split_ends _ _ _ member

theorem mem_cut_endpoint (seams : List (Seam widths)) (lane : Fin m) {lo hi x : Nat}
    (used : x ∈ cuts seams lane lo hi) :
    ∃ e ∈ seams, (e.src = lane ∧ x = e.trigger.val+1) ∨ (e.dst = lane ∧ x = e.target.val+1) := by
  obtain ⟨e,inSeams,hit⟩ := List.mem_flatMap.mp (List.mem_filter.mp (List.mem_mergeSort.mp used)).1
  refine ⟨e,inSeams,?_⟩
  by_cases src : e.src = lane <;> by_cases dst : e.dst = lane <;> simp [fromSeam,src,dst] at hit ⊢ <;> exact hit

theorem cuts_append (a b : List (Seam widths)) (lane : Fin m) (lo hi x : Nat) :
    x ∈ cuts (a++b) lane lo hi ↔ x ∈ cuts a lane lo hi ∨ x ∈ cuts b lane lo hi := by
  simp only [cuts,List.mem_mergeSort,List.flatMap_append,List.filter_append,List.mem_append]

private theorem segments_cuts (seams : List (Seam widths)) (lane : Fin m) {lo hi : Nat}
    (order : lo ≤ hi) {r : Range} (member : r ∈ segments seams lane lo hi) :
    ∀ x ∈ cuts seams lane lo hi, x ≤ r.lo ∨ r.hi ≤ x :=
  (split_local _ _ _ (cut_sorted ..) (fun _ h => cut_inside h) order _ member).2.2.2

/-- Adding cuts outside a nonempty segment leaves that segment intact. -/
theorem segments_append (a b : List (Seam widths)) (lane : Fin m) {lo hi : Nat} {r : Range}
    (order : lo ≤ hi) (member : r ∈ segments a lane lo hi) (nonempty : r.lo < r.hi)
    (apart : ∀ x ∈ cuts b lane lo hi, x ≤ r.lo ∨ r.hi ≤ x) :
    r ∈ segments (a++b) lane lo hi := by
  have rBounds := segments_range a lane order member
  obtain ⟨s,sListed,sContains⟩ := segments_cover (a++b) lane (lo := lo) (hi := hi) (x := r.lo)
    ⟨rBounds.1,Nat.lt_of_lt_of_le nonempty rBounds.2.2⟩
  have sBounds := segments_range (a++b) lane order sListed
  obtain ⟨sLo,sHi⟩ := sContains
  have sClear := segments_cuts (a++b) lane order sListed
  have rClear (x : Nat) (found : x ∈ cuts (a++b) lane lo hi) : x ≤ r.lo ∨ r.hi ≤ x :=
    ((cuts_append ..).mp found).elim (segments_cuts a lane order member x) (apart x)
  obtain ⟨rLeft,rRight⟩ := segments_ends a lane member
  obtain ⟨_,sRight⟩ := segments_ends (a++b) lane sListed
  have left : s.lo = r.lo := by
    rcases rLeft with edge | named
    · omega
    · have h := sClear r.lo ((cuts_append ..).mpr (.inl named))
      omega
  have right : s.hi = r.hi := by
    have le : s.hi ≤ r.hi := by
      rcases rRight with edge | named
      · omega
      · have h := sClear r.hi ((cuts_append ..).mpr (.inl named))
        omega
    rcases sRight with edge | named
    · omega
    · have h := rClear s.hi named
      omega
  have same : s = r := by cases s; cases r; simp_all
  simpa only [same] using sListed

private theorem move_witness (seams : List (Seam widths)) (lo hi : Fin m → Nat) (lane : Fin m) (r : Range)
    (inside : lo lane ≤ r.lo ∧ r.hi ≤ hi lane+1)
    (gap : ∀ k ∈ cuts seams lane (lo lane) (hi lane+1), k ≤ r.lo ∨ r.hi ≤ k)
    (x y : Nat) (atX : r.Has x) (atY : r.Has y) :
    Witness seams lo hi lane x → Witness seams lo hi lane y := by
  rintro ⟨values,within,fits,val⟩
  let updated := replace lane y values
  have stable (i : Fin m) (k : Nat) (used : i = lane → k+1 ∈ seams.flatMap (fromSeam lane)) :
      updated i ≤ k ↔ values i ≤ k := by
    by_cases eq : i = lane
    · subst i
      simp only [updated,replace,if_pos rfl,val]
      exact (same_side seams lane _ _ r inside.1 inside.2 gap x y atX atY k (used rfl)).symm
    · simp [updated,replace,eq]
  refine ⟨updated,fun i => ?_,fun e member => ?_,by simp [updated,replace]⟩
  · by_cases eq : i = lane
    · subst i
      have ⟨ly,hy⟩ := atY
      change lo lane ≤ replace lane y values lane ∧ replace lane y values lane ≤ hi lane
      simp [replace]
      omega
    · simpa [updated,replace,eq] using within i
  · have src := stable e.src e.trigger.val (fun eq => List.mem_flatMap.mpr
      ⟨e,member,by simp [fromSeam,eq]⟩)
    have dst := stable e.dst e.target.val (fun eq => List.mem_flatMap.mpr
      ⟨e,member,by simp [fromSeam,eq]⟩)
    exact fun on => dst.mpr (fits e member (src.mp on))

/-- Complete support of one threshold, with a feasibility check per segment. -/
def compile (seams : List (Seam widths)) (lo hi : Fin m → Nat) (lane : Fin m) : List Range :=
  let start := lo lane
  let stop := hi lane+1
  if start ≤ stop then
    (segments seams lane start stop).filter
      (fun r => decide (r.lo < r.hi) && test seams lo hi lane r.lo)
  else []

theorem mem_compile_segment (seams : List (Seam widths)) (lo hi : Fin m → Nat) (lane : Fin m)
    {r : Range} (member : r ∈ compile seams lo hi lane) : r ∈ segments seams lane (lo lane) (hi lane+1) := by
  unfold compile at member
  dsimp only at member
  split at member
  · exact (List.mem_filter.mp member).1
  · simp at member

theorem compile_exact (seams : List (Seam widths)) (lo hi : Fin m → Nat) (lane : Fin m) (x : Nat) :
    (∃ r ∈ compile seams lo hi lane, r.Has x) ↔ Witness seams lo hi lane x := by
  let a := lo lane
  let b := hi lane+1
  let interior := cuts seams lane a b
  have bounds (r : Range) (sorted : a ≤ b) (mem : r ∈ split a b interior) :=
    split_local interior a b (cut_sorted ..) (fun _ used => cut_inside used) sorted r mem
  by_cases order : a ≤ b
  · change (∃ r ∈ (if a ≤ b then (split a b interior).filter
      (fun r => decide (r.lo < r.hi) && test seams lo hi lane r.lo) else []), r.Has x) ↔ _
    simp only [if_pos order,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨r,⟨mem,live,allowed⟩,atX⟩
      obtain ⟨lower,_,upper,gap⟩ := bounds r order mem
      exact move_witness seams lo hi lane r ⟨lower,upper⟩ gap r.lo x
        ⟨Nat.le_refl _,live⟩ atX ((test_exact ..).mp allowed)
    · intro witness
      have original : a ≤ x ∧ x < b := by
        obtain ⟨values,within,_,atLane⟩ := witness
        have hit := within lane
        dsimp [a,b]
        omega
      obtain ⟨r,mem,atX⟩ := split_covers interior a b x original
      obtain ⟨lower,_,upper,gap⟩ := bounds r order mem
      have live := Nat.lt_of_le_of_lt atX.1 atX.2
      exact ⟨r,⟨mem,live,(test_exact ..).mpr (move_witness seams lo hi lane r ⟨lower,upper⟩ gap x r.lo
        atX ⟨Nat.le_refl _,live⟩ witness)⟩,atX⟩
  · have bad : ¬lo lane ≤ hi lane+1 := order
    simp [compile,bad]
    rintro ⟨values,within,_,_⟩
    have := within lane
    omega

theorem compile_ordered (seams : List (Seam widths)) (lo hi : Fin m → Nat) (lane : Fin m) :
    (compile seams lo hi lane).Pairwise (fun a b => a.hi ≤ b.lo) := by
  unfold compile
  dsimp only
  split
  · exact (split_ordered _ _ _ (cut_sorted ..) (fun _ used => cut_inside used) ‹_›).filter _
  · simp

theorem compile_range (seams : List (Seam widths)) (lo hi : Fin m → Nat) (lane : Fin m)
    (r : Range) (mem : r ∈ compile seams lo hi lane) :
    lo lane ≤ r.lo ∧ r.lo < r.hi ∧ r.hi ≤ hi lane+1 := by
  unfold compile at mem
  dsimp only at mem
  split at mem
  · obtain ⟨piece,live,_⟩ := (by simpa using mem : _ ∧ r.lo < r.hi ∧ _)
    obtain ⟨lower,_,upper,_⟩ := split_local (cuts seams lane _ _) _ _ (cut_sorted ..)
      (fun _ used => cut_inside used) ‹_› r piece
    exact ⟨lower,live,upper⟩
  · simp at mem

private theorem compile_length_cuts (seams : List (Seam widths)) (lo hi : Fin m → Nat) (lane : Fin m) :
    (compile seams lo hi lane).length ≤ (cuts seams lane (lo lane) (hi lane+1)).length+1 := by
  unfold compile
  dsimp only
  split
  · apply Nat.le_trans (List.length_filter_le ..)
    simp only [segments,split_length,Nat.le_refl]
  · simp

theorem compile_length (seams : List (Seam widths)) (lo hi : Fin m → Nat) (lane : Fin m) :
    (compile seams lo hi lane).length ≤ 2*seams.length+1 :=
  Nat.le_trans (compile_length_cuts seams lo hi lane) (Nat.add_le_add_right (cut_length ..) 1)

private theorem all_incidents (seams : List (Seam widths)) :
    ((List.finRange m).map (fun i => (seams.flatMap (fromSeam i)).length)).sum = 2*seams.length := by
  have sumAdd (ls : List (Fin m)) (f g : Fin m → Nat) :
      (ls.map (fun i => f i+g i)).sum = (ls.map f).sum+(ls.map g).sum := by
    induction ls with
    | nil => rfl
    | cons a ls ih => simp [ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have once (k : Fin m) (ls : List (Fin m)) (distinct : ls.Nodup) :
      (ls.map (fun i => if k = i then 1 else 0)).sum = if k ∈ ls then 1 else 0 := by
    induction ls with
    | nil => simp
    | cons i rest ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
      by_cases eq : k = i
      · subst i
        simp [fresh,ih tail]
      · simp [eq,ih tail]
  have two (e : Seam widths) :
      ((List.finRange m).map (fun i => (fromSeam i e).length)).sum = 2 := by
    have ends (i : Fin m) : (fromSeam i e).length =
        (if e.src = i then 1 else 0)+(if e.dst = i then 1 else 0) := by
      by_cases left : e.src = i <;> by_cases right : e.dst = i <;> simp [fromSeam,left,right]
    simp only [ends,sumAdd,once _ _ (finRange_distinct m),mem_finRange,if_true]
  induction seams with
  | nil =>
    simp
    induction List.finRange m <;> simp_all
  | cons e tail ih =>
    simp only [List.flatMap_cons,List.length_append,sumAdd,two,ih,List.length_cons]
    omega

/-- Summed over all lanes, each directed seam contributes at most two cuts. -/
theorem compile_total_length (seams : List (Seam widths)) (lo hi : Fin m → Nat) :
    ((List.finRange m).flatMap (compile seams lo hi)).length ≤ m+2*seams.length := by
  have bound (lane : Fin m) : (compile seams lo hi lane).length ≤
      1+(seams.flatMap (fromSeam lane)).length := by
    apply Nat.le_trans (compile_length_cuts seams lo hi lane)
    rw [Nat.add_comm 1,cuts,(List.mergeSort_perm ..).length_eq]
    exact Nat.add_le_add_right (List.length_filter_le ..) 1
  have parts (ls : List (Fin m)) : (ls.flatMap (compile seams lo hi)).length ≤
      ls.length+(ls.map (fun i => (seams.flatMap (fromSeam i)).length)).sum := by
    induction ls with
    | nil => simp
    | cons i tail ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.map_cons,List.sum_cons]
      have atHead := bound i
      omega
  simpa only [List.length_finRange,all_incidents] using parts (List.finRange m)

def Range.size (r : Range) : Nat := r.hi-r.lo

def count (ranges : List Range) : Nat := (ranges.map Range.size).sum

/-- Select a feasible threshold by its ordinal, skipping entire intervals. -/
def select : List Range → Nat → Option Nat
  | [], _ => none
  | r :: rest, i => if i < r.size then some (r.lo+i) else select rest (i-r.size)

theorem select_some (ranges : List Range) (i : Nat) : (select ranges i).isSome = true ↔ i < count ranges := by
  induction ranges generalizing i with
  | nil => simp [select,count]
  | cons r rest ih =>
    by_cases inHead : i < r.size
    · simp [select,count,inHead]
      omega
    · have equal : count (r :: rest) = r.size+count rest := rfl
      rw [select,if_neg inHead,ih,equal]
      omega

theorem select_member (ranges : List Range) (i x : Nat) (found : select ranges i = some x) :
    ∃ r ∈ ranges, r.Has x := by
  induction ranges generalizing i with
  | nil => simp [select] at found
  | cons r rest ih =>
    by_cases head : i < r.size
    · have eq : r.lo+i = x := by simpa [select,head] using found
      refine ⟨r,by simp,?_⟩
      unfold Range.Has Range.size at *
      omega
    · obtain ⟨r',mem,within⟩ := ih (i-r.size) (by simpa [select,head] using found)
      exact ⟨r',List.mem_cons_of_mem _ mem,within⟩

theorem member_select (ranges : List Range) (r : Range) (mem : r ∈ ranges) (x : Nat) (fits : r.Has x) :
    ∃ i, select ranges i = some x := by
  induction ranges with
  | nil => simp at mem
  | cons head rest ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · have ⟨a,b⟩ := fits
      have good : x-r.lo < r.size := by unfold Range.size; omega
      exact ⟨x-r.lo,by simp [select,good,Nat.add_sub_of_le a]⟩
    · obtain ⟨j,found⟩ := ih tail
      exact ⟨j+head.size,by simp [select,show ¬j+head.size < head.size by omega,found]⟩

theorem select_strict (ranges : List Range) (ordered : ranges.Pairwise (fun a b => a.hi ≤ b.lo))
    (i j x y : Nat) (first : select ranges i = some x) (second : select ranges j = some y) (lt : i < j) : x < y := by
  induction ranges generalizing i j with
  | nil => simp [select] at first
  | cons r rest ih =>
    obtain ⟨before,ordered⟩ := List.pairwise_cons.mp ordered
    by_cases jHead : j < r.size
    · have iHead : i < r.size := by omega
      have eqX : r.lo+i = x := by simpa [select,iHead] using first
      have eqY : r.lo+j = y := by simpa [select,jHead] using second
      omega
    · have next : select rest (j-r.size) = some y := by simpa [select,jHead] using second
      by_cases iHead : i < r.size
      · have eqX : r.lo+i = x := by simpa [select,iHead] using first
        obtain ⟨after,used,low,_⟩ := select_member _ _ _ next
        have gap := before after used
        unfold Range.size at iHead
        omega
      · have prev : select rest (i-r.size) = some x := by simpa [select,iHead] using first
        exact ih ordered _ _ prev next (by omega)

theorem select_support (seams : List (Seam widths)) (lo hi : Fin m → Nat) (lane : Fin m) (x : Nat) :
    (∃ i, select (compile seams lo hi lane) i = some x) ↔ Witness seams lo hi lane x := by
  rw [← compile_exact]
  exact ⟨fun ⟨i,found⟩ => select_member _ i _ found,fun ⟨r,used,atX⟩ => member_select _ r used x atX⟩

def rank : List Range → Nat → Option Nat
  | [], _ => none
  | r :: rest, x => if r.contains x then some (x-r.lo) else (rank rest x).map (r.size+·)

theorem rank_select (ranges : List Range) (ordered : ranges.Pairwise (fun a b => a.hi ≤ b.lo))
    (i x : Nat) (found : select ranges i = some x) : rank ranges x = some i := by
  induction ranges generalizing i with
  | nil => simp [select] at found
  | cons r rest ih =>
    obtain ⟨before,ordered⟩ := List.pairwise_cons.mp ordered
    by_cases head : i < r.size
    · have eq : r.lo+i = x := by simpa [select,head] using found
      have member : r.contains x = true := (Range.contains_exact _ _).mpr (by unfold Range.Has Range.size at *; omega)
      rw [rank,if_pos member,← eq]
      exact congrArg some (by omega)
    · have next : select rest (i-r.size) = some x := by simpa [select,head] using found
      obtain ⟨after,used,low,_⟩ := select_member _ _ _ next
      have outside : r.contains x = false := Bool.eq_false_iff.mpr (fun on => by
        have upper := ((Range.contains_exact _ _).mp on).2
        have gap := before after used
        omega)
      simp [rank,outside,ih ordered _ next,Nat.add_sub_of_le (Nat.le_of_not_gt head)]

/-- A fixed physical marker is an order comparison on the threshold. -/
def possible (ranges : List Range) (slot : Nat) (value : Bool) : Bool :=
  ranges.any fun r => if value then decide (r.lo ≤ slot) else decide (slot+1 < r.hi)

theorem possible_exact (ranges : List Range) (live : ∀ r ∈ ranges, r.lo < r.hi) (slot : Nat) (value : Bool) :
    possible ranges slot value = true ↔ ∃ x, (∃ r ∈ ranges, r.Has x) ∧ decide (x ≤ slot) = value := by
  rw [possible,List.any_eq_true]
  cases value
  · simp only [Bool.false_eq_true,if_false,decide_eq_true_eq,Bool.decide_eq_false]
    constructor
    · rintro ⟨r,mem,enough⟩
      refine ⟨max r.lo (slot+1),⟨r,mem,?_⟩,?_⟩
      · exact ⟨Nat.le_max_left ..,(Nat.max_lt).mpr ⟨live r mem,enough⟩⟩
      · have step := Nat.le_max_right r.lo (slot+1)
        exact decide_eq_false (by omega)
    · rintro ⟨x,⟨r,mem,_,upper⟩,value⟩
      have beyond : ¬ x ≤ slot := of_decide_eq_false value
      exact ⟨r,mem,by omega⟩
  · simp only [if_true,decide_eq_true_eq]
    constructor
    · rintro ⟨r,mem,cut⟩
      exact ⟨r.lo,⟨r,mem,Nat.le_refl _,live r mem⟩,cut⟩
    · rintro ⟨x,⟨r,mem,lower,_⟩,value⟩
      exact ⟨r,mem,Nat.le_trans lower value⟩

/-- Search ordinals through a supplied selection algorithm. -/
def recoverBy (total : Nat) (atOrdinal : Nat → Option Nat) (sample : Nat → Bool) : Option MonotoneSearch.Result :=
  if total = 0 then none else
    let search := HighLifeRowBlocks.Clause.Chain.locateBy (total-1) (fun i => sample ((atOrdinal i).getD 0))
    (atOrdinal search.index).map (fun value => ⟨value,search.comparisons⟩)

def recover (ranges : List Range) (sample : Nat → Bool) : Option MonotoneSearch.Result :=
  recoverBy (count ranges) (select ranges) sample

theorem recover_exact (ranges : List Range) (sample : Nat → Bool) (threshold : Nat)
    (ordered : ranges.Pairwise (fun a b => a.hi ≤ b.lo)) (feasible : ∃ i, select ranges i = some threshold)
    (oracle : ∀ i x, i+1 < count ranges → select ranges i = some x → sample x = decide (threshold ≤ x)) :
    ∃ result, recover ranges sample = some result ∧ result.index = threshold ∧
      result.comparisons ≤ HighLifeRowBlocks.Clause.Chain.budget (count ranges-1) := by
  open HighLifeRowBlocks.Clause in
  obtain ⟨i,found⟩ := feasible
  have inside : i < count ranges := (select_some ranges i).mp (by simp [found])
  let t : Fin ((count ranges-1)+1) := ⟨i,by omega⟩
  let query := fun j => sample ((select ranges j).getD 0)
  have answer (j : Fin (count ranges-1)) : query j.val = Chain.bits t j := by
    have defined := (select_some ranges j.val).mpr (by have := j.isLt; omega)
    obtain ⟨x,atX⟩ := Option.isSome_iff_exists.mp defined
    have le : threshold ≤ x ↔ i ≤ j.val := by
      constructor
      · intro allowed
        apply Nat.le_of_not_gt
        intro contrary
        exact (Nat.not_le_of_lt (select_strict _ ordered _ _ _ _ atX found contrary)) allowed
      · intro order
        rcases Nat.eq_or_lt_of_le order with eq | lt
        · exact Nat.le_of_eq (Option.some.inj (found.symm.trans (eq.symm ▸ atX)))
        · exact Nat.le_of_lt (select_strict _ ordered _ _ _ _ found atX lt)
    simp only [query,atX,Option.getD_some,Chain.bits]
    rw [oracle j.val x (by have := j.isLt; omega) atX]
    simp only [t,le]
  have position : (Chain.locateBy (count ranges-1) query).index = i := Chain.locateBy_exact t query answer
  have size : (count ranges-1)+1 ≤ 2^Chain.budget (count ranges-1) := (Chain.budget_exact _ _).mp (Nat.le_refl _)
  have work := Chain.locateBy_budget query _ size
  refine ⟨⟨threshold, (Chain.locateBy (count ranges-1) query).comparisons⟩,?_,rfl,work⟩
  have positive : count ranges ≠ 0 := by omega
  change (if count ranges = 0 then _ else (select ranges (Chain.locateBy _ query).index).map _) = _
  rw [if_neg positive,position,found]
  rfl

end CVLab.ThresholdSeamClosure.Projection

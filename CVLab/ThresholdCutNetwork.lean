import CVLab.ThresholdCutProjection
import CVLab.ThresholdPieceAntichain
import CVLab.FiniteCutDetour
import CVLab.FiniteCutExtend
import CVLab.FiniteCutCompact
import CVLab.FiniteCutProgram
import CVLab.CutOccurrenceIndex
import CVLab.ThresholdNameIndex

namespace CVLab.ThresholdCuts

open ThresholdSeamClosure
open ThresholdSeamClosure.EndpointSignatures (Legal)
open IndependentGliderQueries (Thresholds)
open FiniteCapacityFlow (WeightedArc Network SparseNetwork OccurrenceIndex ArcProgram)
open FiniteCapacityFlow.CutReuse (Session DecreaseEdit)

variable {m : Nat} {widths : Fin m → Nat}

/-- An interval and its nonnegative contribution to simultaneous occupancy. -/
structure Prize (widths : Fin m → Nat) where
  lane : Fin m
  lo : Nat
  hi : Nat
  cap : hi ≤ widths lane+1
  ordered : lo ≤ hi
  weight : Nat

def Prize.earned (a : Prize widths) (t : Thresholds widths) : Nat :=
  if a.lo ≤ (t a.lane).val ∧ (t a.lane).val < a.hi then a.weight else 0

def reward (prizes : List (Prize widths)) (t : Thresholds widths) : Nat := (prizes.map (·.earned t)).sum

def totalPrize (prizes : List (Prize widths)) : Nat := (prizes.map Prize.weight).sum

inductive Node (m : Nat) where
  | source
  | sink
  | cut (name : CutName m)
  deriving DecidableEq, Repr

abbrev Arrow (m : Nat) := Node m × Node m

private def anchors (widths : Fin m → Nat) : List (CutName m) :=
  (List.finRange m).flatMap (fun i => [(i,0),(i,widths i+1)])

private def seamNames (seams : List (Seam widths)) : List (CutName m) :=
  seams.flatMap (fun e => [(e.src,e.trigger.val+1),(e.dst,e.target.val+1)])

private def prizeNames (prizes : List (Prize widths)) : List (CutName m) :=
  prizes.flatMap (fun a => [(a.lane,a.lo),(a.lane,a.hi)])

private def names (seams : List (Seam widths)) (prizes : List (Prize widths)) : List (CutName m) :=
  anchors widths ++ seamNames seams ++ prizeNames prizes

private def cuts (names : List (CutName m)) (lane : Fin m) : List Nat :=
  ((names.filter (fun p => p.1 == lane)).map Prod.snd).mergeSort (fun a b => decide (a ≤ b))

private theorem cuts_mem (names : List (CutName m)) (lane : Fin m) (p : Nat) :
    p ∈ cuts names lane ↔ (lane,p) ∈ names := by
  simp only [cuts,List.mem_mergeSort,List.mem_map,List.mem_filter,beq_iff_eq,Prod.exists]
  constructor
  · rintro ⟨i,q,⟨used,rfl⟩,rfl⟩
    exact used
  · intro used
    exact ⟨lane,p,⟨used,rfl⟩,rfl⟩

private theorem cuts_order (names : List (CutName m)) (lane : Fin m) : (cuts names lane).Pairwise (· ≤ ·) := by
  unfold cuts
  simpa using List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (fun _ _ _ ab bc => decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc)))
    (fun a b => by
      rcases Nat.le_total a b with ab | ba
      · simp [ab]
      · simp [ba]) _

private theorem names_bound (seams : List (Seam widths)) (prizes : List (Prize widths))
    (p : CutName m) (used : p ∈ names seams prizes) : p.2 ≤ widths p.1+1 := by
  simp only [names,anchors,seamNames,prizeNames,List.mem_append,List.mem_flatMap,List.mem_cons,
    List.not_mem_nil,or_false] at used
  rcases used with (⟨i,_,rfl | rfl⟩ | ⟨e,_,rfl | rfl⟩) | ⟨a,_,rfl | rfl⟩
  · exact Nat.zero_le _
  · exact Nat.le_refl _
  · exact Nat.succ_le_succ (Nat.le_of_lt e.trigger.isLt)
  · exact Nat.succ_le_succ (Nat.le_of_lt e.target.isLt)
  · exact Nat.le_trans a.ordered a.cap
  · exact a.cap

private theorem zero_mem (seams : List (Seam widths)) (prizes : List (Prize widths)) (i : Fin m) :
    (i,0) ∈ names seams prizes := by
  simp only [names,List.mem_append]
  exact .inl (.inl (List.mem_flatMap.mpr ⟨i,mem_finRange i,by simp⟩))

private theorem top_mem (seams : List (Seam widths)) (prizes : List (Prize widths)) (i : Fin m) :
    (i,widths i+1) ∈ names seams prizes := by
  simp only [names,List.mem_append]
  exact .inl (.inl (List.mem_flatMap.mpr ⟨i,mem_finRange i,by simp⟩))

private theorem trigger_mem (seams : List (Seam widths)) (prizes : List (Prize widths)) (e : Seam widths)
    (used : e ∈ seams) : (e.src,e.trigger.val+1) ∈ names seams prizes :=
  List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨e,used,by simp⟩))))

private theorem target_mem (seams : List (Seam widths)) (prizes : List (Prize widths)) (e : Seam widths)
    (used : e ∈ seams) : (e.dst,e.target.val+1) ∈ names seams prizes :=
  List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨e,used,by simp⟩))))

private theorem lower_mem (seams : List (Seam widths)) (prizes : List (Prize widths)) (a : Prize widths)
    (used : a ∈ prizes) : (a.lane,a.lo) ∈ names seams prizes :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨a,used,by simp⟩))

private theorem upper_mem (seams : List (Seam widths)) (prizes : List (Prize widths)) (a : Prize widths)
    (used : a ∈ prizes) : (a.lane,a.hi) ∈ names seams prizes :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨a,used,by simp⟩))

private def nextArrows (lane : Fin m) : List Nat → List (Arrow m)
  | a::b::rest => (.cut (lane,a),.cut (lane,b)) :: nextArrows lane (b::rest)
  | _ => []

private def Arrow.respects (side : Node m → Bool) (a : Arrow m) : Prop :=
  side a.1 = true → side a.2 = true

private theorem next_exact (lane : Fin m) (positions : List Nat)
    (sorted : positions.Pairwise (· ≤ ·)) (side : Node m → Bool) :
    (∀ a ∈ nextArrows lane positions, Arrow.respects side a) ↔
      Adjacent (fun p => side (.cut (lane,p))) positions := by
  induction positions with
  | nil => simp [nextArrows,Adjacent]
  | cons a tail ih =>
    cases tail with
    | nil => simp [nextArrows,Adjacent]
    | cons b rest =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
      simp only [nextArrows,List.forall_mem_cons,Adjacent,head b List.mem_cons_self,true_and]
      exact and_congr_right (fun _ => ih tail)

private def fixedArrows (widths : Fin m → Nat) : List (Arrow m) :=
  (List.finRange m).flatMap (fun i => [(.source,.cut (i,widths i+1)),(.cut (i,0),.sink)])

private def seamArrows (seams : List (Seam widths)) : List (Arrow m) :=
  seams.map (fun e => (.cut (e.src,e.trigger.val+1),.cut (e.dst,e.target.val+1)))

private abbrev hardArrowsWithCuts (seams : List (Seam widths)) (positions : Fin m → List Nat) : List (Arrow m) :=
  fixedArrows widths ++ seamArrows seams ++ (List.finRange m).flatMap (fun i => nextArrows i (positions i))

private def hardArrows (seams : List (Seam widths)) (prizes : List (Prize widths)) : List (Arrow m) :=
  hardArrowsWithCuts seams (cuts (names seams prizes))

private theorem next_in_names (vertices : List (CutName m)) (i : Fin m) (positions : List Nat)
    (inside : ∀ p ∈ positions, (i,p) ∈ vertices) (a : Arrow m) (used : a ∈ nextArrows i positions) :
    ∃ s t : Nat, a = (.cut (i,s),.cut (i,t)) ∧ (i,s) ∈ vertices ∧ (i,t) ∈ vertices := by
  induction positions with
  | nil => simp [nextArrows] at used
  | cons s tail ih =>
    cases tail with
    | nil => simp [nextArrows] at used
    | cons t rest =>
      rw [nextArrows,List.mem_cons] at used
      rcases used with rfl | more
      · exact ⟨s,t,rfl,inside s List.mem_cons_self,inside t (by simp)⟩
      · exact ih (fun p h => inside p (List.mem_cons_of_mem _ h)) more

private def paint (t : Thresholds widths) : Node m → Bool
  | .source => true
  | .sink => false
  | .cut (i,p) => decide ((t i).val < p)

private theorem paint_respects (seams : List (Seam widths)) (prizes : List (Prize widths))
    (t : Thresholds widths) (valid : Legal seams t) (a : Arrow m) (used : a ∈ hardArrows seams prizes) :
    Arrow.respects (paint t) a := by
  simp only [hardArrows,List.mem_append,seamArrows,List.mem_map,List.mem_flatMap] at used
  rcases used with (fixed | ⟨e,he,rfl⟩) | ⟨i,_,next⟩
  · simp only [fixedArrows,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at fixed
    rcases fixed with ⟨i,_,rfl | rfl⟩
    · simp [Arrow.respects,paint,(t i).isLt]
    · simp [Arrow.respects,paint]
  · intro on
    have hit : (t e.src).val ≤ e.trigger.val := Nat.le_of_lt_succ (of_decide_eq_true on)
    exact decide_eq_true (Nat.lt_succ_of_le (valid e he hit))
  · exact ((next_exact i _ (cuts_order ..) (paint t)).mpr
      (adjacent_of_threshold (t i).val (cuts_order ..))) a next

private structure CutModel (seams : List (Seam widths)) (prizes : List (Prize widths)) (side : Node m → Bool) where
  t : Thresholds widths
  valid : Legal seams t
  agreement : ∀ i p, (i,p) ∈ names seams prizes → (side (.cut (i,p)) = true ↔ (t i).val < p)

private def readProjection (seams : List (Seam widths)) (prizes : List (Prize widths))
    (side : Node m → Bool) (root : side .source = true) (last : side .sink = false)
    (legal : ∀ a ∈ hardArrows seams prizes, Arrow.respects side a) :
    CutModel seams prizes side := by
  let vertices := names seams prizes
  let bits i p := side (.cut (i,p))
  have fixed (a : Arrow m) (used : a ∈ fixedArrows widths) :=
    legal a (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl used))))
  have zero (i : Fin m) : bits i 0 = false := Bool.eq_false_iff.mpr fun on => by
    have hit := fixed (.cut (i,0),.sink) (List.mem_flatMap.mpr ⟨i,mem_finRange i,by simp⟩) on
    simp [last] at hit
  have top (i : Fin m) : bits i (widths i+1) = true :=
    fixed (.source,.cut (i,widths i+1)) (List.mem_flatMap.mpr ⟨i,mem_finRange i,by simp⟩) root
  have ordered i : Adjacent (bits i) (cuts vertices i) := by
    apply (next_exact i _ (cuts_order ..) side).mp
    intro a used
    exact legal a (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨i,mem_finRange i,used⟩)))
  have arrows (e : Seam widths) (used : e ∈ seams) :=
    legal (.cut (e.src,e.trigger.val+1),.cut (e.dst,e.target.val+1))
      (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map_of_mem used)))))
  let t : Thresholds widths := fun i => ⟨frontier (cuts vertices i) (bits i),
    Nat.lt_succ_of_le (frontier_bound _ _ _ (fun p h => names_bound seams prizes (i,p) ((cuts_mem ..).mp h)) (top i))⟩
  have agreement i p (used : (i,p) ∈ vertices) : bits i p = true ↔ (t i).val < p :=
    frontier_reads _ _ (zero i) (ordered i).ordered p ((cuts_mem ..).mpr used)
  refine ⟨t,?_,agreement⟩
  intro e used sourceOn
  exact Nat.le_of_lt_succ ((agreement _ _ (target_mem seams prizes e used)).mp
    (arrows e used ((agreement _ _ (trigger_mem seams prizes e used)).mpr (Nat.lt_succ_of_le sourceOn))))

private theorem readProjection_named (seams : List (Seam widths)) (prizes : List (Prize widths))
    (side : Node m → Bool) (root : side .source = true) (last : side .sink = false)
    (legal : ∀ a ∈ hardArrows seams prizes, Arrow.respects side a) (i : Fin m) :
    (i,((readProjection seams prizes side root last legal).t i).val) ∈ names seams prizes := by
  have zeroNamed : (i,0) ∈ names seams prizes := List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨i,mem_finRange i,List.mem_cons_self⟩))
  change (i,frontier (cuts (names seams prizes) i) (fun p => side (.cut (i,p)))) ∈ names seams prizes
  exact (cuts_mem ..).mp (frontier_mem _ _ ((cuts_mem ..).mpr zeroNamed))

private def Node.index (vertices : List (CutName m)) : Node m → Nat
  | .source => 0
  | .sink => 1
  | .cut name => vertices.idxOf name + 2

private def unpack (vertices : List (CutName m)) (side : Node m → Bool) : Nat → Bool
  | 0 => side .source
  | 1 => side .sink
  | i+2 => (vertices[i]?).any (fun p => side (.cut p))

private theorem getIdxOf {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (a : α) (used : a ∈ xs) :
    xs[xs.idxOf a]? = some a := by
  induction xs with
  | nil => contradiction
  | cons x rest ih =>
    by_cases same : x = a
    · subst x
      simp
    · have no : (x == a) = false := Bool.eq_false_iff.mpr (fun e => same (beq_iff_eq.mp e))
      rw [List.idxOf_cons,no]
      exact ih ((List.mem_cons.mp used).resolve_left (Ne.symm same))

private def Node.present (vertices : List (CutName m)) : Node m → Prop
  | .cut name => name ∈ vertices
  | _ => True

private theorem Node.index_lt {vertices : List (CutName m)} {v : Node m} (h : v.present vertices) :
    v.index vertices < vertices.length+2 := by
  cases v with
  | source => simp [Node.index]
  | sink => simp [Node.index]
  | cut name => exact Nat.add_lt_add_right (List.idxOf_lt_length h) _

private theorem unpack_exact (vertices : List (CutName m)) (side : Node m → Bool) {v : Node m}
    (used : v.present vertices) : unpack vertices side (v.index vertices) = side v := by
  cases v with
  | source => rfl
  | sink => rfl
  | cut name => simp [Node.index,unpack,getIdxOf vertices name used]

private abbrev Arrow.arcUsing (address : Node m → Nat) (capacity : Nat) (a : Arrow m) : WeightedArc :=
  ⟨address a.1,address a.2,capacity⟩

private def Arrow.arc (vertices : List (CutName m)) (capacity : Nat) (a : Arrow m) : WeightedArc :=
  Arrow.arcUsing (Node.index vertices) capacity a

private abbrev Prize.arcsUsing (address : Node m → Nat) (a : Prize widths) : List WeightedArc :=
  [Arrow.arcUsing address a.weight (.source,.cut (a.lane,a.hi)),
   Arrow.arcUsing address a.weight (.cut (a.lane,a.lo),.sink)]

private def Prize.arcs (vertices : List (CutName m)) (a : Prize widths) : List WeightedArc :=
  Prize.arcsUsing (Node.index vertices) a

private theorem hard_in_names (seams : List (Seam widths)) (prizes : List (Prize widths))
    (a : Arrow m) (used : a ∈ hardArrows seams prizes) :
    a.1.present (names seams prizes) ∧ a.2.present (names seams prizes) := by
  simp only [hardArrows,List.mem_append,seamArrows,List.mem_map,List.mem_flatMap] at used
  rcases used with (fixed | ⟨e,he,rfl⟩) | ⟨i,_,next⟩
  · simp only [fixedArrows,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at fixed
    rcases fixed with ⟨i,_,rfl | rfl⟩
    · exact ⟨trivial,top_mem ..⟩
    · exact ⟨zero_mem ..,trivial⟩
  · exact ⟨trigger_mem seams prizes e he,target_mem seams prizes e he⟩
  · obtain ⟨s,t,rfl,hs,ht⟩ := next_in_names (names seams prizes) i _ (fun p => (cuts_mem ..).mp) a next
    exact ⟨hs,ht⟩

/-- The network topology consists of named cuts and a linear-size list of weighted arcs. -/
structure CutGraph where
  vertexCount : Nat
  arcs : List WeightedArc
  deriving Repr

def compile (seams : List (Seam widths)) (prizes : List (Prize widths)) : CutGraph :=
  let vertices := names seams prizes
  let hard := (hardArrows seams prizes).map (Arrow.arc vertices (totalPrize prizes+1))
  let soft := prizes.flatMap (Prize.arcs vertices)
  ⟨vertices.length+2,hard++soft⟩

private def Node.readIndex {vertices : List (CutName m)} {address : CutName m → Nat}
    (index : NameIndex vertices address) : Node m → Nat
  | .source => 0
  | .sink => 1
  | .cut p => index.read p

private theorem Node.readIndex_exact {vertices : List (CutName m)}
    (index : NameIndex vertices (fun p => vertices.idxOf p+2)) (v : Node m) (used : v.present vertices) :
    v.readIndex index = v.index vertices := by
  cases v with
  | source | sink => rfl
  | cut p => exact index.read_eq p used

private def compileUsingNames (seams : List (Seam widths)) (prizes : List (Prize widths))
    (vertices : List (CutName m)) (index : NameIndex vertices (fun p => vertices.idxOf p+2))
    (positions : Fin m → List Nat) : CutGraph :=
  let address := Node.readIndex index
  let hard := (hardArrowsWithCuts seams positions).map (Arrow.arcUsing address (totalPrize prizes+1))
  let soft := prizes.flatMap (Prize.arcsUsing address)
  ⟨vertices.length+2,hard++soft⟩

private theorem compileUsingNames_eq (seams : List (Seam widths)) (prizes : List (Prize widths))
    (index : NameIndex (names seams prizes) (fun p => (names seams prizes).idxOf p+2))
    (positions : Fin m → List Nat) (exactPositions : positions = cuts (names seams prizes)) :
    compileUsingNames seams prizes (names seams prizes) index positions = compile seams prizes := by
  subst positions
  let vertices := names seams prizes
  have exactArc (a : Arrow m) (w : Nat) (left : a.1.present vertices) (right : a.2.present vertices) :
      a.arcUsing (Node.readIndex index) w = a.arc vertices w := by
    simp only [Arrow.arc,Arrow.arcUsing,Node.readIndex_exact index _ left,Node.readIndex_exact index _ right]
    rfl
  have hard : (hardArrows seams prizes).map (Arrow.arcUsing (Node.readIndex index) (totalPrize prizes+1)) =
      (hardArrows seams prizes).map (Arrow.arc vertices (totalPrize prizes+1)) := by
    apply List.map_congr_left
    intro a used
    exact exactArc a _ (hard_in_names seams prizes a used).1 (hard_in_names seams prizes a used).2
  have soft : prizes.flatMap (Prize.arcsUsing (Node.readIndex index)) = prizes.flatMap (Prize.arcs vertices) := by
    simp only [List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro a used
    change [Arrow.arcUsing (Node.readIndex index) a.weight (.source,.cut (a.lane,a.hi)),
      Arrow.arcUsing (Node.readIndex index) a.weight (.cut (a.lane,a.lo),.sink)] =
      [Arrow.arc vertices a.weight (.source,.cut (a.lane,a.hi)),
        Arrow.arc vertices a.weight (.cut (a.lane,a.lo),.sink)]
    rw [exactArc (.source,.cut (a.lane,a.hi)) _ trivial (upper_mem seams prizes a used),
      exactArc (.cut (a.lane,a.lo),.sink) _ (lower_mem seams prizes a used) trivial]
  dsimp only [compileUsingNames,compile]
  change CutGraph.mk (vertices.length+2)
    ((hardArrows seams prizes).map (Arrow.arcUsing (Node.readIndex index) (totalPrize prizes+1)) ++
      prizes.flatMap (Prize.arcsUsing (Node.readIndex index))) = _
  rw [hard,soft]

/-- Resolve endpoints with the numbered index and arrange each lane by scanning the name list.
This isolates the cost of lane grouping when comparing with `compileNumbered`. -/
def compileIndexedEndpoints (seams : List (Seam widths)) (prizes : List (Prize widths)) : CutGraph :=
  let vertices := names seams prizes
  compileUsingNames seams prizes vertices (NameIndex.numbered vertices 2) (cuts vertices)

theorem compileIndexedEndpoints_eq (seams : List (Seam widths)) (prizes : List (Prize widths)) :
    compileIndexedEndpoints seams prizes = compile seams prizes := compileUsingNames_eq seams prizes _ _ rfl

private def groupedCuts {vertices : List (CutName m)} (occurrences : LaneOccurrences vertices) (i : Fin m) : List Nat :=
  (occurrences.read i).mergeSort (fun a b => decide (a ≤ b))

private theorem groupedCuts_eq {vertices : List (CutName m)} (occurrences : LaneOccurrences vertices) :
    groupedCuts occurrences = cuts vertices := by
  funext i
  unfold groupedCuts cuts
  rw [occurrences.read_exact]

/-- Compile the original arc inventory using one pass to number and group the cut names. -/
def compileNumbered (seams : List (Seam widths)) (prizes : List (Prize widths)) : CutGraph :=
  let vertices := names seams prizes
  let (index,occurrences) := NameIndex.numberedWithLanes vertices 2
  compileUsingNames seams prizes vertices index (groupedCuts occurrences)

theorem compileNumbered_eq (seams : List (Seam widths)) (prizes : List (Prize widths)) :
    compileNumbered seams prizes = compile seams prizes := compileUsingNames_eq seams prizes _ _ (groupedCuts_eq _)

private theorem pair_length (xs : List α) (left right : α → β) :
    (xs.flatMap (fun x => [left x,right x])).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]; omega

private theorem names_length (seams : List (Seam widths)) (prizes : List (Prize widths)) :
    (names seams prizes).length = 2*(m+seams.length+prizes.length) := by
  simp only [names,anchors,seamNames,prizeNames,List.length_append,pair_length,List.length_finRange]
  omega

theorem compile_vertexCount (seams : List (Seam widths)) (prizes : List (Prize widths)) :
    (compile seams prizes).vertexCount = 2*(m+seams.length+prizes.length)+2 := by
  simp only [compile,names_length]

private theorem next_length (i : Fin m) (positions : List Nat) : (nextArrows i positions).length ≤ positions.length := by
  induction positions with
  | nil => exact Nat.le_refl 0
  | cons a tail ih =>
    cases tail with
    | nil => exact Nat.zero_le _
    | cons b rest => exact Nat.succ_le_succ ih

private theorem sum_map_le {α : Type} (xs : List α) (f g : α → Nat) (le : ∀ i ∈ xs, f i ≤ g i) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i rest ih => exact Nat.add_le_add (le i List.mem_cons_self) (ih (fun j used => le j (List.mem_cons_of_mem _ used)))

private theorem filtered_length_total (vertices : List (CutName m)) :
    ((List.finRange m).map (fun i => (cuts vertices i).length)).sum = vertices.length := by
  unfold cuts
  simp only [List.length_mergeSort,List.length_map]
  induction vertices with
  | nil =>
    induction List.finRange m with
    | nil => rfl
    | cons i rest ih => simpa [List.sum_cons] using ih
  | cons v rest ih =>
    have all (j : Fin m) : (List.filter (fun p : CutName m => p.1 == j) (v::rest)).length =
        (if j = v.1 then 1 else 0) + (List.filter (fun p : CutName m => p.1 == j) rest).length := by
      by_cases h : j = v.1
      · simp [List.filter_cons,h,Nat.add_comm]
      · simp [List.filter_cons,h,Ne.symm h]
    simp only [all,List.length_cons]
    have split := WeightedPosetCut.totalAdd (fun j => if j = v.1 then 1 else 0)
      (fun j => (List.filter (fun p : CutName m => p.1 == j) rest).length)
    unfold WeightedPosetCut.total at split
    rw [split,ih]
    have count (xs : List (Fin m)) (unique : xs.Nodup) :
        (xs.map (fun j => if j = v.1 then 1 else 0)).sum = if v.1 ∈ xs then 1 else 0 := by
      induction xs with
      | nil => simp
      | cons i tail sub =>
        obtain ⟨fresh,uniqueTail⟩ := List.nodup_cons.mp unique
        by_cases same : i = v.1
        · subst i
          simp [List.sum_cons,sub uniqueTail,fresh]
        · simp [List.sum_cons,sub uniqueTail,same,Ne.symm same]
    have once := count (List.finRange m) (by
      apply List.pairwise_iff_getElem.mpr
      intro a b ha hb lt equal
      have := congrArg Fin.val equal
      simp at this
      omega)
    rw [once,if_pos (mem_finRange v.1),Nat.add_comm]

/-- Even without removing repeated coordinates the arc count is linear in the structural input. -/
theorem compile_arcCount (seams : List (Seam widths)) (prizes : List (Prize widths)) :
    (compile seams prizes).arcs.length ≤ 4*m+3*seams.length+4*prizes.length := by
  have adjacency : ((List.finRange m).flatMap (fun i => nextArrows i (cuts (names seams prizes) i))).length ≤
      (names seams prizes).length := by
    rw [List.length_flatMap,← filtered_length_total]
    exact sum_map_le _ _ _ (fun i _ => next_length ..)
  rw [names_length] at adjacency
  have soft : (prizes.flatMap (Prize.arcs (names seams prizes))).length = 2*prizes.length := pair_length ..
  simp only [compile,hardArrows,List.length_append,List.length_map,fixedArrows,seamArrows,pair_length,
    List.length_finRange,soft]
  omega

theorem compile_bounded (seams : List (Seam widths)) (prizes : List (Prize widths))
    (arc : WeightedArc) (used : arc ∈ (compile seams prizes).arcs) :
    arc.bounded (compile seams prizes).vertexCount := by
  simp only [compile,List.mem_append,List.mem_map,List.mem_flatMap] at used
  rcases used with ⟨a,ha,rfl⟩ | ⟨a,ha,one⟩
  · obtain ⟨left,right⟩ := hard_in_names seams prizes a ha
    exact ⟨Node.index_lt left,Node.index_lt right⟩
  · simp only [Prize.arcs,List.mem_cons,List.not_mem_nil,or_false] at one
    rcases one with rfl | rfl
    · exact ⟨Node.index_lt (v := .source) trivial,
        Node.index_lt (v := .cut (a.lane,a.hi)) (upper_mem seams prizes a ha)⟩
    · exact ⟨Node.index_lt (v := .cut (a.lane,a.lo)) (lower_mem seams prizes a ha),
        Node.index_lt (v := .sink) trivial⟩

private def CutGraph.capacity (graph : CutGraph) (side : Nat → Bool) : Nat :=
  (graph.arcs.map (fun a => a.crossing side)).sum

private def interpretation (vertices : List (CutName m)) (side : Nat → Bool) : Node m → Bool :=
  fun v => side (v.index vertices)

private theorem sum_append_nat (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons i rest ih => simp [List.sum_cons,ih,Nat.add_assoc]

private theorem paid_matches (seams : List (Seam widths)) (prizes : List (Prize widths))
    (side : Nat → Bool) (root : side 0 = true) (last : side 1 = false)
    (t : Thresholds widths)
    (agrees : ∀ i p, (i,p) ∈ names seams prizes →
      (interpretation (names seams prizes) side (.cut (i,p)) = true ↔ (t i).val < p)) :
    ((prizes.flatMap (Prize.arcs (names seams prizes))).map (fun a => a.crossing side)).sum +
      reward prizes t = totalPrize prizes := by
  have prizeCost (a : Prize widths) (used : a ∈ prizes) :
      (((a.arcs (names seams prizes)).map (fun a => a.crossing side)).sum) + a.earned t = a.weight := by
    let lo := side (Node.index (names seams prizes) (.cut (a.lane,a.lo)))
    let hi := side (Node.index (names seams prizes) (.cut (a.lane,a.hi)))
    have atLo : lo = true ↔ (t a.lane).val < a.lo := agrees _ _ (lower_mem seams prizes a used)
    have atHi : hi = true ↔ (t a.lane).val < a.hi := agrees _ _ (upper_mem seams prizes a used)
    have imp : lo = true → hi = true := fun on => atHi.mpr (Nat.lt_of_lt_of_le (atLo.mp on) a.ordered)
    have earn : a.earned t = if hi && !lo then a.weight else 0 := by
      unfold Prize.earned
      split
      · rename_i yes
        have low : lo = false := Bool.eq_false_iff.mpr (fun on => Nat.not_lt_of_le yes.1 (atLo.mp on))
        have high := atHi.mpr yes.2
        simp [low,high]
      · rename_i no
        have off : (hi && !lo) = false := Bool.eq_false_iff.mpr fun on => by
          obtain ⟨high,low⟩ := Bool.and_eq_true_iff.mp on
          have le : a.lo ≤ (t a.lane).val := Nat.le_of_not_gt fun lt => by simp [atLo.mpr lt] at low
          exact no ⟨le,atHi.mp high⟩
        simp [off]
    have contribution : (((a.arcs (names seams prizes)).map (fun a => a.crossing side)).sum) =
        crossingCost lo hi a.weight := by
      simp only [Prize.arcs,Arrow.arc,WeightedArc.crossing,Node.index,root,last,Bool.true_and,Bool.not_false,
        Bool.and_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,crossingCost]
      change (if !hi then a.weight else 0) + (if lo then a.weight else 0) = _
      cases hi <;> rfl
    rw [contribution,earn,crossing_balance lo hi a.weight imp]
  let vertices := names seams prizes
  change ∀ a ∈ prizes, _ at prizeCost
  change ((prizes.flatMap (Prize.arcs vertices)).map (fun a => a.crossing side)).sum +
    reward prizes t = totalPrize prizes
  change ∀ a ∈ prizes, ((a.arcs vertices).map (fun a => a.crossing side)).sum + a.earned t = a.weight at prizeCost
  generalize prizes = xs at prizeCost ⊢
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons,List.map_append,sum_append_nat,reward,totalPrize,List.map_cons,List.sum_cons]
    have first := prizeCost a List.mem_cons_self
    have tail := ih (fun b h => prizeCost b (List.mem_cons_of_mem _ h))
    unfold reward totalPrize at tail
    omega

private theorem respects_of_small (seams : List (Seam widths)) (prizes : List (Prize widths))
    (side : Nat → Bool) (bound : (compile seams prizes).capacity side ≤ totalPrize prizes)
    (a : Arrow m) (used : a ∈ hardArrows seams prizes) :
    Arrow.respects (interpretation (names seams prizes) side) a := by
  intro yes
  cases next : side (a.2.index (names seams prizes))
  · let arc := a.arc (names seams prizes) (totalPrize prizes+1)
    have isArc : arc ∈ (compile seams prizes).arcs :=
      List.mem_append.mpr (.inl (List.mem_map_of_mem used))
    have charged : arc.crossing side = totalPrize prizes+1 := by
      change side (a.1.index (names seams prizes)) = true at yes
      simp [arc,WeightedArc.crossing,Arrow.arc,yes,next]
    have cost : arc.crossing side ≤ (compile seams prizes).capacity side := by
      unfold CutGraph.capacity
      generalize (compile seams prizes).arcs = xs at isArc ⊢
      induction xs with
      | nil => contradiction
      | cons e rest ih =>
        rcases List.mem_cons.mp isArc with rfl | later
        · exact Nat.le_add_right ..
        · exact Nat.le_trans (ih later) (Nat.le_add_left ..)
    omega
  · exact next


private theorem capacity_model (seams : List (Seam widths)) (prizes : List (Prize widths))
    (side : Nat → Bool) (root : side 0 = true) (last : side 1 = false)
    (hard : ∀ a ∈ hardArrows seams prizes, Arrow.respects (interpretation (names seams prizes) side) a)
    (model : CutModel seams prizes (interpretation (names seams prizes) side)) :
    (compile seams prizes).capacity side + reward prizes model.t = totalPrize prizes := by
  have zero (a : Arrow m) (used : a ∈ hardArrows seams prizes) :
      (a.arc (names seams prizes) (totalPrize prizes+1)).crossing side = 0 := by
    have imp := hard a used
    unfold Arrow.respects interpretation at imp
    unfold WeightedArc.crossing Arrow.arc
    cases h : side (a.1.index (names seams prizes))
    · rfl
    · have next := imp h
      simp [h,next]
  have vanish : (((hardArrows seams prizes).map fun a =>
      (a.arc (names seams prizes) (totalPrize prizes+1)).crossing side).sum) = 0 := by
    rw [List.map_congr_left zero]
    induction hardArrows seams prizes with
    | nil => rfl
    | cons a rest ih => simpa [List.sum_cons] using ih
  simp only [CutGraph.capacity,compile,List.map_append,sum_append_nat,List.map_map,Function.comp_def]
  rw [vanish,Nat.zero_add]
  exact paid_matches seams prizes side root last model.t model.agreement

private theorem capacity_paint (seams : List (Seam widths)) (prizes : List (Prize widths))
    (t : Thresholds widths) (legal : Legal seams t) :
    (compile seams prizes).capacity (unpack (names seams prizes) (paint t)) + reward prizes t = totalPrize prizes := by
  let vertices := names seams prizes
  let side := unpack vertices (paint t)
  have hard (a : Arrow m) (used : a ∈ hardArrows seams prizes) :
      Arrow.respects (interpretation vertices side) a := by
    obtain ⟨left,right⟩ := hard_in_names seams prizes a used
    unfold Arrow.respects interpretation side
    rw [unpack_exact vertices _ left,unpack_exact vertices _ right]
    exact paint_respects seams prizes t legal a used
  let model : CutModel seams prizes (interpretation vertices side) := ⟨t,legal,fun i p h => by
    unfold interpretation side
    rw [unpack_exact vertices _ (show (Node.cut (i,p)).present vertices from h)]
    simp [paint]⟩
  exact capacity_model seams prizes side rfl rfl hard model

structure Optimum (seams : List (Seam widths)) (prizes : List (Prize widths)) where
  threshold : Thresholds widths
  legal : Legal seams threshold
  greatest : ∀ t : Thresholds widths, Legal seams t → reward prizes t ≤ reward prizes threshold
  /-- Minimum cut capacity in the compiled graph. -/
  cutCapacity : Nat
  balance : cutCapacity + reward prizes threshold = totalPrize prizes
  augmentations : Nat
  /-- The allocation of ordered residual capacity slots after saturation. -/
  residualSlots : Nat
  slots_le : residualSlots ≤ 2*(compile seams prizes).arcs.length

/-- Read the scalar optimum without reconstructing individual threshold coordinates. -/
def Optimum.value {seams : List (Seam widths)} {prizes : List (Prize widths)} (result : Optimum seams prizes) : Nat :=
  totalPrize prizes - result.cutCapacity

theorem Optimum.value_exact {seams : List (Seam widths)} {prizes : List (Prize widths)}
    (result : Optimum seams prizes) : result.value = reward prizes result.threshold := by
  unfold Optimum.value
  have := result.balance
  omega

abbrev SeamSession (seams : List (Seam widths)) (prizes : List (Prize widths)) :=
  Session (compile seams prizes).vertexCount (compile seams prizes).arcs 0 1

def prepareSeams (seams : List (Seam widths)) (prizes : List (Prize widths)) : SeamSession seams prizes :=
  let graph := compile seams prizes
  FiniteCapacityFlow.CutReuse.start graph.vertexCount graph.arcs (compile_bounded seams prizes) (source := 0) (sink := 1)
    (by simp [graph,compile]) (by simp [graph,compile]) (by decide)

def SeamSession.score {seams : List (Seam widths)} {prizes : List (Prize widths)} (session : SeamSession seams prizes) : Nat :=
  totalPrize prizes-session.minimum

/-- Solve simultaneous occupancy and return a concrete threshold vector realizing the optimum. -/
def SeamSession.optimum {seams : List (Seam widths)} {prizes : List (Prize widths)}
    (session : SeamSession seams prizes) : Optimum seams prizes := by
  let graph := compile seams prizes
  let net := Network.ofArcs graph.vertexCount graph.arcs
  let run := session.run
  let side := run.cut.reached
  have asArcs (bits : Nat → Bool) : net.cutCost bits = graph.capacity bits :=
    Network.cutCost_ofArcs _ _ (compile_bounded seams prizes) bits
  have best (t : Thresholds widths) (ok : Legal seams t) : graph.capacity side + reward prizes t ≤ totalPrize prizes := by
    have compare := session.optimal (unpack (names seams prizes) (paint t)) ⟨rfl,rfl⟩
    rw [session.minimum_exact,asArcs,asArcs] at compare
    have exactCost := capacity_paint seams prizes t ok
    change graph.capacity (unpack (names seams prizes) (paint t)) + reward prizes t = totalPrize prizes at exactCost
    change graph.capacity side ≤ _ at compare
    omega
  have bound : graph.capacity side ≤ totalPrize prizes :=
    Nat.le_trans (Nat.le_add_right ..) (best (EndpointSignatures.zeros widths) (EndpointSignatures.zeros_legal seams))
  have hard := respects_of_small seams prizes side bound
  let model := readProjection seams prizes (interpretation (names seams prizes) side) session.terminal.1 session.terminal.2 hard
  have balanced := capacity_model seams prizes side session.terminal.1 session.terminal.2 hard model
  change graph.capacity side + reward prizes model.t = totalPrize prizes at balanced
  have cutExact : session.minimum = graph.capacity side := session.minimum_eq
  refine ⟨model.t,model.valid,?_,session.minimum,cutExact.symm ▸ balanced,run.augmentations,run.residual.slotCount,session.slots_le⟩
  intro t valid
  have upper := best t valid
  omega

def solve (seams : List (Seam widths)) (prizes : List (Prize widths)) : Optimum seams prizes :=
  (prepareSeams seams prizes).optimum

theorem SeamSession.score_exact {seams : List (Seam widths)} {prizes : List (Prize widths)}
    (session : SeamSession seams prizes) : session.score = (solve seams prizes).value := by
  let current := session.optimum
  let fresh := solve seams prizes
  have equal : reward prizes current.threshold = reward prizes fresh.threshold :=
    Nat.le_antisymm (fresh.greatest _ current.legal) (current.greatest _ fresh.legal)
  have score : session.score = current.value := rfl
  exact score.trans (current.value_exact.trans (equal.trans fresh.value_exact.symm))


/-- Every edited seam endpoint already has a stable address in the previous cut graph. -/
def RetainsSeams (seams : List (Seam widths)) (prizes : List (Prize widths)) (added : List (Seam widths)) : Prop :=
  ∀ e ∈ added, (e.src,e.trigger.val+1) ∈ names seams prizes ∧
    (e.dst,e.target.val+1) ∈ names seams prizes

private def retainsSeams (seams : List (Seam widths)) (prizes : List (Prize widths)) (added : List (Seam widths)) : Bool :=
  let vertices := names seams prizes
  added.all fun e => vertices.contains (e.src,e.trigger.val+1) && vertices.contains (e.dst,e.target.val+1)

private theorem retainsSeams_exact (seams : List (Seam widths)) (prizes : List (Prize widths)) (added : List (Seam widths)) :
    retainsSeams seams prizes added = true ↔ RetainsSeams seams prizes added := by
  simp [retainsSeams,RetainsSeams,List.all_eq_true,Bool.and_eq_true_iff]

private def editArcs (seams : List (Seam widths)) (prizes : List (Prize widths)) (added : List (Seam widths)) :
    List WeightedArc :=
  (seamArrows added).map (Arrow.arc (names seams prizes) (totalPrize prizes+1))

private theorem editArcs_bounded (seams : List (Seam widths)) (prizes : List (Prize widths)) (added : List (Seam widths))
    (retained : RetainsSeams seams prizes added) : ∀ a ∈ editArcs seams prizes added, a.bounded (compile seams prizes).vertexCount := by
  intro a used
  simp only [editArcs,seamArrows,List.map_map,List.mem_map] at used
  obtain ⟨e,present,rfl⟩ := used
  obtain ⟨left,right⟩ := retained e present
  exact ⟨Node.index_lt (v := .cut (e.src,e.trigger.val+1)) left,
    Node.index_lt (v := .cut (e.dst,e.target.val+1)) right⟩


private theorem edit_paint {seams : List (Seam widths)} {prizes : List (Prize widths)} {added : List (Seam widths)}
    (retained : RetainsSeams seams prizes added) (t : Thresholds widths) (legal : Legal (seams++added) t) :
    let graph := compile seams prizes
    let bits := unpack (names seams prizes) (paint t)
    (Network.ofArcs graph.vertexCount (graph.arcs++editArcs seams prizes added)).cutCost bits + reward prizes t = totalPrize prizes := by
  let graph := compile seams prizes
  let vertices := names seams prizes
  let bits := unpack vertices (paint t)
  have baseLegal : Legal seams t := fun e used => legal e (List.mem_append.mpr (.inl used))
  have old : graph.capacity bits + reward prizes t = totalPrize prizes := capacity_paint seams prizes t baseLegal
  have new (a : WeightedArc) (used : a ∈ editArcs seams prizes added) : a.crossing bits = 0 := by
    simp only [editArcs,seamArrows,List.map_map,List.mem_map] at used
    obtain ⟨e,here,rfl⟩ := used
    obtain ⟨fromMem,toMem⟩ := retained e here
    change (if bits ((Node.cut (e.src,e.trigger.val+1)).index vertices) &&
      !bits ((Node.cut (e.dst,e.target.val+1)).index vertices) then totalPrize prizes+1 else 0) = 0
    dsimp only [bits]
    rw [unpack_exact vertices (paint t) (show (Node.cut (e.src,e.trigger.val+1)).present vertices from fromMem),
      unpack_exact vertices (paint t) (show (Node.cut (e.dst,e.target.val+1)).present vertices from toMem)]
    cases input : paint t (.cut (e.src,e.trigger.val+1))
    · rfl
    · have on : (t e.src).val ≤ e.trigger.val := Nat.le_of_lt_succ (of_decide_eq_true input)
      have output : paint t (.cut (e.dst,e.target.val+1)) = true :=
        decide_eq_true (Nat.lt_succ_of_le (legal e (List.mem_append.mpr (.inr here)) on))
      simp [input,output]
  have noAddedCost : ((editArcs seams prizes added).map (fun a => a.crossing bits)).sum = 0 := by
    rw [List.map_congr_left new]
    induction editArcs seams prizes added with
    | nil => rfl
    | cons a rest ih => simpa [List.sum_cons] using ih
  change (Network.ofArcs graph.vertexCount (graph.arcs++editArcs seams prizes added)).cutCost bits +
    reward prizes t = totalPrize prizes
  rw [Network.cutCost_append _ _ _ (compile_bounded seams prizes) (editArcs_bounded seams prizes added retained),
    Network.cutCost_ofArcs _ _ (compile_bounded seams prizes),Network.cutCost_ofArcs _ _ (editArcs_bounded seams prizes added retained),
    noAddedCost,Nat.add_zero]
  exact old

private def editRead {seams : List (Seam widths)} {prizes : List (Prize widths)} {added : List (Seam widths)}
    (retained : RetainsSeams seams prizes added) (side : Nat → Bool)
    (sourceSide : FiniteCapacityFlow.CutReuse.SourceSide 0 1 side) {cost : Nat}
    (known : (Network.ofArcs (compile seams prizes).vertexCount ((compile seams prizes).arcs++editArcs seams prizes added)).cutCost
      side = cost) (upper : cost ≤ totalPrize prizes) :
    {t : Thresholds widths // Legal (seams++added) t ∧ cost+reward prizes t = totalPrize prizes ∧
      (∀ i p, (i,p) ∈ names seams prizes → (side ((Node.cut (i,p)).index (names seams prizes)) = true ↔ (t i).val < p)) ∧
      ∀ i, (i,(t i).val) ∈ names seams prizes} := by
  let graph := compile seams prizes
  let vertices := names seams prizes
  let additions := editArcs seams prizes added
  have bounded := editArcs_bounded seams prizes added retained
  let addedCost := (additions.map (fun a => a.crossing side)).sum
  have costs : cost = graph.capacity side+addedCost := by
    have parts := Network.cutCost_append graph.vertexCount graph.arcs additions (compile_bounded seams prizes) bounded side
    rw [known,Network.cutCost_ofArcs _ _ (compile_bounded seams prizes),Network.cutCost_ofArcs _ _ bounded] at parts
    exact parts
  have oldBound : graph.capacity side ≤ totalPrize prizes := by omega
  have hard := respects_of_small seams prizes side oldBound
  let model := readProjection seams prizes (interpretation vertices side) sourceSide.1 sourceSide.2 hard
  have obey (e : Seam widths) (used : e ∈ added) :
      interpretation vertices side (.cut (e.src,e.trigger.val+1)) = true →
        interpretation vertices side (.cut (e.dst,e.target.val+1)) = true := by
    intro on
    let arc := Arrow.arc vertices (totalPrize prizes+1) (.cut (e.src,e.trigger.val+1),.cut (e.dst,e.target.val+1))
    have appears : arc ∈ additions := List.mem_map_of_mem (List.mem_map_of_mem used)
    have part : arc.crossing side ≤ addedCost := by
      unfold addedCost
      generalize additions = xs at appears ⊢
      induction xs with
      | nil => contradiction
      | cons a rest ih =>
        rcases List.mem_cons.mp appears with rfl | later
        · exact Nat.le_add_right ..
        · exact Nat.le_trans (ih later) (Nat.le_add_left ..)
    cases off : interpretation vertices side (.cut (e.dst,e.target.val+1))
    · change side ((Node.cut (e.src,e.trigger.val+1)).index vertices) = true at on
      change side ((Node.cut (e.dst,e.target.val+1)).index vertices) = false at off
      have charged : arc.crossing side = totalPrize prizes+1 := by simp [arc,WeightedArc.crossing,Arrow.arc,on,off]
      rw [charged] at part
      omega
    · rfl
  have noCross (a : WeightedArc) (used : a ∈ additions) : a.crossing side = 0 := by
    simp only [additions,editArcs,seamArrows,List.map_map,List.mem_map] at used
    obtain ⟨e,present,rfl⟩ := used
    cases hit : side ((Node.cut (e.src,e.trigger.val+1)).index vertices)
    · simp only [vertices] at hit
      simp [WeightedArc.crossing,Arrow.arc,hit]
    · have last := obey e present hit
      change side ((Node.cut (e.dst,e.target.val+1)).index vertices) = true at last
      simp only [vertices] at hit last
      simp [WeightedArc.crossing,Arrow.arc,hit,last]
  have noAddedCost : addedCost = 0 := by
    unfold addedCost
    rw [List.map_congr_left noCross]
    induction additions with
    | nil => rfl
    | cons a rest ih => simpa [List.sum_cons] using ih
  have balanced := capacity_model seams prizes side sourceSide.1 sourceSide.2 hard model
  change graph.capacity side+reward prizes model.t = totalPrize prizes at balanced
  refine ⟨model.t,?_,by omega,model.agreement,readProjection_named seams prizes _ _ _ hard⟩
  intro e used fromOn
  rcases List.mem_append.mp used with previous | new
  · exact model.valid e previous fromOn
  · obtain ⟨fromMem,toMem⟩ := retained e new
    have active := (model.agreement e.src (e.trigger.val+1) fromMem).mpr (Nat.lt_succ_of_le fromOn)
    exact Nat.le_of_lt_succ ((model.agreement e.dst (e.target.val+1) toMem).mp (obey e new active))

/-- Three outcomes distinguish unsupported addresses, strict loss, and a replacement joint witness. -/
inductive SeamEdit {seams : List (Seam widths)} {prizes : List (Prize widths)}
    (session : SeamSession seams prizes) (added : List (Seam widths)) where
  | missingCuts (missing : ¬ RetainsSeams seams prizes added)
  | loses (smaller : (solve (seams++added) prizes).value < session.score)
  | keeps (threshold : Thresholds widths) (legal : Legal (seams++added) threshold)
      (score : reward prizes threshold = session.score) (optimal : (solve (seams++added) prizes).value = session.score)

/-- Test only inserted seams whose physical cutoff names already have addresses. -/
def SeamSession.checkAppend {seams : List (Seam widths)} {prizes : List (Prize widths)}
    (session : SeamSession seams prizes) (added : List (Seam widths)) : SeamEdit session added := by
  by_cases retained : retainsSeams seams prizes added = true
  · have supported := (retainsSeams_exact seams prizes added).mp retained
    let additions := editArcs seams prizes added
    let bounded := editArcs_bounded seams prizes added supported
    let search := session.afterAdding additions bounded
    by_cases hit : search.reached 1 = true
    · apply SeamEdit.loses
      let fresh := solve (seams++added) prizes
      have balance := edit_paint supported fresh.threshold fresh.legal
      have excess := session.afterAdding_excess additions bounded hit
        (unpack (names seams prizes) (paint fresh.threshold)) ⟨rfl,rfl⟩
      change fresh.value < session.score
      unfold SeamSession.score
      dsimp only at balance
      dsimp only [additions] at excess
      rw [← fresh.value_exact] at balance
      omega
    · have missed : search.reached 1 = false := Bool.eq_false_iff.mpr hit
      have replay := session.afterAdding_witness additions bounded missed
      let zeros := EndpointSignatures.zeros widths
      have zeroCost := edit_paint supported zeros (EndpointSignatures.zeros_legal (seams++added))
      have minBound := session.minimum_le additions bounded (unpack (names seams prizes) (paint zeros)) ⟨rfl,rfl⟩
      dsimp only [additions] at minBound
      dsimp only at zeroCost
      have upper : session.minimum ≤ totalPrize prizes := by omega
      let model := editRead supported search.reached replay.1 replay.2 upper
      have equality : reward prizes model.val = session.score := by
        have h := model.property.2.1
        unfold SeamSession.score
        omega
      refine SeamEdit.keeps model.val model.property.1 equality ?_
      let fresh := solve (seams++added) prizes
      have lower := fresh.greatest model.val model.property.1
      have old := equality
      have balance := edit_paint supported fresh.threshold fresh.legal
      have minimum := session.minimum_le additions bounded (unpack (names seams prizes) (paint fresh.threshold)) ⟨rfl,rfl⟩
      change fresh.value = session.score
      unfold SeamSession.score at old ⊢
      dsimp only at balance
      dsimp only [additions] at minimum
      rw [← fresh.value_exact] at balance lower
      omega
  · exact SeamEdit.missingCuts (fun supported => retained ((retainsSeams_exact ..).mpr supported))

private theorem editArcs_append (seams : List (Seam widths)) (prizes : List (Prize widths))
    (previous added : List (Seam widths)) :
    editArcs seams prizes (previous++added) = editArcs seams prizes previous++editArcs seams prizes added := by
  simp [editArcs,seamArrows,List.map_append]

private def emptyHistoryArc : WeightedArc := ⟨0,0,0⟩

/-- Zero-capacity placeholders account for stored residual addresses after deletions. -/
private def historyArcs (graph : CutGraph) (seams : List (Seam widths)) (prizes : List (Prize widths))
    (retired : Nat) (active : List (Seam widths)) : List WeightedArc :=
  (graph.arcs++List.replicate retired emptyHistoryArc)++editArcs seams prizes active

-- Keep arc-list construction inside the thunk in compiled code.
@[noinline] private def historyArcsBefore (graph : CutGraph) (seams : List (Seam widths))
    (prizes : List (Prize widths)) (retired : Nat) (active : List (Seam widths)) (_ : Unit) : List WeightedArc :=
  historyArcs graph seams prizes retired active

@[noinline] private def historyArcsAfter (graph : CutGraph) (seams : List (Seam widths))
    (prizes : List (Prize widths)) (retired : Nat) (active : List (Seam widths)) (pos : Nat)
    (_ : Unit) : List WeightedArc :=
  historyArcs graph seams prizes (retired+1) (active.eraseIdx pos)

private theorem emptyHistoryArcs_bounded {n : Nat} (valid : 0 < n) (retired : Nat) :
    ∀ a ∈ List.replicate retired emptyHistoryArc, a.bounded n := by
  intro a used
  have same := (List.mem_replicate.mp used).2
  subst a
  exact ⟨valid,valid⟩

private theorem emptyHistoryArcs_capacity {n : Nat} (valid : 0 < n) (retired i j : Nat) :
    (Network.ofArcs n (List.replicate retired emptyHistoryArc)).capacity i j = 0 := by
  induction retired with
  | zero => simp
  | succ retired ih =>
    rw [List.replicate_succ,Network.capacity_ofArcs_cons _ _ _ (show emptyHistoryArc.bounded n from ⟨valid,valid⟩),ih]
    simp [emptyHistoryArc]

private theorem historyArcs_bounded (graph : CutGraph) (same : graph = compile seams prizes) (retired : Nat)
    (retained : RetainsSeams seams prizes active) :
    ∀ a ∈ historyArcs graph seams prizes retired active, a.bounded graph.vertexCount := by
  subst graph
  intro a used
  rcases List.mem_append.mp used with base | extra
  · exact (List.mem_append.mp base).elim (compile_bounded seams prizes a)
      (emptyHistoryArcs_bounded (by simp [compile]) retired a)
  · exact editArcs_bounded seams prizes active retained a extra

private theorem historyArcs_network (graph : CutGraph) (same : graph = compile seams prizes) (retired : Nat)
    (active : List (Seam widths)) :
    Network.ofArcs graph.vertexCount (historyArcs graph seams prizes retired active) =
      Network.ofArcs graph.vertexCount (graph.arcs++editArcs seams prizes active) := by
  subst graph
  let graph := compile seams prizes
  have pos : 0 < graph.vertexCount := by simp [graph,compile]
  have base := compile_bounded seams prizes
  have bounded (a : WeightedArc) (used : a ∈ graph.arcs++List.replicate retired emptyHistoryArc) :=
    (List.mem_append.mp used).elim (base a) (emptyHistoryArcs_bounded pos retired a)
  apply SparseNetwork.dense_ext (by simp [Network.size_ofArcs])
    (@Network.square_ofArcs _ _) (@Network.square_ofArcs _ _)
  intro i j _ _
  change (Network.ofArcs graph.vertexCount ((graph.arcs++List.replicate retired emptyHistoryArc)++
    editArcs seams prizes active)).capacity i j = _
  rw [Network.capacity_ofArcs_append _ _ _ bounded,Network.capacity_ofArcs_append _ _ _ base,
    Network.capacity_ofArcs_append _ _ _ base,emptyHistoryArcs_capacity pos,Nat.add_zero]

/-- A branch of editable seams with the original cut names and numbering held fixed. -/
structure SeamHistory (seams : List (Seam widths)) (prizes : List (Prize widths)) (previous : List (Seam widths)) where
  graph : CutGraph
  graph_eq : graph = compile seams prizes
  vertices : List (CutName m)
  vertices_eq : vertices = names seams prizes
  prizeTotal : Nat
  prizeTotal_eq : prizeTotal = totalPrize prizes
  retained : RetainsSeams seams prizes previous
  retired : Nat
  flow : Session graph.vertexCount (historyArcs graph seams prizes retired previous) 0 1

private def startHistory (seams : List (Seam widths)) (prizes : List (Prize widths))
    (vertices : List (CutName m)) (known : vertices = names seams prizes)
    (graph : CutGraph) (same : graph = compile seams prizes) : SeamHistory seams prizes [] := by
  have bounded : ∀ a ∈ graph.arcs, a.bounded graph.vertexCount := by
    rw [same]
    exact compile_bounded seams prizes
  let flow := FiniteCapacityFlow.CutReuse.startCompact graph.vertexCount graph.arcs bounded (source := 0) (sink := 1)
    (by simp [same,compile]) (by simp [same,compile]) (by decide)
  have shape : graph.arcs = historyArcs graph seams prizes 0 [] := by simp [historyArcs,editArcs,seamArrows]
  exact ⟨graph,same,vertices,known,totalPrize prizes,rfl,by simp [RetainsSeams],0,shape ▸ flow⟩

def prepareHistory (seams : List (Seam widths)) (prizes : List (Prize widths)) : SeamHistory seams prizes [] :=
  startHistory seams prizes (names seams prizes) rfl (compile seams prizes) rfl

variable {seams : List (Seam widths)} {prizes : List (Prize widths)} {previous : List (Seam widths)}

/-- Read the exact value without materializing the threshold vector or any point array. -/
def SeamHistory.value (history : SeamHistory seams prizes previous) : Nat := history.prizeTotal-history.flow.minimum

def SeamHistory.augmentations (history : SeamHistory seams prizes previous) : Nat := history.flow.run.augmentations

private theorem SeamHistory.top (history : SeamHistory seams prizes previous) : history.flow.minimum ≤ totalPrize prizes := by
  let zeros := EndpointSignatures.zeros widths
  have balanced := edit_paint history.retained zeros (EndpointSignatures.zeros_legal (seams++previous))
  rw [← history.graph_eq] at balanced
  dsimp only at balanced
  have bound := history.flow.optimal (unpack (names seams prizes) (paint zeros)) ⟨rfl,rfl⟩
  rw [historyArcs_network _ history.graph_eq] at bound
  omega

/-- Recover one joint witness for the complete accumulated seam list. -/
def SeamHistory.threshold (history : SeamHistory seams prizes previous) :
    {t : Thresholds widths // Legal (seams++previous) t ∧ reward prizes t = history.value} := by
  let side := history.flow.run.cut.reached
  have cut : (Network.ofArcs (compile seams prizes).vertexCount ((compile seams prizes).arcs++editArcs seams prizes previous)).cutCost
      side = history.flow.minimum := by
    rw [← history.graph_eq]
    simpa only [historyArcs_network _ history.graph_eq] using history.flow.minimum_exact.symm
  let model := editRead history.retained side history.flow.terminal cut history.top
  refine ⟨model.val,model.property.1,?_⟩
  have balanced := model.property.2.1
  unfold SeamHistory.value
  rw [history.prizeTotal_eq]
  omega

theorem SeamHistory.value_exact (history : SeamHistory seams prizes previous) :
    history.value = (solve (seams++previous) prizes).value := by
  let model := history.threshold
  let fresh := solve (seams++previous) prizes
  have lower := fresh.greatest model.val model.property.1
  rw [model.property.2,← fresh.value_exact] at lower
  have upperCost := history.flow.optimal (unpack (names seams prizes) (paint fresh.threshold)) ⟨rfl,rfl⟩
  rw [historyArcs_network _ history.graph_eq] at upperCost
  have balanced := edit_paint history.retained fresh.threshold fresh.legal
  rw [← history.graph_eq] at balanced
  dsimp only at balanced
  rw [← fresh.value_exact] at balanced
  apply Nat.le_antisymm lower
  unfold SeamHistory.value
  rw [history.prizeTotal_eq]
  omega

/-- Append new named seams, retaining the original residual and adjacency on a separate branch. -/
def SeamHistory.append (history : SeamHistory seams prizes previous) (added : List (Seam widths)) :
    Option (SeamHistory seams prizes (previous++added)) := by
  let fits := added.all fun e => history.vertices.contains (e.src,e.trigger.val+1) &&
    history.vertices.contains (e.dst,e.target.val+1)
  if supported : fits = true then
    have retained : RetainsSeams seams prizes added := (retainsSeams_exact ..).mp (by
      unfold retainsSeams
      rw [← history.vertices_eq]
      exact supported)
    let more := (seamArrows added).map (Arrow.arc history.vertices (history.prizeTotal+1))
    have more_eq : more = editArcs seams prizes added := by simp [more,editArcs,history.vertices_eq,history.prizeTotal_eq]
    have bounded : ∀ a ∈ more, a.bounded history.graph.vertexCount := by
      rw [more_eq,history.graph_eq]
      exact editArcs_bounded seams prizes added retained
    let next := (history.flow.appendSolve more bounded).next
    have shape : historyArcs history.graph seams prizes history.retired previous++more =
        historyArcs history.graph seams prizes history.retired (previous++added) := by
      rw [more_eq,historyArcs,historyArcs,editArcs_append,List.append_assoc]
    exact some ⟨history.graph,history.graph_eq,history.vertices,history.vertices_eq,history.prizeTotal,history.prizeTotal_eq,
      (fun e used => (List.mem_append.mp used).elim (history.retained e) (retained e)),history.retired,shape ▸ next⟩
  else
    exact none

theorem SeamHistory.append_isSome (history : SeamHistory seams prizes previous) (added : List (Seam widths)) :
    (history.append added).isSome = true ↔ RetainsSeams seams prizes added := by
  unfold SeamHistory.append
  dsimp only
  have eq : (added.all fun e => history.vertices.contains (e.src,e.trigger.val+1) &&
    history.vertices.contains (e.dst,e.target.val+1)) = retainsSeams seams prizes added := by
    simp [retainsSeams,history.vertices_eq]
  split
  · rename_i yes
    exact ⟨fun _ => (retainsSeams_exact ..).mp (eq ▸ yes),fun _ => rfl⟩
  · rename_i no
    constructor
    · intro bad
      cases bad
    · intro legal
      exact (no (eq.symm ▸ (retainsSeams_exact ..).mpr legal)).elim

private theorem editArcs_length (seams : List (Seam widths)) (prizes : List (Prize widths)) (extra : List (Seam widths)) :
    (editArcs seams prizes extra).length = extra.length := by simp [editArcs,seamArrows]

private theorem eraseOccurrence_split {α : Type} (xs : List α) (atIdx : Fin xs.length) :
    xs = xs.take atIdx.val ++ xs.get atIdx :: xs.drop (atIdx.val+1) := by
  have drop := List.drop_eq_getElem_cons (l := xs) atIdx.isLt
  exact (List.take_append_drop atIdx.val xs).symm.trans (congrArg (xs.take atIdx.val ++ ·) drop)

private theorem editArcs_erase_capacity (seams : List (Seam widths)) (prizes : List (Prize widths))
    (extra : List (Seam widths)) (pos : Fin extra.length) (fit : RetainsSeams seams prizes extra) (i j : Nat) :
    let n := (compile seams prizes).vertexCount
    (Network.ofArcs n (editArcs seams prizes extra)).capacity i j =
      (Network.ofArcs n (editArcs seams prizes (extra.eraseIdx pos.val))).capacity i j +
        (Network.ofArcs n (editArcs seams prizes [extra.get pos])).capacity i j := by
  let n := (compile seams prizes).vertexCount
  let old := extra.take pos.val
  let tail := extra.drop (pos.val+1)
  have bounded : ∀ a ∈ editArcs seams prizes old, a.bounded n := editArcs_bounded seams prizes old
    (fun e used => fit e (List.mem_of_mem_take used))
  have single : ∀ a ∈ editArcs seams prizes [extra.get pos], a.bounded n := editArcs_bounded seams prizes _
    (fun e used => (List.mem_singleton.mp used).symm ▸ fit _ (List.get_mem extra pos))
  have deleted := List.eraseIdx_eq_take_drop_succ (l := extra) (i := pos.val)
  change (Network.ofArcs n (editArcs seams prizes extra)).capacity i j =
    (Network.ofArcs n (editArcs seams prizes (extra.eraseIdx pos.val))).capacity i j +
      (Network.ofArcs n (editArcs seams prizes [extra.get pos])).capacity i j
  have whole : editArcs seams prizes extra = editArcs seams prizes (old++extra.get pos::tail) :=
    congrArg (editArcs seams prizes) (eraseOccurrence_split extra pos)
  have divided : editArcs seams prizes (extra.get pos :: tail) =
      editArcs seams prizes [extra.get pos] ++ editArcs seams prizes tail := by
    exact editArcs_append seams prizes [extra.get pos] tail
  rw [whole,show extra.eraseIdx pos.val = old++tail from deleted,
    editArcs_append,editArcs_append,divided,
    Network.capacity_ofArcs_append _ _ _ bounded,Network.capacity_ofArcs_append _ _ _ bounded,
    Network.capacity_ofArcs_append _ _ _ single]
  omega

/-- Erase exactly the addressed editable occurrence, preserving the fixed cut-name table.
The list appears only in the types and proof. The runtime payload names the single removed seam. -/
@[inline] def SeamHistory.eraseOccurrence (history : SeamHistory seams prizes previous) (pos : Fin previous.length)
    (selected : Seam widths) (atPos : previous.get pos = selected) :
    SeamHistory seams prizes (previous.eraseIdx pos.val) := by
  let removed := Arrow.arc history.vertices (history.prizeTotal+1)
    (.cut (selected.src,selected.trigger.val+1),.cut (selected.dst,selected.target.val+1))
  have encoded : editArcs seams prizes [previous.get pos] = [removed] := by
    rw [atPos]
    simp [removed,editArcs,seamArrows,history.vertices_eq,history.prizeTotal_eq]
  have retained : RetainsSeams seams prizes (previous.eraseIdx pos.val) :=
    fun e used => history.retained e (List.mem_of_mem_eraseIdx used)
  let edit : DecreaseEdit history.graph.vertexCount (historyArcs history.graph seams prizes history.retired previous)
      (historyArcs history.graph seams prizes (history.retired+1) (previous.eraseIdx pos.val)) := by
    refine ⟨removed,?_,historyArcs_bounded _ history.graph_eq _ retained,?_,?_⟩
    · rw [history.graph_eq]
      have bound := editArcs_bounded seams prizes [previous.get pos]
        (fun e used => (List.mem_singleton.mp used).symm ▸ history.retained _ (List.get_mem previous pos))
      exact bound removed (by rw [encoded]; exact List.mem_cons_self)
    · have size := List.length_eraseIdx_of_lt pos.isLt
      simp only [historyArcs,List.length_append,List.length_replicate,editArcs_length]
      have inside := pos.isLt
      omega
    · intro i j
      simp only [historyArcs_network _ history.graph_eq]
      have base := compile_bounded seams prizes
      rw [← history.graph_eq] at base
      rw [Network.capacity_ofArcs_append _ _ _ base,Network.capacity_ofArcs_append _ _ _ base]
      have divided := editArcs_erase_capacity seams prizes previous pos history.retained i j
      dsimp only at divided
      rw [encoded,← history.graph_eq] at divided
      omega
  let before : Thunk (List WeightedArc) := ⟨historyArcsBefore history.graph seams prizes history.retired previous⟩
  let after : Thunk (List WeightedArc) := ⟨historyArcsAfter history.graph seams prizes history.retired previous pos.val⟩
  let next := Session.decreaseDeferred before after history.flow edit
  exact ⟨history.graph,history.graph_eq,history.vertices,history.vertices_eq,history.prizeTotal,history.prizeTotal_eq,
    retained,history.retired+1,next⟩

/-- Address an editable seam by its current ordinal. Out-of-range ordinals yield no edit. -/
def SeamHistory.eraseAt (history : SeamHistory seams prizes previous) (pos : Nat) :
    Option (SeamHistory seams prizes (previous.eraseIdx pos)) :=
  match found : previous[pos]? with
  | none => none
  | some selected =>
    have inside := (List.getElem?_eq_some_iff.mp found).choose
    have equal := (List.getElem?_eq_some_iff.mp found).choose_spec
    some (history.eraseOccurrence ⟨pos,inside⟩ selected equal)

theorem SeamHistory.eraseAt_isSome (history : SeamHistory seams prizes previous) (pos : Nat) :
    (history.eraseAt pos).isSome = true ↔ pos < previous.length := by
  unfold eraseAt
  split
  · rename_i missing
    simp [List.getElem?_eq_none_iff.mp missing]
  · rename_i selected found
    simp [(List.getElem?_eq_some_iff.mp found).choose]

theorem SeamHistory.eraseOccurrence_mono (history : SeamHistory seams prizes previous) (pos : Fin previous.length)
    (selected : Seam widths) (atPos : previous.get pos = selected) :
    history.value ≤ (history.eraseOccurrence pos selected atPos).value := by
  rw [history.value_exact,SeamHistory.value_exact,Optimum.value_exact,Optimum.value_exact]
  apply (solve (seams++previous.eraseIdx pos.val) prizes).greatest
  intro e used on
  exact (solve (seams++previous) prizes).legal e
    (List.mem_append.mpr ((List.mem_append.mp used).imp id List.mem_of_mem_eraseIdx)) on

/-- Deleting one occurrence of an implication that still appears in the history preserves the optimum. -/
theorem SeamHistory.eraseOccurrence_duplicate (history : SeamHistory seams prizes previous) (pos : Fin previous.length)
    (selected : Seam widths) (atPos : previous.get pos = selected)
    (stillUsed : selected ∈ previous.eraseIdx pos.val) :
    (history.eraseOccurrence pos selected atPos).value = history.value := by
  apply Nat.le_antisymm _ (history.eraseOccurrence_mono pos selected atPos)
  let next := history.eraseOccurrence pos selected atPos
  change next.value ≤ history.value
  rw [next.value_exact,history.value_exact,Optimum.value_exact,Optimum.value_exact]
  let chosen := (solve (seams++previous.eraseIdx pos.val) prizes)
  apply (solve (seams++previous) prizes).greatest
  intro e used
  apply chosen.legal e
  rcases List.mem_append.mp used with fixed | editable
  · exact List.mem_append.mpr (.inl fixed)
  · apply List.mem_append.mpr ∘ Or.inr
    have divides := eraseOccurrence_split previous pos
    rw [divides,atPos,List.mem_append,List.mem_cons] at editable
    rw [List.eraseIdx_eq_take_drop_succ,List.mem_append] at stillUsed ⊢
    rcases editable with left | rfl | right
    · exact .inl left
    · exact stillUsed
    · exact .inr right

/-- Reserve both names of each seam by tautological implications, so the initial seams themselves can be edited. -/
def reserveSeams (initial : List (Seam widths)) : List (Seam widths) :=
  initial.flatMap fun e => [⟨e.src,e.trigger,e.src,e.trigger⟩,⟨e.dst,e.target,e.dst,e.target⟩]

theorem reserveSeams_legal (initial active : List (Seam widths)) (t : Thresholds widths) :
    Legal (reserveSeams initial++active) t ↔ Legal active t := by
  constructor
  · exact fun legal e used => legal e (List.mem_append.mpr (.inr used))
  · intro legal e used
    rcases List.mem_append.mp used with reserved | live
    · simp only [reserveSeams,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at reserved
      rcases reserved with ⟨a,_,rfl | rfl⟩ <;> exact id
    · exact legal e live

theorem reserveSeams_retains (initial : List (Seam widths)) (prizes : List (Prize widths)) :
    RetainsSeams (reserveSeams initial) prizes initial := by
  intro e used
  have first : (⟨e.src,e.trigger,e.src,e.trigger⟩ : Seam widths) ∈ reserveSeams initial :=
    List.mem_flatMap.mpr ⟨e,used,List.mem_cons_self⟩
  have second : (⟨e.dst,e.target,e.dst,e.target⟩ : Seam widths) ∈ reserveSeams initial :=
    List.mem_flatMap.mpr ⟨e,used,List.mem_cons_of_mem _ List.mem_cons_self⟩
  exact ⟨trigger_mem _ prizes ⟨e.src,e.trigger,e.src,e.trigger⟩ first,
    trigger_mem _ prizes ⟨e.dst,e.target,e.dst,e.target⟩ second⟩

/-- Initialize an editable history in which every initial seam is addressable as an occurrence. -/
def prepareEditableHistory (initial : List (Seam widths)) (prizes : List (Prize widths)) :
    SeamHistory (reserveSeams initial) prizes initial := by
  let base := prepareHistory (reserveSeams initial) prizes
  let next := base.append initial
  exact next.get ((base.append_isSome initial).mpr (reserveSeams_retains initial prizes))

theorem SeamHistory.reservedValue_exact (initial : List (Seam widths))
    (history : SeamHistory (reserveSeams initial) prizes previous) : history.value = (solve previous prizes).value := by
  rw [history.value_exact,Optimum.value_exact,Optimum.value_exact]
  apply Nat.le_antisymm
  · exact (solve previous prizes).greatest _ ((reserveSeams_legal ..).mp (solve _ prizes).legal)
  · exact (solve (reserveSeams initial++previous) prizes).greatest _ ((reserveSeams_legal ..).mpr (solve _ prizes).legal)

open FiniteCapacityFlow.CutReuse (bridgeArcs SourceSide)

abbrev CutGap (seams : List (Seam widths)) (prizes : List (Prize widths)) := NameGap (names seams prizes)

theorem CutGap.fresh (gap : CutGap seams prizes) : (gap.lane,gap.middle) ∉ names seams prizes :=
  NameGap.fresh gap

/-- Check a proposed bracket by reading the cached names on its track. -/
def SeamHistory.checkCutGap (history : SeamHistory seams prizes previous) (lane : Fin m) (middle lower upper : Nat) :
    Option (CutGap seams prizes) := by
  change Option (NameGap (names seams prizes))
  exact history.vertices_eq ▸ NameGap.check history.vertices lane middle lower upper

private def CutGap.links (history : SeamHistory seams prizes previous) (gap : CutGap seams prizes) : List WeightedArc :=
  bridgeArcs history.graph.vertexCount ((Node.cut (gap.lane,gap.lower)).index history.vertices)
    ((Node.cut (gap.lane,gap.upper)).index history.vertices) (history.prizeTotal+1)

private theorem SeamHistory.name_bound (history : SeamHistory seams prizes previous) {name : CutName m}
    (used : name ∈ names seams prizes) : (Node.cut name).index history.vertices < history.graph.vertexCount := by
  rw [history.graph_eq,history.vertices_eq]
  exact Node.index_lt used

private theorem CutGap.links_bounded (history : SeamHistory seams prizes previous) (gap : CutGap seams prizes) :
    ∀ a ∈ gap.links history, a.bounded (history.graph.vertexCount+1) := by
  intro a used
  simp only [CutGap.links,bridgeArcs,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact ⟨Nat.lt.step (history.name_bound gap.lower_mem),Nat.lt_succ_self _⟩
  · exact ⟨Nat.lt_succ_self _,Nat.lt.step (history.name_bound gap.upper_mem)⟩

private def CutGap.index (history : SeamHistory seams prizes previous) (gap : CutGap seams prizes) (name : CutName m) :
    Nat :=
  if name = (gap.lane,gap.middle) then history.graph.vertexCount else (Node.cut name).index history.vertices

private theorem CutGap.index_old (history : SeamHistory seams prizes previous) (gap : CutGap seams prizes)
    {name : CutName m} (used : name ∈ names seams prizes) :
    gap.index history name = (Node.cut name).index history.vertices := by
  have different : name ≠ (gap.lane,gap.middle) := by
    intro same
    rw [same] at used
    exact gap.fresh used
  simp only [CutGap.index,if_neg different]

/-- A seam can be added if both of its endpoints already have addresses, including the one new cutoff. -/
def CutGap.Ready (gap : CutGap seams prizes) (more : List (Seam widths)) : Prop :=
  ∀ e ∈ more,
    ((e.src,e.trigger.val+1) = (gap.lane,gap.middle) ∨ (e.src,e.trigger.val+1) ∈ names seams prizes) ∧
    ((e.dst,e.target.val+1) = (gap.lane,gap.middle) ∨ (e.dst,e.target.val+1) ∈ names seams prizes)

private def CutGap.seamArc (history : SeamHistory seams prizes previous) (gap : CutGap seams prizes)
    (e : Seam widths) : WeightedArc :=
  ⟨gap.index history (e.src,e.trigger.val+1),gap.index history (e.dst,e.target.val+1),history.prizeTotal+1⟩

private theorem CutGap.seamArcs_bounded (history : SeamHistory seams prizes previous) (gap : CutGap seams prizes)
    {added : List (Seam widths)} (ready : gap.Ready added) :
    ∀ a ∈ added.map (gap.seamArc history), a.bounded (history.graph.vertexCount+1) := by
  have bound (p : CutName m) (fits : p = (gap.lane,gap.middle) ∨ p ∈ names seams prizes) :
      gap.index history p < history.graph.vertexCount+1 := by
    rcases fits with rfl | named
    · simp [CutGap.index]
    · rw [gap.index_old history named]
      exact Nat.lt.step (history.name_bound named)
  intro a used
  obtain ⟨e,present,rfl⟩ := List.mem_map.mp used
  have fits := ready e present
  exact ⟨bound _ fits.1,bound _ fits.2⟩

/-- A history with one freshly addressed cut. The old implication shortcut is kept as a redundant arc. -/
structure RefinedHistory (history : SeamHistory seams prizes previous) (gap : CutGap seams prizes)
    (added : List (Seam widths)) where
  ready : gap.Ready added
  flow : Session (history.graph.vertexCount+1)
    ((historyArcs history.graph seams prizes history.retired previous++gap.links history)++
      added.map (gap.seamArc history)) 0 1

private def castSession {n source sink : Nat} {a b : List WeightedArc} (eq : a = b)
    (flow : Session n a source sink) : Session n b source sink := eq ▸ flow

private theorem castSession_minimum {n source sink : Nat} {a b : List WeightedArc} (eq : a = b)
    (flow : Session n a source sink) : (castSession eq flow).minimum = flow.minimum := by
  cases eq
  rfl

private theorem castSession_rounds {n source sink : Nat} {a b : List WeightedArc} (eq : a = b)
    (flow : Session n a source sink) : (castSession eq flow).run.augmentations = flow.run.augmentations := by
  cases eq
  rfl

private theorem SeamHistory.refine_obeys (history : SeamHistory seams prizes previous) (gap : CutGap seams prizes) :
    history.flow.run.cut.reached ((Node.cut (gap.lane,gap.lower)).index history.vertices) = true →
      history.flow.run.cut.reached ((Node.cut (gap.lane,gap.upper)).index history.vertices) = true := by
  let side := history.flow.run.cut.reached
  have cost : (Network.ofArcs (compile seams prizes).vertexCount
      ((compile seams prizes).arcs++editArcs seams prizes previous)).cutCost side = history.flow.minimum := by
    rw [← history.graph_eq]
    simpa only [historyArcs_network _ history.graph_eq] using history.flow.minimum_exact.symm
  let model := editRead history.retained side history.flow.terminal cost history.top
  change side ((Node.cut (gap.lane,gap.lower)).index history.vertices) = true →
    side ((Node.cut (gap.lane,gap.upper)).index history.vertices) = true
  rw [history.vertices_eq]
  intro on
  have lower := (model.property.2.2.1 _ _ gap.lower_mem).mp on
  have l := gap.lower_lt
  have h := gap.upper_gt
  exact (model.property.2.2.1 _ _ gap.upper_mem).mpr (by omega)

/-- Insert a fresh cut after the existing addresses without reallocating old capacity slots. -/
def SeamHistory.refine (history : SeamHistory seams prizes previous) (gap : CutGap seams prizes) :
    RefinedHistory history gap [] := by
  let flow := history.flow.bridgeClosed ((Node.cut (gap.lane,gap.lower)).index history.vertices)
    ((Node.cut (gap.lane,gap.upper)).index history.vertices) (history.prizeTotal+1)
    (history.name_bound gap.lower_mem) (history.name_bound gap.upper_mem) (history.refine_obeys gap)
  have lengthen : historyArcs history.graph seams prizes history.retired previous++gap.links history =
      (historyArcs history.graph seams prizes history.retired previous++gap.links history)++
        [].map (gap.seamArc history) := by simp
  exact ⟨by simp [CutGap.Ready],castSession lengthen flow⟩

def RefinedHistory.value {history : SeamHistory seams prizes previous} {gap : CutGap seams prizes}
    {added : List (Seam widths)} (state : RefinedHistory history gap added) : Nat :=
  history.prizeTotal - state.flow.minimum

/-- The original indices remain available; an inserted coordinate has the old vertex count as its address. -/
def RefinedHistory.address {history : SeamHistory seams prizes previous} {gap : CutGap seams prizes}
    {added : List (Seam widths)} (_state : RefinedHistory history gap added) : CutName m → Nat :=
  gap.index history

theorem RefinedHistory.address_inserted {history : SeamHistory seams prizes previous} {gap : CutGap seams prizes}
    {added : List (Seam widths)} (state : RefinedHistory history gap added) :
    state.address (gap.lane,gap.middle) = history.graph.vertexCount := by simp [address,CutGap.index]

theorem RefinedHistory.address_retained {history : SeamHistory seams prizes previous} {gap : CutGap seams prizes}
    {added : List (Seam widths)} (state : RefinedHistory history gap added) {name : CutName m}
    (present : name ∈ history.vertices) :
    state.address name = history.vertices.idxOf name + 2 :=
  gap.index_old history (history.vertices_eq ▸ present)

private theorem SeamHistory.refine_keeps (history : SeamHistory seams prizes previous) (gap : CutGap seams prizes) :
    (history.refine gap).flow.minimum = history.flow.minimum ∧ (history.refine gap).flow.run.augmentations = 0 := by
  exact ⟨castSession_minimum ..,castSession_rounds ..⟩

theorem SeamHistory.refine_value (history : SeamHistory seams prizes previous) (gap : CutGap seams prizes) :
    (history.refine gap).value = history.value :=
  congrArg (history.prizeTotal - ·) (history.refine_keeps gap).1

theorem SeamHistory.refine_rounds (history : SeamHistory seams prizes previous) (gap : CutGap seams prizes) :
    (history.refine gap).flow.run.augmentations = 0 := (history.refine_keeps gap).2

/-- Append seams that may use the new coordinate. The old graph and its names remain shared. -/
def RefinedHistory.append {history : SeamHistory seams prizes previous} {gap : CutGap seams prizes}
    {added : List (Seam widths)} (state : RefinedHistory history gap added) (more : List (Seam widths)) :
    Option (RefinedHistory history gap (added++more)) := by
  let has := fun name => name == (gap.lane,gap.middle) || history.vertices.contains name
  let fits := more.all fun e => has (e.src,e.trigger.val+1) && has (e.dst,e.target.val+1)
  if yes : fits = true then
    have ready : gap.Ready more := by simpa [fits,has,CutGap.Ready,List.all_eq_true,history.vertices_eq] using yes
    let run := (state.flow.appendSolve (more.map (gap.seamArc history)) (gap.seamArcs_bounded history ready)).next
    have changeArcs : ((historyArcs history.graph seams prizes history.retired previous ++ gap.links history) ++
      added.map (gap.seamArc history)) ++ more.map (gap.seamArc history) =
      (historyArcs history.graph seams prizes history.retired previous ++ gap.links history) ++
        (added++more).map (gap.seamArc history) := by rw [List.map_append,List.append_assoc]
    exact some ⟨fun e used => (List.mem_append.mp used).elim (state.ready e) (ready e),changeArcs ▸ run⟩
  else exact none

theorem RefinedHistory.append_isSome {history : SeamHistory seams prizes previous} {gap : CutGap seams prizes}
    {added : List (Seam widths)} (state : RefinedHistory history gap added) (more : List (Seam widths)) :
    (state.append more).isSome = true ↔ gap.Ready more := by
  unfold RefinedHistory.append
  dsimp only
  split
  · rename_i yes
    simpa [CutGap.Ready,List.all_eq_true,history.vertices_eq] using yes
  · rename_i no
    constructor
    · intro impossible
      cases impossible
    · intro ready
      exact False.elim (no (by simpa [CutGap.Ready,List.all_eq_true,history.vertices_eq] using ready))

private def NameGap.fitBit {known : List (CutName m)} (gap : NameGap known) (t : Thresholds widths) (high : Bool)
    (bound : gap.upper ≤ widths gap.lane+1) : Thresholds widths :=
  fun i => if atLane : i = gap.lane then
    let v := if high then min (t i).val (gap.middle-1) else max (t i).val gap.middle
    ⟨v,by
      have original := (t i).isLt
      have strictly := gap.upper_gt
      subst i
      dsimp only [v]
      split
      · exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) original
      · exact Nat.max_lt.mpr ⟨original,by omega⟩⟩
  else t i

private theorem NameGap.fitBit_new {known : List (CutName m)} (gap : NameGap known) (t : Thresholds widths) (high : Bool)
    (bound : gap.upper ≤ widths gap.lane+1) : high = true ↔ (gap.fitBit t high bound gap.lane).val < gap.middle := by
  have pos := gap.lower_lt
  cases high <;> simp [NameGap.fitBit] <;> omega

private theorem NameGap.fitBit_old {known : List (CutName m)} (gap : NameGap known) (t : Thresholds widths) (high : Bool)
    (bound : gap.upper ≤ widths gap.lane+1)
    (towardsUpper : high = true → (t gap.lane).val < gap.upper)
    (fromLower : (t gap.lane).val < gap.lower → high = true)
    (i : Fin m) (p : Nat) (used : (i,p) ∈ known) :
    (gap.fitBit t high bound i).val < p ↔ (t i).val < p := by
  by_cases lane : i = gap.lane
  · subst i
    have outside := gap.noInterior p used
    have left := gap.lower_lt
    have right := gap.upper_gt
    cases high <;> simp [NameGap.fitBit] at towardsUpper fromLower ⊢ <;> omega
  · simp [NameGap.fitBit,lane]

private theorem legal_of_name_agreement (t : Thresholds widths) (u : Thresholds widths)
    (agrees : ∀ i p, (i,p) ∈ names seams prizes → ((u i).val < p ↔ (t i).val < p))
    (retained : RetainsSeams seams prizes previous) (legal : Legal (seams++previous) t) :
    Legal (seams++previous) u := by
  intro e used fromOn
  have both : (e.src,e.trigger.val+1) ∈ names seams prizes ∧ (e.dst,e.target.val+1) ∈ names seams prizes :=
    (List.mem_append.mp used).elim (fun h => ⟨trigger_mem seams prizes e h,target_mem seams prizes e h⟩) (retained e)
  exact Nat.le_of_lt_succ ((agrees _ _ both.2).mpr
    (Nat.lt_succ_of_le (legal e used (Nat.le_of_lt_succ ((agrees _ _ both.1).mp (Nat.lt_succ_of_le fromOn))))))

private theorem reward_of_name_agreement (t : Thresholds widths) (u : Thresholds widths)
    (agrees : ∀ i p, (i,p) ∈ names seams prizes → ((u i).val < p ↔ (t i).val < p)) :
    reward prizes u = reward prizes t := by
  unfold reward
  apply congrArg List.sum
  apply List.map_congr_left
  intro a used
  unfold Prize.earned
  have lo := agrees _ _ (lower_mem seams prizes a used)
  have hi := agrees _ _ (upper_mem seams prizes a used)
  by_cases outside : a.lo ≤ (t a.lane).val ∧ (t a.lane).val < a.hi
  · rw [if_pos outside,if_pos ⟨by omega,hi.mpr outside.2⟩]
  · rw [if_neg outside]
    exact if_neg (fun h => outside ⟨by omega,hi.mp h.2⟩)

private theorem RefinedHistory.cut_parts {history : SeamHistory seams prizes previous} {gap : CutGap seams prizes}
    {added : List (Seam widths)} (state : RefinedHistory history gap added) (side : Nat → Bool) :
    (Network.ofArcs (history.graph.vertexCount+1)
      ((historyArcs history.graph seams prizes history.retired previous++gap.links history)++
        added.map (gap.seamArc history))).cutCost side =
      (Network.ofArcs history.graph.vertexCount (history.graph.arcs++editArcs seams prizes previous)).cutCost side +
        ((gap.links history ++ added.map (gap.seamArc history)).map (·.crossing side)).sum := by
  let old := historyArcs history.graph seams prizes history.retired previous
  let links := gap.links history
  let fresh := added.map (gap.seamArc history)
  have oldBound : ∀ a ∈ old, a.bounded (history.graph.vertexCount+1) := fun a used =>
    let inside := history.flow.bounded a used
    ⟨Nat.lt.step inside.1,Nat.lt.step inside.2⟩
  have moreBound : ∀ a ∈ links++fresh, a.bounded (history.graph.vertexCount+1) := fun a used =>
    (List.mem_append.mp used).elim (gap.links_bounded history a) (gap.seamArcs_bounded history state.ready a)
  change (Network.ofArcs _ ((old++links)++fresh)).cutCost side = _
  rw [List.append_assoc,Network.cutCost_append _ _ _ oldBound moreBound,
    Network.cutCost_ofArcs _ _ moreBound,Network.cutCost_ofArcs _ _ oldBound,
    ← Network.cutCost_ofArcs _ _ history.flow.bounded,historyArcs_network _ history.graph_eq]

private theorem RefinedHistory.paint_cost {history : SeamHistory seams prizes previous} {gap : CutGap seams prizes}
    {added : List (Seam widths)} (state : RefinedHistory history gap added) (t : Thresholds widths)
    (legal : Legal ((seams++previous)++added) t) :
    let side := fun i => if i = history.graph.vertexCount then decide ((t gap.lane).val < gap.middle)
      else unpack (names seams prizes) (paint t) i
    (Network.ofArcs (history.graph.vertexCount+1)
      ((historyArcs history.graph seams prizes history.retired previous++gap.links history)++
        added.map (gap.seamArc history))).cutCost side + reward prizes t = history.prizeTotal := by
  let prior := unpack (names seams prizes) (paint t)
  let side := fun i => if i = history.graph.vertexCount then decide ((t gap.lane).val < gap.middle) else prior i
  have unchanged (name : CutName m) (present : name ∈ names seams prizes) :
      side ((Node.cut name).index history.vertices) = decide ((t name.1).val < name.2) := by
    rw [show side ((Node.cut name).index history.vertices) = prior ((Node.cut name).index history.vertices)
      from if_neg (Nat.ne_of_lt (history.name_bound present)),history.vertices_eq]
    exact unpack_exact _ _ present
  have exactIndex (name : CutName m) (present : name = (gap.lane,gap.middle) ∨ name ∈ names seams prizes) :
      side (gap.index history name) = decide ((t name.1).val < name.2) := by
    rcases present with rfl | old
    · simp [CutGap.index,side]
    · rw [gap.index_old history old]
      exact unchanged _ old
  have oldLegal : Legal (seams++previous) t := fun e used => legal e (List.mem_append.mpr (.inl used))
  have oldFit : ∀ a ∈ history.graph.arcs++editArcs seams prizes previous, a.bounded history.graph.vertexCount := by
    rw [history.graph_eq]
    exact fun a used => (List.mem_append.mp used).elim (compile_bounded seams prizes a)
      (editArcs_bounded seams prizes previous history.retained a)
  have priorCost := edit_paint history.retained t oldLegal
  dsimp only at priorCost
  rw [← history.graph_eq] at priorCost
  have unchangedCost :
      (Network.ofArcs history.graph.vertexCount (history.graph.arcs++editArcs seams prizes previous)).cutCost side =
        (Network.ofArcs history.graph.vertexCount (history.graph.arcs++editArcs seams prizes previous)).cutCost prior := by
    rw [Network.cutCost_ofArcs _ _ oldFit,Network.cutCost_ofArcs _ _ oldFit]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a used
    have fits := oldFit a used
    simp [WeightedArc.crossing,side,Nat.ne_of_lt fits.1,Nat.ne_of_lt fits.2]
  have linksZero : ∀ a ∈ gap.links history, a.crossing side = 0 := by
    intro a used
    simp only [CutGap.links,bridgeArcs,List.mem_cons,List.not_mem_nil,or_false] at used
    have lower := unchanged (gap.lane,gap.lower) gap.lower_mem
    have upper := unchanged (gap.lane,gap.upper) gap.upper_mem
    have fresh : side history.graph.vertexCount = decide ((t gap.lane).val < gap.middle) := by simp [side]
    rcases used with rfl | rfl
    · have ordered := gap.lower_lt
      simp [WeightedArc.crossing,lower,fresh]
      omega
    · have ordered := gap.upper_gt
      simp [WeightedArc.crossing,upper,fresh]
      omega
  have seamsZero : ∀ a ∈ added.map (gap.seamArc history), a.crossing side = 0 := by
    intro a used
    obtain ⟨e,present,rfl⟩ := List.mem_map.mp used
    have well := state.ready e present
    have obey := legal e (List.mem_append.mpr (.inr present))
    unfold WeightedArc.crossing
    simp only [CutGap.seamArc,exactIndex _ well.1,exactIndex _ well.2]
    by_cases on : (t e.src).val < e.trigger.val+1
    · have next : (t e.dst).val ≤ e.target.val := obey (Nat.le_of_lt_succ on)
      simp [on,Nat.lt_succ_of_le next]
    · simp [on]
  have vanish : ((gap.links history ++ added.map (gap.seamArc history)).map (·.crossing side)).sum = 0 := by
    have all (a : WeightedArc) (used : a ∈ gap.links history ++ added.map (gap.seamArc history)) :
        a.crossing side = 0 := (List.mem_append.mp used).elim (linksZero a) (seamsZero a)
    rw [List.map_congr_left all]
    induction gap.links history ++ added.map (gap.seamArc history) with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  change (Network.ofArcs _ _).cutCost side + reward prizes t = history.prizeTotal
  rw [state.cut_parts,unchangedCost,vanish,Nat.add_zero,history.prizeTotal_eq]
  exact priorCost

private theorem RefinedHistory.top {history : SeamHistory seams prizes previous} {gap : CutGap seams prizes}
    {added : List (Seam widths)} (state : RefinedHistory history gap added) :
    state.flow.minimum ≤ history.prizeTotal := by
  let zeros := EndpointSignatures.zeros widths
  let side := fun i => if i = history.graph.vertexCount then decide ((zeros gap.lane).val < gap.middle)
    else unpack (names seams prizes) (paint zeros) i
  have h0 : 0 < history.graph.vertexCount := history.flow.sourceBound
  have h1 : 1 < history.graph.vertexCount := history.flow.sinkBound
  have valid : SourceSide 0 1 side := ⟨by simp [side,Nat.ne_of_lt h0,unpack,paint],
    by simp [side,Nat.ne_of_lt h1,unpack,paint]⟩
  have upper := state.flow.optimal side valid
  have cost := state.paint_cost zeros (EndpointSignatures.zeros_legal _)
  change (Network.ofArcs _ _).cutCost side + reward prizes zeros = history.prizeTotal at cost
  omega

/-- Decode one joint maximizing threshold vector after the refinement and all subsequent seams. -/
def RefinedHistory.threshold {history : SeamHistory seams prizes previous} {gap : CutGap seams prizes}
    {added : List (Seam widths)} (state : RefinedHistory history gap added) :
    {t : Thresholds widths // Legal ((seams++previous)++added) t ∧ reward prizes t = state.value} := by
  let side := state.flow.run.cut.reached
  let rest := gap.links history ++ added.map (gap.seamArc history)
  let oldCost := (Network.ofArcs history.graph.vertexCount (history.graph.arcs++editArcs seams prizes previous)).cutCost side
  let newCost := (rest.map (·.crossing side)).sum
  have pieces : state.flow.minimum = oldCost+newCost := state.flow.minimum_exact.trans (state.cut_parts side)
  have upper := state.top
  have clean (a : WeightedArc) (used : a ∈ rest) : a.capacity = history.prizeTotal+1 := by
    rcases List.mem_append.mp used with inLink | inSeams
    · simp only [CutGap.links,bridgeArcs,List.mem_cons,List.not_mem_nil,or_false] at inLink
      rcases inLink with rfl | rfl <;> rfl
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp inSeams
      rfl
  have respects (a : WeightedArc) (used : a ∈ rest) (on : side a.tail = true) : side a.head = true := by
    cases atHead : side a.head
    · have charge : a.crossing side = history.prizeTotal+1 := by
        simp [WeightedArc.crossing,on,atHead,clean a used]
      have share : a.crossing side ≤ newCost := by
        have bound (costs : List Nat) (x : Nat) : x ∈ costs → x ≤ costs.sum := by
          induction costs with
          | nil => simp
          | cons first later ih =>
            intro here
            rcases List.mem_cons.mp here with rfl | member
            · exact Nat.le_add_right x later.sum
            · exact Nat.le_trans (ih member) (Nat.le_add_left _ _)
        exact bound _ _ (List.mem_map_of_mem used)
      omega
    · rfl
  have noCost : newCost = 0 := by
    have zeros (a : WeightedArc) (used : a ∈ rest) : a.crossing side = 0 := by
      cases left : side a.tail
      · simp [WeightedArc.crossing,left]
      · simp [WeightedArc.crossing,left,respects a used left]
    unfold newCost
    rw [List.map_congr_left zeros]
    induction rest with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  have originalCost : (Network.ofArcs (compile seams prizes).vertexCount
      ((compile seams prizes).arcs++editArcs seams prizes previous)).cutCost side = state.flow.minimum := by
    rw [← history.graph_eq]
    change oldCost = state.flow.minimum
    omega
  have originalBound : state.flow.minimum ≤ totalPrize prizes := by simpa [history.prizeTotal_eq] using upper
  let model := editRead history.retained side state.flow.terminal originalCost originalBound
  let high := side history.graph.vertexCount
  have cap : gap.upper ≤ widths gap.lane+1 := names_bound seams prizes _ gap.upper_mem
  let u := gap.fitBit model.val high cap
  have agrees (i p) (used : (i,p) ∈ names seams prizes) :
      side ((Node.cut (i,p)).index history.vertices) = true ↔ (model.val i).val < p := by
    rw [history.vertices_eq]
    exact model.property.2.2.1 i p used
  let left : WeightedArc := ⟨(Node.cut (gap.lane,gap.lower)).index history.vertices,history.graph.vertexCount,history.prizeTotal+1⟩
  let right : WeightedArc := ⟨history.graph.vertexCount,(Node.cut (gap.lane,gap.upper)).index history.vertices,history.prizeTotal+1⟩
  have leftUsed : left ∈ rest := List.mem_append.mpr (.inl List.mem_cons_self)
  have rightUsed : right ∈ rest := List.mem_append.mpr (.inl (List.mem_cons_of_mem _ List.mem_cons_self))
  have changeModel : ∀ i p, (i,p) ∈ names seams prizes → ((u i).val < p ↔ (model.val i).val < p) :=
    gap.fitBit_old _ _ cap (fun on => (agrees _ _ gap.upper_mem).mp (respects right rightUsed on))
      (fun hit => respects left leftUsed ((agrees _ _ gap.lower_mem).mpr hit))
  have preserves := reward_of_name_agreement model.val u changeModel
  have balance := model.property.2.1
  have freshReads (i p) (used : (i,p) = (gap.lane,gap.middle) ∨ (i,p) ∈ names seams prizes) :
      side (gap.index history (i,p)) = true ↔ (u i).val < p := by
    rcases used with equal | old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
      rw [CutGap.index,if_pos rfl]
      exact gap.fitBit_new model.val high cap
    · rw [gap.index_old history old,changeModel i p old]
      exact agrees i p old
  refine ⟨u,?_,?_⟩
  · intro e used fromOn
    rcases List.mem_append.mp used with former | live
    · exact legal_of_name_agreement model.val u changeModel history.retained model.property.1 e former fromOn
    · have access := state.ready e live
      have edge := respects (gap.seamArc history e)
        (List.mem_append.mpr (.inr (List.mem_map_of_mem live)))
      exact Nat.le_of_lt_succ ((freshReads _ _ access.2).mp
        (edge ((freshReads _ _ access.1).mpr (Nat.lt_succ_of_le fromOn))))
  · unfold RefinedHistory.value
    rw [history.prizeTotal_eq,preserves]
    omega

theorem RefinedHistory.value_exact {history : SeamHistory seams prizes previous} {gap : CutGap seams prizes}
    {added : List (Seam widths)} (state : RefinedHistory history gap added) :
    state.value = (solve ((seams++previous)++added) prizes).value := by
  let model := state.threshold
  let fresh := solve ((seams++previous)++added) prizes
  have upper := fresh.greatest model.val model.property.1
  rw [model.property.2,← fresh.value_exact] at upper
  let side := fun i => if i = history.graph.vertexCount then decide ((fresh.threshold gap.lane).val < gap.middle)
    else unpack (names seams prizes) (paint fresh.threshold) i
  have h0 : 0 < history.graph.vertexCount := history.flow.sourceBound
  have h1 : 1 < history.graph.vertexCount := history.flow.sinkBound
  have legal : SourceSide 0 1 side := ⟨by simp [side,Nat.ne_of_lt h0,unpack,paint],
    by simp [side,Nat.ne_of_lt h1,unpack,paint]⟩
  have minimum := state.flow.optimal side legal
  have cost := state.paint_cost fresh.threshold fresh.legal
  change (Network.ofArcs _ _).cutCost side + reward prizes fresh.threshold = history.prizeTotal at cost
  rw [← fresh.value_exact] at cost
  apply Nat.le_antisymm upper
  change fresh.value ≤ history.prizeTotal-state.flow.minimum
  omega

private abbrev arcCost (arcs : List WeightedArc) (side : Nat → Bool) : Nat :=
  (arcs.map (·.crossing side)).sum

private theorem arcCost_append (old added : List WeightedArc) (side : Nat → Bool) :
    arcCost (old++added) side = arcCost old side+arcCost added side := by
  induction old with
  | nil => simp [arcCost]
  | cons a rest ih =>
    change a.crossing side + arcCost (rest++added) side = _
    rw [ih]
    exact (Nat.add_assoc ..).symm

private theorem arcCost_zero {arcs : List WeightedArc} {side : Nat → Bool}
    (obeys : ∀ a ∈ arcs, side a.tail = true → side a.head = true) : arcCost arcs side = 0 := by
  have noCross (a : WeightedArc) (used : a ∈ arcs) : a.crossing side = 0 := by
    cases tail : side a.tail
    · simp [WeightedArc.crossing,tail]
    · simp [WeightedArc.crossing,tail,obeys a used tail]
  unfold arcCost
  rw [List.map_congr_left noCross]
  have empty (xs : List WeightedArc) : (xs.map (fun _ => (0 : Nat))).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  exact empty arcs

private theorem arcCost_charge (arcs : List WeightedArc) (side : Nat → Bool) (a : WeightedArc)
    (used : a ∈ arcs) : a.crossing side ≤ arcCost arcs side := by
  induction arcs with
  | nil => contradiction
  | cons b rest ih =>
    rcases List.mem_cons.mp used with rfl | later
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih later) (Nat.le_add_left ..)

private theorem arcCost_obeys {arcs : List WeightedArc} {side : Nat → Bool} {total : Nat}
    (bound : arcCost arcs side ≤ total) (hard : ∀ a ∈ arcs, a.capacity = total+1) :
    ∀ a ∈ arcs, side a.tail = true → side a.head = true := by
  intro a used on
  cases atHead : side a.head
  · have charge := arcCost_charge arcs side a used
    simp [WeightedArc.crossing,on,atHead,hard a used] at charge
    omega
  · rfl

private theorem arcCost_congr {arcs : List WeightedArc} {side painted : Nat → Bool}
    (same : ∀ a ∈ arcs, side a.tail = painted a.tail ∧ side a.head = painted a.head) :
    arcCost arcs side = arcCost arcs painted := by
  unfold arcCost
  apply congrArg List.sum
  apply List.map_congr_left
  intro a used
  simp [WeightedArc.crossing,(same a used).1,(same a used).2]

/-- Cut names include the lane identity. Satisfying a seam refers to its two named tests. -/
def NamedSeams (keys : List (CutName m)) (active : List (Seam widths)) : Prop :=
  ∀ e ∈ active, (e.src,e.trigger.val+1) ∈ keys ∧ (e.dst,e.target.val+1) ∈ keys

private abbrev CutReading (keys : List (CutName m)) (address : CutName m → Nat)
    (side : Nat → Bool) (t : Thresholds widths) : Prop :=
  ∀ p ∈ keys, side (address p) = true ↔ (t p.1).val < p.2

private abbrev NamedThreshold (keys : List (CutName m)) (t : Thresholds widths) : Prop :=
  ∀ i, (i,(t i).val) ∈ keys

private theorem NameGap.fitBit_named {known : List (CutName m)} (gap : NameGap known) (t : Thresholds widths)
    (high : Bool) (bound : gap.upper ≤ widths gap.lane+1) (named : NamedThreshold known t)
    (below : high = true → (t gap.lane).val < gap.upper) :
    NamedThreshold ((gap.lane,gap.middle)::known) (gap.fitBit t high bound) := by
  intro i
  by_cases same : i = gap.lane
  · subst i
    have outside := gap.noInterior _ (named gap.lane)
    have lower := gap.lower_lt
    cases high with
    | false =>
      by_cases enough : gap.middle ≤ (t gap.lane).val
      · simp [NameGap.fitBit,Nat.max_eq_left enough,named]
      · simp [NameGap.fitBit,Nat.max_eq_right (Nat.le_of_not_ge enough)]
    | true =>
      have cap := below rfl
      have keep : (t gap.lane).val ≤ gap.middle-1 := by omega
      simp [NameGap.fitBit,Nat.min_eq_left keep,named]
  · simpa [NameGap.fitBit,same] using (List.mem_cons_of_mem (gap.lane,gap.middle) (named i))

private theorem NamedSeams.legal_of_reads {keys : List (CutName m)} {active : List (Seam widths)}
    (named : NamedSeams keys active) {t u : Thresholds widths}
    (agrees : ∀ p ∈ keys, ((u p.1).val < p.2 ↔ (t p.1).val < p.2)) (legal : Legal active t) : Legal active u := by
  intro e used fromOn
  have ports := named e used
  exact Nat.le_of_lt_succ ((agrees _ ports.2).mpr
    (Nat.lt_succ_of_le (legal e used (Nat.le_of_lt_succ ((agrees _ ports.1).mp (Nat.lt_succ_of_le fromOn))))))

/-- A finite sparse checkpoint with a total decoder for every sufficiently cheap terminal cut.
The semantic arc list is suspended. Its edges are already represented by the sparse flow and rows. -/
structure NamedSession (original : List (Seam widths)) (prizes : List (Prize widths))
    (active : List (Seam widths)) where
  size : Nat
  keys : List (CutName m)
  address : CutName m → Nat
  originalKeys : ∀ p ∈ names original prizes, p ∈ keys
  cutBound : ∀ p ∈ keys, p.2 ≤ widths p.1+1
  addressBound : ∀ p ∈ keys, address p < size
  addressIdentity : ∀ p ∈ keys, ∀ q ∈ keys, address p = address q → p = q
  named : NamedSeams keys active
  total : Nat
  total_eq : total = totalPrize prizes
  arcs : Unit → List WeightedArc
  flow : Session size (arcs ()) 0 1
  serialize : ∀ t : Thresholds widths, Legal active t → ∃ side : Nat → Bool,
    SourceSide 0 1 side ∧ CutReading keys address side t ∧ arcCost (arcs ()) side+reward prizes t = total
  deserialize : ∀ side : Nat → Bool, SourceSide 0 1 side → arcCost (arcs ()) side ≤ total →
    {t : Thresholds widths // Legal active t ∧ CutReading keys address side t ∧
      (arcCost (arcs ()) side+reward prizes t = total) ∧ NamedThreshold keys t}

/-- Start a recursively editable branch from a fixed-name checkpoint, sharing its solved flow. -/
def SeamHistory.toNamed (history : SeamHistory seams prizes previous) : NamedSession seams prizes (seams++previous) := by
  let known := history.vertices
  let addr := fun p => (Node.cut p).index known
  let arcs := historyArcsBefore history.graph seams prizes history.retired previous
  have named : NamedSeams known (seams++previous) := by
    intro e used
    dsimp only [known]
    rw [history.vertices_eq]
    exact (List.mem_append.mp used).elim (fun h => ⟨trigger_mem seams prizes e h,target_mem seams prizes e h⟩)
      (history.retained e)
  have cost (side : Nat → Bool) : arcCost (arcs ()) side =
      (Network.ofArcs (compile seams prizes).vertexCount
        ((compile seams prizes).arcs++editArcs seams prizes previous)).cutCost side := by
    dsimp only [arcCost,arcs,historyArcsBefore]
    rw [← Network.cutCost_ofArcs history.graph.vertexCount _ history.flow.bounded,
      historyArcs_network _ history.graph_eq,history.graph_eq]
  refine ⟨history.graph.vertexCount,known,addr,?_,?_,?_,?_,named,history.prizeTotal,history.prizeTotal_eq,
    arcs,history.flow,?_,?_⟩
  · intro p used
    change p ∈ history.vertices
    exact history.vertices_eq.symm ▸ used
  · intro p used
    exact names_bound seams prizes p (history.vertices_eq ▸ used)
  · intro p used
    exact history.name_bound (history.vertices_eq ▸ used)
  · intro p used q other same
    have atSame : known.idxOf p = known.idxOf q := Nat.add_right_cancel same
    have reads := getIdxOf known p used
    rw [atSame,getIdxOf known q other] at reads
    exact (Option.some.inj reads).symm
  · intro t legal
    let side := unpack (names seams prizes) (paint t)
    refine ⟨side,⟨rfl,rfl⟩,?_,?_⟩
    · intro p used
      have present : p ∈ names seams prizes := history.vertices_eq ▸ used
      change side ((Node.cut p).index history.vertices) = true ↔ _
      dsimp only [side]
      rw [history.vertices_eq,unpack_exact _ _ (v := .cut p) present]
      simp [paint]
    · rw [cost,history.prizeTotal_eq]
      exact edit_paint history.retained t legal
  · intro side terminals small
    have present : (Network.ofArcs (compile seams prizes).vertexCount
        ((compile seams prizes).arcs++editArcs seams prizes previous)).cutCost side ≤ totalPrize prizes := by
      rw [← cost,← history.prizeTotal_eq]
      exact small
    let model := editRead history.retained side terminals rfl present
    refine ⟨model.val,model.property.1,?_,?_,?_⟩
    · intro p used
      have here : p ∈ names seams prizes := history.vertices_eq ▸ used
      change side ((Node.cut p).index history.vertices) = true ↔ _
      rw [history.vertices_eq]
      exact model.property.2.2.1 p.1 p.2 here
    · rw [history.prizeTotal_eq]
      rw [cost]
      exact model.property.2.1
    · intro i
      change (i,(model.val i).val) ∈ history.vertices
      rw [history.vertices_eq]
      exact model.property.2.2.2 i

variable {active : List (Seam widths)}

def NamedSession.value (state : NamedSession seams prizes active) : Nat := state.total-state.flow.minimum

def NamedSession.augmentations (state : NamedSession seams prizes active) : Nat := state.flow.run.augmentations

private theorem NamedSession.top (state : NamedSession seams prizes active) : state.flow.minimum ≤ state.total := by
  let zeros := EndpointSignatures.zeros widths
  obtain ⟨side,legal,_,cost⟩ := state.serialize zeros (EndpointSignatures.zeros_legal _)
  have best := state.flow.optimal side legal
  rw [Network.cutCost_ofArcs _ _ state.flow.bounded] at best
  exact Nat.le_trans best (Nat.le.intro cost)

/-- A single decoded vector shares all threshold tests of the currently active seam list. -/
def NamedSession.threshold (state : NamedSession seams prizes active) :
    {t : Thresholds widths // Legal active t ∧ reward prizes t = state.value} := by
  have bound : arcCost (state.arcs ()) state.flow.run.cut.reached ≤ state.total := by
    dsimp only [arcCost]
    rw [← state.flow.minimum_eq]
    exact state.top
  let model := state.deserialize state.flow.run.cut.reached state.flow.terminal bound
  refine ⟨model.val,model.property.1,?_⟩
  have cost := model.property.2.2.1
  have optimum := state.flow.minimum_eq
  change state.flow.minimum = arcCost (state.arcs ()) state.flow.run.cut.reached at optimum
  unfold NamedSession.value
  omega

theorem NamedSession.threshold_reads (state : NamedSession seams prizes active) (p : CutName m)
    (present : p ∈ state.keys) :
    state.flow.run.cut.reached (state.address p) = true ↔ (state.threshold.val p.1).val < p.2 := by
  have bound : arcCost (state.arcs ()) state.flow.run.cut.reached ≤ state.total := by
    dsimp only [arcCost]
    rw [← state.flow.minimum_eq]
    exact state.top
  exact (state.deserialize _ state.flow.terminal bound).property.2.1 p present

theorem NamedSession.threshold_named (state : NamedSession seams prizes active) (i : Fin m) :
    (i,(state.threshold.val i).val) ∈ state.keys := by
  have bound : arcCost (state.arcs ()) state.flow.run.cut.reached ≤ state.total := by
    dsimp only [arcCost]
    rw [← state.flow.minimum_eq]
    exact state.top
  exact (state.deserialize _ state.flow.terminal bound).property.2.2.2 i

theorem NamedSession.value_exact (state : NamedSession seams prizes active) : state.value = (solve active prizes).value := by
  let best := solve active prizes
  let decoded := state.threshold
  have lower := best.greatest decoded.val decoded.property.1
  rw [decoded.property.2,← best.value_exact] at lower
  obtain ⟨side,terminals,_,cost⟩ := state.serialize best.threshold best.legal
  have upper := state.flow.optimal side terminals
  rw [Network.cutCost_ofArcs _ _ state.flow.bounded] at upper
  change state.flow.minimum ≤ arcCost (state.arcs ()) side at upper
  rw [← best.value_exact] at cost
  apply Nat.le_antisymm lower
  change best.value ≤ state.total-state.flow.minimum
  omega

/-- Schedules with the same legal vectors have the same optimal value, regardless of address allocation. -/
theorem NamedSession.value_congr {other : List (Seam widths)} (left : NamedSession seams prizes active)
    (right : NamedSession seams prizes other) (equiv : ∀ t, Legal active t ↔ Legal other t) :
    left.value = right.value := by
  apply Nat.le_antisymm
  · rw [left.value_exact,right.value_exact,Optimum.value_exact,Optimum.value_exact]
    exact (solve other prizes).greatest _ ((equiv _).mp (solve active prizes).legal)
  · rw [left.value_exact,right.value_exact,Optimum.value_exact,Optimum.value_exact]
    exact (solve active prizes).greatest _ ((equiv _).mpr (solve other prizes).legal)

@[noinline] private def laterArcs (old : Unit → List WeightedArc) (added : List WeightedArc) (_ : Unit) :
    List WeightedArc := old ()++added

-- Keep only the input decoder and transformation. The proof of correctness may use the whole old state.
@[noinline] private def mapDecoder {α : Type} {accept accepts : (Nat → Bool) → Prop}
    {oldSpec newSpec : (Nat → Bool) → α → Prop}
    (input : ∀ side, SourceSide 0 1 side → accept side → {t // oldSpec side t})
    (adjust : (Nat → Bool) → α → α) (within : ∀ side, accepts side → accept side)
    (sound : ∀ side t, accepts side → oldSpec side t → newSpec side (adjust side t)) :
    ∀ side, SourceSide 0 1 side → accepts side → {t // newSpec side t} :=
  fun side terminals accepted =>
    let old := input side terminals (within side accepted)
    ⟨adjust side old.val,sound side old.val accepted old.property⟩

/-- Validate against the current table, including every cut added in earlier refinements. -/
def NamedSession.checkGap (state : NamedSession seams prizes active) (i : Fin m) (c a b : Nat) :
    Option (NameGap state.keys) := NameGap.check state.keys i c a b

private def NameGap.extendAddress {keys : List (CutName m)} (gap : NameGap keys) (size : Nat)
    (address : CutName m → Nat) (p : CutName m) : Nat :=
  if p = (gap.lane,gap.middle) then size else address p

private theorem NameGap.extendAddress_old {keys : List (CutName m)} (gap : NameGap keys) (size : Nat)
    (address : CutName m → Nat) (p : CutName m) (used : p ∈ keys) :
    gap.extendAddress size address p = address p := by
  apply if_neg
  intro same
  exact gap.fresh (same ▸ used)

private theorem NameGap.extendAddress_new {keys : List (CutName m)} (gap : NameGap keys) (size : Nat)
    (address : CutName m → Nat) : gap.extendAddress size address (gap.lane,gap.middle) = size := if_pos rfl

private def NameGap.adjustReading {keys : List (CutName m)} (gap : NameGap keys) (size : Nat)
    (cap : gap.upper ≤ widths gap.lane+1) (side : Nat → Bool) (t : Thresholds widths) : Thresholds widths :=
  gap.fitBit t (side size) cap

private theorem NamedSession.refine_identity (state : NamedSession seams prizes active) (gap : NameGap state.keys)
    {p q : CutName m} (hp : p ∈ (gap.lane,gap.middle)::state.keys) (hq : q ∈ (gap.lane,gap.middle)::state.keys)
    (same : gap.extendAddress state.size state.address p = gap.extendAddress state.size state.address q) : p = q := by
  rcases List.mem_cons.mp hp with rfl | oldP
  · rcases List.mem_cons.mp hq with rfl | oldQ
    · rfl
    · rw [gap.extendAddress_new,gap.extendAddress_old _ _ _ oldQ] at same
      exact False.elim (Nat.ne_of_lt (state.addressBound q oldQ) same.symm)
  · rw [gap.extendAddress_old _ _ _ oldP] at same
    rcases List.mem_cons.mp hq with rfl | oldQ
    · rw [gap.extendAddress_new] at same
      exact False.elim (Nat.ne_of_lt (state.addressBound p oldP) same)
    · rw [gap.extendAddress_old _ _ _ oldQ] at same
      exact state.addressIdentity p oldP q oldQ same

private theorem NamedSession.refine_obeys (state : NamedSession seams prizes active) (gap : NameGap state.keys) :
    state.flow.run.cut.reached (state.address (gap.lane,gap.lower)) = true →
      state.flow.run.cut.reached (state.address (gap.lane,gap.upper)) = true := by
  let side := state.flow.run.cut.reached
  have top := state.flow.minimum_eq ▸ state.top
  let model := state.deserialize side state.flow.terminal top
  intro on
  have low := (model.property.2.1 _ gap.lower_mem).mp on
  have ordered := Nat.lt_trans gap.lower_lt gap.upper_gt
  exact (model.property.2.1 _ gap.upper_mem).mpr (Nat.lt_trans low ordered)

-- Refine with the old shortcut kept. Every cut below the hard weight still represents a single vector.
def NamedSession.refine (state : NamedSession seams prizes active) (gap : NameGap state.keys) :
    NamedSession seams prizes active := by
  let name := (gap.lane,gap.middle)
  let addr := gap.extendAddress state.size state.address
  let lo := state.address (gap.lane,gap.lower)
  let hi := state.address (gap.lane,gap.upper)
  let weight := state.total+1
  let links := bridgeArcs state.size lo hi weight
  let arcs := laterArcs state.arcs links
  have hlo : lo < state.size := state.addressBound _ gap.lower_mem
  have hhi : hi < state.size := state.addressBound _ gap.upper_mem
  have cap : gap.upper ≤ widths gap.lane+1 := state.cutBound _ gap.upper_mem
  have left : (⟨lo,state.size,weight⟩ : WeightedArc) ∈ links := List.mem_cons_self
  have right : (⟨state.size,hi,weight⟩ : WeightedArc) ∈ links := List.mem_cons_of_mem _ List.mem_cons_self
  have linksMember (a : WeightedArc) (used : a ∈ links) :
      a = ⟨lo,state.size,weight⟩ ∨ a = ⟨state.size,hi,weight⟩ := by
    simpa only [links,bridgeArcs,List.mem_cons,List.not_mem_nil,or_false] using used
  have splitCost (side : Nat → Bool) : arcCost (arcs ()) side = arcCost (state.arcs ()) side+arcCost links side :=
    arcCost_append _ _ _
  refine ⟨state.size+1,name::state.keys,addr,?_,?_,?_,?_,?_,state.total,state.total_eq,arcs,
    state.flow.bridgeClosed lo hi weight hlo hhi (state.refine_obeys gap),?_,?_⟩
  · intro p used
    exact List.mem_cons_of_mem _ (state.originalKeys p used)
  · intro p used
    rcases List.mem_cons.mp used with rfl | prior
    · exact Nat.le_trans (Nat.le_of_lt gap.upper_gt) cap
    · exact state.cutBound p prior
  · intro p used
    dsimp only [addr]
    rcases List.mem_cons.mp used with rfl | prior
    · rw [show name = (gap.lane,gap.middle) from rfl,gap.extendAddress_new]
      exact Nat.lt_succ_self _
    · rw [gap.extendAddress_old _ _ _ prior]
      exact Nat.lt.step (state.addressBound p prior)
  · intro p hp q hq same
    exact state.refine_identity gap hp hq same
  · intro e used
    let ports := state.named e used
    exact ⟨List.mem_cons_of_mem _ ports.1,List.mem_cons_of_mem _ ports.2⟩
  · intro t legal
    obtain ⟨old,terminals,oldReading,oldCost⟩ := state.serialize t legal
    let side := fun a => if a = state.size then decide ((t gap.lane).val < gap.middle) else old a
    have keep {a : Nat} (bound : a < state.size) : side a = old a := if_neg (Nat.ne_of_lt bound)
    have new : side state.size = decide ((t gap.lane).val < gap.middle) := if_pos rfl
    have oldExact (p : CutName m) (used : p ∈ state.keys) :
        side (state.address p) = true ↔ (t p.1).val < p.2 := by
      rw [keep (state.addressBound p used)]
      exact oldReading p used
    refine ⟨side,⟨(keep state.flow.sourceBound).trans terminals.1,(keep state.flow.sinkBound).trans terminals.2⟩,?_,?_⟩
    · intro p used
      dsimp only [addr]
      rcases List.mem_cons.mp used with rfl | oldName
      · rw [show name = (gap.lane,gap.middle) from rfl,gap.extendAddress_new,new]
        simp
      · rw [gap.extendAddress_old _ _ _ oldName]
        exact oldExact p oldName
    · have sameCost : arcCost (state.arcs ()) side = arcCost (state.arcs ()) old :=
        arcCost_congr fun a used => let bound := state.flow.bounded a used; ⟨keep bound.1,keep bound.2⟩
      have extraZero : arcCost links side = 0 := by
        apply arcCost_zero
        intro a used fromOn
        rcases linksMember a used with rfl | rfl
        · have atLower := (oldExact _ gap.lower_mem).mp fromOn
          exact new.trans (decide_eq_true (Nat.lt_trans atLower gap.lower_lt))
        · have atMiddle : (t gap.lane).val < gap.middle := by
            apply of_decide_eq_true
            exact new.symm.trans fromOn
          exact (oldExact _ gap.upper_mem).mpr (Nat.lt_trans atMiddle gap.upper_gt)
      rw [splitCost,sameCost,extraZero,Nat.add_zero]
      exact oldCost
  · refine mapDecoder state.deserialize (gap.adjustReading state.size cap) ?_ ?_
    · intro side small
      rw [splitCost] at small
      omega
    intro side model small witness
    rw [splitCost] at small
    have obey := arcCost_obeys (show arcCost links side ≤ state.total by omega)
      (fun a used => (linksMember a used).elim (fun h => h ▸ rfl) (fun h => h ▸ rfl))
    have extraZero := arcCost_zero obey
    let high := side state.size
    let t := gap.fitBit model high cap
    have atLower := witness.2.1 _ gap.lower_mem
    have atUpper := witness.2.1 _ gap.upper_mem
    have keep (p : CutName m) (used : p ∈ state.keys) : (t p.1).val < p.2 ↔ (model p.1).val < p.2 :=
      gap.fitBit_old _ _ cap (fun on => atUpper.mp (obey _ right on))
        (fun hit => obey _ left (atLower.mpr hit)) p.1 p.2 used
    refine ⟨state.named.legal_of_reads keep witness.1,?_,?_,?_⟩
    · intro p used
      dsimp only [addr]
      rcases List.mem_cons.mp used with rfl | prior
      · rw [show name = (gap.lane,gap.middle) from rfl,gap.extendAddress_new]
        exact gap.fitBit_new model high cap
      · change side (gap.extendAddress state.size state.address p) = true ↔ (t p.1).val < p.2
        rw [gap.extendAddress_old _ _ _ prior,keep p prior]
        exact witness.2.1 p prior
    · change arcCost (arcs ()) side + reward prizes t = state.total
      rw [splitCost,extraZero,Nat.add_zero,
        reward_of_name_agreement (seams := seams) model t
          (fun i p used => keep (i,p) (state.originalKeys _ used))]
      exact witness.2.2.1
    · exact gap.fitBit_named model high cap witness.2.2.2 (fun on => atUpper.mp (obey _ right on))

theorem NamedSession.refine_address (state : NamedSession seams prizes active) (gap : NameGap state.keys)
    (p : CutName m) (old : p ∈ state.keys) : (state.refine gap).address p = state.address p :=
  gap.extendAddress_old _ _ _ old

theorem NamedSession.refine_fresh (state : NamedSession seams prizes active) (gap : NameGap state.keys) :
    (state.refine gap).address (gap.lane,gap.middle) = state.size := gap.extendAddress_new _ _

theorem NamedSession.refine_slots (state : NamedSession seams prizes active) (gap : NameGap state.keys) :
    (state.refine gap).flow.run.residual.slotCount ≤ state.flow.run.residual.slotCount+4 :=
  state.flow.bridgeClosed_slots (state.total+1) (state.addressBound _ gap.lower_mem) (state.addressBound _ gap.upper_mem)
    (state.refine_obeys gap)

/-- Pure refinement preserves the optimum and needs no further flow augmentation. -/
theorem NamedSession.refine_value (state : NamedSession seams prizes active) (gap : NameGap state.keys) :
    (state.refine gap).value = state.value ∧ (state.refine gap).augmentations = 0 := ⟨rfl,rfl⟩

/-- The old membership bits are shared, and the new bit is copied from the lower endpoint. -/
theorem NamedSession.refine_reached (state : NamedSession seams prizes active) (gap : NameGap state.keys) (i : Nat) :
    (state.refine gap).flow.run.cut.reached i = if state.size = i then
      state.flow.run.cut.reached (state.address (gap.lane,gap.lower)) else state.flow.run.cut.reached i :=
  state.flow.bridgeClosed_reached (state.addressBound _ gap.lower_mem) (state.addressBound _ gap.upper_mem)
    (state.refine_obeys gap) i

private def NamedSession.seamEdge (state : NamedSession seams prizes active) (e : Seam widths) : WeightedArc :=
  ⟨state.address (e.src,e.trigger.val+1),state.address (e.dst,e.target.val+1),state.total+1⟩

-- Pass the address reader itself across a seam append, without a closure capturing the old checkpoint.
@[noinline] private def retainAddress (read : CutName m → Nat) : CutName m → Nat := read

@[noinline] private def zeroArcAt (arcs : Unit → List WeightedArc) (pos : Nat) (arc : WeightedArc)
    (_ : Unit) : List WeightedArc := (arcs ()).set pos {arc with capacity := arc.capacity-arc.capacity}

/-- The weighted occurrence at this address is the shortcut between the two endpoints of the gap. -/
def NamedSession.shortcut (state : NamedSession seams prizes active) (gap : NameGap state.keys) : WeightedArc :=
  ⟨state.address (gap.lane,gap.lower),state.address (gap.lane,gap.upper),state.total+1⟩

/-- Diagnose an unindexed checkpoint by replaying its arc inventory and finding the first matching occurrence. -/
def NamedSession.findShortcut (state : NamedSession seams prizes active) (gap : NameGap state.keys) :
    Option {pos : Nat // (state.arcs ())[pos]? = some (state.shortcut gap)} := by
  let arcs := state.arcs ()
  let target := state.shortcut gap
  match found : arcs.findIdx? (fun a => decide (a = target)) with
  | none => exact none
  | some pos => exact some ⟨pos,by
    obtain ⟨atPos,matchAt,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    exact List.getElem?_eq_some_iff.mpr ⟨atPos,of_decide_eq_true matchAt⟩⟩

set_option maxHeartbeats 800000 in
private def NamedSession.replaceShortcut (state : NamedSession seams prizes active) (gap : NameGap state.keys)
    (pos : Nat) (selected : (state.arcs ())[pos]? = some (state.shortcut gap)) :
    {next : NamedSession seams prizes active // next.size = state.size+1 ∧ next.keys = (state.refine gap).keys ∧
      next.address = (state.refine gap).address ∧ next.value = state.value ∧ next.augmentations = 0} := by
  let full := state.refine gap
  let removed := state.shortcut gap
  let changeArcs := zeroArcAt full.arcs pos removed
  let links := bridgeArcs state.size removed.tail removed.head removed.capacity
  have fullArcs : full.arcs () = state.arcs ()++links := rfl
  have atOld := (List.getElem?_eq_some_iff.mp selected).choose
  have foundAt : (full.arcs ())[pos]? = some removed := by
    rw [fullArcs,List.getElem?_append_left atOld]
    exact selected
  have atFull := (List.getElem?_eq_some_iff.mp foundAt).choose
  have found : (full.arcs ()).get ⟨pos,atFull⟩ = removed := by
    exact (List.getElem?_eq_some_iff.mp foundAt).choose_spec
  let edit : DecreaseEdit full.size (full.arcs ()) (changeArcs ()) :=
    DecreaseEdit.atIndex (full.arcs ()) ⟨pos,atFull⟩ removed found removed.capacity (Nat.le_refl _) full.flow.bounded
  have edge : edit.removed = removed := rfl
  have hlo : removed.tail < state.size := state.addressBound _ gap.lower_mem
  have hhi : removed.head < state.size := state.addressBound _ gap.upper_mem
  have available : removed.capacity ≤ full.flow.run.residual.capacity removed.tail state.size ∧
      removed.capacity ≤ full.flow.run.residual.capacity state.size removed.head :=
    state.flow.bridgeClosed_capacity removed.capacity hlo hhi (state.refine_obeys gap)
  let worked := full.flow.decreaseThrough edit state.size (show state.size < full.size from Nat.lt_succ_self _)
    (by rw [edge]; exact Nat.ne_of_lt hlo) (by rw [edge]; exact Nat.ne_of_gt hhi)
    (by rw [edge]; exact Nat.le_trans (Nat.sub_le ..) available.1)
    (by rw [edge]; exact Nat.le_trans (Nat.sub_le ..) available.2)
  have cost (side : Nat → Bool) : arcCost (full.arcs ()) side = arcCost (changeArcs ()) side+removed.crossing side := by
    have eq := edit.cutCost side
    rw [Network.cutCost_ofArcs _ _ full.flow.bounded,Network.cutCost_ofArcs _ _ edit.reducedBounded,edge] at eq
    exact eq
  have cheap (side : Nat → Bool) (small : arcCost (changeArcs ()) side ≤ state.total) :
      removed.crossing side = 0 := by
    have bridgeSmall : arcCost links side ≤ state.total := by
      have eq : changeArcs () = (state.arcs ()).set pos {removed with capacity := removed.capacity-removed.capacity} ++ links := by
        dsimp only [changeArcs,zeroArcAt]
        rw [fullArcs,List.set_append_left _ _ atOld]
      rw [eq,arcCost_append] at small
      omega
    have respect := arcCost_obeys bridgeSmall (show ∀ a ∈ links, a.capacity = state.total+1 from by
      intro a used
      simp only [links,bridgeArcs,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl <;> rfl)
    have first : (⟨removed.tail,state.size,removed.capacity⟩ : WeightedArc) ∈ links := List.mem_cons_self
    have last : (⟨state.size,removed.head,removed.capacity⟩ : WeightedArc) ∈ links := List.mem_cons_of_mem _ List.mem_cons_self
    cases on : side removed.tail
    · simp [WeightedArc.crossing,on]
    · have reaches := respect _ last (respect _ first on)
      change side removed.head = true at reaches
      simp [WeightedArc.crossing,on,reaches]
  let next : NamedSession seams prizes active :=
    ⟨full.size,full.keys,retainAddress full.address,full.originalKeys,full.cutBound,full.addressBound,full.addressIdentity,
      full.named,full.total,full.total_eq,changeArcs,worked.val,by
        intro t legal
        obtain ⟨side,terminals,reads,score⟩ := full.serialize t legal
        have same := cost side
        have no := cheap side (by change _ ≤ full.total; omega)
        rw [no,Nat.add_zero] at same
        exact ⟨side,terminals,reads,same ▸ score⟩,
      mapDecoder full.deserialize (fun _ t => t) (by
        intro side small
        have same := cost side
        rw [cheap side small,Nat.add_zero] at same
        exact same.symm ▸ small) (by
        intro side t small witness
        have same := cost side
        rw [cheap side small,Nat.add_zero] at same
        exact ⟨witness.1,witness.2.1,same ▸ witness.2.2.1,witness.2.2.2⟩)⟩
  refine ⟨next,rfl,rfl,rfl,?_,worked.property.2.2⟩
  exact (congrArg (full.total-·) worked.property.1).trans (state.refine_value gap).1

@[noinline] private def NamedSession.reclaim (state : NamedSession seams prizes active) (u v : Nat) :
    {next : NamedSession seams prizes active // next.size = state.size ∧ next.keys = state.keys ∧
      next.address = state.address ∧ next.value = state.value ∧ next.augmentations = state.augmentations} := by
  let reclaimed := state.flow.releaseEmptyPair u v
  let next : NamedSession seams prizes active := { state with flow := reclaimed.val }
  exact ⟨next,rfl,rfl,rfl,congrArg (state.total-·) reclaimed.property.1,reclaimed.property.2.2⟩

/-- Refine a certified gap and retire the specified occurrence of its old shortcut, without a search.
A zero-capacity placeholder keeps occurrence addresses stable, and an empty pair releases its physical slots. -/
def NamedSession.refineReplacing (state : NamedSession seams prizes active) (gap : NameGap state.keys)
    (pos : Nat) (selected : (state.arcs ())[pos]? = some (state.shortcut gap)) :
    {next : NamedSession seams prizes active // next.size = state.size+1 ∧ next.keys = (state.refine gap).keys ∧
      next.address = (state.refine gap).address ∧ next.value = state.value ∧ next.augmentations = 0} := by
  let replacement := state.replaceShortcut gap pos selected
  let shortcut := state.shortcut gap
  let updated := replacement.val.reclaim shortcut.tail shortcut.head
  exact ⟨updated.val,updated.property.1.trans replacement.property.1,
    updated.property.2.1.trans replacement.property.2.1,
    updated.property.2.2.1.trans replacement.property.2.2.1,
    updated.property.2.2.2.1.trans replacement.property.2.2.2.1,
    updated.property.2.2.2.2.trans replacement.property.2.2.2.2⟩

/-- Add a batch of seams whose endpoints already have addresses. -/
def NamedSession.appendChecked (state : NamedSession seams prizes active) (more : List (Seam widths))
    (named : NamedSeams state.keys more) : NamedSession seams prizes (active++more) := by
  let added := more.map state.seamEdge
  let arcs := laterArcs state.arcs added
  have fit (a : WeightedArc) (used : a ∈ added) : a.bounded state.size := by
    obtain ⟨e,here,rfl⟩ := List.mem_map.mp used
    have ports := named e here
    exact ⟨state.addressBound _ ports.1,state.addressBound _ ports.2⟩
  have splitCost (side : Nat → Bool) : arcCost (arcs ()) side = arcCost (state.arcs ()) side+arcCost added side :=
    arcCost_append _ _ _
  refine ⟨state.size,state.keys,retainAddress state.address,state.originalKeys,state.cutBound,state.addressBound,state.addressIdentity,
    (fun e used => (List.mem_append.mp used).elim (state.named e) (named e)),state.total,state.total_eq,
    arcs,state.flow.append added fit,?_,?_⟩
  · intro t legal
    obtain ⟨side,terminals,reads,cost⟩ := state.serialize t (fun e used => legal e (List.mem_append_left _ used))
    have extraZero : arcCost added side = 0 := by
      apply arcCost_zero
      intro a used on
      obtain ⟨e,here,rfl⟩ := List.mem_map.mp used
      let ports := named e here
      have hit := Nat.le_of_lt_succ ((reads _ ports.1).mp on)
      exact (reads _ ports.2).mpr (Nat.lt_succ_of_le (legal e (List.mem_append_right _ here) hit))
    refine ⟨side,terminals,reads,?_⟩
    rw [splitCost,extraZero,Nat.add_zero]
    exact cost
  · refine mapDecoder state.deserialize (fun _ t => t) ?_ ?_
    · intro side small
      rw [splitCost] at small
      omega
    intro side model small witness
    rw [splitCost] at small
    have obey := arcCost_obeys (show arcCost added side ≤ state.total by omega) (by
      intro a used
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
      rfl)
    have extraZero := arcCost_zero obey
    refine ⟨?_,witness.2.1,?_,witness.2.2.2⟩
    · intro e used fromOn
      rcases List.mem_append.mp used with prior | new
      · exact witness.1 e prior fromOn
      · have ports := named e new
        let reads := witness.2.1
        have bit := (reads _ ports.1).mpr (Nat.lt_succ_of_le fromOn)
        have passed := obey (state.seamEdge e) (List.mem_map_of_mem new) bit
        exact Nat.le_of_lt_succ ((reads _ ports.2).mp passed)
    · rw [splitCost,extraZero,Nat.add_zero]
      exact witness.2.2.1

/-- Reject a new seam if either endpoint still lacks a name. A successful state stays editable. -/
def NamedSession.append (state : NamedSession seams prizes active) (more : List (Seam widths)) :
    Option (NamedSession seams prizes (active++more)) := by
  let fits := more.all fun e => state.keys.contains (e.src,e.trigger.val+1) && state.keys.contains (e.dst,e.target.val+1)
  if yes : fits = true then
    exact some (state.appendChecked more (by simpa [NamedSeams,fits,List.all_eq_true] using yes))
  else exact none

theorem NamedSession.append_isSome (state : NamedSession seams prizes active) (more : List (Seam widths)) :
    (state.append more).isSome = true ↔ NamedSeams state.keys more := by
  unfold NamedSession.append
  dsimp only
  split
  · rename_i yes
    simpa [NamedSeams,List.all_eq_true] using yes
  · rename_i no
    constructor
    · intro bad
      cases bad
    · intro ready
      exact False.elim (no (by simpa [NamedSeams,List.all_eq_true] using ready))

private def NamedSession.bridgeEdges (state : NamedSession seams prizes active) (gap : NameGap state.keys) :
    List WeightedArc :=
  let shortcut := state.shortcut gap
  bridgeArcs state.size shortcut.tail shortcut.head shortcut.capacity

private theorem NamedSession.refine_inventory (state : NamedSession seams prizes active) (gap : NameGap state.keys) :
    (state.refine gap).arcs () = state.arcs ()++state.bridgeEdges gap := rfl

private theorem NamedSession.refineReplacing_inventory (state : NamedSession seams prizes active)
    (gap : NameGap state.keys) (pos : Nat) (selected : (state.arcs ())[pos]? = some (state.shortcut gap)) :
    (state.refineReplacing gap pos selected).val.arcs () =
      (state.arcs ()).set pos {state.shortcut gap with capacity := 0} ++ state.bridgeEdges gap := by
  have inside := (List.getElem?_eq_some_iff.mp selected).choose
  change (state.arcs ()++state.bridgeEdges gap).set pos
    {state.shortcut gap with capacity := (state.shortcut gap).capacity-(state.shortcut gap).capacity} = _
  rw [Nat.sub_self,List.set_append_left _ _ inside]

private theorem NamedSession.refineReplacing_total (state : NamedSession seams prizes active)
    (gap : NameGap state.keys) (pos : Nat) (selected : (state.arcs ())[pos]? = some (state.shortcut gap)) :
    (state.refineReplacing gap pos selected).val.total = state.total := rfl

-- Keep just the inventory closure that the old state already shared.
@[noinline] private def retainInventory (arcs : Unit → List WeightedArc) : Unit → List WeightedArc := arcs

-- Replace address and witness computation by tree queries. The previous decoder appears only in proofs.
@[noinline] private def NamedSession.withNameReaders (state : NamedSession seams prizes active)
    (read : CutName m → Nat) (find : (Nat → Bool) → Fin m → Nat)
    (same : ∀ p ∈ state.keys, read p = state.address p)
    (coordinate : ∀ side (terminals : SourceSide 0 1 side) (small : arcCost (state.arcs ()) side ≤ state.total) i,
      find side i = ((state.deserialize side terminals small).val i).val) : NamedSession seams prizes active := by
  have agrees (side : Nat → Bool) (t : Thresholds widths) :
      CutReading state.keys read side t ↔ CutReading state.keys state.address side t := by
    constructor <;> intro h p used <;> have readBit := h p used
    · simpa only [same p used] using readBit
    · rw [same p used]
      exact readBit
  refine { state with
    address := read
    addressBound := ?_
    addressIdentity := ?_
    arcs := retainInventory state.arcs
    serialize := ?_
    deserialize := ?_ }
  · intro p used
    rw [same p used]
    exact state.addressBound p used
  · intro p used q other equal
    rw [same p used,same q other] at equal
    exact state.addressIdentity p used q other equal
  · intro t legal
    obtain ⟨side,valid,bits,cost⟩ := state.serialize t legal
    exact ⟨side,valid,(agrees side t).mpr bits,cost⟩
  · intro side terminals small
    let old := state.deserialize side terminals small
    let t : Thresholds widths := fun i => ⟨find side i,by
      rw [coordinate side terminals small i]; exact (old.val i).isLt⟩
    have sameVector : t = old.val := funext fun i => Fin.ext (coordinate side terminals small i)
    refine ⟨t,?_⟩
    rw [sameVector]
    exact ⟨old.property.1,(agrees side old.val).mpr old.property.2.1,old.property.2.2⟩

private def NamedSession.withNameIndex (state : NamedSession seams prizes active)
    (index : NameIndex state.keys state.address) : NamedSession seams prizes active :=
  state.withNameReaders index.read index.lastFalse index.read_eq (by
    intro side terminals small i
    let old := state.deserialize side terminals small
    exact index.lastFalse_eq side i _ (old.property.2.2.2 i) (fun p used => old.property.2.1 (i,p) used))

/-- A named checkpoint with persistent ordered coordinates and hard-arc occurrences. -/
structure IndexedNamedSession (seams : List (Seam widths)) (prizes : List (Prize widths))
    (active : List (Seam widths)) where
  state : NamedSession seams prizes active
  directory : OccurrenceIndex state.arcs (state.total+1)
  coordinates : NameIndex state.keys state.address

private def IndexedNamedSession.attach (state : NamedSession seams prizes active)
    (directory : OccurrenceIndex state.arcs (state.total+1)) (index : NameIndex state.keys state.address) :
    IndexedNamedSession seams prizes active :=
  ⟨state.withNameIndex index,directory,index.rebase rfl index.read_eq⟩

/-- Initialize the name and arc directories. Descendant edits share both indexes. -/
def NamedSession.indexShortcuts (state : NamedSession seams prizes active) : IndexedNamedSession seams prizes active :=
  IndexedNamedSession.attach state (OccurrenceIndex.build (state.total+1) (state.arcs ()))
    (NameIndex.build (retainAddress state.address) state.keys)

private def SeamHistory.indexKnown (history : SeamHistory seams prizes previous)
    (index : NameIndex history.vertices (fun p => history.vertices.idxOf p+2)) :
    IndexedNamedSession seams prizes (seams++previous) :=
  let state := history.toNamed
  IndexedNamedSession.attach state (OccurrenceIndex.build (state.total+1) (state.arcs ())) index

/-- Index an existing checkpoint whose named addresses are still the original list ordinals. -/
def SeamHistory.toIndexed (history : SeamHistory seams prizes previous) :
    IndexedNamedSession seams prizes (seams++previous) :=
  history.indexKnown (NameIndex.numbered history.vertices 2)

/-- Share the numbered name table between graph compilation and the initial indexed checkpoint. -/
def prepareIndexed (seams : List (Seam widths)) (prizes : List (Prize widths)) :
    IndexedNamedSession seams prizes (seams++[]) :=
  let vertices := names seams prizes
  let (index,occurrences) := NameIndex.numberedWithLanes vertices 2
  let graph := compileUsingNames seams prizes vertices index (groupedCuts occurrences)
  let history := startHistory seams prizes vertices rfl graph (compileUsingNames_eq seams prizes index _ (groupedCuts_eq occurrences))
  history.indexKnown index

theorem prepareIndexed_eq_toIndexed (seams : List (Seam widths)) (prizes : List (Prize widths)) :
    prepareIndexed seams prizes = (prepareHistory seams prizes).toIndexed := by
  have same (graph : CutGraph) (eq : graph = compile seams prizes)
      (index : NameIndex (names seams prizes) (fun p => (names seams prizes).idxOf p+2)) :
      (startHistory seams prizes (names seams prizes) rfl graph eq).indexKnown index =
        (prepareHistory seams prizes).indexKnown index := by
    subst graph
    rfl
  dsimp only [prepareIndexed,SeamHistory.toIndexed]
  rw [same,NameIndex.numberedWithLanes_index]
  rfl

private theorem NamedSession.withNameIndex_threshold (state : NamedSession seams prizes active)
    (index : NameIndex state.keys state.address) : (state.withNameIndex index).threshold.val = state.threshold.val := by
  funext i
  apply Fin.ext
  change index.lastFalse state.flow.run.cut.reached i = (state.threshold.val i).val
  exact index.lastFalse_eq _ i _ (state.threshold_named i)
    (fun p used => state.threshold_reads (i,p) used)

theorem NamedSession.indexShortcuts_threshold (state : NamedSession seams prizes active) :
    state.indexShortcuts.state.threshold.val = state.threshold.val := state.withNameIndex_threshold _

theorem SeamHistory.toIndexed_threshold (history : SeamHistory seams prizes previous) :
    history.toIndexed.state.threshold.val = history.toNamed.threshold.val := history.toNamed.withNameIndex_threshold _

theorem prepareIndexed_threshold (seams : List (Seam widths)) (prizes : List (Prize widths)) :
    (prepareIndexed seams prizes).state.threshold.val = (prepareHistory seams prizes).toNamed.threshold.val := by
  rw [prepareIndexed_eq_toIndexed,SeamHistory.toIndexed_threshold]

/-- Accept a fresh interior coordinate using just the ordered index on its lane. -/
def IndexedNamedSession.findGap (indexed : IndexedNamedSession seams prizes active) (i : Fin m) (c : Nat) :
    Option {gap : NameGap indexed.state.keys // gap.lane = i ∧ gap.middle = c} := indexed.coordinates.findGap i c

/-- Read a lane's canonical threshold directly from the current cut and coordinate tree. -/
def IndexedNamedSession.thresholdAt (indexed : IndexedNamedSession seams prizes active) (i : Fin m) : Nat :=
  indexed.coordinates.lastFalse indexed.state.flow.run.cut.reached i

theorem IndexedNamedSession.thresholdAt_exact (indexed : IndexedNamedSession seams prizes active) (i : Fin m) :
    indexed.thresholdAt i = (indexed.state.threshold.val i).val :=
  indexed.coordinates.lastFalse_eq _ i _ (indexed.state.threshold_named i)
    (fun p used => indexed.state.threshold_reads (i,p) used)

/-- Read a physical point at the given clock using only the lane selected by its observation key. -/
def IndexedNamedSession.cellAt (indexed : IndexedNamedSession seams prizes active) (time : Nat) : Config :=
  fun p => (IndependentGliderQueries.probe widths time p).eval indexed.thresholdAt

theorem IndexedNamedSession.cellAt_exact (indexed : IndexedNamedSession seams prizes active) (rule : Rule)
    (supported : rule = life ∨ rule = highLife) (time : Nat) :
    indexed.cellAt time = evolve rule time ((IndependentGliderQueries.grid widths indexed.state.threshold.val).decode 0) := by
  unfold IndexedNamedSession.cellAt
  rw [show indexed.thresholdAt = (fun i => (indexed.state.threshold.val i).val) from funext indexed.thresholdAt_exact,
    IndependentGliderQueries.probe_exact,IndependentGliderQueries.read_exact rule supported]

/-- Consecutive repetitions of a physical implication on the same named endpoints. -/
structure SeamRun (widths : Fin m → Nat) where
  seam : Seam widths
  count : Nat

def SeamRun.expand (runs : List (SeamRun widths)) : List (Seam widths) :=
  runs.flatMap fun r => List.replicate r.count r.seam

theorem SeamRun.length_expand (runs : List (SeamRun widths)) :
    (expand runs).length = (runs.map (·.count)).sum := by
  induction runs with
  | nil => rfl
  | cons first rest ih =>
    change (List.replicate first.count first.seam ++ expand rest).length = _
    simp [ih]

def SeamRun.support (runs : List (SeamRun widths)) : List (Seam widths) :=
  runs.filterMap fun r => if 0 < r.count then some r.seam else none

theorem SeamRun.mem_expand (runs : List (SeamRun widths)) (e : Seam widths) :
    e ∈ expand runs ↔ e ∈ support runs := by
  simp only [expand,support,List.mem_flatMap,List.mem_filterMap,List.mem_replicate]
  constructor
  · rintro ⟨r,used,positive,rfl⟩
    exact ⟨r,used,if_pos (Nat.pos_of_ne_zero positive)⟩
  · rintro ⟨r,used,found⟩
    split at found
    · rename_i positive
      exact ⟨r,used,Nat.ne_of_gt positive,(Option.some.inj found).symm⟩
    · contradiction

theorem SeamRun.legal_support (seams : List (Seam widths)) (runs : List (SeamRun widths)) (t : Thresholds widths) :
    Legal (seams++expand runs) t ↔ Legal (seams++support runs) t := by
  have same (e : Seam widths) : e ∈ seams++expand runs ↔ e ∈ seams++support runs := by
    rw [List.mem_append,List.mem_append,mem_expand]
  exact ⟨fun h e used => h e ((same e).mpr used),fun h e used => h e ((same e).mp used)⟩

private theorem expand_nonempty_seamRuns (runs : List (SeamRun widths)) :
    SeamRun.expand (runs.filter fun r => 0 < r.count) = SeamRun.expand runs := by
  induction runs with
  | nil => rfl
  | cons r rest ih =>
    by_cases used : 0 < r.count
    · simp only [List.filter_cons,decide_eq_true used,if_true]
      change List.replicate r.count r.seam ++ SeamRun.expand (rest.filter fun x => 0 < x.count) =
        List.replicate r.count r.seam ++ SeamRun.expand rest
      rw [ih]
    · have zero : r.count = 0 := by omega
      simp only [List.filter_cons,zero,Nat.lt_irrefl,decide_false,if_false]
      change SeamRun.expand (rest.filter fun x => 0 < x.count) = List.replicate r.count r.seam ++ SeamRun.expand rest
      simpa [zero] using ih

private def compileSeamRuns (seams : List (Seam widths)) (prizes : List (Prize widths))
    (index : NameIndex (names seams prizes) (fun p => (names seams prizes).idxOf p+2))
    (weight : Nat) (weight_eq : weight = totalPrize prizes+1)
    (runs : List (SeamRun widths)) (retained : RetainsSeams seams prizes (SeamRun.support runs)) :
    {arcs : List (ArcProgram.Run ((names seams prizes).length+2)) //
      arcs.flatMap ArcProgram.Run.expand = editArcs seams prizes (SeamRun.expand runs) ∧
      arcs.length = (runs.filter fun r => 0 < r.count).length} := by
  let nonempty := runs.filter fun r => 0 < r.count
  let arrow := fun (e : Seam widths) => ((.cut (e.src,e.trigger.val+1),.cut (e.dst,e.target.val+1)) : Arrow m)
  let address := Node.readIndex index
  have endpoints (r : SeamRun widths) (used : r ∈ nonempty) :
      (arrow r.seam).1.present (names seams prizes) ∧ (arrow r.seam).2.present (names seams prizes) := by
    obtain ⟨here,positive⟩ := List.mem_filter.mp used
    exact retained r.seam (List.mem_filterMap.mpr ⟨r,here,if_pos (of_decide_eq_true positive)⟩)
  have arc_eq (r : SeamRun widths) (used : r ∈ nonempty) :
      Arrow.arcUsing address weight (arrow r.seam) = Arrow.arc (names seams prizes) weight (arrow r.seam) := by
    have ends := endpoints r used
    simp [Arrow.arc,address,Node.readIndex_exact index _ ends.1,Node.readIndex_exact index _ ends.2]
  let one (r : SeamRun widths) (used : r ∈ nonempty) : ArcProgram.Run ((names seams prizes).length+2) :=
    ⟨r.count,Arrow.arcUsing address weight (arrow r.seam),by
      rw [arc_eq r used]
      exact ⟨Node.index_lt (endpoints r used).1,Node.index_lt (endpoints r used).2⟩⟩
  let arcs : List (ArcProgram.Run ((names seams prizes).length+2)) := nonempty.pmap one (fun _ used => used)
  refine ⟨arcs,?_,List.length_pmap⟩
  have ordered :
      arcs.map ArcProgram.Run.expand =
        nonempty.map (fun r => List.replicate r.count (Arrow.arc (names seams prizes) weight (arrow r.seam))) := by
    dsimp only [arcs]
    rw [List.map_pmap]
    have eq (r : SeamRun widths) (used : r ∈ nonempty) :
        (one r used : ArcProgram.Run ((names seams prizes).length+2)).expand =
          List.replicate r.count (Arrow.arc (names seams prizes) weight (arrow r.seam)) := by
      change List.replicate r.count (Arrow.arcUsing address weight (arrow r.seam)) = _
      rw [arc_eq r used]
    simp only [eq,List.pmap_eq_map]
  rw [List.flatMap_def,ordered]
  change nonempty.flatMap (fun r => List.replicate r.count (Arrow.arc (names seams prizes) weight (arrow r.seam))) = _
  rw [weight_eq]
  rw [← expand_nonempty_seamRuns runs]
  simp [editArcs,seamArrows,SeamRun.expand,List.map_map,List.map_flatMap,Function.comp_def,arrow,nonempty]

private abbrev SeamSlot (widths : Fin m → Nat) := Seam widths × Bool

private def activeSlots (slots : List (SeamSlot widths)) : List (Seam widths) :=
  slots.filterMap fun (e,live) => if live then some e else none

private def slotArc (seams : List (Seam widths)) (prizes : List (Prize widths)) (s : SeamSlot widths) : WeightedArc :=
  let e := s.1
  Arrow.arc (names seams prizes) (if s.2 then totalPrize prizes+1 else 0)
    (.cut (e.src,e.trigger.val+1),.cut (e.dst,e.target.val+1))

private def seamSlots (runs : List (SeamRun widths)) (base : Nat) (retired : RetiredOrdinals count) : List (SeamSlot widths) :=
  ((SeamRun.expand runs).zipIdx base).map fun (seam,i) => (seam,!retired.contains i)

private theorem seamSlots_get (runs : List (SeamRun widths)) (base : Nat) (retired : RetiredOrdinals count) (i : Nat) :
    (seamSlots runs base retired)[i]? = ((SeamRun.expand runs)[i]?).map (fun e => (e,!retired.contains (base+i))) := by
  simp [seamSlots,List.getElem?_zipIdx,Nat.add_comm,Function.comp_def]

private theorem seamSlots_empty (runs : List (SeamRun widths)) (base count : Nat) :
    seamSlots runs base (RetiredOrdinals.empty count) = (SeamRun.expand runs).map fun e => (e,true) := by
  apply List.ext_getElem?
  intro i
  simp [seamSlots_get]

private theorem seamSlots_insert (runs : List (SeamRun widths)) (base : Nat)
    (retired : RetiredOrdinals count) (i : Nat) (inside : base+i < count) :
    seamSlots runs base (retired.insert (base+i) inside) = (seamSlots runs base retired).modify i (fun s => (s.1,false)) := by
  apply List.ext_getElem?
  intro j
  rw [seamSlots_get,List.getElem?_modify,seamSlots_get]
  by_cases same : i = j
  · subst j
    simp [RetiredOrdinals.contains_insert,Option.map_map,Function.comp_def]
  · have different : base+i ≠ base+j := by omega
    have bit : (base+i == base+j) = false := by simpa [Bool.eq_false_iff] using different
    simp [same,bit,RetiredOrdinals.contains_insert]

private theorem slotArcs_active (seams : List (Seam widths)) (prizes : List (Prize widths))
    (slots : List (SeamSlot widths)) (retained : RetainsSeams seams prizes (slots.map Prod.fst)) :
    Network.ofArcs (compile seams prizes).vertexCount (slots.map (slotArc seams prizes)) =
      Network.ofArcs (compile seams prizes).vertexCount (editArcs seams prizes (activeSlots slots)) := by
  let n := (compile seams prizes).vertexCount
  apply SparseNetwork.dense_ext (by simp [Network.size_ofArcs]) (Network.square_ofArcs _ _) (Network.square_ofArcs _ _)
  intro i j _ _
  clear ‹i < _› ‹j < _›
  induction slots with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨e,live⟩ := s
    have ends := retained e (List.mem_cons_self (a := e) (l := rest.map Prod.fst))
    have restOK : RetainsSeams seams prizes (rest.map Prod.fst) := fun f used => retained f (List.mem_cons_of_mem _ used)
    have bounded : (slotArc seams prizes (e,live)).bounded n :=
      ⟨Node.index_lt (v := .cut (e.src,e.trigger.val+1)) ends.1,
       Node.index_lt (v := .cut (e.dst,e.target.val+1)) ends.2⟩
    rw [List.map_cons,Network.capacity_ofArcs_cons _ _ _ bounded,ih restOK]
    cases live with
    | false => simp [slotArc,Arrow.arc,activeSlots]
    | true =>
      simp only [activeSlots,List.filterMap_cons,if_true,Option.some]
      change _ = (Network.ofArcs n (slotArc seams prizes (e,true)::editArcs seams prizes (activeSlots rest))).capacity i j
      rw [Network.capacity_ofArcs_cons _ _ _ bounded]
      rfl

/-- A fixed-name physical cut problem with compressed added occurrences and a total readout. -/
structure RepeatedSeamCheckpoint (seams : List (Seam widths)) (prizes : List (Prize widths))
    (runs : List (SeamRun widths)) where
  coordinates : NameIndex (names seams prizes) (fun p => (names seams prizes).idxOf p+2)
  size : Nat
  size_eq : size = (names seams prizes).length+2
  total : Nat
  total_eq : total = totalPrize prizes
  baseCount : Nat
  baseCount_eq : baseCount = (compile seams prizes).arcs.length
  count : Nat
  program : ArcProgram.Retirement size count
  heightBound : program.source.height ≤
    max (NamedBalancedFold.levels baseCount) (NamedBalancedFold.levels (runs.filter fun r => 0 < r.count).length)+2
  inventory : program.decode = (compile seams prizes).arcs ++ (seamSlots runs baseCount program.retired).map (slotArc seams prizes)
  flow : Session size program.decode 0 1
  retained : RetainsSeams seams prizes (SeamRun.support runs)

private def prepareRepeatedChecked (seams : List (Seam widths)) (prizes : List (Prize widths))
    (runs : List (SeamRun widths)) (index : NameIndex (names seams prizes) (fun p => (names seams prizes).idxOf p+2))
    (occurrences : LaneOccurrences (names seams prizes)) (retained : RetainsSeams seams prizes (SeamRun.support runs)) :
    RepeatedSeamCheckpoint seams prizes runs := by
  let graph := compileUsingNames seams prizes (names seams prizes) index (groupedCuts occurrences)
  have same : graph = compile seams prizes := compileUsingNames_eq seams prizes _ _ (groupedCuts_eq _)
  have bounded : ∀ a ∈ graph.arcs, a.bounded ((names seams prizes).length+2) := by
    rw [same]
    exact compile_bounded seams prizes
  let base := ArcProgram.ofArcs graph.arcs bounded
  let total := totalPrize prizes
  let runsCompiled := compileSeamRuns seams prizes index (total+1) rfl runs retained
  let added := ArcProgram.balance runsCompiled.val
  let program := base.val.join added.2
  have exactInventory : (ArcProgram.Retirement.initial program).decode = (compile seams prizes).arcs ++
      (seamSlots runs graph.arcs.length (ArcProgram.Retirement.initial program).retired).map (slotArc seams prizes) := by
    rw [ArcProgram.Retirement.decode_initial]
    change base.val.decode ++ added.2.decode = (compile seams prizes).arcs ++
      (seamSlots runs graph.arcs.length (RetiredOrdinals.empty _)).map (slotArc seams prizes)
    rw [base.property,show added.2.decode = _ from (ArcProgram.balance_decode _).trans runsCompiled.property.1,
      same,seamSlots_empty]
    simp [List.map_map,Function.comp_def,editArcs,seamArrows,slotArc]
  let seed := program.start (source := 0) (sink := 1) (by simp) (by simp) (by decide)
  have leftHeight := ArcProgram.ofArcs_height graph.arcs bounded
  have rightHeight : added.2.height ≤ NamedBalancedFold.levels (runs.filter fun r => 0 < r.count).length+1 := by
    simpa only [runsCompiled.property.2] using ArcProgram.balance_height runsCompiled.val
  have height : program.height ≤
      max (NamedBalancedFold.levels graph.arcs.length) (NamedBalancedFold.levels (runs.filter fun r => 0 < r.count).length)+2 := by
    change max base.val.height added.2.height+1 ≤ _
    apply Nat.succ_le_succ
    apply Nat.max_le.mpr
    exact ⟨Nat.le_trans leftHeight (Nat.add_le_add_right (Nat.le_max_left _ _) 1),
      Nat.le_trans rightHeight (Nat.add_le_add_right (Nat.le_max_right _ _) 1)⟩
  refine ⟨index,graph.vertexCount,rfl,total,rfl,graph.arcs.length,congrArg (fun g => g.arcs.length) same,_,
    ArcProgram.Retirement.initial program,height,exactInventory,?_,retained⟩
  exact (ArcProgram.Retirement.decode_initial program).symm ▸ seed

/-- Check the finite set of named endpoints and solve without enumerating the repeated seams. -/
def prepareRepeated (seams : List (Seam widths)) (prizes : List (Prize widths)) (runs : List (SeamRun widths)) :
    Option (RepeatedSeamCheckpoint seams prizes runs) := by
  let (index,occurrences) := NameIndex.numberedWithLanes (names seams prizes) 2
  let ready := (SeamRun.support runs).all fun e =>
    index.contains (e.src,e.trigger.val+1) && index.contains (e.dst,e.target.val+1)
  if accepted : ready = true then
    exact some (prepareRepeatedChecked seams prizes runs index occurrences
      (by simpa [ready,RetainsSeams,List.all_eq_true,Bool.and_eq_true_iff] using accepted))
  else exact none

theorem prepareRepeated_isSome (seams : List (Seam widths)) (prizes : List (Prize widths))
    (runs : List (SeamRun widths)) :
    (prepareRepeated seams prizes runs).isSome = true ↔ RetainsSeams seams prizes (SeamRun.expand runs) := by
  have same : RetainsSeams seams prizes (SeamRun.support runs) ↔ RetainsSeams seams prizes (SeamRun.expand runs) := by
    simp only [RetainsSeams,SeamRun.mem_expand]
  rw [← same]
  unfold prepareRepeated
  dsimp only
  split <;> rename_i ready <;>
    simpa [RetainsSeams,List.all_eq_true,Bool.and_eq_true_iff] using ready

namespace RepeatedSeamCheckpoint

variable {runs : List (SeamRun widths)}

/-- Explicit slot list with original seam identities and their current live bits. -/
def slots (state : RepeatedSeamCheckpoint seams prizes runs) (_ : Unit) : List (SeamSlot widths) :=
  seamSlots runs state.baseCount state.program.retired

theorem originalSlots (state : RepeatedSeamCheckpoint seams prizes runs) :
    (state.slots ()).map Prod.fst = SeamRun.expand runs := by
  simp [slots,seamSlots,List.map_map,Function.comp_def,List.zipIdx_map_fst]

/-- Explicit reference schedule for diagnostics. Queries and edits use the compressed program. -/
def activeSeams (state : RepeatedSeamCheckpoint seams prizes runs) : List (Seam widths) := activeSlots (state.slots ())

theorem prepare_active (state : RepeatedSeamCheckpoint seams prizes runs)
    (ready : prepareRepeated seams prizes runs = some state) : state.activeSeams = SeamRun.expand runs := by
  unfold prepareRepeated at ready
  dsimp only at ready
  split at ready
  · obtain rfl := Option.some.inj ready
    change activeSlots (seamSlots runs _ (RetiredOrdinals.empty _)) = _
    simp [seamSlots_empty,activeSlots,List.filterMap_map,Function.comp_def]
  · contradiction

theorem count_exact (state : RepeatedSeamCheckpoint seams prizes runs) :
    state.count = state.baseCount + (runs.map (·.count)).sum := by
  have size := congrArg List.length state.inventory
  simpa [state.baseCount_eq,seamSlots,SeamRun.length_expand] using size

/-- Check the live bit of an original added ordinal without reading its arc payload. -/
def seamLive (state : RepeatedSeamCheckpoint seams prizes runs) (i : Nat) : Bool :=
  decide (state.baseCount+i < state.count) && !state.program.retired.contains (state.baseCount+i)

theorem seamLive_exact (state : RepeatedSeamCheckpoint seams prizes runs) (i : Nat) :
    state.seamLive i = ((state.slots ())[i]?).any Prod.snd := by
  have size : state.count = state.baseCount+(SeamRun.expand runs).length := by
    simpa [SeamRun.length_expand] using state.count_exact
  rw [slots,seamSlots_get]
  by_cases inside : i < (SeamRun.expand runs).length
  · simp [seamLive,List.getElem?_eq_getElem inside,show state.baseCount+i < state.count by omega]
  · simp [seamLive,List.getElem?_eq_none (by omega : (SeamRun.expand runs).length ≤ i),
      show ¬ state.baseCount+i < state.count by omega]

/-- The first nonempty half-open interval of live added occurrences at or after the original ordinal. -/
def liveSeamInterval (state : RepeatedSeamCheckpoint seams prizes runs) (start : Nat) : Option (Nat × Nat) :=
  (state.program.retired.liveInterval (state.baseCount+start)).map fun (lo,hi) =>
    (lo-state.baseCount,hi-state.baseCount)

theorem liveSeamInterval_none (state : RepeatedSeamCheckpoint seams prizes runs) (start : Nat) :
    state.liveSeamInterval start = none ↔ ∀ i, start ≤ i → state.seamLive i = false := by
  rw [liveSeamInterval,Option.map_eq_none',RetiredOrdinals.liveInterval_none]
  constructor
  · intro missing i lower
    by_cases inside : state.baseCount+i < state.count
    · simp [seamLive,inside,missing _ (by omega) inside]
    · simp [seamLive,inside]
  · intro missing i lower inside
    have offset : state.baseCount+(i-state.baseCount) = i := by omega
    have bit := missing (i-state.baseCount) (by omega)
    simpa [seamLive,offset,inside] using bit

theorem liveSeamInterval_some (state : RepeatedSeamCheckpoint seams prizes runs) (start lo hi : Nat)
    (found : state.liveSeamInterval start = some (lo,hi)) :
    start ≤ lo ∧ lo < hi ∧ hi ≤ state.count-state.baseCount ∧
    (∀ i, start ≤ i → i < lo → state.seamLive i = false) ∧
    (∀ i, lo ≤ i → i < hi → state.seamLive i = true) ∧
    (hi < state.count-state.baseCount → state.seamLive hi = false) := by
  rw [liveSeamInterval] at found
  cases selected : state.program.retired.liveInterval (state.baseCount+start) with
  | none => simp [selected] at found
  | some interval =>
    obtain ⟨first,last⟩ := interval
    simp only [selected] at found
    have exact : (first-state.baseCount,last-state.baseCount) = (lo,hi) := Option.some.inj found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj exact.symm
    obtain ⟨lower,nonempty,bound,skipped,live,next⟩ := state.program.retired.liveInterval_some _ _ _ selected
    refine ⟨by omega,by omega,by omega,?_,?_,?_⟩
    · intro i after before
      simp [seamLive,skipped (state.baseCount+i) (by omega) (by omega)]
    · intro i after before
      simp [seamLive,show state.baseCount+i < state.count by omega,live (state.baseCount+i) (by omega) (by omega)]
    · intro inside
      have offset : state.baseCount+(last-state.baseCount) = last := by omega
      simp [seamLive,offset,next (by omega)]

private theorem retainsExpanded (state : RepeatedSeamCheckpoint seams prizes runs) :
    RetainsSeams seams prizes (SeamRun.expand runs) :=
  fun e used => state.retained e ((SeamRun.mem_expand runs e).mp used)

private theorem retainsActive (state : RepeatedSeamCheckpoint seams prizes runs) : RetainsSeams seams prizes state.activeSeams := by
  intro e used
  obtain ⟨s,here,found⟩ := List.mem_filterMap.mp used
  have same : s.1 = e := by cases s with | mk f live => cases live <;> simp_all
  apply state.retainsExpanded e
  rw [← state.originalSlots,← same]
  exact List.mem_map_of_mem here

def value (state : RepeatedSeamCheckpoint seams prizes runs) : Nat := state.total-state.flow.minimum

private theorem cutCost_exact (state : RepeatedSeamCheckpoint seams prizes runs) (side : Nat → Bool) :
    (Network.ofArcs state.size state.program.decode).cutCost side =
      (Network.ofArcs (compile seams prizes).vertexCount
        ((compile seams prizes).arcs++editArcs seams prizes state.activeSeams)).cutCost side := by
  let n := (compile seams prizes).vertexCount
  have retained : RetainsSeams seams prizes ((state.slots ()).map Prod.fst) := state.originalSlots.symm ▸ state.retainsExpanded
  have same := slotArcs_active seams prizes (state.slots ()) retained
  have eq : Network.ofArcs n ((compile seams prizes).arcs ++ (state.slots ()).map (slotArc seams prizes)) =
      Network.ofArcs n ((compile seams prizes).arcs ++ editArcs seams prizes state.activeSeams) := by
    apply SparseNetwork.dense_ext (by simp [Network.size_ofArcs]) (Network.square_ofArcs _ _) (Network.square_ofArcs _ _)
    intro i j _ _
    rw [Network.capacity_ofArcs_append _ _ _ (compile_bounded seams prizes),
      Network.capacity_ofArcs_append _ _ _ (compile_bounded seams prizes),same]
    rfl
  calc
    _ = (Network.ofArcs n state.program.decode).cutCost side :=
      congrArg (fun size => (Network.ofArcs size state.program.decode).cutCost side) state.size_eq
    _ = _ := by
      rw [state.inventory]
      exact congrArg (fun net : Network => net.cutCost side) eq

private theorem minimum_reward (state : RepeatedSeamCheckpoint seams prizes runs) (t : Thresholds widths)
    (legal : Legal (seams++state.activeSeams) t) : state.flow.minimum+reward prizes t ≤ totalPrize prizes := by
  let side := unpack (names seams prizes) (paint t)
  have minimum := state.flow.optimal side ⟨rfl,rfl⟩
  have cost := edit_paint state.retainsActive t legal
  exact cost ▸ Nat.add_le_add_right (Nat.le_trans minimum (Nat.le_of_eq (state.cutCost_exact side))) (reward prizes t)

private def scannedWitness (state : RepeatedSeamCheckpoint seams prizes runs) := by
  let side := state.flow.run.cut.reached
  have cost := (state.cutCost_exact side).symm.trans state.flow.minimum_exact.symm
  have bound := state.minimum_reward (EndpointSignatures.zeros widths) (EndpointSignatures.zeros_legal _)
  exact editRead state.retainsActive state.flow.run.cut.reached state.flow.terminal cost (by omega)

/-- Query one lane directly from the compressed solution's cut. -/
def thresholdAt (state : RepeatedSeamCheckpoint seams prizes runs) (i : Fin m) : Nat :=
  state.coordinates.lastFalse state.flow.run.cut.reached i

private theorem thresholdAt_scanned (state : RepeatedSeamCheckpoint seams prizes runs) (i : Fin m) :
    state.thresholdAt i = (state.scannedWitness.val i).val :=
  state.coordinates.lastFalse_eq _ _ _ (state.scannedWitness.property.2.2.2 i)
    (state.scannedWitness.property.2.2.1 i)

/-- Each coordinate is evaluated on demand. The vector is a single legal maximizing witness. -/
def threshold (state : RepeatedSeamCheckpoint seams prizes runs) :
    {t : Thresholds widths // Legal (seams++state.activeSeams) t ∧ reward prizes t = state.value} := by
  let read := state.thresholdAt
  let t : Thresholds widths := fun i => ⟨read i,by
    rw [show read i = (state.scannedWitness.val i).val from state.thresholdAt_scanned i]
    exact (state.scannedWitness.val i).isLt⟩
  have same : t = state.scannedWitness.val := funext fun i => Fin.ext (state.thresholdAt_scanned i)
  refine ⟨t,?_⟩
  rw [same]
  have cost := state.scannedWitness.property.2.1
  exact ⟨state.scannedWitness.property.1,by unfold value; rw [state.total_eq]; omega⟩

theorem value_exact (state : RepeatedSeamCheckpoint seams prizes runs) :
    state.value = (solve (seams++state.activeSeams) prizes).value := by
  let best := solve (seams++state.activeSeams) prizes
  have upper := best.greatest state.threshold.val state.threshold.property.1
  rw [state.threshold.property.2,← best.value_exact] at upper
  have lower := state.minimum_reward best.threshold best.legal
  rw [← best.value_exact] at lower
  change state.value = best.value
  exact Nat.le_antisymm upper (by unfold value; rw [state.total_eq]; omega)

/-- Read one Life or HighLife cell using the already verified observation key. -/
def cellAt (state : RepeatedSeamCheckpoint seams prizes runs) (time : Nat) : Config :=
  fun p => (IndependentGliderQueries.probe widths time p).eval state.thresholdAt

theorem cellAt_read (state : RepeatedSeamCheckpoint seams prizes runs) (time : Nat) :
    state.cellAt time = IndependentGliderQueries.read widths state.threshold.val time :=
  IndependentGliderQueries.probe_exact widths state.threshold.val time

theorem cellAt_exact (state : RepeatedSeamCheckpoint seams prizes runs) (rule : Rule)
    (supported : rule = life ∨ rule = highLife) (time : Nat) :
    state.cellAt time = evolve rule time ((IndependentGliderQueries.grid widths state.threshold.val).decode 0) := by
  rw [cellAt_read,IndependentGliderQueries.read_exact rule supported]

theorem cellAt_advance (state : RepeatedSeamCheckpoint seams prizes runs) (rule : Rule)
    (supported : rule = life ∨ rule = highLife) (time ticks : Nat) :
    state.cellAt (time+ticks) = evolve rule ticks (state.cellAt time) := by
  rw [cellAt_exact state rule supported,cellAt_exact state rule supported,evolve_add]

open DelayedBlocks.Dense.Named.LifeHistory.RectangleCover in
theorem cellAt_respects (state : RepeatedSeamCheckpoint seams prizes runs) (time : Nat) (e : Seam widths)
    (used : e ∈ seams++state.activeSeams) :
    state.cellAt time (Glider.marker time e.src.val e.trigger.val) = true →
      state.cellAt time (Glider.marker time e.dst.val e.target.val) = true := by
  rw [cellAt_read,IndependentGliderQueries.marker_read,IndependentGliderQueries.marker_read]
  simpa [HighLifeRowBlocks.Clause.Chain.bits,Seam.fits] using state.threshold.property.1 e used

/-- The added seam ordinal is relative to the first compressed run, regardless of virtual length. -/
def seamArcAt (state : RepeatedSeamCheckpoint seams prizes runs) (i : Nat) : Option WeightedArc :=
  state.program.read (state.baseCount+i)

theorem seamArcAt_visits_le (state : RepeatedSeamCheckpoint seams prizes runs) (i : Nat) :
    state.program.source.readVisits (state.baseCount+i) ≤
      max (NamedBalancedFold.levels state.baseCount) (NamedBalancedFold.levels (runs.filter fun r => 0 < r.count).length)+2 :=
  Nat.le_trans (state.program.source.readVisits_le _) state.heightBound

theorem seamArcAt_exact (state : RepeatedSeamCheckpoint seams prizes runs) (i : Nat) :
    state.seamArcAt i = ((state.slots ())[i]?).map (slotArc seams prizes) := by
  have endBase : (compile seams prizes).arcs.length ≤ state.baseCount+i := by rw [← state.baseCount_eq]; omega
  have pos : state.baseCount+i-(compile seams prizes).arcs.length = i := by
    rw [← state.baseCount_eq,Nat.add_sub_cancel_left]
  rw [seamArcAt,state.program.read_exact,state.inventory,List.getElem?_append_right endBase,pos]
  exact List.getElem?_map

private theorem erasedArc (state : RepeatedSeamCheckpoint seams prizes runs) (i : Nat) (a : WeightedArc)
    (found : state.seamArcAt i = some a) :
    (((state.slots ()).modify i (fun s => (s.1,false))).map (slotArc seams prizes)) =
      ((state.slots ()).map (slotArc seams prizes)).set i {a with capacity := 0} := by
  rw [state.seamArcAt_exact] at found
  cases hit : (state.slots ())[i]? with
  | none => simp [hit] at found
  | some s =>
    have inside := (List.getElem?_eq_some_iff.mp hit).choose
    have selected : slotArc seams prizes s = a := by simpa [hit] using found
    subst a
    apply List.ext_getElem?
    intro j
    by_cases same : j = i
    · subst j
      have mapped : i < ((state.slots ()).map (slotArc seams prizes)).length := by simpa using inside
      rw [List.getElem?_set_self mapped]
      simp [hit,slotArc,Arrow.arc,Arrow.arcUsing]
    · simp [List.getElem?_set_ne (Ne.symm same),List.getElem?_modify_ne _ _ (Ne.symm same)]

private def arcCheckpoint (state : RepeatedSeamCheckpoint seams prizes runs) :
    ArcProgram.Retirement.Checkpoint state.size state.count 0 1 := ⟨state.program,state.flow⟩

private def applyRangeResult (state : RepeatedSeamCheckpoint seams prizes runs) (lo hi : Nat)
    (result : ArcProgram.Retirement.RangeResult state.arcCheckpoint (state.baseCount+lo) (state.baseCount+hi)) :
    RepeatedSeamCheckpoint seams prizes runs := by
  let next := result.next
  have sameSource : next.program.source = state.program.source := result.source_eq
  have inventory : next.program.decode = (compile seams prizes).arcs ++
      (seamSlots runs state.baseCount next.program.retired).map (slotArc seams prizes) := by
    apply List.ext_getElem?
    intro j
    rw [← next.program.read_exact]
    by_cases base : j < (compile seams prizes).arcs.length
    · have outside : ¬ (state.baseCount+lo ≤ j ∧ j < state.baseCount+hi) := by
        rw [state.baseCount_eq]
        omega
      have unchanged : next.program.read j = state.program.read j := by
        simpa [outside,arcCheckpoint] using result.read_exact j
      rw [unchanged,state.program.read_exact,state.inventory,List.getElem?_append_left base,
        List.getElem?_append_left base]
    · let i := j-state.baseCount
      have pos : j = state.baseCount+i := by
        dsimp [i]
        rw [state.baseCount_eq]
        omega
      have exactArc := result.read_exact (state.baseCount+i)
      rw [pos,exactArc,List.getElem?_append_right (by rw [← state.baseCount_eq]; omega),
        ← state.baseCount_eq,Nat.add_sub_cancel_left,List.getElem?_map]
      change (if state.baseCount+lo ≤ state.baseCount+i ∧ state.baseCount+i < state.baseCount+hi then
          (state.seamArcAt i).map (fun a => {a with capacity := 0}) else state.seamArcAt i) = _
      rw [state.seamArcAt_exact,slots,seamSlots_get,seamSlots_get]
      have bits := result.contains_eq (state.baseCount+i)
      change next.program.retired.contains (state.baseCount+i) =
        (decide (state.baseCount+lo ≤ state.baseCount+i ∧ state.baseCount+i < state.baseCount+hi) ||
          state.program.retired.contains (state.baseCount+i)) at bits
      by_cases inside : state.baseCount+lo ≤ state.baseCount+i ∧ state.baseCount+i < state.baseCount+hi
      · cases here : (SeamRun.expand runs)[i]? <;> simp [here,inside,bits,slotArc,Arrow.arc,Arrow.arcUsing]
      · have outside : ¬ (lo ≤ i ∧ i < hi) := by omega
        have unchanged : next.program.retired.contains (state.baseCount+i) =
            state.program.retired.contains (state.baseCount+i) := by
          simp only [bits,decide_eq_false inside,Bool.false_or]
        simp only [if_neg inside,if_neg outside,unchanged]
  exact { state with
    program := next.program
    heightBound := by rw [sameSource]; exact state.heightBound
    inventory := inventory
    flow := next.flow }

/-- Retire a live half-open interval by original added ordinals, combining equal directed endpoints. -/
def retireRange (state : RepeatedSeamCheckpoint seams prizes runs) (lo hi : Nat) :
    Option (RepeatedSeamCheckpoint seams prizes runs) :=
  (state.arcCheckpoint.retireRange (state.baseCount+lo) (state.baseCount+hi)).map (state.applyRangeResult lo hi)

/-- The original positive totals of the interval. Admission separately checks that it is all live. -/
def seamRangeDelta (state : RepeatedSeamCheckpoint seams prizes runs) (lo hi : Nat) : List WeightedArc :=
  (state.program.source.rangeDelta (state.baseCount+lo) (state.baseCount+hi)).positiveArcs

theorem retireRange_capacity (state next : RepeatedSeamCheckpoint seams prizes runs) (lo hi u v : Nat)
    (done : state.retireRange lo hi = some next) :
    (Network.ofArcs state.size state.program.decode).capacity u v =
      (Network.ofArcs next.size next.program.decode).capacity u v+
        (Network.ofArcs state.size (state.seamRangeDelta lo hi)).capacity u v := by
  obtain ⟨result,_,rfl⟩ := Option.map_eq_some'.mp done
  exact result.capacity_eq u v

theorem retireRange_isSome (state : RepeatedSeamCheckpoint seams prizes runs) (lo hi : Nat) :
    (state.retireRange lo hi).isSome = true ↔ lo < hi ∧ state.baseCount+hi ≤ state.count ∧
      ∀ i, lo ≤ i → i < hi → state.seamLive i = true := by
  rw [retireRange,Option.isSome_map',ArcProgram.Retirement.Checkpoint.retireRange_isSome]
  constructor
  · rintro ⟨nonempty,ends,all⟩
    refine ⟨by omega,ends,?_⟩
    intro i lower upper
    have free := all (state.baseCount+i) (by omega) (by omega)
    simpa [seamLive,arcCheckpoint,show state.baseCount+i < state.count by omega] using free
  · rintro ⟨nonempty,ends,all⟩
    refine ⟨by omega,ends,?_⟩
    intro j lower upper
    have pos : state.baseCount+(j-state.baseCount) = j := by omega
    have free := all (j-state.baseCount) (by omega) (by omega)
    simpa [seamLive,pos,arcCheckpoint,show j < state.count by omega] using free

theorem retireRange_slots (state next : RepeatedSeamCheckpoint seams prizes runs) (lo hi i : Nat)
    (done : state.retireRange lo hi = some next) :
    (next.slots ())[i]? = if lo ≤ i ∧ i < hi then ((state.slots ())[i]?).map (fun s => (s.1,false))
      else (state.slots ())[i]? := by
  obtain ⟨result,_,rfl⟩ := Option.map_eq_some'.mp done
  change (seamSlots runs state.baseCount result.next.program.retired)[i]? = _
  rw [seamSlots_get,slots,seamSlots_get]
  have marked := result.contains_eq (state.baseCount+i)
  have shift : (state.baseCount+lo ≤ state.baseCount+i ∧ state.baseCount+i < state.baseCount+hi) ↔
      lo ≤ i ∧ i < hi := by omega
  simp only [shift] at marked
  by_cases inside : lo ≤ i ∧ i < hi
  · simp [inside,marked,Option.map_map,Function.comp_def]
  · simp [inside,marked,arcCheckpoint]

theorem retireRange_arc (state next : RepeatedSeamCheckpoint seams prizes runs) (lo hi i : Nat)
    (done : state.retireRange lo hi = some next) :
    next.seamArcAt i = if lo ≤ i ∧ i < hi then
      (state.seamArcAt i).map (fun a => {a with capacity := 0}) else state.seamArcAt i := by
  obtain ⟨result,_,rfl⟩ := Option.map_eq_some'.mp done
  have shift : (state.baseCount+lo ≤ state.baseCount+i ∧ state.baseCount+i < state.baseCount+hi) ↔
      lo ≤ i ∧ i < hi := by omega
  simpa only [shift] using result.read_exact (state.baseCount+i)

theorem retireRange_index (state next : RepeatedSeamCheckpoint seams prizes runs) (lo hi : Nat)
    (done : state.retireRange lo hi = some next) :
    next.program.source.height = state.program.source.height ∧
    (∀ i, next.program.source.readVisits (next.baseCount+i) = state.program.source.readVisits (state.baseCount+i)) ∧
    next.program.retired.size = state.program.retired.size+(hi-lo) := by
  obtain ⟨result,_,rfl⟩ := Option.map_eq_some'.mp done
  have sameSource : result.next.program.source = state.program.source := result.source_eq
  have size := result.size_eq
  rw [Nat.add_sub_add_left] at size
  exact ⟨congrArg ArcProgram.height sameSource,fun i => congrArg (fun p => p.readVisits (state.baseCount+i)) sameSource,size⟩

private def retireAt (state : RepeatedSeamCheckpoint seams prizes runs) (i : Nat) (a : WeightedArc)
    (found : state.seamArcAt i = some a) : RepeatedSeamCheckpoint seams prizes runs := by
  let edit := state.arcCheckpoint.retireAt (state.baseCount+i) a found
  let next := edit.val
  have exactProgram : next.program =
      state.program.mark (state.baseCount+i) (state.program.read_lt _ a found) := edit.property
  have inventory : next.program.decode = (compile seams prizes).arcs ++
      (seamSlots runs state.baseCount next.program.retired).map (slotArc seams prizes) := by
    have endBase : (compile seams prizes).arcs.length ≤ state.baseCount+i := by rw [← state.baseCount_eq]; omega
    have pos : state.baseCount+i-(compile seams prizes).arcs.length = i := by
      rw [← state.baseCount_eq,Nat.add_sub_cancel_left]
    have erased := state.erasedArc i a found
    simp only [slots] at erased
    rw [exactProgram,state.program.mark_decode _ a found,state.inventory,List.set_append_right _ _ endBase,pos,← erased]
    simp [ArcProgram.Retirement.mark,seamSlots_insert]
  exact { state with
    program := next.program
    heightBound := by rw [exactProgram]; exact state.heightBound
    inventory := inventory
    flow := next.flow }

/-- Retire an added occurrence by original ordinal. Its zero-capacity slot is retained. -/
def retire (state : RepeatedSeamCheckpoint seams prizes runs) (i : Nat) :
    Option (RepeatedSeamCheckpoint seams prizes runs) :=
  match found : state.seamArcAt i with
  | none => none
  | some a => if 0 < a.capacity then some (state.retireAt i a found) else none

private theorem live_arc (state : RepeatedSeamCheckpoint seams prizes runs) (i : Nat) :
    (state.seamArcAt i).any (fun a => 0 < a.capacity) = ((state.slots ())[i]?).any Prod.snd := by
  rw [state.seamArcAt_exact]
  cases hit : (state.slots ())[i]? with
  | none => rfl
  | some s => obtain ⟨e,live⟩ := s; cases live <;> simp [slotArc,Arrow.arc,Arrow.arcUsing]

theorem retire_isSome (state : RepeatedSeamCheckpoint seams prizes runs) (i : Nat) :
    (state.retire i).isSome = ((state.slots ())[i]?).any Prod.snd := by
  rw [← state.live_arc]
  unfold retire
  split
  · rename_i found
    simp [found]
  · rename_i a found
    by_cases positive : 0 < a.capacity <;> simp [found,positive]

/-- Each edit preserves all original arc query paths and marks one more ordinal. -/
theorem retire_index (state next : RepeatedSeamCheckpoint seams prizes runs) (i : Nat)
    (done : state.retire i = some next) : next.program.source.height = state.program.source.height ∧
    (∀ j, next.program.source.readVisits (next.baseCount+j) = state.program.source.readVisits (state.baseCount+j)) ∧
    next.program.retired.size = state.program.retired.size+1 := by
  unfold retire at done
  split at done
  · contradiction
  · split at done
    · obtain rfl := Option.some.inj done
      rename_i a found positive
      let changed := state.arcCheckpoint.retireAt (state.baseCount+i) a found
      have exactProgram : changed.val.program =
          state.program.mark (state.baseCount+i) (state.program.read_lt _ a found) := changed.property
      have absent := state.program.not_retired_of_positive (state.baseCount+i) a found positive
      change changed.val.program.source.height = state.program.source.height ∧
        (∀ j, changed.val.program.source.readVisits (state.baseCount+j) = state.program.source.readVisits (state.baseCount+j)) ∧
          changed.val.program.retired.size = state.program.retired.size+1
      rw [exactProgram]
      simp [ArcProgram.Retirement.mark,RetiredOrdinals.size_insert,absent]
    · contradiction

theorem retire_slots (state next : RepeatedSeamCheckpoint seams prizes runs) (i j : Nat)
    (done : state.retire i = some next) :
    (next.slots ())[j]? = if i = j then ((state.slots ())[j]?).map (fun s => (s.1,false)) else (state.slots ())[j]? := by
  unfold retire at done
  split at done
  · contradiction
  · split at done
    · obtain rfl := Option.some.inj done
      rename_i a found _
      have exactProgram := (state.arcCheckpoint.retireAt (state.baseCount+i) a found).property
      change (seamSlots runs state.baseCount
        (state.arcCheckpoint.retireAt (state.baseCount+i) a found).val.program.retired)[j]? = _
      rw [exactProgram]
      simp only [ArcProgram.Retirement.mark,seamSlots_insert,List.getElem?_modify]
      by_cases same : i = j <;> simp [same,slots,arcCheckpoint]
    · contradiction

/-- Reference relation for successful single-occurrence retirements in ordinal order. -/
inductive RetiresInOrder : Nat → Nat → RepeatedSeamCheckpoint seams prizes runs →
    RepeatedSeamCheckpoint seams prizes runs → Prop
  | empty (start : Nat) (state : RepeatedSeamCheckpoint seams prizes runs) : RetiresInOrder start 0 state state
  | step {start length : Nat} {first middle last : RepeatedSeamCheckpoint seams prizes runs}
      (head : first.retire start = some middle) (rest : RetiresInOrder (start+1) length middle last) :
      RetiresInOrder start (length+1) first last

theorem RetiresInOrder.slots_eq {state next : RepeatedSeamCheckpoint seams prizes runs} {lo length : Nat}
    (edits : RetiresInOrder lo length state next) (i : Nat) :
    (next.slots ())[i]? = if lo ≤ i ∧ i < lo+length then ((state.slots ())[i]?).map (fun s => (s.1,false))
      else (state.slots ())[i]? := by
  induction edits with
  | empty start state => simp [show ¬ (start ≤ i ∧ i < start) by omega]
  | @step start length first middle last head _ ih =>
    rw [ih,first.retire_slots middle start i head]
    by_cases same : start = i
    · subst i
      simp [show ¬ (start+1 ≤ start ∧ start < start+1+length) by omega]
    · have shift : (start+1 ≤ i ∧ i < start+1+length) ↔ (start ≤ i ∧ i < start+(length+1)) := by omega
      simp [same,shift]

theorem RetiresInOrder.exists_of_live (state : RepeatedSeamCheckpoint seams prizes runs) (lo length : Nat)
    (all : ∀ i, lo ≤ i → i < lo+length → state.seamLive i = true) :
    ∃ next, RetiresInOrder lo length state next := by
  induction length generalizing lo state with
  | zero => exact ⟨state,.empty lo state⟩
  | succ length ih =>
    have live := all lo (by omega) (by omega)
    rw [state.seamLive_exact,← state.retire_isSome] at live
    obtain ⟨middle,head⟩ := Option.isSome_iff_exists.mp live
    have restLive (i : Nat) (lower : lo+1 ≤ i) (upper : i < lo+1+length) : middle.seamLive i = true := by
      rw [middle.seamLive_exact,state.retire_slots middle lo i head,if_neg (by omega),← state.seamLive_exact]
      exact all i (by omega) (by omega)
    obtain ⟨last,rest⟩ := ih middle (lo+1) restLive
    exact ⟨last,.step head rest⟩

/-- The batch removes exactly the same constraints and has the same optimum as the sequential reference. -/
theorem retireRange_matches (state batch : RepeatedSeamCheckpoint seams prizes runs) (lo length : Nat)
    (done : state.retireRange lo (lo+length) = some batch) :
    ∃ serial, RetiresInOrder lo length state serial ∧ batch.activeSeams = serial.activeSeams ∧
      batch.value = serial.value := by
  have accepted : (state.retireRange lo (lo+length)).isSome = true := by simp [done]
  obtain ⟨_,_,live⟩ := (state.retireRange_isSome _ _).mp accepted
  obtain ⟨serial,edits⟩ := RetiresInOrder.exists_of_live state lo length live
  have same : batch.slots () = serial.slots () := by
    apply List.ext_getElem?
    intro i
    rw [state.retireRange_slots batch lo (lo+length) i done,edits.slots_eq i]
  have constraints : batch.activeSeams = serial.activeSeams := congrArg activeSlots same
  exact ⟨serial,edits,constraints,by rw [batch.value_exact,serial.value_exact,constraints]⟩

theorem retire_arc (state next : RepeatedSeamCheckpoint seams prizes runs) (i j : Nat)
    (done : state.retire i = some next) :
    next.seamArcAt j = if i = j then (state.seamArcAt j).map (fun a => {a with capacity := 0}) else state.seamArcAt j := by
  rw [next.seamArcAt_exact,state.retire_slots next i j done,state.seamArcAt_exact]
  by_cases same : i = j
  · cases read : (state.slots ())[j]? <;> simp [same,read,slotArc,Arrow.arc,Arrow.arcUsing]
  · simp [same]

theorem retire_active (state next : RepeatedSeamCheckpoint seams prizes runs) (i : Nat)
    (done : state.retire i = some next) (e : Seam widths) :
    e ∈ next.activeSeams ↔ ∃ j, j ≠ i ∧ (state.slots ())[j]? = some (e,true) := by
  have memLive (slots : List (SeamSlot widths)) : e ∈ activeSlots slots ↔ ∃ j : Nat, slots[j]? = some (e,true) := by
    constructor
    · intro used
      obtain ⟨⟨f,live⟩,here,found⟩ := List.mem_filterMap.mp used
      cases live <;> simp at found
      subst f
      exact List.mem_iff_getElem?.mp here
    · rintro ⟨j,found⟩
      exact List.mem_filterMap.mpr ⟨(e,true),List.mem_iff_getElem?.mpr ⟨j,found⟩,rfl⟩
  rw [activeSeams,memLive]
  constructor
  · rintro ⟨j,hit⟩
    rw [state.retire_slots next i j done] at hit
    by_cases same : i = j
    · simp only [same,if_true] at hit
      cases read : (state.slots ())[j]? <;> simp [read] at hit
    · exact ⟨j,Ne.symm same,by simpa [same] using hit⟩
  · rintro ⟨j,other,hit⟩
    exact ⟨j,by rw [state.retire_slots next i j done,if_neg (Ne.symm other),hit]⟩

theorem retire_value_mono (state next : RepeatedSeamCheckpoint seams prizes runs) (i : Nat)
    (done : state.retire i = some next) : state.value ≤ next.value := by
  have legal : Legal (seams++next.activeSeams) state.threshold.val := by
    intro e used
    apply state.threshold.property.1 e
    rcases List.mem_append.mp used with base | edited
    · exact List.mem_append_left _ base
    · obtain ⟨j,_,here⟩ := (state.retire_active next i done e).mp edited
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨(e,true),List.mem_iff_getElem?.mpr ⟨j,here⟩,rfl⟩)
  rw [next.value_exact,Optimum.value_exact,← state.threshold.property.2]
  exact (solve (seams++next.activeSeams) prizes).greatest _ legal

/-- A parallel live occurrence, even in a different run, keeps the selected implication in force. -/
theorem retire_keeps_value (state next : RepeatedSeamCheckpoint seams prizes runs) (i : Nat)
    (done : state.retire i = some next) (e : Seam widths) (selected : (state.slots ())[i]? = some (e,true))
    (still : e ∈ seams ∨ ∃ j : Nat, j ≠ i ∧ (state.slots ())[j]? = some (e,true)) : next.value = state.value := by
  have legal : Legal (seams++state.activeSeams) next.threshold.val := by
    intro f used
    apply next.threshold.property.1 f
    rcases List.mem_append.mp used with base | old
    · exact List.mem_append_left _ base
    · obtain ⟨⟨g,live⟩,here,hit⟩ := List.mem_filterMap.mp old
      cases live <;> simp at hit
      subst g
      obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp here
      by_cases same : j = i
      · subst j
        have eq : f = e := congrArg Prod.fst (Option.some.inj (found.symm.trans selected))
        subst f
        exact still.elim (List.mem_append_left _) (fun h => List.mem_append_right _ ((state.retire_active next i done e).mpr h))
      · exact List.mem_append_right _ ((state.retire_active next i done f).mpr ⟨j,same,found⟩)
  refine Nat.le_antisymm ?_ (state.retire_value_mono next i done)
  rw [state.value_exact,Optimum.value_exact,← next.threshold.property.2]
  exact (solve (seams++state.activeSeams) prizes).greatest _ legal

end RepeatedSeamCheckpoint

/-- Read a retained cutoff bit directly from the stored cut. Unnamed queries have no indexed bit. -/
def IndexedNamedSession.cutBit (indexed : IndexedNamedSession seams prizes active) (p : CutName m) : Option Bool :=
  if indexed.coordinates.contains p then some (indexed.state.flow.run.cut.reached (indexed.coordinates.read p))
  else none

theorem IndexedNamedSession.cutBit_exact (indexed : IndexedNamedSession seams prizes active) (p : CutName m) :
    indexed.cutBit p = if p ∈ indexed.state.keys then some (decide ((indexed.state.threshold.val p.1).val < p.2))
      else none := by
  unfold IndexedNamedSession.cutBit
  by_cases present : p ∈ indexed.state.keys
  · rw [if_pos ((indexed.coordinates.contains_exact p).mpr present),if_pos present,
      indexed.coordinates.read_eq p present]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simpa using indexed.state.threshold_reads p present
  · have missing : indexed.coordinates.contains p ≠ true := fun h => present ((indexed.coordinates.contains_exact p).mp h)
    rw [if_neg missing,if_neg present]

theorem IndexedNamedSession.findGap_isSome (indexed : IndexedNamedSession seams prizes active) (i : Fin m) (c : Nat) :
    (indexed.findGap i c).isSome = true ↔ 0 < c ∧ c ≤ widths i ∧ (i,c) ∉ indexed.state.keys := by
  let state := indexed.state
  have anchor (p : Nat) (endAt : p = 0 ∨ p = widths i+1) : (i,p) ∈ state.keys := by
    apply state.originalKeys
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨i,mem_finRange i,by simpa using endAt⟩
  rw [findGap,NameIndex.findGap_isSome]
  constructor
  · rintro ⟨fresh,⟨a,_,al⟩,⟨b,listed,br⟩⟩
    have top := state.cutBound (i,b) listed
    change b ≤ widths i+1 at top
    exact ⟨by omega,by omega,fresh⟩
  · rintro ⟨positive,inside,fresh⟩
    exact ⟨fresh,⟨0,anchor 0 (.inl rfl),positive⟩,
      ⟨widths i+1,anchor _ (.inr rfl),Nat.lt_succ_of_le inside⟩⟩

/-- Find the newest positive occurrence of the exact shortcut. -/
def IndexedNamedSession.lookup (indexed : IndexedNamedSession seams prizes active)
    (gap : NameGap indexed.state.keys) :
    Option {pos : Nat // (indexed.state.arcs ())[pos]? = some (indexed.state.shortcut gap)} :=
  let shortcut := indexed.state.shortcut gap
  indexed.directory.lookup shortcut.tail shortcut.head

theorem IndexedNamedSession.lookup_isSome (indexed : IndexedNamedSession seams prizes active)
    (gap : NameGap indexed.state.keys) : (indexed.lookup gap).isSome = true ↔ indexed.state.shortcut gap ∈ indexed.state.arcs () :=
  let shortcut := indexed.state.shortcut gap
  indexed.directory.lookup_isSome shortcut.tail shortcut.head

/-- Refine and keep the shortcut, inserting both new hard arcs in the index. -/
def IndexedNamedSession.refine (indexed : IndexedNamedSession seams prizes active) (gap : NameGap indexed.state.keys) :
    IndexedNamedSession seams prizes active := by
  let state := indexed.state
  let next := state.refine gap
  let directory := indexed.directory.extend (state.bridgeEdges gap)
  let coordinates := indexed.coordinates.insert (gap.lane,gap.middle) next.address
    (fun key old _ => state.refine_address gap key old)
  exact IndexedNamedSession.attach next (directory.rebase (state.refine_inventory gap).symm) coordinates

/-- Replace just the newest matching shortcut, and index both new arcs using the old count. -/
def IndexedNamedSession.refineReplacing (indexed : IndexedNamedSession seams prizes active)
    (gap : NameGap indexed.state.keys) : Option (IndexedNamedSession seams prizes active) := by
  let state := indexed.state
  let shortcut := state.shortcut gap
  match found : indexed.lookup gap with
  | none => exact none
  | some entry =>
    let worked := state.refineReplacing gap entry.val entry.property
    let next := worked.val
    have head : (indexed.directory.buckets.getD (shortcut.tail,shortcut.head) []).head? = some entry.val :=
      indexed.directory.lookup_head shortcut.tail shortcut.head found
    let retired := indexed.directory.retireHead shortcut.tail shortcut.head entry.val head (Nat.zero_lt_succ _)
    let directory := (retired.extend (state.bridgeEdges gap)).rebase
      (state.refineReplacing_inventory gap entry.val entry.property).symm
    have total := state.refineReplacing_total gap entry.val entry.property
    let coordinates := indexed.coordinates.insert (gap.lane,gap.middle) next.address (fun p used _ => by
      change (state.refineReplacing gap entry.val entry.property).val.address p = _
      rw [worked.property.2.2.1]
      exact state.refine_address gap p used)
    exact some (IndexedNamedSession.attach next (congrArg (·+1) total.symm ▸ directory)
      (coordinates.rebase worked.property.2.1.symm (fun _ _ => rfl)))

theorem IndexedNamedSession.refineReplacing_isSome (indexed : IndexedNamedSession seams prizes active)
    (gap : NameGap indexed.state.keys) :
    (indexed.refineReplacing gap).isSome = true ↔ indexed.state.shortcut gap ∈ indexed.state.arcs () := by
  rw [← indexed.lookup_isSome gap]
  unfold IndexedNamedSession.refineReplacing
  dsimp only
  split <;> rename_i found <;> simp [found]

/-- Append the already named seam batch and register its hard occurrences. -/
def IndexedNamedSession.append (indexed : IndexedNamedSession seams prizes active) (more : List (Seam widths)) :
    Option (IndexedNamedSession seams prizes (active++more)) := by
  let state := indexed.state
  let has := indexed.coordinates.contains
  let fits := more.all fun e => has (e.src,e.trigger.val+1) && has (e.dst,e.target.val+1)
  if yes : fits = true then
    have named : NamedSeams state.keys more := by simpa [fits,has,NamedSeams,List.all_eq_true] using yes
    let next := state.appendChecked more named
    let directory := indexed.directory.extend (more.map state.seamEdge)
    exact some (IndexedNamedSession.attach next directory indexed.coordinates)
  else exact none

theorem IndexedNamedSession.append_isSome (indexed : IndexedNamedSession seams prizes active) (more : List (Seam widths)) :
    (indexed.append more).isSome = true ↔ NamedSeams indexed.state.keys more := by
  unfold IndexedNamedSession.append
  dsimp only
  split
  · rename_i yes
    simpa [NamedSeams,List.all_eq_true] using yes
  · rename_i no
    constructor
    · intro impossible
      cases impossible
    · intro ready
      exact False.elim (no (by simpa [NamedSeams,List.all_eq_true] using ready))

open ThresholdSeamClosure.GroupBudget
open IndependentChainConditionalBudget (Layout Port)
open ThresholdSeamClosure.EndpointSignatures (PhysicalSecondBatchBudget)

/-- Compile the actual widest-unread interval weights of a legal quota vector. -/
def quotaPrizes (items : List (FixedEnds widths)) (qs : List Nat)
    (fits : QuotaBoxSearch.Contains (SharedQuota.box items) qs) : List (Prize widths) :=
  (List.finRange items.length).map fun i =>
    let a := items.get i
    ⟨a.lane,a.piece.lo,a.piece.hi,a.cap,Nat.le_trans a.left.1 (by have := a.left.2; omega),PieceAntichain.gapWeight items qs fits i⟩

private def occupancy (items : List (FixedEnds widths)) (t : Thresholds widths) (i : Fin items.length) : Bool :=
  let a := items.get i
  decide (a.piece.lo ≤ (t a.lane).val ∧ (t a.lane).val < a.piece.hi)

private theorem occupancy_exact (items : List (FixedEnds widths)) (qs : List Nat)
    (fits : QuotaBoxSearch.Contains (SharedQuota.box items) qs) (t : Thresholds widths) :
    reward (quotaPrizes items qs fits) t =
      WeightedAntichain.value (PieceAntichain.gapWeight items qs fits) (occupancy items t) := by
  simp only [reward,quotaPrizes,WeightedAntichain.value,WeightedPosetCut.total,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp [Prize.earned,occupancy,WeightedPosetCut.mask]

/-- The endpoint network computes the same exact weighted interior width as the conflict graph. -/
theorem quotaWidth_interior (seams : List (Seam widths)) (items : List (FixedEnds widths)) (outer : List (Port widths))
    (qs : List Nat) (fits : QuotaBoxSearch.Contains (SharedQuota.box items) qs)
    (good : SharedQuota.valid seams items outer = true) :
    reward (quotaPrizes items qs fits) (solve seams (quotaPrizes items qs fits)).threshold =
      PieceAntichain.interiorWidth seams items outer qs fits good := by
  let opt := solve seams (quotaPrizes items qs fits)
  let old := WeightedAntichain.maximize (PieceCompatibility.comparisons seams items)
    (PieceAntichain.gapWeight items qs fits) (PieceAntichain.order seams items outer good)
  have jointly : JointQuota.Common seams (PieceAntichain.select items (occupancy items opt.threshold)) := by
    refine ⟨opt.threshold,opt.legal,?_⟩
    intro a used
    obtain ⟨i,kept,rfl⟩ := List.mem_map.mp used
    have on : occupancy items opt.threshold i = true := (List.mem_filter.mp kept).2
    change (items.get i).piece.lo ≤ (opt.threshold (items.get i).lane).val ∧
      (opt.threshold (items.get i).lane).val < (items.get i).piece.hi
    exact of_decide_eq_true on
  have upper := old.greatest _ ((PieceAntichain.select_common ..).mpr jointly)
  obtain ⟨t,legal,includes⟩ := (PieceAntichain.select_common ..).mp old.compatible
  have mask_le (i : Fin items.length) :
      WeightedPosetCut.mask (old.keep i) (PieceAntichain.gapWeight items qs fits i) ≤
        WeightedPosetCut.mask (occupancy items t i) (PieceAntichain.gapWeight items qs fits i) := by
    cases off : old.keep i
    · simp [WeightedPosetCut.mask,off]
    · have used : items.get i ∈ PieceAntichain.select items old.keep :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨mem_finRange i,off⟩)
      have on : occupancy items t i = true := decide_eq_true (includes _ used)
      simp [WeightedPosetCut.mask,off,on]
  have lower : WeightedAntichain.value (PieceAntichain.gapWeight items qs fits) old.keep ≤
      WeightedAntichain.value (PieceAntichain.gapWeight items qs fits) (occupancy items t) := by
    simp only [WeightedAntichain.value,WeightedPosetCut.total]
    induction List.finRange items.length with
    | nil => exact Nat.le_refl _
    | cons i rest ih => exact Nat.add_le_add (mask_le i) ih
  have best := opt.greatest t legal
  rw [occupancy_exact items qs fits t] at best
  change reward _ opt.threshold = WeightedAntichain.value _ old.keep
  exact Nat.le_antisymm ((occupancy_exact items qs fits opt.threshold).symm ▸ upper) (Nat.le_trans lower best)

def quotaWidth (seams : List (Seam widths)) (items : List (FixedEnds widths)) (qs : List Nat)
    (fits : QuotaBoxSearch.Contains (SharedQuota.box items) qs) : Nat :=
  (solve seams (quotaPrizes items qs fits)).value

/-- Full coverage transfers the optimal cut to the physical second-batch budget. -/
theorem quotaWidth_exact (seams : List (Seam widths)) (layout : Layout widths)
    (items : List (FixedEnds widths)) (outer : List (Port widths)) (qs : List Nat)
    (fits : QuotaBoxSearch.Contains (SharedQuota.box items) qs)
    (good : SharedQuota.valid seams items outer = true)
    (cover : JointGap.Covers (SharedQuota.groups items qs) outer) :
    quotaWidth seams items qs fits = SharedQuota.cost seams items outer qs := by
  rw [quotaWidth,Optimum.value_exact]
  exact (quotaWidth_interior seams items outer qs fits good).trans
    (PieceAntichain.interiorWidth_exact seams layout items outer qs fits good cover)

theorem quotaWidth_physical (seams : List (Seam widths)) (layout : Layout widths)
    (items : List (FixedEnds widths)) (outer : List (Port widths)) (qs : List Nat)
    (fits : QuotaBoxSearch.Contains (SharedQuota.box items) qs)
    (good : SharedQuota.valid seams items outer = true)
    (cover : JointGap.Covers (SharedQuota.groups items qs) outer)
    (source : List (Fin layout.size)) (addresses : source.map layout.port =
      (SharedQuota.groups items qs).flatMap Group.markers ++ outer)
    (rule : Rule) (rules : rule = life ∨ rule = highLife) (clock budget : Nat) :
    PhysicalSecondBatchBudget seams layout rule clock source budget ↔ quotaWidth seams items qs fits ≤ budget := by
  rw [quotaWidth,Optimum.value_exact,quotaWidth_interior seams items outer qs fits good]
  exact PieceAntichain.interiorWidth_physical seams layout items outer qs fits good cover source addresses rule rules clock budget

/-- A retained-name edit history gives the exact second-batch budget when coverage is re-established. -/
theorem SeamHistory.quotaWidth_physical (seams previous : List (Seam widths)) (layout : Layout widths)
    (items : List (FixedEnds widths)) (outer : List (Port widths)) (qs : List Nat)
    (fits : QuotaBoxSearch.Contains (SharedQuota.box items) qs)
    (history : SeamHistory seams (quotaPrizes items qs fits) previous)
    (good : SharedQuota.valid (seams++previous) items outer = true)
    (cover : JointGap.Covers (SharedQuota.groups items qs) outer)
    (source : List (Fin layout.size)) (addresses : source.map layout.port =
      (SharedQuota.groups items qs).flatMap Group.markers ++ outer)
    (rule : Rule) (rules : rule = life ∨ rule = highLife) (clock budget : Nat) :
    PhysicalSecondBatchBudget (seams++previous) layout rule clock source budget ↔ history.value ≤ budget := by
  rw [history.value_exact]
  exact CVLab.ThresholdCuts.quotaWidth_physical (seams++previous) layout items outer qs fits good cover source addresses rule rules clock budget

/-- Refinement also gives the physical budget when the updated seams satisfy the coverage assumptions. -/
theorem RefinedHistory.quotaWidth_physical (seams previous added : List (Seam widths)) (layout : Layout widths)
    (items : List (FixedEnds widths)) (outer : List (Port widths)) (qs : List Nat)
    (fits : QuotaBoxSearch.Contains (SharedQuota.box items) qs)
    (history : SeamHistory seams (quotaPrizes items qs fits) previous)
    (gap : CutGap seams (quotaPrizes items qs fits)) (state : RefinedHistory history gap added)
    (good : SharedQuota.valid ((seams++previous)++added) items outer = true)
    (cover : JointGap.Covers (SharedQuota.groups items qs) outer)
    (source : List (Fin layout.size)) (addresses : source.map layout.port =
      (SharedQuota.groups items qs).flatMap Group.markers ++ outer)
    (rule : Rule) (rules : rule = life ∨ rule = highLife) (clock budget : Nat) :
    PhysicalSecondBatchBudget ((seams++previous)++added) layout rule clock source budget ↔ state.value ≤ budget := by
  rw [state.value_exact]
  exact CVLab.ThresholdCuts.quotaWidth_physical ((seams++previous)++added) layout items outer qs fits
    good cover source addresses rule rules clock budget

/-- The physical interpretation follows any finite sequence of refinements and supported appends. -/
theorem NamedSession.quotaWidth_physical (seams active : List (Seam widths)) (layout : Layout widths)
    (items : List (FixedEnds widths)) (outer : List (Port widths)) (qs : List Nat)
    (fits : QuotaBoxSearch.Contains (SharedQuota.box items) qs)
    (state : NamedSession seams (quotaPrizes items qs fits) active)
    (good : SharedQuota.valid active items outer = true)
    (cover : JointGap.Covers (SharedQuota.groups items qs) outer)
    (source : List (Fin layout.size)) (addresses : source.map layout.port =
      (SharedQuota.groups items qs).flatMap Group.markers ++ outer)
    (rule : Rule) (rules : rule = life ∨ rule = highLife) (clock budget : Nat) :
    PhysicalSecondBatchBudget active layout rule clock source budget ↔ state.value ≤ budget := by
  rw [state.value_exact]
  exact CVLab.ThresholdCuts.quotaWidth_physical active layout items outer qs fits good cover source addresses rule rules clock budget

/-- Physical budgets depend only on the active seams. Reserved names do not impose a condition. -/
theorem SeamHistory.reservedQuotaWidth_physical (initial previous : List (Seam widths)) (layout : Layout widths)
    (items : List (FixedEnds widths)) (outer : List (Port widths)) (qs : List Nat)
    (fits : QuotaBoxSearch.Contains (SharedQuota.box items) qs)
    (history : SeamHistory (reserveSeams initial) (quotaPrizes items qs fits) previous)
    (good : SharedQuota.valid previous items outer = true)
    (cover : JointGap.Covers (SharedQuota.groups items qs) outer)
    (source : List (Fin layout.size)) (addresses : source.map layout.port =
      (SharedQuota.groups items qs).flatMap Group.markers ++ outer)
    (rule : Rule) (rules : rule = life ∨ rule = highLife) (clock budget : Nat) :
    PhysicalSecondBatchBudget previous layout rule clock source budget ↔ history.value ≤ budget := by
  rw [history.reservedValue_exact initial]
  exact CVLab.ThresholdCuts.quotaWidth_physical previous layout items outer qs fits good cover source addresses rule rules clock budget

end CVLab.ThresholdCuts

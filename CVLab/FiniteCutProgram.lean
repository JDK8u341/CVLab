import CVLab.FiniteCutCompact
import CVLab.FiniteCutBulkDecrease
import CVLab.NamedBalancedFold
import CVLab.OrdinalMask

namespace CVLab.FiniteCapacityFlow

open CutReuse

/-- A finite arc inventory indexed by its vertex bound and number of logical occurrences. -/
inductive ArcProgram (n : Nat) : Nat → Type where
  | empty : ArcProgram n 0
  | copies (count : Nat) (arc : WeightedArc) (bounded : arc.bounded n) : ArcProgram n count
  | join {leftCount rightCount : Nat} (left : ArcProgram n leftCount) (right : ArcProgram n rightCount) :
      ArcProgram n (leftCount+rightCount)

namespace ArcProgram

variable {n count : Nat}

/-- Materialize the original occurrence sequence when explicitly requested. -/
def decode : {count : Nat} → ArcProgram n count → List WeightedArc
  | _,.empty => []
  | _,.copies count arc _ => List.replicate count arc
  | _,.join left right => left.decode ++ right.decode

private def decodeOnto : {count : Nat} → ArcProgram n count → List WeightedArc → List WeightedArc
  | _,.empty,tail => tail
  | _,.copies count arc _,tail => List.replicate count arc ++ tail
  | _,.join left right,tail => decodeOnto left (decodeOnto right tail)

private theorem decodeOnto_eq (program : ArcProgram n count) (tail : List WeightedArc) :
    decodeOnto program tail = program.decode ++ tail := by
  induction program generalizing tail with
  | empty | copies => rfl
  | join left right ihl ihr => simp [decodeOnto,decode,ihl,ihr,List.append_assoc]

private def decodeList (program : ArcProgram n count) : List WeightedArc := decodeOnto program []

@[csimp] private theorem decode_eq_decodeList : @decode = @decodeList := by
  funext n count program
  simp [decodeList,decodeOnto_eq]

@[simp] theorem length_decode (program : ArcProgram n count) : program.decode.length = count := by
  induction program <;> simp_all [decode]

/-- Count the nodes of the finite expression tree, counting a shared subtree once per use. -/
def nodes : {count : Nat} → ArcProgram n count → Nat
  | _,.empty | _,.copies _ _ _ => 1
  | _,.join left right => left.nodes+right.nodes+1

def height : {count : Nat} → ArcProgram n count → Nat
  | _,.empty | _,.copies _ _ _ => 1
  | _,.join left right => max left.height right.height+1

theorem decode_bounded (program : ArcProgram n count) : ∀ a ∈ program.decode, a.bounded n := by
  induction program with
  | empty => simp [decode]
  | copies count arc bound =>
    intro a used
    exact (List.mem_replicate.mp used).2 ▸ bound
  | join left right leftBound rightBound =>
    intro a used
    exact (List.mem_append.mp used).elim (leftBound a) (rightBound a)

private theorem decode_cast {u v : Nat} (h : u = v) (program : ArcProgram n u) :
    (h ▸ program : ArcProgram n v).decode = program.decode := by cases h; rfl

/-- A physical arc and its logical multiplicity. The endpoints are already checked. -/
structure Run (n : Nat) where
  count : Nat
  arc : WeightedArc
  bounded : arc.bounded n

def Run.expand (run : Run n) : List WeightedArc := List.replicate run.count run.arc

private abbrev Packed (n : Nat) := Σ count, ArcProgram n count

private def packRun (run : Run n) : Packed n := ⟨run.count,.copies run.count run.arc run.bounded⟩

private def joinPacked (left right : Packed n) : Packed n := ⟨left.1+right.1,left.2.join right.2⟩

/-- Pair adjacent runs in rounds. Logical multiplicities stay inside leaves. -/
def balance (runs : List (Run n)) : Σ count, ArcProgram n count :=
  match NamedBalancedFold.balanced runs with
  | none => ⟨0,.empty⟩
  | some tree => tree.fold joinPacked packRun

theorem balance_decode (runs : List (Run n)) : (balance runs).2.decode = runs.flatMap Run.expand := by
  have order := NamedBalancedFold.balanced_flat runs
  unfold balance
  split
  · rename_i missing
    simp [missing] at order
    subst runs
    rfl
  · rename_i tree hit
    have leaves : tree.flat = runs := by simpa [hit] using order
    have shape := tree.fold_map joinPacked packRun (fun p : Packed n => p.2.decode) List.append (fun _ _ => rfl)
    change (tree.fold joinPacked packRun).2.decode = _
    dsimp only at shape
    rw [shape,tree.fold_append,leaves]
    rfl

theorem balance_height (runs : List (Run n)) : (balance runs).2.height ≤ NamedBalancedFold.levels runs.length+1 := by
  unfold balance
  split
  · change 1 ≤ NamedBalancedFold.levels runs.length+1
    omega
  · rename_i tree hit
    have localBound := tree.fold_height_bound joinPacked packRun (fun p : Packed n => p.2.height)
      (fun _ _ => rfl) 1 (fun _ _ => Nat.le_refl 1)
    have bound := NamedBalancedFold.balanced_height runs tree hit
    exact Nat.le_trans localBound (by omega)

private def singleRuns (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n) : List (Run n) :=
  arcs.pmap (fun a h => ⟨1,a,h⟩) bounded

private theorem singleRuns_decode (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n) :
    (singleRuns arcs bounded).flatMap Run.expand = arcs := by
  simp [singleRuns,List.flatMap_def,List.map_pmap,Run.expand,Function.comp_def]
  exact List.flatMap_singleton' arcs

/-- Lift an explicit ordered inventory into a balanced arc tree. -/
def ofArcs (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n) :
    {program : ArcProgram n arcs.length // program.decode = arcs} := by
  let built := balance (singleRuns arcs bounded)
  have ordered : built.2.decode = arcs := (balance_decode _).trans (singleRuns_decode arcs bounded)
  have count : built.1 = arcs.length := built.2.length_decode.symm.trans (congrArg List.length ordered)
  exact ⟨count ▸ built.2,(decode_cast count built.2).trans ordered⟩

theorem ofArcs_height (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n) :
    (ofArcs arcs bounded).val.height ≤ NamedBalancedFold.levels arcs.length+1 := by
  have cast {a b : Nat} (eq : a = b) (p : ArcProgram n a) : (eq ▸ p : ArcProgram n b).height = p.height := by
    cases eq
    rfl
  dsimp only [ofArcs]
  rw [cast]
  simpa [singleRuns,List.length_pmap] using balance_height (singleRuns arcs bounded)

/-- Read a logical occurrence by following only the branch that contains its original ordinal. -/
def read : {count : Nat} → ArcProgram n count → Nat → Option WeightedArc
  | _,.empty,_ => none
  | _,.copies count arc _,i => if i < count then some arc else none
  | _,.join (leftCount := leftCount) left right,i => if i < leftCount then left.read i else right.read (i-leftCount)

/-- The number of arc-tree nodes visited by the branch choices of `read`. -/
def readVisits : {count : Nat} → ArcProgram n count → Nat → Nat
  | _,.empty,_ | _,.copies _ _ _,_ => 1
  | _,.join (leftCount := leftCount) left right,i =>
    1 + (if i < leftCount then left.readVisits i else right.readVisits (i-leftCount))

theorem readVisits_le (program : ArcProgram n count) (i : Nat) : program.readVisits i ≤ program.height := by
  induction program generalizing i with
  | empty | copies => simp [readVisits,height]
  | @join l r left right ihl ihr =>
    by_cases leftSide : i < l
    · simp only [readVisits,height,if_pos leftSide]
      have le := Nat.le_trans (ihl i) (Nat.le_max_left left.height right.height)
      omega
    · simp only [readVisits,height,if_neg leftSide]
      have le := Nat.le_trans (ihr (i-l)) (Nat.le_max_right left.height right.height)
      omega

theorem read_exact (program : ArcProgram n count) (i : Nat) : program.read i = program.decode[i]? := by
  induction program generalizing i with
  | empty => rfl
  | copies count arc bound => by_cases inside : i < count <;> simp [read,decode,List.getElem?_replicate,inside]
  | @join leftCount rightCount left right leftExact rightExact =>
    by_cases inside : i < leftCount
    · have inLeft : i < left.decode.length := by simpa
      simp [read,decode,inside,List.getElem?_append_left inLeft,leftExact]
    · have beyond : left.decode.length ≤ i := by simpa using Nat.le_of_not_gt inside
      simp [read,decode,inside,List.getElem?_append_right beyond,rightExact]

/-- The part of the original run from the requested ordinal through the end of its leaf. -/
structure RunSuffix (program : ArcProgram n count) (start : Nat) where
  stop : Nat
  arc : WeightedArc
  bounded : arc.bounded n
  nonempty : start < stop
  stopBound : stop ≤ count
  exactAt : ∀ i, start ≤ i → i < stop → program.read i = some arc

def runSuffix : {count : Nat} → (program : ArcProgram n count) → (start : Nat) → Option (RunSuffix program start)
  | _,.empty,_ => none
  | _,.copies count arc bounded,start =>
    if inside : start < count then
      some ⟨count,arc,bounded,inside,Nat.le_refl _,fun i _ before => by simp [read,before]⟩
    else none
  | _,.join (leftCount := leftCount) left right,start =>
    if inLeft : start < leftCount then
      (runSuffix left start).map fun hit =>
        ⟨hit.stop,hit.arc,hit.bounded,hit.nonempty,by have := hit.stopBound; omega,
          fun i after before => by
            rw [read,if_pos (Nat.lt_of_lt_of_le before hit.stopBound)]
            exact hit.exactAt i after before⟩
    else
      (runSuffix right (start-leftCount)).map fun hit =>
        ⟨leftCount+hit.stop,hit.arc,hit.bounded,by have := hit.nonempty; omega,
          Nat.add_le_add_left hit.stopBound _,fun i after before => by
            rw [read,if_neg (by omega)]
            exact hit.exactAt (i-leftCount) (by omega) (by omega)⟩

theorem runSuffix_isSome (program : ArcProgram n count) (start : Nat) :
    (program.runSuffix start).isSome = decide (start < count) := by
  induction program generalizing start with
  | empty => simp [runSuffix]
  | copies count arc bounded => by_cases h : start < count <;> simp [runSuffix,h]
  | @join l r left right ihLeft ihRight =>
    by_cases h : start < l
    · simp [runSuffix,h,ihLeft,show start < l+r by omega]
    · have same : (start-l < r) ↔ (start < l+r) := by omega
      simp [runSuffix,h,ihRight,same]

/-- Replace one occurrence by copying its path and splitting at most one run. -/
def replace (arc : WeightedArc) (bound : arc.bounded n) : {count : Nat} → ArcProgram n count → Nat → ArcProgram n count
  | _,.empty,_ => .empty
  | _,.copies count old oldBound,i =>
    if inside : i < count then
      let front := (ArcProgram.copies i old oldBound).join (.copies 1 arc bound)
      let next := front.join (.copies (count-i-1) old oldBound)
      have size : i+1+(count-i-1) = count := by omega
      size ▸ next
    else .copies count old oldBound
  | _,.join (leftCount := leftCount) left right,i =>
    if i < leftCount then (replace arc bound left i).join right
    else left.join (replace arc bound right (i-leftCount))

theorem replace_exact (program : ArcProgram n count) (i : Nat) (arc : WeightedArc) (bound : arc.bounded n) :
    (replace arc bound program i).decode = program.decode.set i arc := by
  induction program generalizing i with
  | empty => rfl
  | copies count old oldBound =>
    rw [replace,decode]
    by_cases inside : i < count
    · rw [dif_pos inside,decode_cast,List.set_eq_take_append_cons_drop,
        if_pos (by simpa using inside : i < (List.replicate count old).length)]
      simp [decode,Nat.min_eq_left (Nat.le_of_lt inside),Nat.sub_sub]
    · rw [dif_neg inside,List.set_eq_of_length_le (by simpa using Nat.le_of_not_gt inside)]
      rfl
  | @join leftCount rightCount left right leftExact rightExact =>
    rw [replace,decode]
    by_cases inside : i < leftCount
    · have inLeft : i < left.decode.length := by simpa
      simp [inside,decode,List.set_append_left _ _ inLeft,leftExact]
    · have beyond : left.decode.length ≤ i := by simpa using Nat.le_of_not_gt inside
      simp [inside,decode,List.set_append_right _ _ beyond,rightExact]

private theorem nodes_cast {u v : Nat} (h : u = v) (program : ArcProgram n u) :
    (h ▸ program : ArcProgram n v).nodes = program.nodes := by cases h; rfl

theorem replace_nodes_le (program : ArcProgram n count) (i : Nat) (arc : WeightedArc) (bound : arc.bounded n) :
    (replace arc bound program i).nodes ≤ program.nodes+4 := by
  induction program generalizing i with
  | empty => simp [replace,nodes]
  | copies count old oldBound =>
    by_cases inside : i < count <;> simp [replace,nodes_cast,nodes,inside]
  | @join leftCount rightCount left right ihl ihr =>
    by_cases inside : i < leftCount
    · have le := ihl i
      simp [replace,nodes,inside]
      omega
    · have le := ihr (i-leftCount)
      simp [replace,nodes,inside]
      omega

private def scale (arc : WeightedArc) (count : Nat) : WeightedArc := {arc with capacity := count*arc.capacity}

private def aggregateOnto : {count : Nat} → ArcProgram n count → List WeightedArc → List WeightedArc
  | _,.empty,tail => tail
  | _,.copies count arc _,tail => if count = 0 then tail else scale arc count :: tail
  | _,.join left right,tail => aggregateOnto left (aggregateOnto right tail)

/-- One weighted arc per nonempty run gives the same capacities as all of its occurrences. -/
def aggregate (program : ArcProgram n count) : List WeightedArc := aggregateOnto program []

private theorem aggregateOnto_eq (program : ArcProgram n count) (tail : List WeightedArc) :
    aggregateOnto program tail = program.aggregate ++ tail := by
  induction program generalizing tail with
  | empty => rfl
  | copies count arc bound => by_cases zero : count = 0 <;> simp [aggregateOnto,aggregate,zero]
  | join left right ihl ihr =>
    simp only [aggregate,aggregateOnto]
    rw [ihl (aggregateOnto right tail),ihl (aggregateOnto right []),ihr tail,List.append_assoc]
    rfl

private theorem aggregate_join {l r : Nat} (left : ArcProgram n l) (right : ArcProgram n r) :
    (left.join right).aggregate = left.aggregate ++ right.aggregate :=
  aggregateOnto_eq left right.aggregate

theorem aggregate_bounded (program : ArcProgram n count) : ∀ a ∈ program.aggregate, a.bounded n := by
  induction program with
  | empty => simp [aggregate,aggregateOnto]
  | copies count arc bound =>
    by_cases zero : count = 0
    · simp [aggregate,aggregateOnto,zero]
    · simpa [aggregate,aggregateOnto,zero,scale,WeightedArc.bounded] using bound
  | join left right leftBound rightBound =>
    intro a used
    rw [aggregate_join] at used
    exact (List.mem_append.mp used).elim (leftBound a) (rightBound a)

theorem aggregate_length_le (program : ArcProgram n count) : program.aggregate.length ≤ count := by
  induction program with
  | empty => simp [aggregate,aggregateOnto]
  | copies count arc bound => by_cases zero : count = 0 <;> simp [aggregate,aggregateOnto,zero] <;> omega
  | join left right leftBound rightBound =>
    simpa [aggregate_join] using Nat.add_le_add leftBound rightBound

theorem aggregate_length_le_nodes (program : ArcProgram n count) : program.aggregate.length ≤ program.nodes := by
  induction program with
  | empty => simp [aggregate,aggregateOnto,nodes]
  | copies count arc bound => by_cases zero : count = 0 <;> simp [aggregate,aggregateOnto,nodes,zero]
  | join left right leftBound rightBound =>
    rw [aggregate_join,List.length_append,nodes]
    omega

private theorem capacity_copies (arc : WeightedArc) (bound : arc.bounded n) (count i j : Nat) :
    (Network.ofArcs n (List.replicate count arc)).capacity i j =
      if arc.tail = i ∧ arc.head = j then count*arc.capacity else 0 := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [List.replicate_succ,Network.capacity_ofArcs_cons n _ _ bound,ih]
    split <;> simp [*,Nat.succ_mul]

theorem aggregate_capacity (program : ArcProgram n count) (i j : Nat) :
    (Network.ofArcs n program.aggregate).capacity i j = (Network.ofArcs n program.decode).capacity i j := by
  induction program with
  | empty => rfl
  | copies count arc bound =>
    have scaled : (scale arc count).bounded n := bound
    rw [aggregate,aggregateOnto,decode,capacity_copies arc bound]
    by_cases zero : count = 0
    · simp [zero]
    · rw [if_neg zero,Network.capacity_singleArc n _ scaled]
      rfl
  | join left right leftExact rightExact =>
    rw [aggregate_join,decode,Network.capacity_ofArcs_append n _ _ left.aggregate_bounded,
      Network.capacity_ofArcs_append n _ _ left.decode_bounded,leftExact,rightExact]

theorem aggregate_network (program : ArcProgram n count) :
    Network.ofArcs n program.aggregate = Network.ofArcs n program.decode := by
  apply SparseNetwork.dense_ext (by simp [Network.size_ofArcs]) (Network.square_ofArcs _ _) (Network.square_ofArcs _ _)
  intro i j _ _
  exact program.aggregate_capacity i j

theorem aggregate_cost (program : ArcProgram n count) (side : Nat → Bool) :
    (program.aggregate.map (·.crossing side)).sum = (program.decode.map (·.crossing side)).sum := by
  rw [← Network.cutCost_ofArcs n _ program.aggregate_bounded,program.aggregate_network,
    Network.cutCost_ofArcs n _ program.decode_bounded]

private theorem slice_append (left right : List α) (lo hi : Nat) :
    (((left++right).drop lo).take (hi-lo)) =
      (left.drop lo).take (hi-lo) ++ (right.drop (lo-left.length)).take ((hi-left.length)-(lo-left.length)) := by
  rw [List.drop_append_eq_append_drop,List.take_append_eq_append_take,List.length_drop]
  rw [show hi-lo-(left.length-lo) = hi-left.length-(lo-left.length) by omega]

/-- Select a half-open ordinal interval, retaining a fully covered subtree by reference. -/
def crop : {count : Nat} → ArcProgram n count → Nat → Nat → Σ size, ArcProgram n size
  | count,program,lo,hi =>
    if hi ≤ lo ∨ count ≤ lo then ⟨0,.empty⟩
    else if lo = 0 ∧ count ≤ hi then ⟨count,program⟩
    else match program with
      | .empty => ⟨0,.empty⟩
      | .copies count arc bounded => ⟨min hi count-lo,.copies (min hi count-lo) arc bounded⟩
      | .join (leftCount := leftCount) left right =>
        joinPacked (crop left lo hi) (crop right (lo-leftCount) (hi-leftCount))

theorem crop_decode (program : ArcProgram n count) (lo hi : Nat) :
    (program.crop lo hi).2.decode = (program.decode.drop lo).take (hi-lo) := by
  have disjoint (parts : List WeightedArc) (lo hi : Nat) (miss : hi ≤ lo ∨ parts.length ≤ lo) :
      (parts.drop lo).take (hi-lo) = [] := by
    rcases miss with ends | outside
    · simp [Nat.sub_eq_zero_of_le ends]
    · rw [List.drop_eq_nil_of_le outside]
      simp
  induction program generalizing lo hi with
  | empty => rw [crop,if_pos (Or.inr (Nat.zero_le lo))]; simp [decode]
  | copies count arc bounded =>
    by_cases miss : hi ≤ lo ∨ count ≤ lo
    · rw [crop,if_pos miss,decode,disjoint _ _ _ (by simpa using miss)]
    · by_cases full : lo = 0 ∧ count ≤ hi
      · rw [crop,if_neg miss,if_pos full,full.1,Nat.sub_zero,List.drop_zero,
          List.take_of_length_le (by simpa using full.2)]
      · rw [crop,if_neg miss,if_neg full,decode,decode,List.drop_replicate,List.take_replicate]
        rw [show min hi count-lo = min (hi-lo) (count-lo) by omega]
  | @join l r left right ihLeft ihRight =>
    by_cases miss : hi ≤ lo ∨ l+r ≤ lo
    · rw [crop,if_pos miss,decode,disjoint _ _ _ (by simpa using miss)]
    · by_cases full : lo = 0 ∧ l+r ≤ hi
      · rw [crop,if_neg miss,if_pos full,full.1,Nat.sub_zero,List.drop_zero,
          List.take_of_length_le (by simpa using full.2)]
      · rw [crop,if_neg miss,if_neg full]
        change (left.crop lo hi).2.decode ++ (right.crop (lo-l) (hi-l)).2.decode = _
        rw [ihLeft,ihRight,decode,slice_append,left.length_decode]

/-- The positive capacity totals of an original interval, with one entry per directed pair. -/
def rangeDelta (program : ArcProgram n count) (lo hi : Nat) : SparseNetwork :=
  SparseNetwork.ofArcs n (program.crop lo hi).2.aggregate

@[simp] theorem rangeDelta_size (program : ArcProgram n count) (lo hi : Nat) :
    (program.rangeDelta lo hi).size = n := by simp [rangeDelta]

theorem rangeDelta_bounded (program : ArcProgram n count) (lo hi : Nat) :
    (program.rangeDelta lo hi).KeysBounded :=
  SparseNetwork.ofArcs_bounded n _ (program.crop lo hi).2.aggregate_bounded

theorem rangeDelta_dense (program : ArcProgram n count) (lo hi : Nat) :
    (program.rangeDelta lo hi).dense =
      Network.ofArcs n ((program.decode.drop lo).take (hi-lo)) := by
  rw [rangeDelta,SparseNetwork.dense_ofArcs n _ (program.crop lo hi).2.aggregate_bounded,
    (program.crop lo hi).2.aggregate_network,program.crop_decode]

theorem rangeDelta_exact (program : ArcProgram n count) (lo hi : Nat) :
    Network.ofArcs n (program.rangeDelta lo hi).positiveArcs =
      Network.ofArcs n ((program.decode.drop lo).take (hi-lo)) := by
  simpa only [rangeDelta_size] using
    ((program.rangeDelta lo hi).positiveArcs_dense (program.rangeDelta_bounded lo hi)).trans
      (program.rangeDelta_dense lo hi)

theorem rangeDelta_length (program : ArcProgram n count) (lo hi : Nat) :
    (program.rangeDelta lo hi).positiveArcs.length ≤ hi-lo := by
  have pieces := SparseNetwork.positiveArcs_ofArcs_length_le n _ (program.crop lo hi).2.aggregate_bounded
  have occurrences := (program.crop lo hi).2.aggregate_length_le
  have countEq := congrArg List.length (program.crop_decode lo hi)
  simp only [length_decode,List.length_take] at countEq
  exact Nat.le_trans pieces (Nat.le_trans occurrences (countEq.symm ▸ Nat.min_le_left ..))

theorem rangeDelta_minimal (program : ArcProgram n count) (lo hi : Nat) (arcs : List WeightedArc)
    (bounded : ∀ a ∈ arcs, a.bounded n)
    (same : Network.ofArcs n arcs = (program.rangeDelta lo hi).dense) :
    (program.rangeDelta lo hi).positiveArcs.length ≤ arcs.length :=
  (program.rangeDelta lo hi).positiveArcs_length_le_of_dense (program.rangeDelta_bounded lo hi)
    arcs (by simpa only [rangeDelta_size] using bounded) (by simpa only [rangeDelta_size] using same)

/-- Retain the original occurrence type while executing the initial solve on run totals. -/
def start (program : ArcProgram n count) {source sink : Nat}
    (sourceBound : source < n) (sinkBound : sink < n) (distinct : source ≠ sink) :
    Session n program.decode source sink := by
  let small := startCompact n program.aggregate program.aggregate_bounded sourceBound sinkBound distinct
  have same := program.aggregate_network
  have cost := (small.minimum_eq).trans (program.aggregate_cost small.run.cut.reached)
  have bound : program.aggregate.length ≤ program.decode.length := by simpa using program.aggregate_length_le
  refine ⟨program.decode_bounded,sourceBound,sinkBound,distinct,
    small.rows.rebaseNetwork n program.aggregate_bounded program.decode_bounded same,
    small.run,?_,small.symmetric,small.keysBounded,small.terminal,small.closed,?_,small.minimum,cost⟩
  · rw [← same]
    exact small.conserved
  · exact Nat.le_trans small.slots_le (Nat.mul_le_mul_left _ bound)

theorem start_run_exact (program : ArcProgram n count) {source sink : Nat}
    (sourceBound : source < n) (sinkBound : sink < n) (distinct : source ≠ sink) :
    (program.start sourceBound sinkBound distinct).run.searchResult =
      (CutReuse.start n program.decode program.decode_bounded sourceBound sinkBound distinct).run.searchResult := by
  change (startCompact n program.aggregate program.aggregate_bounded sourceBound sinkBound distinct).run.searchResult = _
  rw [startCompact_run_eq]
  apply Option.some.inj
  rw [← CutReuse.start_run_exact,← CutReuse.start_run_exact,program.aggregate_network]

/-- Pair a compressed inventory with an editable checkpoint over its logical occurrences. -/
structure Checkpoint (n count source sink : Nat) where
  program : ArcProgram n count
  flow : Session n program.decode source sink

def prepare (program : ArcProgram n count) {source sink : Nat}
    (sourceBound : source < n) (sinkBound : sink < n) (distinct : source ≠ sink) : Checkpoint n count source sink :=
  ⟨program,program.start sourceBound sinkBound distinct⟩

-- Keep the occurrence materialization inside the thunk after compilation.
@[noinline] private def decodeLater (program : ArcProgram n count) (_ : Unit) : List WeightedArc := program.decode

private def Checkpoint.decreaseAt {source sink : Nat} (state : Checkpoint n count source sink)
    (i : Nat) (old : WeightedArc) (found : state.program.read i = some old)
    (amount : Nat) (fits : amount ≤ old.capacity) : Checkpoint n count source sink := by
  have read := (state.program.read_exact i).symm.trans found
  have selected := List.getElem?_eq_some_iff.mp read
  have bounded := state.flow.bounded old (List.mem_iff_getElem?.mpr ⟨i,read⟩)
  let replacement := {old with capacity := old.capacity-amount}
  let next := replace replacement bounded state.program i
  let removed := {old with capacity := amount}
  have capacity (u v : Nat) : (Network.ofArcs n state.program.decode).capacity u v =
      (Network.ofArcs n next.decode).capacity u v + (Network.ofArcs n [removed]).capacity u v := by
    rw [replace_exact state.program i replacement bounded]
    exact (DecreaseEdit.atIndex _ ⟨i,selected.choose⟩ old selected.choose_spec amount fits state.flow.bounded).capacity u v
  let edit : DecreaseEdit n state.program.decode next.decode :=
    ⟨removed,bounded,next.decode_bounded,by simp,capacity⟩
  refine ⟨next,?_⟩
  let before : Thunk (List WeightedArc) := ⟨decodeLater state.program⟩
  let after : Thunk (List WeightedArc) := ⟨decodeLater next⟩
  exact state.flow.decreaseDeferred before after edit

/-- Reduce an individual occurrence. Invalid ordinals or amounts are rejected before editing. -/
def Checkpoint.decrease {source sink : Nat} (state : Checkpoint n count source sink) (i amount : Nat) :
    Option (Checkpoint n count source sink) :=
  match found : state.program.read i with
  | none => none
  | some a => if fits : amount ≤ a.capacity then some (state.decreaseAt i a found amount fits) else none

theorem Checkpoint.decrease_isSome {source sink : Nat} (state : Checkpoint n count source sink) (i amount : Nat) :
    (state.decrease i amount).isSome = true ↔ ∃ a, state.program.read i = some a ∧ amount ≤ a.capacity := by
  unfold decrease
  split <;> rename_i found <;> simp [found]

theorem Checkpoint.decrease_inventory {source sink : Nat} (state next : Checkpoint n count source sink)
    (i amount : Nat) (succeeded : state.decrease i amount = some next) :
    ∃ a, state.program.read i = some a ∧ amount ≤ a.capacity ∧
      next.program.decode = state.program.decode.set i {a with capacity := a.capacity-amount} := by
  unfold decrease at succeeded
  split at succeeded
  · contradiction
  · rename_i a read
    split at succeeded
    · rename_i fits
      obtain rfl := Option.some.inj succeeded
      exact ⟨a,read,fits,replace_exact _ _ _ _⟩
    · contradiction

theorem Checkpoint.minimum_exact {source sink : Nat} (state : Checkpoint n count source sink) :
    state.flow.minimum = (state.program.start state.flow.sourceBound state.flow.sinkBound state.flow.distinct).minimum := by
  let cold := state.program.start state.flow.sourceBound state.flow.sinkBound state.flow.distinct
  have less := cold.optimal state.flow.run.cut.reached state.flow.terminal
  have more := state.flow.optimal cold.run.cut.reached cold.terminal
  rw [← state.flow.minimum_exact] at less
  rw [← cold.minimum_exact] at more
  exact Nat.le_antisymm more less

/-- Preserve the original path to every occurrence and keep retired ordinals in a separate tree. -/
structure Retirement (n count : Nat) where
  source : ArcProgram n count
  retired : RetiredOrdinals count

namespace Retirement

def initial (program : ArcProgram n count) : Retirement n count := ⟨program,RetiredOrdinals.empty count⟩

def nodes (program : Retirement n count) : Nat := program.source.nodes

def overlay (retired : RetiredOrdinals count) (i : Nat) (arc : WeightedArc) : WeightedArc :=
  if retired.contains i then {arc with capacity := 0} else arc

def decode (program : Retirement n count) : List WeightedArc :=
  program.source.decode.zipIdx.map fun (arc,i) => overlay program.retired i arc

theorem decode_initial (program : ArcProgram n count) : (initial program).decode = program.decode := by
  simp [initial,decode,overlay,List.zipIdx_map_fst]

@[simp] theorem length_decode (program : Retirement n count) : program.decode.length = count := by simp [decode]

def read (program : Retirement n count) (i : Nat) : Option WeightedArc :=
  (program.source.read i).map (overlay program.retired i)

theorem read_exact (program : Retirement n count) (i : Nat) : program.read i = program.decode[i]? := by
  simp only [read,decode,ArcProgram.read_exact,List.getElem?_map,List.getElem?_zipIdx,Option.map_map,Function.comp_def,Nat.zero_add]

theorem read_lt (program : Retirement n count) (i : Nat) (arc : WeightedArc) (found : program.read i = some arc) :
    i < count := by
  rw [read_exact] at found
  simpa using (List.getElem?_eq_some_iff.mp found).choose

theorem decode_bounded (program : Retirement n count) : ∀ a ∈ program.decode, a.bounded n := by
  intro a used
  obtain ⟨⟨original,i⟩,here,rfl⟩ := List.mem_map.mp used
  have originalHere : original ∈ program.source.decode := by
    have indexed : original ∈ program.source.decode.zipIdx.map Prod.fst := List.mem_map_of_mem here
    simpa only [List.zipIdx_map_fst] using indexed
  have bounded := program.source.decode_bounded original originalHere
  change (overlay program.retired i original).bounded n
  unfold overlay
  split <;> exact bounded

theorem not_retired_of_positive (program : Retirement n count) (i : Nat) (arc : WeightedArc)
    (readArc : program.read i = some arc) (positive : 0 < arc.capacity) : program.retired.contains i = false := by
  cases marked : program.retired.contains i with
  | false => rfl
  | true =>
    cases source : program.source.read i with
    | none => simp [read,source] at readArc
    | some a =>
      have same : {a with capacity := 0} = arc := by simpa [read,overlay,source,marked] using readArc
      simp [← same] at positive

def mark (program : Retirement n count) (i : Nat) (inside : i < count) : Retirement n count :=
  ⟨program.source,program.retired.insert i inside⟩

theorem mark_read (program : Retirement n count) (i j : Nat) (inside : i < count) :
    (program.mark i inside).read j = if i = j then (program.read j).map (fun a => {a with capacity := 0}) else program.read j := by
  by_cases same : i = j
  · subst j
    have marked : (program.retired.insert i inside).contains i = true := by simp [RetiredOrdinals.contains_insert]
    cases hit : program.source.read i <;> by_cases old : program.retired.contains i <;>
      simp [mark,read,overlay,marked,old,hit]
  · have unchanged : (program.retired.insert i inside).contains j = program.retired.contains j := by
      simp [RetiredOrdinals.contains_insert,same]
    simp only [mark,read,if_neg same]
    congr 1
    funext a
    simp [overlay,unchanged]

theorem mark_decode (program : Retirement n count) (i : Nat) (a : WeightedArc) (found : program.read i = some a) :
    (program.mark i (program.read_lt i a found)).decode = program.decode.set i {a with capacity := 0} := by
  apply List.ext_getElem?
  intro j
  rw [← read_exact,mark_read]
  by_cases same : i = j
  · subst j
    have inside := (List.getElem?_eq_some_iff.mp ((program.read_exact i).symm.trans found)).choose
    simp [found,List.getElem?_set_self inside]
  · simp [same,List.getElem?_set_ne same,read_exact]

/-- A warm residual tied to the overlay's exact, ordered inventory. -/
structure Checkpoint (n count source sink : Nat) where
  program : Retirement n count
  flow : Session n program.decode source sink

-- Do not let the compiler evaluate the reference inventory while creating a thunk.
@[noinline] private def decodeLater (program : Retirement n count) (_ : Unit) : List WeightedArc := program.decode

/-- Retire a checked occurrence through the sparse decrease solver. The original tree is reused. -/
def Checkpoint.retireAt {source sink : Nat} (state : Checkpoint n count source sink) (i : Nat) (arc : WeightedArc)
    (found : state.program.read i = some arc) :
    { next : Checkpoint n count source sink // next.program = state.program.mark i (state.program.read_lt i arc found) } := by
  let next := state.program.mark i (state.program.read_lt i arc found)
  have read := (state.program.read_exact i).symm.trans found
  have selected := List.getElem?_eq_some_iff.mp read
  have bounded := state.flow.bounded arc (List.mem_iff_getElem?.mpr ⟨i,read⟩)
  have same := state.program.mark_decode i arc found
  have capacity (u v : Nat) : (Network.ofArcs n state.program.decode).capacity u v =
      (Network.ofArcs n next.decode).capacity u v + (Network.ofArcs n [arc]).capacity u v := by
    rw [same]
    simpa only [Nat.sub_self] using (DecreaseEdit.atIndex _ ⟨i,selected.choose⟩ arc selected.choose_spec arc.capacity
      (Nat.le_refl _) state.flow.bounded).capacity u v
  let edit : DecreaseEdit n state.program.decode next.decode := ⟨arc,bounded,next.decode_bounded,by simp,capacity⟩
  let before : Thunk (List WeightedArc) := ⟨decodeLater state.program⟩
  let after : Thunk (List WeightedArc) := ⟨decodeLater next⟩
  exact ⟨⟨next,state.flow.decreaseDeferred before after edit⟩,rfl⟩

/-- The successful edit certifies the original tree, the marked ordinals, and the joint capacity difference. -/
structure RangeResult {source sink : Nat} (state : Checkpoint n count source sink) (lo hi : Nat) where
  next : Checkpoint n count source sink
  source_eq : next.program.source = state.program.source
  contains_eq : ∀ i, next.program.retired.contains i = (decide (lo ≤ i ∧ i < hi) || state.program.retired.contains i)
  size_eq : next.program.retired.size = state.program.retired.size+(hi-lo)
  capacity_eq : ∀ u v, (Network.ofArcs n state.program.decode).capacity u v =
    (Network.ofArcs n next.program.decode).capacity u v+
      (Network.ofArcs n (state.program.source.rangeDelta lo hi).positiveArcs).capacity u v

theorem RangeResult.read_exact {source sink : Nat} {state : Checkpoint n count source sink} {lo hi : Nat}
    (result : RangeResult state lo hi) (i : Nat) :
    result.next.program.read i = if lo ≤ i ∧ i < hi then
      (state.program.read i).map (fun a => {a with capacity := 0}) else state.program.read i := by
  simp only [read,result.source_eq]
  by_cases inside : lo ≤ i ∧ i < hi
  · simp only [if_pos inside,Option.map_map]
    congr 1
    funext a
    cases bit : state.program.retired.contains i <;> simp [overlay,result.contains_eq i,inside,bit,Function.comp_def]
  · simp only [if_neg inside]
    congr 1
    funext a
    simp [overlay,result.contains_eq i,inside]

private theorem splice_span (arcs : List WeightedArc) (lo hi : Nat) (order : lo ≤ hi) :
    arcs = arcs.take lo ++ (arcs.drop lo).take (hi-lo) ++ arcs.drop hi := by
  calc
    arcs = arcs.take lo ++ arcs.drop lo := (List.take_append_drop ..).symm
    _ = arcs.take lo ++ ((arcs.drop lo).take (hi-lo) ++ (arcs.drop lo).drop (hi-lo)) := by
      rw [List.take_append_drop (hi-lo) (arcs.drop lo)]
    _ = _ := by rw [List.drop_drop,show lo+(hi-lo) = hi by omega,List.append_assoc]

private theorem span_congr (left right : List WeightedArc) (lo hi : Nat)
    (same : ∀ i, lo ≤ i → i < hi → left[i]? = right[i]?) :
    (left.drop lo).take (hi-lo) = (right.drop lo).take (hi-lo) := by
  apply List.ext_getElem?
  intro i
  by_cases inside : i < hi-lo
  · simp only [List.getElem?_take_of_lt inside,List.getElem?_drop]
    exact same (lo+i) (by omega) (by omega)
  · simp [List.getElem?_take,inside]

private def zeroCapacity (a : WeightedArc) : WeightedArc := {a with capacity := 0}

private theorem zeroCapacity_cost (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n) (u v : Nat) :
    (Network.ofArcs n (arcs.map zeroCapacity)).capacity u v = 0 := by
  induction arcs with
  | nil => simp
  | cons a rest ih =>
    have head : (zeroCapacity a).bounded n := bounded a List.mem_cons_self
    rw [List.map_cons,Network.capacity_ofArcs_cons n _ _ head,ih (fun e used => bounded e (List.mem_cons_of_mem _ used))]
    split <;> rfl

@[noinline] private def decodeOutside (program : Retirement n count) (lo hi : Nat) (_ : Unit) : List WeightedArc :=
  program.decode.take lo ++ program.decode.drop hi

private def Checkpoint.retireRangeChecked {source sink : Nat} (state : Checkpoint n count source sink)
    (lo hi : Nat) (nonempty : lo < hi) (endBound : hi ≤ count)
    (free : ∀ i, lo ≤ i → i < hi → state.program.retired.contains i = false) : RangeResult state lo hi := by
  let next : Retirement n count := ⟨state.program.source,state.program.retired.insertRange lo hi endBound free⟩
  have marks := state.program.retired.contains_insertRange lo hi endBound free
  let block := (state.program.source.decode.drop lo).take (hi-lo)
  let kept : Thunk (List WeightedArc) := ⟨decodeOutside state.program lo hi⟩
  let delta := (state.program.source.rangeDelta lo hi).positiveArcs
  have keptBounded : ∀ a ∈ kept.get, a.bounded n := by
    intro a used
    exact (List.mem_append.mp used).elim (fun h => state.flow.bounded a (List.mem_of_mem_take h))
      (fun h => state.flow.bounded a (List.mem_of_mem_drop h))
  have deltaBounded : ∀ a ∈ delta, a.bounded n := by
    simpa only [delta,rangeDelta_size] using
      (state.program.source.rangeDelta lo hi).positiveArcs_bounded (state.program.source.rangeDelta_bounded lo hi)
  have deltaExact : Network.ofArcs n delta = Network.ofArcs n block := state.program.source.rangeDelta_exact lo hi
  have deltaLength : delta.length ≤ hi-lo := state.program.source.rangeDelta_length lo hi
  have blockBounded : ∀ a ∈ block, a.bounded n := fun a used =>
    state.program.source.decode_bounded a (List.mem_of_mem_drop (List.mem_of_mem_take used))
  have prefixBounded (a : WeightedArc) (used : a ∈ state.program.decode.take lo) :=
    state.flow.bounded a (List.mem_of_mem_take used)
  have zeroBounded (a : WeightedArc) (used : a ∈ block.map zeroCapacity) : a.bounded n := by
    obtain ⟨original,here,rfl⟩ := List.mem_map.mp used
    exact blockBounded original here
  have oldBlock : (state.program.decode.drop lo).take (hi-lo) = block := by
    apply span_congr
    intro i lower upper
    rw [← state.program.read_exact i,← state.program.source.read_exact i,read]
    cases state.program.source.read i <;> simp [overlay,free i lower upper]
  have newBlock : (next.decode.drop lo).take (hi-lo) = block.map zeroCapacity := by
    rw [List.map_take,List.map_drop]
    apply span_congr
    intro i lower upper
    have marked : next.retired.contains i = true := by simp [next,marks i,lower,upper]
    rw [List.getElem?_map,← next.read_exact i,← state.program.source.read_exact i,read,
      show next.source = state.program.source from rfl]
    cases state.program.source.read i <;> simp [overlay,marked,zeroCapacity]
  have outside (i : Nat) (other : ¬ (lo ≤ i ∧ i < hi)) : next.decode[i]? = state.program.decode[i]? := by
    have unchanged : next.retired.contains i = state.program.retired.contains i := by simp [next,marks i,other]
    simp only [← read_exact,read,show next.source = state.program.source from rfl]
    congr 1
    funext a
    simp [overlay,unchanged]
  have prefixSame : next.decode.take lo = state.program.decode.take lo := by
    apply List.ext_getElem?
    intro i
    by_cases before : i < lo
    · simp only [List.getElem?_take_of_lt before]
      exact outside i (by omega)
    · simp [List.getElem?_take,before]
  have suffixSame : next.decode.drop hi = state.program.decode.drop hi := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_drop]
    exact outside (hi+i) (by omega)
  have oldShape : state.program.decode = state.program.decode.take lo ++ block ++ state.program.decode.drop hi := by
    exact (splice_span _ lo hi (Nat.le_of_lt nonempty)).trans (by rw [oldBlock])
  have newShape : next.decode = state.program.decode.take lo ++ block.map zeroCapacity ++ state.program.decode.drop hi := by
    exact (splice_span _ lo hi (Nat.le_of_lt nonempty)).trans (by rw [prefixSame,suffixSame,newBlock])
  let edit : BatchDecrease n state.program.decode next.decode := by
    refine ⟨kept,delta,hi-lo-delta.length,keptBounded,deltaBounded,next.decode_bounded,?_,by simp,?_,?_⟩
    · change (state.program.decode.take lo ++ state.program.decode.drop hi).length+_+_ = _
      simp only [List.length_append,List.length_take,List.length_drop,length_decode]
      omega
    · apply SparseNetwork.dense_ext (by simp [Network.size_ofArcs]) (Network.square_ofArcs _ _) (Network.square_ofArcs _ _)
      intro u v _ _
      calc
        _ = (Network.ofArcs n (state.program.decode.take lo ++ block ++ state.program.decode.drop hi)).capacity u v :=
          congrArg (fun arcs => (Network.ofArcs n arcs).capacity u v) oldShape
        _ = _ := by
          change _ = (Network.ofArcs n ((state.program.decode.take lo ++ state.program.decode.drop hi)++delta)).capacity u v
          simp only [List.append_assoc]
          rw [Network.capacity_ofArcs_append n _ _ prefixBounded,Network.capacity_ofArcs_append n _ _ prefixBounded,
            Network.capacity_ofArcs_append n _ _ blockBounded,
            Network.capacity_ofArcs_append n _ _ (fun a used => state.flow.bounded a (List.mem_of_mem_drop used)),deltaExact]
          omega
    · apply SparseNetwork.dense_ext (by simp [Network.size_ofArcs]) (Network.square_ofArcs _ _) (Network.square_ofArcs _ _)
      intro u v _ _
      change _ = (Network.ofArcs n (state.program.decode.take lo ++ state.program.decode.drop hi)).capacity u v
      rw [newShape]
      simp only [List.append_assoc]
      rw [Network.capacity_ofArcs_append n _ _ prefixBounded,Network.capacity_ofArcs_append n _ _ prefixBounded,
        Network.capacity_ofArcs_append n _ _ zeroBounded,zeroCapacity_cost block blockBounded,Nat.zero_add]
  exact ⟨⟨next,state.flow.decreaseBatch edit⟩,rfl,marks,rfl,edit.capacity⟩

/-- Retire any nonempty, entirely live interval, with one warm decrease per positive directed total. -/
def Checkpoint.retireRange {source sink : Nat} (state : Checkpoint n count source sink) (lo hi : Nat) :
    Option (RangeResult state lo hi) :=
  if nonempty : lo < hi then
    if bound : hi ≤ count then
      if free : hi ≤ state.program.retired.tree.seek true lo then
        some (state.retireRangeChecked lo hi nonempty bound ((state.program.retired.range_free lo hi bound).mp free))
      else none
    else none
  else none

theorem Checkpoint.retireRange_isSome {source sink : Nat} (state : Checkpoint n count source sink) (lo hi : Nat) :
    (state.retireRange lo hi).isSome = true ↔ lo < hi ∧ hi ≤ count ∧
      ∀ i, lo ≤ i → i < hi → state.program.retired.contains i = false := by
  unfold retireRange
  by_cases nonempty : lo < hi
  · by_cases bound : hi ≤ count
    · simp [nonempty,bound,state.program.retired.range_free lo hi bound]
    · simp [nonempty,bound]
  · simp [nonempty]

end Retirement

end ArcProgram
end CVLab.FiniteCapacityFlow

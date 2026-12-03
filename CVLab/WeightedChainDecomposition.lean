import CVLab.FiniteCapacityFlow
import CVLab.WeightedPosetCut

namespace CVLab.WeightedChainDecomposition

open WeightedPosetCut (total totalAdd positiveSummand)
open FiniteCapacityFlow (minimumFrom minimumFrom_exact minimumFrom_attained)

variable {n : Nat}

private theorem listed (i : Fin n) : i ∈ List.finRange n := by
  simp [List.finRange,List.mem_ofFn]

private theorem boundedSum (xs : List α) (a b : α → Nat) (le : ∀ i ∈ xs, a i ≤ b i) :
    (xs.map a).sum ≤ (xs.map b).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    exact Nat.add_le_add (le x List.mem_cons_self) (ih fun i used => le i (List.mem_cons_of_mem _ used))

private theorem smallerSum (xs : List α) (a b : α → Nat) (le : ∀ i ∈ xs, a i ≤ b i)
    {j : α} (has : j ∈ xs) (lt : a j < b j) :
    (xs.map a).sum < (xs.map b).sum := by
  induction xs with
  | nil => contradiction
  | cons x rest ih =>
    have restLe := fun i used => le i (List.mem_cons_of_mem x used)
    rcases List.mem_cons.mp has with same | used
    · subst j
      exact Nat.add_lt_add_of_lt_of_le lt (boundedSum rest a b restLe)
    · exact Nat.add_lt_add_of_le_of_lt (le x List.mem_cons_self) (ih restLe used)

structure Order (before : Fin n → Fin n → Bool) : Prop where
  irrefl : ∀ i, before i i = false
  trans : ∀ {i j k}, before i j = true → before j k = true → before i k = true

instance (before : Fin n → Fin n → Bool) : Decidable (Order before) :=
  decidable_of_iff ((∀ i, before i i = false) ∧
    ∀ i j k, before i j = true → before j k = true → before i k = true)
    ⟨fun ⟨irrefl,trans⟩ => ⟨irrefl,fun {i j k} => trans i j k⟩,
      fun order => ⟨order.irrefl,fun _ _ _ => order.trans⟩⟩

private def rank (before : Fin n → Fin n → Bool) (i : Fin n) : Nat :=
  total fun j => (before i j).toNat

private theorem rank_step {before : Fin n → Fin n → Bool} (order : Order before)
    {i j : Fin n} (step : before i j = true) : rank before j < rank before i := by
  refine smallerSum _ _ _ ?_ (listed j) ?_
  · intro k _
    cases hit : before j k with
    | false => exact Nat.zero_le _
    | true => simp [order.trans step hit]
  · simp [order.irrefl,step]

inductive Slot (n : Nat)
  | enter (i : Fin n)
  | exit (i : Fin n)
  | edge (i j : Fin n)
  deriving DecidableEq

structure Flow (n : Nat) where
  enters : Vector Nat n
  exits : Vector Nat n
  edges : Vector (Vector Nat n) n

def Flow.read (flow : Flow n) : Slot n → Nat
  | .enter i => flow.enters.get i
  | .exit i => flow.exits.get i
  | .edge i j => (flow.edges.get i).get j

def Flow.ofFn (f : Slot n → Nat) : Flow n :=
  ⟨Vector.ofFn (fun i => f (.enter i)),Vector.ofFn (fun i => f (.exit i)),
    Vector.ofFn (fun i => Vector.ofFn (fun j => f (.edge i j)))⟩

@[simp] theorem Flow.read_ofFn (f : Slot n → Nat) (slot : Slot n) : (ofFn f).read slot = f slot := by
  cases slot <;> simp [ofFn,read,Vector.get,Vector.getElem_ofFn]

def input (f : Slot n → Nat) (i : Fin n) : Nat := f (.enter i) + total (fun j => f (.edge j i))

def output (f : Slot n → Nat) (i : Fin n) : Nat := f (.exit i) + total (fun j => f (.edge i j))

structure Flow.Valid (flow : Flow n) (before : Fin n → Fin n → Bool) : Prop where
  balances : ∀ i, input flow.read i = output flow.read i
  supports : ∀ {i j}, 0 < flow.read (.edge i j) → before i j = true

/-- A cycle can carry positive flow without any source entry. Both conservation and
the strict order are needed when inferring that no entrances means no residual flow. -/
theorem cycle_without_entries :
    ∃ flow : Flow 2, flow.Valid (fun i j => decide (i ≠ j)) ∧
      (∀ i, flow.read (.enter i) = 0) ∧ 0 < flow.read (.edge 0 1) := by
  let capacities : Slot 2 → Nat
    | .edge i j => (decide (i ≠ j)).toNat
    | _ => 0
  let cycle := Flow.ofFn capacities
  refine ⟨cycle,⟨fun i => ?_,fun {i j} live => ?_⟩,fun i => Flow.read_ofFn _ _,by decide⟩
  · simp only [cycle,input,output,Flow.read_ofFn,capacities]
    apply congrArg (fun f : Fin 2 → Nat => 0 + total f)
    funext j
    by_cases same : i = j
    · simp [same]
    · simp [same,Ne.symm same]
  · simp only [cycle,Flow.read_ofFn,capacities] at live
    cases edge : decide (i ≠ j) with
    | false => rw [edge] at live; exact False.elim (Nat.lt_irrefl 0 live)
    | true => rfl

private def firstPositive (f : Fin n → Nat) : Option (Fin n) :=
  (List.finRange n).find? (fun i => 0 < f i)

private theorem firstPositive_some {f : Fin n → Nat} {i : Fin n} (hit : firstPositive f = some i) : 0 < f i :=
  of_decide_eq_true (List.find?_some (p := fun j => decide (0 < f j)) hit)

private theorem firstPositive_none {f : Fin n → Nat} (hit : firstPositive f = none) (i : Fin n) : f i = 0 := by
  have no := List.find?_eq_none.mp hit i (listed i)
  exact Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (fun pos => no (decide_eq_true pos)))

private theorem firstPositive_exists (f : Fin n → Nat) (witness : ∃ i, 0 < f i) :
    ∃ i, firstPositive f = some i := by
  cases hit : firstPositive f with
  | some i => exact ⟨i,rfl⟩
  | none =>
    obtain ⟨i,positive⟩ := witness
    exact False.elim ((Nat.ne_of_gt positive) (firstPositive_none hit i))

private theorem forward_exists {flow : Flow n} {before : Fin n → Fin n → Bool} (valid : flow.Valid before)
    (i : Fin n) (live : 0 < input flow.read i) (noEnd : flow.read (.exit i) = 0) :
    ∃ j, firstPositive (fun j => flow.read (.edge i j)) = some j := by
  have out : 0 < total (fun j => flow.read (.edge i j)) := by
    rw [valid.balances i,output,noEnd,Nat.zero_add] at live
    exact live
  exact firstPositive_exists _ (positiveSummand _ out)

private theorem total_zero {f : Fin n → Nat} (zero : ∀ i, f i = 0) : total f = 0 := by
  unfold total
  generalize List.finRange n = xs
  induction xs with
  | nil => rfl
  | cons i rest ih => simp [zero,ih]

private theorem term_le_total (f : Fin n → Nat) (i : Fin n) : f i ≤ total f := by
  have le (xs : List (Fin n)) (used : i ∈ xs) : f i ≤ (xs.map f).sum := by
    induction xs with
    | nil => contradiction
    | cons j rest ih =>
      rcases List.mem_cons.mp used with rfl | inner
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih inner) (Nat.le_add_left _ _)
  exact le _ (listed i)

private theorem input_edge_positive (f : Slot n → Nat) {i j : Fin n} (positive : 0 < f (.edge i j)) :
    0 < input f j :=
  Nat.lt_of_lt_of_le positive (Nat.le_trans (term_le_total (fun k => f (.edge k j)) i) (Nat.le_add_left _ _))

/-- With no entry flow, balance and acyclicity force the entire flow to vanish. -/
private theorem no_start_empty {flow : Flow n} {before : Fin n → Fin n → Bool} (order : Order before)
    (valid : flow.Valid before) (noStart : ∀ i, flow.read (.enter i) = 0) :
    ∀ slot, flow.read slot = 0 := by
  have noVolume (i : Fin n) : input flow.read i = 0 := by
    induction k : rank (fun a b => before b a) i using Nat.strongRecOn generalizing i with
    | ind k ih =>
      have reverse : Order (fun a b => before b a) := ⟨order.irrefl,fun p q => order.trans q p⟩
      have noIn (j : Fin n) : flow.read (.edge j i) = 0 := by
        by_cases live : 0 < flow.read (.edge j i)
        · have previous := rank_step reverse (valid.supports live)
          rw [k] at previous
          have exhausted := ih _ previous j rfl
          have used : 0 < output flow.read j := Nat.lt_of_lt_of_le live
            (Nat.le_trans (term_le_total (fun x => flow.read (.edge j x)) i) (Nat.le_add_left _ _))
          rw [← valid.balances j,exhausted] at used
          exact False.elim (Nat.lt_irrefl 0 used)
        · exact Nat.eq_zero_of_le_zero (Nat.le_of_not_lt live)
      simp [input,noStart,total_zero noIn]
  intro slot
  cases slot with
  | enter i => exact noStart i
  | exit i =>
    have none := noVolume i
    rw [valid.balances i,output] at none
    exact (Nat.eq_zero_of_add_eq_zero none).1
  | edge i j =>
    have none := noVolume j
    apply Nat.eq_zero_of_le_zero
    apply Nat.le_of_not_lt
    intro live
    have contradiction := input_edge_positive flow.read live
    rw [none] at contradiction
    exact (Nat.lt_irrefl 0) contradiction

private def tailSlots (i : Fin n) : List (Fin n) → List (Slot n)
  | [] => [.exit i]
  | j::rest => .edge i j :: tailSlots j rest

/-- Choose the first positive exit or transfer at each visit. Each transfer reduces the
number of strict successors, while balance guarantees an exit or another transfer. -/
private def findTail {flow : Flow n} {before : Fin n → Fin n → Bool} (order : Order before)
    (valid : flow.Valid before) (i : Fin n) (live : 0 < input flow.read i) :
    {rest : List (Fin n) // (i::rest).Pairwise (fun a b => before a b = true) ∧
      ∀ slot ∈ tailSlots i rest, 0 < flow.read slot} :=
  if exit : 0 < flow.read (.exit i) then
    ⟨[],List.pairwise_singleton _ _,fun slot member => by
      have same : slot = Slot.exit i := List.mem_singleton.mp member
      exact same.symm ▸ exit⟩
  else
    match hit : firstPositive (fun j => flow.read (.edge i j)) with
    | none => False.elim (by
        obtain ⟨j,found⟩ := forward_exists valid i live (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt exit))
        rw [hit] at found
        contradiction)
    | some j =>
      have used := firstPositive_some hit
      have related := valid.supports used
      have tail := findTail order valid j (input_edge_positive flow.read used)
      ⟨j::tail.val,List.pairwise_cons.mpr
        ⟨fun k member => (List.mem_cons.mp member).elim (fun eq => eq ▸ related)
          (fun inner => order.trans related ((List.pairwise_cons.mp tail.property.1).1 k inner)),
          tail.property.1⟩,
        fun slot member => (List.mem_cons.mp member).elim (fun eq => eq ▸ used) (tail.property.2 slot)⟩
termination_by rank before i
decreasing_by exact rank_step order related

structure Path (n : Nat) where
  first : Fin n
  tail : List (Fin n)

def Path.members (path : Path n) : List (Fin n) := path.first :: path.tail

def Path.slots (path : Path n) : List (Slot n) := .enter path.first :: tailSlots path.first path.tail

def findPath {flow : Flow n} {before : Fin n → Fin n → Bool} (order : Order before)
    (valid : flow.Valid before) :
    Option {path : Path n // path.members.Pairwise (fun a b => before a b = true) ∧
      ∀ slot ∈ path.slots, 0 < flow.read slot} :=
  match hit : firstPositive (fun i => flow.read (.enter i)) with
  | none => none
  | some i =>
    have started := firstPositive_some hit
    let tail := findTail order valid i (Nat.lt_of_lt_of_le started (Nat.le_add_right _ _))
    some ⟨⟨i,tail.val⟩,tail.property.1,fun slot member =>
      (List.mem_cons.mp member).elim (fun eq => eq ▸ started) (tail.property.2 slot)⟩

theorem findPath_none {flow : Flow n} {before : Fin n → Fin n → Bool} (order : Order before)
    (valid : flow.Valid before) (done : findPath order valid = none) : ∀ slot, flow.read slot = 0 := by
  unfold findPath at done
  split at done
  · rename_i hit
    exact no_start_empty order valid (firstPositive_none hit)
  · contradiction

private def allSlots (n : Nat) : List (Slot n) :=
  (List.finRange n).map Slot.enter ++ (List.finRange n).map Slot.exit ++
    (List.finRange n).flatMap (fun i => (List.finRange n).map (Slot.edge i))

private theorem slot_listed (slot : Slot n) : slot ∈ allSlots n := by
  cases slot <;> simp [allSlots,listed,List.mem_map,List.mem_flatMap]

def Flow.active (flow : Flow n) : Nat :=
  ((allSlots n).map (fun slot => (decide (0 < flow.read slot)).toNat)).sum

theorem Flow.active_bound (flow : Flow n) : flow.active ≤ n*n + 2*n := by
  unfold active
  have size : (allSlots n).length = n*n+2*n := by
    have flat (xs : List (Fin n)) : (xs.flatMap (fun i => (List.finRange n).map (Slot.edge i))).length = xs.length*n := by
      induction xs with
      | nil => simp
      | cons i rest ih => simp [ih,Nat.add_mul,Nat.add_comm]
    simp [allSlots,flat,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm,Nat.two_mul]
  have ones (xs : List (Slot n)) : (xs.map (fun _ => (1 : Nat))).sum = xs.length := by
    induction xs <;> simp_all [Nat.add_comm]
  rw [← size,← ones]
  apply boundedSum
  intro slot _
  cases decide (0 < flow.read slot) <;> decide

@[nospecialize] private def unit [DecidableEq α] (name : α) (copies : Nat) (atName : α) : Nat :=
  if name = atName then copies else 0

private theorem total_unit (i : Fin n) (copies : Nat) : total (unit i copies) = copies := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      unfold total
      rw [List.finRange_succ]
      simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,unit,if_true]
      have zero : (List.finRange n).map (fun j : Fin n => if (0 : Fin (n+1)) = j.succ then copies else 0) =
          (List.finRange n).map (fun _ => 0) := by
        apply List.map_congr_left
        intro j _
        simp [Ne.symm (Fin.succ_ne_zero j)]
      rw [zero]
      have sum := total_zero (f := fun _ : Fin n => 0) (fun _ => rfl)
      rw [show (List.map (fun _ : Fin n => 0) (List.finRange n)).sum = 0 from sum,Nat.add_zero]
    | succ i =>
      unfold total
      rw [List.finRange_succ]
      simp only [List.map_cons,List.sum_cons,List.map_map,unit,Fin.succ_ne_zero,if_false,Nat.zero_add]
      simpa [Function.comp_def,unit] using ih i

@[nospecialize] private def usage [DecidableEq α] (copies : Nat) (slots : List α) (slot : α) : Nat :=
  (slots.map (fun name => unit name copies slot)).sum

private theorem tailSlot_source {i j k : Fin n} {tail : List (Fin n)} (used : Slot.edge j k ∈ tailSlots i tail) :
    j ∈ i::tail := by
  induction tail generalizing i with
  | nil => simp [tailSlots] at used
  | cons a rest ih =>
    rcases List.mem_cons.mp used with same | later
    · exact List.mem_cons.mpr (.inl (Slot.edge.inj same).1)
    · exact List.mem_cons_of_mem _ (ih later)

private theorem tailSlot_no_enter (i j : Fin n) (tail : List (Fin n)) : Slot.enter j ∉ tailSlots i tail := by
  induction tail generalizing i <;> simp [tailSlots, *]

private theorem pathSlots_distinct (path : Path n) (unique : path.members.Nodup) : path.slots.Nodup := by
  have tailDistinct (i : Fin n) (tail : List (Fin n)) (unique : (i::tail).Nodup) :
      (tailSlots i tail).Nodup := by
    induction tail generalizing i with
    | nil => simp [tailSlots]
    | cons j rest ih =>
      obtain ⟨head,inner⟩ := List.nodup_cons.mp unique
      exact List.nodup_cons.mpr ⟨fun used => head (tailSlot_source used),ih j inner⟩
  exact List.nodup_cons.mpr ⟨tailSlot_no_enter _ _ _,tailDistinct _ _ unique⟩

private theorem usage_exact [DecidableEq α] (copies : Nat) (slots : List α) (unique : slots.Nodup) (slot : α) :
    usage copies slots slot = if slot ∈ slots then copies else 0 := by
  induction slots with
  | nil => simp [usage]
  | cons name rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    unfold usage at *
    rw [List.map_cons,List.sum_cons,ih tail]
    by_cases hit : name = slot
    · subst name
      simp [unit,fresh]
    · simp [unit,hit,Ne.symm hit]

private def visits (copies : Nat) (members : List (Fin n)) (i : Fin n) : Nat :=
  usage copies members i

private theorem transfer_in (a b i : Fin n) (copies : Nat) :
    total (fun j => unit (Slot.edge a b) copies (Slot.edge j i)) = unit b copies i := by
  by_cases hit : b = i
  · subst i
    simpa [unit] using total_unit a copies
  · simp [unit,hit,total_zero]

private theorem transfer_out (a b i : Fin n) (copies : Nat) :
    total (fun j => unit (Slot.edge a b) copies (Slot.edge i j)) = unit a copies i := by
  by_cases hit : a = i
  · subst i
    simpa [unit] using total_unit b copies
  · simp [unit,hit,total_zero]

private theorem usage_tail (i : Fin n) (tail : List (Fin n)) (copies : Nat) (k : Fin n) :
    let used := usage copies (tailSlots i tail)
    total (fun j => used (.edge j k)) = visits copies tail k ∧
      output used k = visits copies (i::tail) k := by
  induction tail generalizing i with
  | nil => simp [tailSlots,usage,output,unit,visits,total_zero]
  | cons j rest ih =>
    obtain ⟨inTail,outTail⟩ := ih j
    change total (fun l => unit (Slot.edge i j) copies (.edge l k) + usage copies (tailSlots j rest) (.edge l k)) = _ ∧ _
    constructor
    · rw [totalAdd,transfer_in,inTail]
      rfl
    · unfold output
      change (unit (Slot.edge i j) copies (.exit k) + usage copies (tailSlots j rest) (.exit k)) +
        total (fun l => unit (Slot.edge i j) copies (.edge k l) + usage copies (tailSlots j rest) (.edge k l)) = _
      rw [totalAdd,transfer_out]
      simp only [unit,reduceCtorEq,if_false,Nat.zero_add]
      change usage copies (tailSlots j rest) (.exit k) +
        ((unit i copies k) + total (fun l => usage copies (tailSlots j rest) (.edge k l))) = _
      rw [Nat.add_left_comm,← output,outTail]
      rfl

private theorem usage_path (path : Path n) (copies : Nat) (i : Fin n) :
    input (usage copies path.slots) i = visits copies path.members i ∧
      output (usage copies path.slots) i = visits copies path.members i := by
  obtain ⟨inTail,outTail⟩ := usage_tail path.first path.tail copies i
  constructor
  · unfold input Path.slots
    rw [show usage copies (.enter path.first :: tailSlots path.first path.tail) =
        (fun slot => unit (.enter path.first) copies slot + usage copies (tailSlots path.first path.tail) slot)
        from rfl, totalAdd]
    simp only [unit,Slot.enter.injEq,reduceCtorEq,if_false,Nat.zero_add,total_zero (fun _ => rfl)]
    have none (head : Fin n) (tail : List (Fin n)) : usage copies (tailSlots head tail) (.enter i) = 0 := by
      induction tail generalizing head with
      | nil => simp [tailSlots,usage,unit]
      | cons j rest ih => simpa [tailSlots,usage,unit] using ih j
    rw [none,Nat.add_zero]
    rw [inTail]
    rfl
  · unfold output Path.slots
    rw [show usage copies (.enter path.first :: tailSlots path.first path.tail) =
        (fun slot => unit (.enter path.first) copies slot + usage copies (tailSlots path.first path.tail) slot)
        from rfl, totalAdd]
    simpa only [unit,reduceCtorEq,if_false,Nat.zero_add,total_zero (fun _ => rfl),output] using outTail

private theorem input_add (a b : Slot n → Nat) (i : Fin n) :
    input (fun slot => a slot + b slot) i = input a i + input b i := by
  simp [input,totalAdd,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem output_add (a b : Slot n → Nat) (i : Fin n) :
    output (fun slot => a slot + b slot) i = output a i + output b i := by
  simp [output,totalAdd,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private def Flow.debit (flow : Flow n) (copies : Nat) (slot : Slot n) : Flow n :=
  match slot with
  | .enter i => {flow with enters := flow.enters.set i.val (flow.read slot - copies) i.isLt}
  | .exit i => {flow with exits := flow.exits.set i.val (flow.read slot - copies) i.isLt}
  | .edge i j =>
    let row := (flow.edges.get i).set j.val (flow.read slot - copies) j.isLt
    {flow with edges := flow.edges.set i.val row i.isLt}

private theorem Flow.debit_read (flow : Flow n) (copies : Nat) (slot ask : Slot n) :
    (flow.debit copies slot).read ask = if slot = ask then flow.read ask - copies else flow.read ask := by
  cases slot <;> cases ask <;> simp [debit,read,Vector.get,Vector.getElem_set,Fin.ext_iff]
  all_goals split <;> simp_all [Vector.getElem_set]
  rename_i i j k l mismatch
  by_cases same : i = k
  · subst k
    simp [Vector.getElem_set,mismatch rfl]
  · have diff : i.val ≠ k.val := fun eq => same (Fin.ext eq)
    simp [Vector.getElem_set,diff]

private def Flow.subtract (flow : Flow n) (slots : List (Slot n)) (copies : Nat) : Flow n :=
  slots.foldl (fun state slot => state.debit copies slot) flow

private theorem Flow.subtract_read (flow : Flow n) (slots : List (Slot n)) (unique : slots.Nodup)
    (copies : Nat) (ask : Slot n) :
    (flow.subtract slots copies).read ask = flow.read ask - usage copies slots ask := by
  rw [usage_exact _ _ unique]
  induction slots generalizing flow with
  | nil => simp [subtract]
  | cons slot rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rw [subtract,List.foldl_cons,← subtract,ih _ tail,debit_read]
    by_cases hit : slot = ask
    · subst slot
      simp [fresh]
    · simp [hit,Ne.symm hit]

private theorem ordered_distinct {before : Fin n → Fin n → Bool} (order : Order before)
    {members : List (Fin n)} (sorted : members.Pairwise (fun i j => before i j = true)) : members.Nodup := by
  induction members with
  | nil => exact List.nodup_nil
  | cons i rest ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    exact List.nodup_cons.mpr ⟨fun repeated => Bool.noConfusion ((order.irrefl i).symm.trans (first i repeated)),ih tail⟩

structure WeightedPath (n : Nat) extends Path n where
  copies : Nat

def WeightedPath.coverage (chain : WeightedPath n) (i : Fin n) : Nat :=
  if i ∈ chain.members then chain.copies else 0

def WeightedPath.slotWeight (chain : WeightedPath n) (slot : Slot n) : Nat :=
  if slot ∈ chain.slots then chain.copies else 0

def WeightedPath.debit (chain : WeightedPath n) (flow : Flow n) : Flow n :=
  flow.subtract chain.slots chain.copies

private def Path.bottleneck (flow : Flow n) (path : Path n) : Nat :=
  minimumFrom flow.read (flow.read (.enter path.first)) (tailSlots path.first path.tail)

private theorem bottleneck_exact (flow : Flow n) (path : Path n) (value : Nat) :
    value ≤ path.bottleneck flow ↔ ∀ slot ∈ path.slots, value ≤ flow.read slot := by
  rw [Path.bottleneck,minimumFrom_exact]
  simp [Path.slots,List.mem_cons,forall_eq_or_imp]

private theorem bottleneck_attained (flow : Flow n) (path : Path n) :
    ∃ slot ∈ path.slots, path.bottleneck flow = flow.read slot := by
  rcases minimumFrom_attained flow.read (tailSlots path.first path.tail) (flow.read (.enter path.first)) with
    atHead | ⟨slot,used,atTail⟩
  · exact ⟨.enter path.first,List.mem_cons_self,atHead⟩
  · exact ⟨slot,List.mem_cons_of_mem _ used,atTail⟩

structure Peel (before : Fin n → Fin n → Bool) (flow : Flow n) where
  chain : WeightedPath n
  ordered : chain.members.Pairwise (fun i j => before i j = true)
  positive : 0 < chain.copies
  valid : (chain.debit flow).Valid before
  progress : (chain.debit flow).active < flow.active
  slots_exact : ∀ slot, (chain.debit flow).read slot + chain.slotWeight slot = flow.read slot
  covers : ∀ i, input (chain.debit flow).read i + chain.coverage i = input flow.read i
  entries : total (fun i => (chain.debit flow).read (.enter i)) + chain.copies =
    total (fun i => flow.read (.enter i))

def peel {before : Fin n → Fin n → Bool} {flow : Flow n} (order : Order before) (valid : flow.Valid before)
    (path : Path n) (ordered : path.members.Pairwise (fun i j => before i j = true))
    (positive : ∀ slot ∈ path.slots, 0 < flow.read slot) : Peel before flow := by
  let chain : WeightedPath n := ⟨path,path.bottleneck flow⟩
  let used := usage chain.copies path.slots
  let remaining := chain.debit flow
  have distinct := ordered_distinct order ordered
  have unique := pathSlots_distinct path distinct
  have read (slot : Slot n) : remaining.read slot = flow.read slot - used slot :=
    Flow.subtract_read flow path.slots unique chain.copies slot
  have live : 0 < chain.copies := (bottleneck_exact flow path 1).mpr positive
  have enough (slot : Slot n) : used slot ≤ flow.read slot := by
    dsimp only [used]
    rw [usage_exact _ _ unique]
    split
    · rename_i hit
      exact (bottleneck_exact flow path _).mp (Nat.le_refl _) slot hit
    · exact Nat.zero_le _
  have separated : (fun slot => remaining.read slot + used slot) = flow.read := by
    funext slot
    rw [read,Nat.sub_add_cancel (enough slot)]
  have balance (i : Fin n) : input remaining.read i = output remaining.read i := by
    have equation := valid.balances i
    rw [← separated,input_add,output_add,(usage_path path _ i).1,(usage_path path _ i).2] at equation
    exact Nat.add_right_cancel equation
  have decreases (slot : Slot n) : remaining.read slot ≤ flow.read slot := by
    rw [read]
    exact Nat.sub_le _ _
  have progress : remaining.active < flow.active := by
    obtain ⟨slot,member,hit⟩ := bottleneck_attained flow path
    have zero : remaining.read slot = 0 := by
      rw [read]
      dsimp only [used]
      rw [usage_exact _ _ unique,if_pos member]
      exact Nat.sub_eq_zero_of_le (Nat.le_of_eq hit.symm)
    refine smallerSum _ _ _ ?_ (slot_listed slot) ?_
    · intro s _
      by_cases live : 0 < remaining.read s
      · have before := Nat.lt_of_lt_of_le live (decreases s)
        simp [live,before]
      · simp [live]
    · simp [zero,positive slot member]
  refine ⟨chain,ordered,live,⟨balance,fun positive => valid.supports (Nat.lt_of_lt_of_le positive (decreases _))⟩,
    progress,?_,?_,?_⟩
  · intro slot
    have account := congrFun separated slot
    dsimp only [used] at account
    rwa [usage_exact _ _ unique] at account
  · intro i
    have preserve := congrArg (fun f => input f i) separated
    change input (fun slot => remaining.read slot + used slot) i = input flow.read i at preserve
    rw [input_add,(usage_path path _ i).1] at preserve
    rw [show visits chain.copies path.members i = chain.coverage i from usage_exact _ _ distinct i] at preserve
    exact preserve
  · have preserve := congrArg (fun f => total (fun i => f (.enter i))) separated
    change total (fun i => remaining.read (.enter i) + used (.enter i)) = _ at preserve
    rw [totalAdd] at preserve
    have start : total (fun i => used (.enter i)) = chain.copies := by
      have exactly (i : Fin n) : used (.enter i) = unit path.first chain.copies i := by
        dsimp only [used]
        rw [usage_exact _ _ unique]
        simp [Path.slots,unit,tailSlot_no_enter,eq_comm]
      simp [exactly,total_unit]
    rwa [start] at preserve

structure Decomposition (before : Fin n → Fin n → Bool) (flow : Flow n) where
  chains : List (WeightedPath n)
  ordered : ∀ chain ∈ chains, chain.members.Pairwise (fun i j => before i j = true)
  copiesPositive : ∀ chain ∈ chains, 0 < chain.copies
  length_le : chains.length ≤ flow.active
  slots_exact : ∀ slot, (chains.map (fun chain => chain.slotWeight slot)).sum = flow.read slot
  covers : ∀ i, (chains.map (fun chain => chain.coverage i)).sum = input flow.read i
  entries : (chains.map WeightedPath.copies).sum = total (fun i => flow.read (.enter i))

/-- Decompose a balanced flow on a strict order without iterating over units of capacity. -/
def decompose {before : Fin n → Fin n → Bool} (order : Order before) (flow : Flow n) (valid : flow.Valid before) :
    Decomposition before flow :=
  match hit : findPath order valid with
  | none => ⟨[],fun _ h => by contradiction,fun _ h => by contradiction,Nat.zero_le _,
      fun slot => (findPath_none order valid hit slot).symm,fun i => by
      simp [input,findPath_none order valid hit,total_zero],by simp [findPath_none order valid hit,total_zero]⟩
  | some path =>
    let step := peel order valid path.val path.property.1 path.property.2
    let remaining := decompose order (step.chain.debit flow) step.valid
    ⟨step.chain::remaining.chains,
      fun c member => (List.mem_cons.mp member).elim (fun eq => eq ▸ step.ordered) (remaining.ordered c),
      fun c member => (List.mem_cons.mp member).elim (fun eq => eq ▸ step.positive) (remaining.copiesPositive c),
      Nat.le_trans (Nat.succ_le_succ remaining.length_le) step.progress,
      fun slot => by simpa [remaining.slots_exact slot,Nat.add_comm] using step.slots_exact slot,
      fun i => by simpa [remaining.covers i,Nat.add_comm] using step.covers i,
      by simpa [remaining.entries,Nat.add_comm] using step.entries⟩
termination_by flow.active
decreasing_by exact step.progress

theorem decompose_length {before : Fin n → Fin n → Bool}
    (order : Order before) (flow : Flow n) (valid : flow.Valid before) :
    (decompose order flow valid).chains.length ≤ n*n + 2*n :=
  Nat.le_trans (decompose order flow valid).length_le flow.active_bound

open WeightedPosetCut (Matrix incoming outgoing)

/-- Capacitated matching, with one left and one right copy of each ordered element. -/
def MatchingValid (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (matching : Matrix n) : Prop :=
  (∀ i, incoming matching i ≤ weight i ∧ outgoing matching i ≤ weight i) ∧
    ∀ i j, 0 < matching i j → before i j = true

instance (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (matching : Matrix n) :
    Decidable (MatchingValid before weight matching) := by
  unfold MatchingValid
  infer_instance

def Flow.ofMatching (weight : Fin n → Nat) (matching : Matrix n) : Flow n :=
  ofFn fun
    | .enter i => weight i - incoming matching i
    | .exit i => weight i - outgoing matching i
    | .edge i j => matching i j

@[simp] theorem Flow.read_ofMatching (weight : Fin n → Nat) (matching : Matrix n) (slot : Slot n) :
    (ofMatching weight matching).read slot =
      match slot with
      | .enter i => weight i - incoming matching i
      | .exit i => weight i - outgoing matching i
      | .edge i j => matching i j := Flow.read_ofFn _ _

theorem MatchingValid.input_exact {before : Fin n → Fin n → Bool} {weight : Fin n → Nat} {matching : Matrix n}
    (valid : MatchingValid before weight matching) (i : Fin n) :
    input (Flow.ofMatching weight matching).read i = weight i := by
  simp only [input,Flow.read_ofMatching]
  exact Nat.sub_add_cancel (valid.1 i).1

theorem MatchingValid.flow_valid {before : Fin n → Fin n → Bool} {weight : Fin n → Nat} {matching : Matrix n}
    (valid : MatchingValid before weight matching) : (Flow.ofMatching weight matching).Valid before := by
  refine ⟨fun i => ?_,fun {i j} positive => valid.2 i j (by simpa using positive)⟩
  rw [valid.input_exact i]
  simp only [output,Flow.read_ofMatching]
  exact (Nat.sub_add_cancel (valid.1 i).2).symm

theorem MatchingValid.cover_exact {before : Fin n → Fin n → Bool} {weight : Fin n → Nat} {matching : Matrix n}
    (valid : MatchingValid before weight matching) (order : Order before) (i : Fin n) :
    ((decompose order (Flow.ofMatching weight matching) valid.flow_valid).chains.map
      (fun chain => chain.coverage i)).sum = weight i :=
  ((decompose order (Flow.ofMatching weight matching) valid.flow_valid).covers i).trans (valid.input_exact i)

/-- The extracted weighted cover and the terminal cut have the same cardinality. -/
theorem MatchingValid.cover_matches_cut {before : Fin n → Fin n → Bool} {weight : Fin n → Nat}
    {matching : Matrix n} {left right : Fin n → Bool} (valid : MatchingValid before weight matching)
    (order : Order before) (cut : WeightedPosetCut.Valid before weight matching left right) :
    ((decompose order (Flow.ofMatching weight matching) valid.flow_valid).chains.map WeightedPath.copies).sum =
      total (fun i => WeightedPosetCut.mask (WeightedPosetCut.selected left right i) (weight i)) := by
  rw [(decompose order (Flow.ofMatching weight matching) valid.flow_valid).entries]
  apply Nat.add_right_cancel (m := total (outgoing matching))
  rw [cut.weight_balance,WeightedPosetCut.total_outgoing_eq_incoming,← totalAdd]
  apply congrArg total
  funext i
  simp [Nat.sub_add_cancel (valid.1 i).1]

end CVLab.WeightedChainDecomposition

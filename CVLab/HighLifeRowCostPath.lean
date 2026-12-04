import CVLab.BooleanCostPath
import CVLab.HighLifeRowCutGoals

namespace CVLab.HighLifeRowBlocks.CutGoals.Path

open FiniteCapacityFlow.BinaryCut

/-- Consecutive physical blocks, including the two edges that touch the fixed exterior. -/
def place (origin : Int) : List (List Goal) → List BlockGoals
  | [] => []
  | group::rest => ⟨origin,group⟩ :: place (origin+1) rest

def table (group : List Goal) : Table := (⟨0,group⟩ : BlockGoals).table

theorem energy_physical (origin : Int) (groups : List (List Goal)) (word : Int → Bool) :
    totalLoss (place origin groups) word = CostPath.energy (groups.map table) (fun i => word (origin-1+(i : Int))) := by
  induction groups generalizing origin with
  | nil => rfl
  | cons group rest ih =>
    change (⟨origin,group⟩ : BlockGoals).loss word+totalLoss (place (origin+1) rest) word = _
    rw [BlockGoals.loss_exact,ih]
    change (table group).eval (word (origin-1)) (word origin)+
        CostPath.energy (rest.map table) (fun i => word (origin+1-1+(i : Int))) =
      (table group).eval (word (origin-1+(0 : Nat))) (word (origin-1+(1 : Nat)))+
        CostPath.energy (rest.map table) (fun i => word (origin-1+((i+1 : Nat) : Int)))
    have shifted : (fun i : Nat => word (origin+1-1+(i : Int))) =
        (fun i : Nat => word (origin-1+((i+1 : Nat) : Int))) := by
      funext i
      congr 1
      omega
    rw [shifted]
    simp [show origin-1+1 = origin by omega]

private def indexedWord (width : Nat) (origin : Int) (atIndex : Nat → Bool) (block : Int) : Bool :=
  if origin < block ∧ block < origin+(width : Int) then atIndex (block-origin).toNat else false

/-- The original locally tie-broken witness. -/
def word (program : CostPath.Program) (origin : Int) : Int → Bool :=
  indexedWord program.width origin (program.letter false false)

/-- The least optimal word in physical block order, independent of the tree shape. -/
def canonicalWord (program : CostPath.Program) (origin : Int) : Int → Bool :=
  indexedWord program.width origin (program.canonicalLetter false false)

def frame (program : CostPath.Program) (origin : Int) : Frame :=
  ⟨origin+1,program.width-1⟩

private theorem indexedWord_confined (program : CostPath.Program) (origin : Int) (atIndex : Nat → Bool) :
    (frame program origin).Confined (indexedWord program.width origin atIndex) := by
  intro i outside
  have pos := program.width_pos
  have no : ¬ (origin < i ∧ i < origin+(program.width : Int)) := by
    unfold Frame.Inside frame at outside
    dsimp only at outside
    omega
  exact if_neg no

theorem word_confined (program : CostPath.Program) (origin : Int) :
    (frame program origin).Confined (word program origin) :=
  indexedWord_confined program origin _

theorem canonicalWord_confined (program : CostPath.Program) (origin : Int) :
    (frame program origin).Confined (canonicalWord program origin) :=
  indexedWord_confined program origin _

private theorem indexedWord_at (width : Nat) (origin : Int) (read : Nat → Bool)
    (start : read 0 = false) (finish : read width = false) (i : Nat) (inside : i ≤ width) :
    indexedWord width origin read (origin+(i : Int)) = read i := by
  by_cases left : i = 0
  · subst i
    simp [indexedWord,start]
  · by_cases right : i = width
    · subst i
      simp [indexedWord,finish]
    · have interior : origin < origin+(i : Int) ∧ origin+(i : Int) < origin+(width : Int) := by omega
      rw [indexedWord,if_pos interior,show origin+(i : Int)-origin = (i : Int) by omega]
      simp

theorem word_at (program : CostPath.Program) (origin : Int) (i : Nat) (inside : i ≤ program.width) :
    word program origin (origin+(i : Int)) = program.letter false false i :=
  indexedWord_at _ _ _ (program.letter_first _ _) (program.letter_last _ _) _ inside

theorem canonicalWord_at (program : CostPath.Program) (origin : Int) (i : Nat) (inside : i ≤ program.width) :
    canonicalWord program origin (origin+(i : Int)) = program.canonicalLetter false false i :=
  indexedWord_at _ _ _ (program.canonicalLetter_first _ _) (program.canonicalLetter_last _ _) _ inside

theorem canonicalWord_of_flatten (p q : CostPath.Program) (origin : Int) (same : p.flatten = q.flatten) :
    canonicalWord p origin = canonicalWord q origin := by
  have width : p.width = q.width := by simpa using congrArg List.length same
  funext block
  by_cases within : origin < block ∧ block < origin+(p.width : Int)
  · have qWithin : origin < block ∧ block < origin+(q.width : Int) := by simpa only [← width] using within
    have index : (block-origin).toNat ≤ p.width := by omega
    simp only [canonicalWord,indexedWord,if_pos within,if_pos qWithin]
    exact p.canonicalLetter_of_flatten q same false false _ index
  · simp only [canonicalWord,indexedWord,← width,if_neg within]

def minimum (program : CostPath.Program) : Nat := program.summary.eval false false

/-- Matching the flattened table list is a proof-only condition. Solving and selecting letters
    do not materialize that list, the other candidate words, or the plane. -/
theorem optimal (program : CostPath.Program) (origin : Int) (groups : List (List Goal))
    (ordered : program.flatten = groups.map table) :
    totalLoss (place (origin+1) groups) (word program origin) = minimum program ∧
    ∀ other, (frame program origin).Confined other →
      minimum program ≤ totalLoss (place (origin+1) groups) other := by
  constructor
  · rw [energy_physical,← ordered]
    have same : CostPath.energy program.flatten (fun i => word program origin (origin+1-1+(i : Int))) =
        CostPath.energy program.flatten (program.letter false false) := by
      apply CostPath.energy_congr
      intro i inside
      rw [CostPath.Program.flatten_length] at inside
      simpa using word_at program origin i inside
    exact same.trans (program.energy_letter false false)
  · intro other confined
    rw [energy_physical,← ordered]
    have pos := program.width_pos
    have left : other (origin+1-1+(0 : Nat)) = false := confined _ (by
      unfold Frame.Inside frame
      dsimp
      omega)
    have right : other (origin+1-1+(program.width : Int)) = false := confined _ (by
      unfold Frame.Inside frame
      dsimp
      omega)
    have bound := program.energy_lower (fun i => other (origin+1-1+(i : Int)))
    simpa only [left,right,minimum] using bound

theorem canonical_optimal (program : CostPath.Program) (origin : Int) (groups : List (List Goal))
    (ordered : program.flatten = groups.map table) :
    totalLoss (place (origin+1) groups) (canonicalWord program origin) = minimum program ∧
    ∀ other, (frame program origin).Confined other →
      minimum program ≤ totalLoss (place (origin+1) groups) other := by
  refine ⟨?_,(optimal program origin groups ordered).2⟩
  rw [energy_physical,← ordered]
  have same : CostPath.energy program.flatten (fun i => canonicalWord program origin (origin+1-1+(i : Int))) =
      CostPath.energy program.flatten (program.canonicalLetter false false) := by
    apply CostPath.energy_congr
    intro i inside
    rw [CostPath.Program.flatten_length] at inside
    simpa using canonicalWord_at program origin i inside
  exact same.trans (program.energy_canonicalLetter false false)

/-- Replace the request group of a single block. The first group has ordinal zero. -/
def replaceGroup (program : CostPath.Program) (i : Nat) (group : List Goal) : Option CostPath.Program :=
  program.replace i (table group)

theorem replaceGroup_optimal (program next : CostPath.Program) (origin : Int) (i : Nat) (group : List Goal)
    (groups : List (List Goal)) (ordered : program.flatten = groups.map table)
    (done : replaceGroup program i group = some next) :
    totalLoss (place (origin+1) (groups.set i group)) (canonicalWord next origin) = minimum next ∧
    ∀ other, (frame next origin).Confined other →
      minimum next ≤ totalLoss (place (origin+1) (groups.set i group)) other := by
  have updated := (program.replace_exact next i (table group) done).2.2
  apply canonical_optimal
  rw [updated,ordered,List.map_set]

/-- Update physical request groups in input order, retaining their original ordinals. -/
def patchGroups (program : CostPath.Program) (edits : List (Nat × List Goal)) :
    Option (CostPath.Revision program) :=
  program.patch (edits.map fun edit => (edit.1,table edit.2))

theorem patchGroups_isSome (program : CostPath.Program) (edits : List (Nat × List Goal)) :
    (patchGroups program edits).isSome = true ↔ ∀ edit ∈ edits, edit.1 < program.width := by
  rw [patchGroups,CostPath.Program.patch_isSome]
  constructor
  · intro valid edit mem
    exact valid (edit.1,table edit.2) (List.mem_map.mpr ⟨edit,mem,rfl⟩)
  · intro valid edit mem
    obtain ⟨original,inEdits,same⟩ := List.mem_map.mp mem
    rw [← same]
    exact valid original inEdits

theorem patchGroups_optimal (program : CostPath.Program) (origin : Int) (edits : List (Nat × List Goal))
    (groups : List (List Goal)) (ordered : program.flatten = groups.map table) (rev : CostPath.Revision program)
    (done : patchGroups program edits = some rev) :
    let changed := CostPath.replay groups edits
    totalLoss (place (origin+1) changed) (canonicalWord rev.next origin) = minimum rev.next ∧
    ∀ other, (frame rev.next origin).Confined other → minimum rev.next ≤ totalLoss (place (origin+1) changed) other := by
  have updated := (program.patch_exact _ rev done).2.2.1
  dsimp only
  apply canonical_optimal
  rw [updated,ordered,CostPath.replay_map]

/-- Compare canonical block letters in `[lo, hi)`. Ordinal `i` owns block `origin+i+1`. -/
def firstChangedBlock {program : CostPath.Program} (rev : CostPath.Revision program) (lo hi : Nat) : Option Nat :=
  rev.firstDifference false false false false lo hi

theorem firstChangedBlock_word {program : CostPath.Program} (rev : CostPath.Revision program)
    (origin : Int) (lo hi : Nat) :
    CostPath.FirstDifference (fun i : Nat => canonicalWord program origin (origin+((i+1 : Nat) : Int)))
      (fun i : Nat => canonicalWord rev.next origin (origin+((i+1 : Nat) : Int)))
      program.width lo hi (firstChangedBlock rev lo hi) :=
  (rev.firstDifference_exact false false false false lo hi).congr
    (fun i within => (canonicalWord_at program origin (i+1) (by omega)).symm)
    (fun i within => (canonicalWord_at rev.next origin (i+1) (by rw [rev.width_eq]; omega)).symm)

/-- Any finite nonempty list of blocks can be balanced, regardless of submodularity. -/
def prepare (groups : List (List Goal)) : Option CostPath.Program :=
  CostPath.balance (groups.map table)

theorem prepare_exact (groups : List (List Goal)) (program : CostPath.Program)
    (found : prepare groups = some program) : program.flatten = groups.map table := by
  have exactOrder := CostPath.balance_flatten (groups.map table)
  change CostPath.balance (groups.map table) = some program at found
  simpa [found] using exactOrder

theorem prepare_isSome (groups : List (List Goal)) :
    (prepare groups).isSome = true ↔ groups ≠ [] := by
  have exactOrder := CostPath.balance_flatten (groups.map table)
  change (CostPath.balance (groups.map table)).isSome = true ↔ _
  cases found : CostPath.balance (groups.map table) with
  | none => simp [found,List.map_eq_nil_iff] at exactOrder; simp [exactOrder]
  | some p =>
    constructor
    · intro _ empty
      have flat := prepare_exact groups p found
      subst groups
      have width := p.width_pos
      have size := congrArg List.length flat
      simp at size
      omega
    · intro _
      rfl

/-- A repeated subprogram has an exact reference interpretation without replaying its copies. -/
theorem repeated_optimal (unit : CostPath.Program) (groups : List (List Goal)) (bits : List Bool) (origin : Int)
    (ordered : unit.flatten = groups.map table) :
    let p := unit.repeatBits bits
    let repeated := (List.replicate (CostPath.copies bits) groups).flatten
    totalLoss (place (origin+1) repeated) (word p origin) = minimum p ∧
      ∀ other, (frame p origin).Confined other → minimum p ≤ totalLoss (place (origin+1) repeated) other := by
  dsimp only
  apply optimal
  rw [CostPath.Program.repeatBits_flatten,List.map_flatten,List.map_replicate,ordered]

def cellAt (program : CostPath.Program) (origin : Int) (time : Nat) : Config :=
  read (word program origin) (time : Int)

theorem cellAt_exact (program : CostPath.Program) (origin : Int) (time : Nat) :
    cellAt program origin time = evolve highLife time (UniformRows.place (row (word program origin))) :=
  read_nat _ time

theorem cellAt_advance (program : CostPath.Program) (origin : Int) (time ticks : Nat) :
    cellAt program origin (time+ticks) = evolve highLife ticks (cellAt program origin time) := by
  rw [cellAt_exact,cellAt_exact,evolve_add]

def canonicalCellAt (program : CostPath.Program) (origin : Int) (time : Nat) : Config :=
  read (canonicalWord program origin) (time : Int)

theorem canonicalCellAt_exact (program : CostPath.Program) (origin : Int) (time : Nat) :
    canonicalCellAt program origin time =
      evolve highLife time (UniformRows.place (row (canonicalWord program origin))) :=
  read_nat _ time

theorem canonicalCellAt_of_flatten (p q : CostPath.Program) (origin : Int) (same : p.flatten = q.flatten) (time : Nat) :
    canonicalCellAt p origin time = canonicalCellAt q origin time := by
  rw [canonicalCellAt,canonicalCellAt,canonicalWord_of_flatten p q origin same]

/-- On the residue-one marker column within each block, the changed positions are the same at every clock. -/
theorem firstChangedBlock_marker {program : CostPath.Program} (rev : CostPath.Revision program)
    (origin : Int) (time lo hi : Nat) :
    CostPath.FirstDifference
      (fun i : Nat => canonicalCellAt program origin time (0,4*(origin+((i+1 : Nat) : Int))+1))
      (fun i : Nat => canonicalCellAt rev.next origin time (0,4*(origin+((i+1 : Nat) : Int))+1))
      program.width lo hi (firstChangedBlock rev lo hi) := by
  let x (i : Nat) := canonicalCellAt program origin time (0,4*(origin+((i+1 : Nat) : Int))+1)
  let y (i : Nat) := canonicalCellAt rev.next origin time (0,4*(origin+((i+1 : Nat) : Int))+1)
  let bit := decide (2 ≤ (phase (time : Int)).val)
  have eq (i : Nat) :
      canonicalWord program origin (origin+((i+1 : Nat) : Int)) =
      canonicalWord rev.next origin (origin+((i+1 : Nat) : Int)) ↔ x i = y i := by
    rw [← recover (canonicalWord program origin) (time : Int),← recover (canonicalWord rev.next origin) (time : Int)]
    change Bool.xor (x i) bit = Bool.xor (y i) bit ↔ x i = y i
    cases bit <;> cases x i <;> cases y i <;> decide
  have proof := firstChangedBlock_word rev origin lo hi
  cases h : firstChangedBlock rev lo hi with
  | none =>
    rw [h] at proof
    exact fun i a b c => (eq i).mp (proof i a b c)
  | some i =>
    rw [h] at proof
    obtain ⟨a,b,c,d,e⟩ := proof
    exact ⟨a,b,c,fun same => d ((eq i).mpr same),fun j l r => (eq j).mp (e j l r)⟩

namespace Propagation

/-- At zero loss, the two incident letters must agree. -/
def agree : List Goal := [⟨1,0,true,1⟩,⟨3,0,true,1⟩]

/-- Set the right letter independently of the left one at zero loss. -/
def force (value : Bool) : List Goal := [⟨0,1,value,1⟩]

private theorem agree_zero (a b : Bool) : (table agree).eval a b = 0 ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem force_zero (value a b : Bool) : (table (force value)).eval a b = 0 ↔ b = value := by
  cases value <;> cases a <;> cases b <;> decide

private theorem agreement_energy (n : Nat) (w : Nat → Bool) :
    CostPath.energy (List.replicate n (table agree)) w = 0 ↔ ∀ i, i ≤ n → w i = w 0 := by
  induction n generalizing w with
  | zero => simp [CostPath.energy]
  | succ n ih =>
    rw [List.replicate_succ,CostPath.energy,Nat.add_eq_zero_iff,agree_zero,ih]
    constructor
    · rintro ⟨head,tail⟩ i within
      cases i with
      | zero => rfl
      | succ i => exact (tail i (by omega)).trans head.symm
    · intro all
      refine ⟨(all 1 (by omega)).symm,?_⟩
      intro i within
      exact (all (i+1) (by omega)).trans (all 1 (by omega)).symm

private theorem forced_energy (value : Bool) (n : Nat) (w : Nat → Bool) :
    CostPath.energy (table (force value)::(List.replicate n (table agree)++[table []])) w = 0 ↔
      ∀ i, i ≤ n → w (i+1) = value := by
  have free (a b : Bool) : (table []).eval a b = 0 := by cases a <;> cases b <;> rfl
  rw [CostPath.energy,CostPath.energy_append]
  simp only [CostPath.energy,free,Nat.add_zero,Nat.add_eq_zero_iff,force_zero,agreement_energy]
  constructor
  · rintro ⟨head,tail⟩ i within
    exact (tail i within).trans head
  · intro all
    refine ⟨all 0 (by omega),?_⟩
    intro i within
    exact (all i within).trans (all 0 (by omega)).symm

private theorem forced_word (p : CostPath.Program) (n : Nat) (value : Bool)
    (flat : p.flatten = table (force value)::(List.replicate n (table agree)++[table []])) :
    minimum p = 0 ∧ ∀ i, i ≤ n → p.canonicalLetter false false (i+1) = value := by
  have width : p.width = n+2 := by simpa using congrArg List.length flat
  let witness (i : Nat) := if 0 < i ∧ i < p.width then value else false
  have zero : CostPath.energy p.flatten witness = 0 := by
    rw [flat,forced_energy]
    intro i inside
    exact if_pos ⟨by omega,by omega⟩
  have opt := p.energy_lower witness
  have score : minimum p = 0 := by
    have first : witness 0 = false := by simp [witness]
    have last : witness p.width = false := by simp [witness]
    rw [first,last,zero] at opt
    exact Nat.eq_zero_of_le_zero opt
  have exactOpt : CostPath.energy p.flatten (p.canonicalLetter false false) = 0 :=
    (p.energy_canonicalLetter false false).trans score
  rw [flat,forced_energy] at exactOpt
  exact ⟨score,exactOpt⟩

/-- Share a chain of equality goals and anchor its first letter to false. -/
def chain (bits : List Bool) : CostPath.Program :=
  let core := (CostPath.Program.edge (table agree)).repeatBits bits
  ((CostPath.Program.edge (table (force false))).join core).join (.edge (table []))

private theorem chain_flat (bits : List Bool) :
    (chain bits).flatten = table (force false)::(List.replicate (CostPath.copies bits) (table agree)++[table []]) := by
  simp only [chain,CostPath.Program.flatten_join,CostPath.Program.flatten_edge,CostPath.Program.repeatBits_flatten,
    List.singleton_append,List.cons_append]
  have singles (n : Nat) : (List.replicate n [table agree]).flatten = List.replicate n (table agree) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
  rw [singles,List.nil_append]

/-- Changing a single group flips every interior letter of a chain of arbitrary logical length. -/
theorem flip_entire_chain (bits : List Bool) (rev : CostPath.Revision (chain bits))
    (edited : patchGroups (chain bits) [(0,force true)] = some rev) :
    minimum (chain bits) = 0 ∧ minimum rev.next = 0 ∧
      ∀ i, i ≤ CostPath.copies bits → firstChangedBlock rev i (i+1) = some i := by
  have flat := chain_flat bits
  have newFlat := ((chain bits).patch_exact _ rev edited).2.2.1
  rw [flat] at newFlat
  change rev.next.flatten = table (force true)::(List.replicate (CostPath.copies bits) (table agree)++[table []]) at newFlat
  obtain ⟨before,oldWord⟩ := forced_word (chain bits) _ false flat
  obtain ⟨after,newWord⟩ := forced_word rev.next _ true newFlat
  refine ⟨before,after,?_⟩
  intro i within
  have width : (chain bits).width = CostPath.copies bits+2 := by simpa using congrArg List.length flat
  have diff := rev.firstDifference_exact false false false false i (i+1)
  change CostPath.FirstDifference _ _ _ _ _ (firstChangedBlock rev i (i+1)) at diff
  cases hit : firstChangedBlock rev i (i+1) with
  | none =>
    rw [hit] at diff
    have same := diff i (by omega) (by omega) (by omega)
    dsimp only at same
    rw [oldWord i within,newWord i within] at same
    contradiction
  | some j =>
    rw [hit] at diff
    obtain ⟨lo,hi,_,_,_⟩ := diff
    exact congrArg some (show j = i by omega)

end Propagation

end CVLab.HighLifeRowBlocks.CutGoals.Path

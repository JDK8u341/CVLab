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

end CVLab.HighLifeRowBlocks.CutGoals.Path

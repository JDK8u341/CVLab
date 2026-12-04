import CVLab.BinaryCutObjective
import CVLab.HighLifeRowBlocks

namespace CVLab.HighLifeRowBlocks.CutGoals

open FiniteCapacityFlow FiniteCapacityFlow.BinaryCut FiniteCapacityFlow.CutReuse

/-- A request uses one physical phase and one row within a four-row block. -/
structure Goal where
  time : Nat
  residue : Fin 4
  desired : Bool
  weight : Nat
  deriving Repr

def Goal.loss (goal : Goal) (left right : Bool) : Nat :=
  let found := (phaseCode (phase (goal.time : Int)) left right).testBit goal.residue.val
  if found = goal.desired then 0 else goal.weight

def Goal.site (goal : Goal) (block : Int) : Point := (0,4*block+(goal.residue.val : Int))

def Goal.physicalLoss (goal : Goal) (block : Int) (word : Int → Bool) : Nat :=
  if evolve highLife goal.time (UniformRows.place (row word)) (goal.site block) = goal.desired then 0 else goal.weight

theorem Goal.loss_exact (goal : Goal) (block : Int) (word : Int → Bool) :
    goal.physicalLoss block word = goal.loss (word (block-1)) (word block) := by
  have lower : 0 ≤ (goal.residue.val : Int) := by omega
  have upper : (goal.residue.val : Int) < 4 := by have := goal.residue.isLt; omega
  have div : (4*block+(goal.residue.val : Int))/4 = block := by
    rw [Int.add_comm,Int.add_mul_ediv_left _ _ (by decide),Int.ediv_eq_zero_of_lt lower upper,Int.zero_add]
  have mod : (4*block+(goal.residue.val : Int))%4 = (goal.residue.val : Int) := by
    rw [Int.add_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt lower upper]
  simp [Goal.physicalLoss,← read_nat word goal.time,Goal.loss,read,Goal.site,div,mod]

/-- Group requests about the same four-row block before testing representability. -/
structure BlockGoals where
  block : Int
  goals : List Goal

def blockLoss (goals : List Goal) (x y : Bool) : Nat :=
  (goals.map (fun g => g.loss x y)).sum

def BlockGoals.table (block : BlockGoals) : Table :=
  ⟨blockLoss block.goals false false,blockLoss block.goals false true,
   blockLoss block.goals true false,blockLoss block.goals true true⟩

theorem BlockGoals.table_exact (block : BlockGoals) (x y : Bool) :
    block.table.eval x y = blockLoss block.goals x y := by cases x <;> cases y <;> rfl

def BlockGoals.loss (block : BlockGoals) (word : Int → Bool) : Nat :=
  (block.goals.map (fun g => g.physicalLoss block.block word)).sum

theorem BlockGoals.loss_exact (block : BlockGoals) (word : Int → Bool) :
    block.loss word = block.table.eval (word (block.block-1)) (word block.block) := by
  rw [block.table_exact,BlockGoals.loss,blockLoss]
  congr 1
  exact List.map_congr_left (fun g _ => g.loss_exact block.block word)

/-- A finite interval of editable letters with the false letter fixed outside. -/
structure Frame where
  origin : Int
  length : Nat

def Frame.Inside (frame : Frame) (i : Int) : Prop := frame.origin ≤ i ∧ i < frame.origin+(frame.length : Int)

instance (frame : Frame) (i : Int) : Decidable (frame.Inside i) := inferInstanceAs (Decidable (_ ∧ _))

def Frame.port (frame : Frame) (i : Int) : Nat :=
  if frame.Inside i then (i-frame.origin).toNat+2 else 1

theorem Frame.portBound (frame : Frame) (i : Int) : frame.port i < frame.length+2 := by
  unfold Frame.port
  split
  · rename_i inside
    unfold Frame.Inside at inside
    omega
  · omega

def Frame.word (frame : Frame) (side : Nat → Bool) (i : Int) : Bool :=
  if frame.Inside i then side (frame.port i) else false

theorem Frame.word_port (frame : Frame) (side : Nat → Bool) (terminal : SourceSide 0 1 side) (i : Int) :
    frame.word side i = side (frame.port i) := by
  by_cases inside : frame.Inside i
  · simp [Frame.word,inside]
  · simp [Frame.word,Frame.port,inside,terminal.2]

def Frame.Confined (frame : Frame) (word : Int → Bool) : Prop := ∀ i, ¬ frame.Inside i → word i = false

def Frame.paint (frame : Frame) (word : Int → Bool) (i : Nat) : Bool :=
  if i = 0 then true else if 2 ≤ i ∧ i < frame.length+2 then word (frame.origin+((i-2 : Nat) : Int)) else false

theorem Frame.paint_terminal (frame : Frame) (word : Int → Bool) : SourceSide 0 1 (frame.paint word) := by
  simp [Frame.paint,SourceSide]

theorem Frame.word_paint (frame : Frame) (word : Int → Bool) (confined : frame.Confined word) :
    frame.word (frame.paint word) = word := by
  funext i
  by_cases inside : frame.Inside i
  · have lower : frame.origin ≤ i := inside.1
    have step : (i-frame.origin).toNat < frame.length := by unfold Frame.Inside at inside; omega
    simp [Frame.word,Frame.paint,Frame.port,inside,step,Int.toNat_of_nonneg (by omega : 0 ≤ i-frame.origin),
      show frame.origin+(i-frame.origin) = i by omega]
  · simp [Frame.word,inside,confined i inside]

/-- Replace out-of-frame arguments by their fixed exterior values before testing the table. -/
def BlockGoals.specialized (bundle : BlockGoals) (frame : Frame) : Table :=
  let left := decide (frame.Inside (bundle.block-1))
  let right := decide (frame.Inside bundle.block)
  let cost := bundle.table.eval
  ⟨cost false false,cost false right,cost left false,cost left right⟩

private theorem BlockGoals.specialized_exact (bundle : BlockGoals) (frame : Frame) (side : Nat → Bool)
    (terminal : SourceSide 0 1 side) :
    bundle.loss (frame.word side) =
      (bundle.specialized frame).eval (side (frame.port (bundle.block-1))) (side (frame.port bundle.block)) := by
  rw [bundle.loss_exact,frame.word_port _ terminal,frame.word_port _ terminal]
  by_cases l : frame.Inside (bundle.block-1) <;> by_cases r : frame.Inside bundle.block <;>
    cases a : side (frame.port (bundle.block-1)) <;> cases b : side (frame.port bundle.block) <;>
    simp_all [BlockGoals.specialized,Frame.port,Table.eval,SourceSide]

theorem BlockGoals.exterior_submodular (bundle : BlockGoals) (frame : Frame)
    (outside : ¬ frame.Inside (bundle.block-1) ∨ ¬ frame.Inside bundle.block) :
    (bundle.specialized frame).Submodular := by
  rcases outside with l | r
  · simp [BlockGoals.specialized,Table.Submodular,l,Table.eval,Nat.add_comm]
  · simp [BlockGoals.specialized,Table.Submodular,r,Table.eval,Nat.add_comm]

def totalLoss (bundles : List BlockGoals) (word : Int → Bool) : Nat :=
  (bundles.map (fun bundle => bundle.loss word)).sum

/-- A compiled batch of jointly interpreted block objectives. -/
structure Compilation (frame : Frame) (bundles : List BlockGoals) where
  arcs : List WeightedArc
  bounded : ∀ a ∈ arcs, a.bounded (frame.length+2)
  size : arcs.length ≤ 6*bundles.length
  exactAt : ∀ side, SourceSide 0 1 side → price arcs side = totalLoss bundles (frame.word side)

def compile (frame : Frame) : (bundles : List BlockGoals) → Option (Compilation frame bundles)
  | [] => some ⟨[],by simp,by simp,fun _ _ => rfl⟩
  | bundle::rest => by
    let table := bundle.specialized frame
    if valid : table.Submodular then
      let u := frame.port (bundle.block-1)
      let v := frame.port bundle.block
      let here := table.arcs 0 1 u v
      exact (compile frame rest).map fun tail =>
        ⟨here++tail.arcs,fun a used => (List.mem_append.mp used).elim
          (table.arcs_bounded (by omega) (by omega) (frame.portBound _) (frame.portBound _) a) (tail.bounded a),
          by have head := table.arcs_length_le 0 1 u v
             have older := tail.size
             simp only [List.length_append,List.length_cons]
             change here.length ≤ 6 at head
             omega,
          fun side terminal => by
            rw [price_append,tail.exactAt side terminal,table.arcs_exact valid 0 1 u v side terminal,
              ← bundle.specialized_exact frame side terminal]
            rfl⟩
    else exact none

theorem compile_isSome (frame : Frame) (bundles : List BlockGoals) :
    (compile frame bundles).isSome = true ↔ ∀ bundle ∈ bundles, (bundle.specialized frame).Submodular := by
  induction bundles with
  | nil => simp [compile]
  | cons bundle rest ih =>
    by_cases yes : (bundle.specialized frame).Submodular
    · simp [compile,yes,ih]
    · simp [compile,yes]

/-- A cut model with the original word visible. Auxiliary vertices may be assigned independently
    for every confined word, and an additive normalization is allowed. -/
def RepresentsWord (frame : Frame) (bundles : List BlockGoals) (arcs : List WeightedArc) : Prop :=
  ∃ addCut addLoss : Nat,
    (∀ side, SourceSide 0 1 side → totalLoss bundles (frame.word side)+addLoss ≤ price arcs side+addCut) ∧
    (∀ word, frame.Confined word → ∃ side, SourceSide 0 1 side ∧ frame.word side = word ∧
      price arcs side+addCut = totalLoss bundles word+addLoss)

theorem RepresentsWord.submodular {frame : Frame} {bundles : List BlockGoals} {arcs : List WeightedArc}
    (model : RepresentsWord frame bundles arcs) (a b : Int → Bool)
    (aOk : frame.Confined a) (bOk : frame.Confined b) :
    totalLoss bundles (fun i => a i && b i)+totalLoss bundles (fun i => a i || b i) ≤
      totalLoss bundles a+totalLoss bundles b := by
  obtain ⟨addCut,addLoss,lower,exactAt⟩ := model
  obtain ⟨x,xTerm,xEq,xPrice⟩ := exactAt a aOk
  obtain ⟨y,yTerm,yEq,yPrice⟩ := exactAt b bOk
  have meet : SourceSide 0 1 (fun i => x i && y i) := by
    simp [SourceSide,xTerm.1,xTerm.2,yTerm.1,yTerm.2]
  have join : SourceSide 0 1 (fun i => x i || y i) := by
    simp [SourceSide,xTerm.1,xTerm.2,yTerm.1,yTerm.2]
  have meetWord : frame.word (fun i => x i && y i) = fun i => a i && b i := by
    rw [← xEq,← yEq]
    funext i
    by_cases inside : frame.Inside i <;> simp [Frame.word,inside]
  have joinWord : frame.word (fun i => x i || y i) = fun i => a i || b i := by
    rw [← xEq,← yEq]
    funext i
    by_cases inside : frame.Inside i <;> simp [Frame.word,inside]
  have first := lower _ meet
  have second := lower _ join
  rw [meetWord] at first
  rw [joinWord] at second
  have cut := price_uncross arcs x y
  omega

private def corner (block : Int) (left right : Bool) (i : Int) : Bool :=
  if i = block-1 then left else if i = block then right else false

private theorem corner_loss (bundle : BlockGoals) (left right : Bool) :
    bundle.loss (corner bundle.block left right) = bundle.table.eval left right := by
  rw [bundle.loss_exact]
  simp [corner,show bundle.block ≠ bundle.block-1 by omega]

private theorem corner_neutral (bundle : BlockGoals) (block : Int) (other : bundle.block ≠ block) :
    bundle.loss (corner block false false)+bundle.loss (corner block true true) =
      bundle.loss (corner block false true)+bundle.loss (corner block true false) := by
  simp only [BlockGoals.loss_exact,corner]
  have differentLeft : bundle.block-1 ≠ block-1 := by omega
  by_cases left : bundle.block = block-1
  · have differentRight : bundle.block-1 ≠ block := by omega
    simp only [if_neg differentLeft,if_neg differentRight,if_pos left]
  · simp [differentLeft,other,left,Nat.add_comm]

private theorem neutral_sum (bundles : List BlockGoals) (block : Int) (apart : ∀ b ∈ bundles, b.block ≠ block) :
    totalLoss bundles (corner block false false)+totalLoss bundles (corner block true true) =
      totalLoss bundles (corner block false true)+totalLoss bundles (corner block true false) := by
  induction bundles with
  | nil => rfl
  | cons head rest ih =>
    have headEq := corner_neutral head block (apart head List.mem_cons_self)
    have tailEq := ih (fun b used => apart b (List.mem_cons_of_mem _ used))
    simp only [totalLoss,List.map_cons,List.sum_cons] at tailEq ⊢
    omega

private theorem isolated_bundle (bundles : List BlockGoals) (bundle : BlockGoals) (used : bundle ∈ bundles)
    (unique : bundles.Pairwise (fun a b => a.block ≠ b.block))
    (face : totalLoss bundles (corner bundle.block false false)+totalLoss bundles (corner bundle.block true true) ≤
      totalLoss bundles (corner bundle.block false true)+totalLoss bundles (corner bundle.block true false)) :
    bundle.table.Submodular := by
  induction bundles with
  | nil => simp at used
  | cons head rest ih =>
    obtain ⟨headOk,tailOk⟩ := List.pairwise_cons.mp unique
    rcases List.mem_cons.mp used with rfl | later
    · have tailNeutral := neutral_sum rest bundle.block (fun b seen => (headOk b seen).symm)
      simp only [totalLoss,List.map_cons,List.sum_cons,corner_loss,Table.eval,ite_true,ite_false,
        Bool.false_eq_true] at face
      simp only [totalLoss] at tailNeutral
      unfold Table.Submodular
      omega
    · apply ih later tailOk
      have headNeutral := corner_neutral head bundle.block (headOk bundle later)
      simp only [totalLoss,List.map_cons,List.sum_cons] at face ⊢
      omega

/-- For a grouped word with at most one bundle per block, admission is necessary and sufficient
    even if a competing model may hide extra vertices. -/
theorem compile_represents_iff (frame : Frame) (bundles : List BlockGoals)
    (unique : bundles.Pairwise (fun a b => a.block ≠ b.block)) :
    (compile frame bundles).isSome = true ↔ ∃ arcs, RepresentsWord frame bundles arcs := by
  constructor
  · intro accepted
    obtain ⟨program,_⟩ := Option.isSome_iff_exists.mp accepted
    refine ⟨program.arcs,0,0,?_,?_⟩
    · intro side terminal
      simp [program.exactAt side terminal]
    · intro word confined
      have terminal := frame.paint_terminal word
      have wordEq := frame.word_paint word confined
      refine ⟨frame.paint word,terminal,wordEq,?_⟩
      rw [program.exactAt _ terminal,wordEq]
  · rintro ⟨arcs,model⟩
    apply (compile_isSome _ _).mpr
    intro bundle used
    by_cases l : frame.Inside (bundle.block-1)
    · by_cases r : frame.Inside bundle.block
      · have confined (x y : Bool) : frame.Confined (corner bundle.block x y) := by
          intro i outside
          have first : i ≠ bundle.block-1 := fun e => outside (e.symm ▸ l)
          have second : i ≠ bundle.block := fun e => outside (e.symm ▸ r)
          simp [corner,first,second]
        have bound := model.submodular _ _ (confined false true) (confined true false)
        have meet : (fun i => corner bundle.block false true i && corner bundle.block true false i) =
            corner bundle.block false false := by
          funext i
          by_cases first : i = bundle.block-1 <;> by_cases second : i = bundle.block <;>
            simp [corner,first,second]
        have join : (fun i => corner bundle.block false true i || corner bundle.block true false i) =
            corner bundle.block true true := by
          funext i
          by_cases first : i = bundle.block-1 <;> by_cases second : i = bundle.block <;>
            simp [corner,first,second]
        rw [meet,join] at bound
        have valid := isolated_bundle bundles bundle used unique bound
        simpa [BlockGoals.specialized,l,r,Table.Submodular,Table.eval] using valid
      · exact bundle.exterior_submodular frame (.inr r)
    · exact bundle.exterior_submodular frame (.inl l)

structure Solution (frame : Frame) (bundles : List BlockGoals) where
  word : Int → Bool
  confined : frame.Confined word
  loss : Nat
  exactLoss : totalLoss bundles word = loss
  optimal : ∀ other, frame.Confined other → loss ≤ totalLoss bundles other

def Solution.seed {frame : Frame} {bundles : List BlockGoals} (result : Solution frame bundles) : Config :=
  UniformRows.place (row result.word)

def Solution.cellAt {frame : Frame} {bundles : List BlockGoals} (result : Solution frame bundles)
    (time : Nat) : Config := read result.word (time : Int)

theorem Solution.cellAt_exact {frame : Frame} {bundles : List BlockGoals} (result : Solution frame bundles)
    (time : Nat) : result.cellAt time = evolve highLife time result.seed :=
  read_nat result.word time

theorem Solution.cellAt_advance {frame : Frame} {bundles : List BlockGoals} (result : Solution frame bundles)
    (time ticks : Nat) : result.cellAt (time+ticks) = evolve highLife ticks (result.cellAt time) := by
  rw [result.cellAt_exact,result.cellAt_exact,evolve_add]

def Compilation.solve {frame : Frame} {bundles : List BlockGoals} (program : Compilation frame bundles) :
    Solution frame bundles := by
  let session := startCompact (frame.length+2) program.arcs program.bounded
    (source := 0) (sink := 1) (by omega) (by omega) (by decide)
  let cut := session.run.cut.reached
  refine ⟨frame.word cut,fun i outside => if_neg outside,session.minimum,?_,?_⟩
  · exact (session.minimum_eq.trans (program.exactAt cut session.terminal)).symm
  · intro other confined
    have lower := session.optimal (frame.paint other) (frame.paint_terminal other)
    rw [Network.price_exact _ _ program.bounded,program.exactAt _ (frame.paint_terminal other),
      frame.word_paint other confined] at lower
    exact lower

private theorem phase_one_zero : ∀ left right : Bool,
    (phaseCode (phase 1) left right).testBit 0 = (!left || right) := by decide +kernel

/-- The coupled cell at phase one, row zero, is the physical implication of adjacent letters. -/
theorem first_row_one (word : Int → Bool) (block : Int) :
    evolve highLife 1 (UniformRows.place (row word)) (0,4*block) = (!word (block-1) || word block) := by
  rw [← read_nat word 1]
  change (phaseCode (phase 1) (word (4*block/4-1)) (word (4*block/4))).testBit ((4*block)%4).toNat = _
  have div : 4*block/4 = block := by omega
  have mod : (4*block)%4 = 0 := by omega
  rw [div,mod]
  exact phase_one_zero _ _

def firstRowGoal (desired : Bool) (weight : Nat) : BlockGoals :=
  ⟨0,[⟨1,0,desired,weight⟩]⟩

private theorem firstRow_loss (desired left right : Bool) (weight : Nat) :
    (⟨1,0,desired,weight⟩ : Goal).loss left right = if (!left || right) = desired then 0 else weight := by
  change (if (phaseCode (phase 1) left right).testBit 0 = desired then 0 else weight) = _
  rw [phase_one_zero]

theorem firstRowGoal_dark_table (weight : Nat) :
    (firstRowGoal false weight).table = ⟨weight,weight,0,weight⟩ := by
  simp [firstRowGoal,BlockGoals.table,blockLoss,firstRow_loss]

theorem firstRowGoal_light_table (weight : Nat) :
    (firstRowGoal true weight).table = ⟨0,0,weight,0⟩ := by
  simp [firstRowGoal,BlockGoals.table,blockLoss,firstRow_loss]

def firstRowMixed (light dark : Nat) : BlockGoals :=
  ⟨0,[⟨1,0,true,light⟩,⟨1,0,false,dark⟩]⟩

theorem firstRowMixed_table (light dark : Nat) :
    (firstRowMixed light dark).table = ⟨dark,dark,light,dark⟩ := by
  simp [firstRowMixed,BlockGoals.table,blockLoss,firstRow_loss]

theorem firstRowMixed_submodular (light dark : Nat) :
    (firstRowMixed light dark).table.Submodular ↔ dark ≤ light := by
  rw [firstRowMixed_table]
  change dark+dark ≤ dark+light ↔ dark ≤ light
  omega

/-- With unchanged physical input polarity, a dark goal fails for every finite cut network,
including networks with hidden vertices and additive shifts. -/
theorem firstRowGoal_dark_no_cut (weight : Nat) (positive : 0 < weight)
    (arcs : List WeightedArc) (source sink u v : Nat) :
    ¬ Represents (firstRowGoal false weight).table arcs source sink u v := by
  intro model
  have valid := model.submodular
  rw [firstRowGoal_dark_table] at valid
  change weight+weight ≤ weight+0 at valid
  omega

/-- The obstruction is about a fixed physical bit polarity. Complementing the left
    visible input makes this isolated table submodular. -/
theorem firstRowGoal_dark_flipped (weight : Nat) :
    ∃ arcs : List WeightedArc, Represents (firstRowGoal false weight).table.flipLeft arcs 0 1 2 3 := by
  apply (Table.representable_iff _).mpr
  rw [Table.flipLeft_submodular,firstRowGoal_dark_table]
  change weight+0 ≤ weight+weight
  omega

end CVLab.HighLifeRowBlocks.CutGoals

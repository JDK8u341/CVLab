import CVLab.PeriodicLifeBandSharedResidues
import CVLab.PersistentResidueParity

namespace CVLab.PeriodicColumns

open PersistentEndpointParity (Fits Signed ElasticSigned Residues ResidueCoordinates oddCount oddCount_cons)

variable {α : Type} [ResidueCoordinates α]

private def readPlan (root : Residues α) (scale : LifeResidueScale depth) (plan : LifeMaskPlan) (j : Int) : Bool :=
  let coordinates := root.locate scale.bits j
  plan.evalWith (ResidueCoordinates.readRange coordinates) (j/scale.modulus)

private theorem readPlan_exact {root : Residues α} (meaning : root.Meaning depth edits)
    (scale : LifeResidueScale depth) (mask : Nat) (multiple : mask%scale.modulus = 0) (j : Int) :
    readPlan root scale (LifeMaskPlan.compile (mask/scale.modulus)) j = oddCount edits (fun e => readLifeBlock mask (j-e)) := by
  let quotients : List Int := (edits.filter (fun e => decide (e%scale.modulus = j%scale.modulus))).map (·/scale.modulus)
  have ranges (lo hi : Int) (order : lo ≤ hi) : root.readRange scale.bits j lo hi =
      decide (quotients.countP (fun e => decide (lo ≤ e ∧ e ≤ hi))%2 = 1) := by
    simpa only [quotients,scale.power,oddCount] using meaning.range_exact scale.bits scale.covered j lo hi order
  change (LifeMaskPlan.compile (mask/scale.modulus)).evalWith (root.readRange scale.bits j) (j/scale.modulus) = _
  rw [LifeMaskPlan.evalWith_exact quotients _ ranges]
  unfold oddCount quotients
  rw [List.countP_map,List.countP_filter]
  apply congrArg (fun n : Nat => decide (n%2 = 1))
  apply List.countP_congr
  intro e _
  simp only [Function.comp_apply]
  rw [scale.power] at multiple
  rw [scale.power,readLifeBlock_quotients scale.bits mask multiple,Bool.and_comm]

private def plainScale (depth : Nat) : LifeResidueScale depth := .atBits 0 (Nat.zero_le _)

private def readDelta (root : Residues α) : {q : Nat} → SharedResidueClock depth q → Int → Bool
  | _,.ordinary .initial,j => root.before 0 0 (j+1)
  | _,.ordinary (.scan mask),j => ResidueCoordinates.fold root.current (fun e => readLifeBlock mask (j-e))
  | _,.ordinary (.indexed _ plan _),j => readPlan root (plainScale depth) plan j
  | _,.strided _ scale _ plan _,j => readPlan root scale plan j

private theorem readDelta_exact {root : Residues α} (meaning : root.Meaning depth edits)
    (clock : SharedResidueClock depth q) (j : Int) :
    readDelta root clock j = oddCount edits (fun e => readLifeTransition q (j-e)) := by
  cases clock with
  | ordinary clock =>
    cases clock with
    | initial =>
      rw [readDelta,meaning.prefix_exact]
      apply congrArg (oddCount edits)
      funext e
      change decide (e < j+1) = decide (0 ≤ j-e)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    | scan mask =>
      rw [readDelta]
      exact meaning.fold (fun e => readLifeBlock mask (j-e))
    | indexed mask plan compiled =>
      rw [readDelta,compiled]
      have exactRead := readPlan_exact meaning (plainScale depth) mask (Nat.mod_one _) j
      simpa only [show (plainScale depth).modulus = 1 by rfl,Nat.div_one,readLifeTransition] using exactRead
  | strided mask scale multiple plan compiled =>
    rw [readDelta,compiled]
    exact readPlan_exact meaning scale mask multiple j

/-- The immutable packed seed and clock are shared with every branch.
The residual index contains only parity changes to endpoint occurrences. -/
structure BandEditProgram (α : Type) [ResidueCoordinates α] (depth : Nat) where
  base : SharedResidueLifeBandProgram depth
  delta : Residues α
  valid : ∃ edits, delta.Meaning depth edits

def BandEditProgram.prepare (α : Type) [ResidueCoordinates α] (depth : Nat) (program : LifeBandProgram) : BandEditProgram α depth :=
  ⟨SharedResidueLifeBandProgram.prepare depth program,.empty,⟨[],Residues.empty_meaning α depth⟩⟩

def BandEditProgram.advance (program : BandEditProgram α depth) (time : Nat) :
    BandEditProgram α depth :=
  ⟨program.base.advance time,program.delta,program.valid⟩

/-- Add one endpoint occurrence modulo two. A second edit at the same
address cancels the first. Work counts visited coordinate and residue nodes. -/
def BandEditProgram.toggle (program : BandEditProgram α depth) (edge : Int)
    (fits : ResidueCoordinates.fits (α := α) edge) : BandEditProgram α depth × Nat :=
  let update := program.delta.toggle depth edge
  (⟨program.base,update.1,by
    obtain ⟨edits,meaning⟩ := program.valid
    exact ⟨edge::edits,meaning.toggle edge fits⟩⟩,update.2)

theorem BandEditProgram.toggle_base (program : BandEditProgram α depth) (edge : Int)
    (fits : ResidueCoordinates.fits (α := α) edge) : (program.toggle edge fits).1.base = program.base := rfl

def BandEditProgram.readBlock (program : BandEditProgram α depth) (j : Int) : Bool :=
  Bool.xor (program.base.readBlock j).1 (readDelta program.delta program.base.clock j)

theorem BandEditProgram.read_toggle (program : BandEditProgram α depth) (edge j : Int)
    (fits : ResidueCoordinates.fits (α := α) edge) : (program.toggle edge fits).1.readBlock j =
      Bool.xor (program.readBlock j) (readLifeTransition (program.base.age/2) (j-edge)) := by
  obtain ⟨edits,meaning⟩ := program.valid
  unfold readBlock toggle
  dsimp only
  rw [readDelta_exact (meaning.toggle edge fits),readDelta_exact meaning,oddCount_cons,Bool.xor_assoc]

theorem BandEditProgram.read_cancel (program : BandEditProgram α depth) (edge j : Int)
    (fits : ResidueCoordinates.fits (α := α) edge) : ((program.toggle edge fits).1.toggle edge fits).1.readBlock j = program.readBlock j := by
  rw [read_toggle,read_toggle,toggle_base,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

def BandEditProgram.decode (program : BandEditProgram α depth) : Config :=
  uniformBlockPlane program.base.age (program.base.age%2 == 1) program.readBlock

def BandEditProgram.rebuild (program : BandEditProgram α depth) (edits : List Int) : LifeBandProgram :=
  ⟨program.base.seed.merge ⟨false,edits⟩,program.base.age⟩

theorem BandEditProgram.decode_rebuild (program : BandEditProgram α depth)
    (edits : List Int) (meaning : program.delta.Meaning depth edits) : program.decode = (program.rebuild edits).decode := by
  have reads : program.readBlock = (program.base.seed.merge ⟨false,edits⟩).read (program.base.age/2) := by
    funext j
    rw [readBlock,SharedResidueLifeBandProgram.readBlock,SharedResidueClock.query_exact,
      readDelta_exact meaning,LifeBandSeed.read_merge,uniformBlockMerge_life]
    rw [LifeBandSeed.read_count (LifeBandSeed.mk false edits)]
    by_cases zero : program.base.age/2 = 0 <;> simp [zero,oddCount]
  simp only [decode,rebuild,LifeBandProgram.decode,reads]

theorem BandEditProgram.decode_prepared_rebuild (program : BandEditProgram α depth)
    (edits : List Int) (meaning : program.delta.Meaning depth edits) :
    program.decode = (SharedResidueLifeBandProgram.prepare depth (program.rebuild edits)).decode := by
  rw [SharedResidueLifeBandProgram.prepare_exact,decode_rebuild program edits meaning]

theorem BandEditProgram.prepare_exact (α : Type) [ResidueCoordinates α] (depth : Nat) (program : LifeBandProgram) :
    (prepare α depth program).decode = program.decode := by
  rw [decode_rebuild _ [] (Residues.empty_meaning α depth)]
  cases program with
  | mk seed age =>
    cases seed with
    | mk bit edges => simp [prepare,rebuild,SharedResidueLifeBandProgram.prepare,LifeBandSeed.merge]

theorem BandEditProgram.advance_exact (program : BandEditProgram α depth) (time : Nat) :
    (program.advance time).decode = evolve life time program.decode := by
  obtain ⟨edits,meaning⟩ := program.valid
  rw [decode_rebuild (program.advance time) edits meaning,decode_rebuild program edits meaning]
  exact LifeBandProgram.advance_exact (program.rebuild edits) time

abbrev EditedLifeBandProgram (depth width : Nat) := BandEditProgram (Signed width) depth

namespace EditedLifeBandProgram

def prepare (depth width : Nat) (program : LifeBandProgram) : EditedLifeBandProgram depth width :=
  BandEditProgram.prepare (Signed width) depth program

theorem prepare_exact (depth width : Nat) (program : LifeBandProgram) :
    (prepare depth width program).decode = program.decode :=
  BandEditProgram.prepare_exact (Signed width) depth program

end EditedLifeBandProgram

def EditedLifeBandProgram.tryToggle (program : EditedLifeBandProgram depth width) (edge : Int) :
    Option (EditedLifeBandProgram depth width × Nat) :=
  if fits : Fits width edge then some (program.toggle edge fits) else none

theorem EditedLifeBandProgram.tryToggle_available (program : EditedLifeBandProgram depth width) (edge : Int) :
    (program.tryToggle edge).isSome = true ↔ Fits width edge := by
  by_cases fits : Fits width edge <;> simp [tryToggle,fits]

theorem EditedLifeBandProgram.toggle_work (program : EditedLifeBandProgram depth width) (edge : Int)
    (fits : Fits width edge) : (program.toggle edge fits).2 = (depth+1)*(width+2) := by
  change (program.delta.toggle depth edge).2 = _
  rw [Residues.toggle_work]
  have charge : (fun root : Signed width => fun e => (ResidueCoordinates.toggle root e).2) =
      fun _ _ => width+1 := by
    funext root e
    exact root.toggle_work e
  rw [charge,Residues.pathWork_constant]

abbrev ElasticLifeBandProgram (depth : Nat) := BandEditProgram ElasticSigned depth

def ElasticLifeBandProgram.prepare (depth : Nat) (program : LifeBandProgram) : ElasticLifeBandProgram depth :=
  BandEditProgram.prepare ElasticSigned depth program

theorem ElasticLifeBandProgram.prepare_exact (depth : Nat) (program : LifeBandProgram) :
    (prepare depth program).decode = program.decode :=
  BandEditProgram.prepare_exact ElasticSigned depth program

/-- Toggle any signed endpoint. Only the coordinate roots on the selected
residue path have the opportunity to grow. -/
def ElasticLifeBandProgram.toggle (program : ElasticLifeBandProgram depth) (edge : Int) :
    ElasticLifeBandProgram depth × Nat :=
  BandEditProgram.toggle program edge True.intro

theorem ElasticLifeBandProgram.read_toggle (program : ElasticLifeBandProgram depth) (edge j : Int) :
    (program.toggle edge).1.readBlock j =
      Bool.xor (program.readBlock j) (readLifeTransition (program.base.age/2) (j-edge)) :=
  BandEditProgram.read_toggle program edge j True.intro

theorem ElasticLifeBandProgram.read_cancel (program : ElasticLifeBandProgram depth) (edge j : Int) :
    ((program.toggle edge).1.toggle edge).1.readBlock j = program.readBlock j :=
  BandEditProgram.read_cancel program edge j True.intro

theorem ElasticLifeBandProgram.advance_toggle (program : ElasticLifeBandProgram depth) (edge : Int) (time : Nat) :
    (toggle (program.advance time) edge).1 = (program.toggle edge).1.advance time := rfl

/-- Two edits can be reordered at a fixed age, even when their allocation
paths differ. The reader sees the same two endpoint contributions. -/
theorem ElasticLifeBandProgram.decode_commute (program : ElasticLifeBandProgram depth) (a b : Int) :
    ((program.toggle a).1.toggle b).1.decode = ((program.toggle b).1.toggle a).1.decode := by
  apply congrArg (uniformBlockPlane program.base.age (program.base.age%2 == 1))
  funext j
  rw [read_toggle (program.toggle a).1,read_toggle (program.toggle b).1,
    read_toggle program,read_toggle program]
  simp only [toggle,BandEditProgram.toggle_base,Bool.xor_assoc]
  rw [Bool.xor_comm (readLifeTransition (program.base.age/2) (j-a))]

theorem ElasticLifeBandProgram.toggle_work (program : ElasticLifeBandProgram depth) (edge : Int) :
    (program.toggle edge).2 =
      program.delta.pathWork (fun root e => (ElasticSigned.toggle root e).2) depth edge :=
  program.delta.toggle_work depth edge

theorem ElasticLifeBandProgram.toggle_work_height (program : ElasticLifeBandProgram depth) (edge : Int) :
    (program.toggle edge).2 ≤ program.delta.pathWork
      (fun root e => max 1 (root.side e).tree.height) depth edge := by
  rw [toggle_work]
  exact Residues.pathWork_mono _ _ _ ElasticSigned.toggle_work_height _ _

theorem ElasticLifeBandProgram.toggle_work_le (program : ElasticLifeBandProgram depth) (edge : Int) :
    (program.toggle edge).2 ≤ program.delta.pathWork (fun root e =>
      let old := (root.side e).width
      let needed := PersistentEndpointParity.addressWidth (PersistentEndpointParity.signedAddress e)
      max old needed+1+(needed-old)) depth edge := by
  rw [toggle_work]
  exact Residues.pathWork_mono _ _ _ ElasticSigned.toggle_work_le _ _

end CVLab.PeriodicColumns

import CVLab.PeriodTwoSignalSchedule
import CVLab.PackedWindowWitness

namespace CVLab.PeriodicColumns.ReceiverPreimage

abbrev Block (k : Nat) := Fin (2^(2*(k+1)))

private def stride (k : Nat) : Int := (k : Int)+1

private theorem stride_pos (k : Nat) : 0 < stride k := by unfold stride; omega

/-- An observation in the central block of a three-block window.
Every supported age is at most the block height. -/
structure Reading (k : Nat) where
  row : Fin (k+1)
  lane : Fin 2
  age : Fin (k+2)
  value : Bool

private def blockRows (k : Nat) (blocks : Int → Block k) : Signal 1 :=
  fun y lane => (blocks (y/stride k)).val.testBit (2*(y%stride k).toNat+lane.val)

private def packBlock (k : Nat) (rows : Signal 1) (j : Int) : Block k :=
  ⟨packBits (fun bit => rows (j*stride k+(bit/2 : Nat)) ⟨bit%2,by omega⟩) 0 (2*(k+1)),
    packBits_bound _ _⟩

private theorem blockRows_roundtrip (k : Nat) (rows : Signal 1) :
    blockRows k (packBlock k rows) = rows := by
  funext y lane
  have positive := stride_pos k
  have height : stride k = ((k+1 : Nat) : Int) := by simp [stride]
  have small := Int.emod_lt_of_pos y positive
  have nonneg := Int.emod_nonneg y (Int.ne_of_gt positive)
  have address := Int.emod_add_ediv' y (stride k)
  rw [Int.add_comm] at address
  have index := lane.isLt
  have fits : 0 ≤ 2*(y%stride k).toNat+lane.val ∧ 2*(y%stride k).toNat+lane.val < 0+2*(k+1) := by omega
  simp only [blockRows,packBlock,testBit_packBits,if_pos fits]
  have offset : (2*(y%stride k).toNat+lane.val)/2 = (y%stride k).toNat := by omega
  have column : (⟨(2*(y%stride k).toNat+lane.val)%2,by omega⟩ : Fin 2) = lane := by
    apply Fin.ext
    change (2*(y%stride k).toNat+lane.val)%2 = lane.val
    omega
  rw [offset,Int.toNat_of_nonneg nonneg,address,column]

private def triple {k : Nat} (below here above : Block k) (j : Int) : Block k :=
  if j < 0 then below else if j = 0 then here else above

private def localRead (k : Nat) (below here above : Block k) (q : Reading k) : Bool :=
  let rows := blockRows k (triple below here above)
  let patch := crop ((q.row.val : Int)-(q.age.val : Int)) (expandedHeight 1 q.age.val) rows
  (runBand (encoding true) 1 q.age.val patch)[0][q.lane]

private theorem localRead_planar (k : Nat) (below here above : Block k) (q : Reading k) :
    localRead k below here above q =
      evolve highLife q.age.val (place (blockRows k (triple below here above))) (q.lane.val,q.row.val) := by
  change localRead k below here above q = evolve (planarRule true) _ _ _
  rw [localRead,runBand_exact,← replay_exact (encoding true)]
  simp only [crop,Fin.getElem_fin,Vector.getElem_ofFn,Int.ofNat_zero,Int.add_zero]
  change replay (encoding true) q.age.val (blockRows k (triple below here above)) q.row.val q.lane =
    replay (encoding true) q.age.val (blockRows k (triple below here above)) q.row.val (residue 1 q.lane.val)
  rw [residue_repr]

def Reading.site {k : Nat} (q : Reading k) (center : Int) : Point :=
  (q.lane.val,center*stride k+q.row.val)

def Reading.Holds {k : Nat} (q : Reading k) (center : Int) (config : Config) : Prop :=
  evolve highLife q.age.val config (q.site center) = q.value

private theorem localRead_exact (k : Nat) (blocks : Int → Block k) (center : Int) (q : Reading k) :
    localRead k (blocks (center-1)) (blocks center) (blocks (center+1)) q =
      evolve highLife q.age.val (place (blockRows k blocks)) (q.site center) := by
  let delta : Point := (0,center*stride k)
  let localBlocks := triple (blocks (center-1)) (blocks center) (blocks (center+1))
  have positive := stride_pos k
  have height : stride k = ((k+1 : Nat) : Int) := by simp [stride]
  have agrees : agreeWithin q.age.val (q.site center)
      (shift delta (place (blockRows k localBlocks))) (place (blockRows k blocks)) := by
    intro ⟨x,y⟩ ⟨_,_,lo,hi⟩
    change center*stride k+((q.row.val : Nat) : Int)-(q.age.val : Int) ≤ y at lo
    change y ≤ center*stride k+((q.row.val : Nat) : Int)+(q.age.val : Int) at hi
    let relative := y-center*stride k
    have age := q.age.isLt
    have row := q.row.isLt
    have near₁ : -stride k ≤ relative := by dsimp [relative]; omega
    have near₂ : relative < 2*stride k := by dsimp [relative]; omega
    have lower : -1 ≤ relative/stride k := Int.le_ediv_of_mul_le positive (by rwa [Int.neg_one_mul])
    have upper : relative/stride k < 2 := Int.ediv_lt_of_lt_mul positive near₂
    have atY : y = relative+center*stride k := by dsimp [relative]; omega
    have address : y/stride k = relative/stride k+center := by
      calc
        y/stride k = (relative+center*stride k)/stride k := congrArg (·/stride k) atY
        _ = _ := Int.add_mul_ediv_right _ _ (Int.ne_of_gt positive)
    have inner : y%stride k = relative%stride k := by
      calc
        y%stride k = (relative+center*stride k)%stride k := congrArg (·%stride k) atY
        _ = _ := Int.add_mul_emod_self
    have pick : localBlocks (relative/stride k) = blocks (y/stride k) := by
      rcases (show relative/stride k = -1 ∨ relative/stride k = 0 ∨ relative/stride k = 1 by omega) with
        left|middle|right
      · rw [address,left,show -1+center = center-1 by omega]
        rfl
      · rw [address,middle,Int.zero_add]
        rfl
      · rw [address,right,Int.add_comm 1 center]
        rfl
    change (localBlocks (relative/stride k)).val.testBit (2*(relative%stride k).toNat+(residue 1 (x-0)).val) =
      (blocks (y/stride k)).val.testBit (2*(y%stride k).toNat+(residue 1 x).val)
    rw [Int.sub_zero,pick,inner]
  have probe : sub (q.site center) delta = ((q.lane.val : Int),(q.row.val : Int)) := by
    simp [Reading.site,sub,delta] <;> omega
  rw [← evolve_local highLife q.age.val agrees,evolve_shift]
  unfold shift
  rw [probe]
  exact localRead_planar _ _ _ _ _

def edge (k : Nat) : TypedColumnWindowConstraint (2^(2*(k+1))) (List (Reading k)) :=
  fun below here above requests => requests.all (fun q => localRead k below here above q == q.value)

private theorem edge_exact (k : Nat) (blocks : Int → Block k) (center : Int) (requests : List (Reading k)) :
    edge k (blocks (center-1)) (blocks center) (blocks (center+1)) requests = true ↔
      ∀ q ∈ requests, q.Holds center (place (blockRows k blocks)) := by
  simp only [edge,List.all_eq_true,beq_iff_eq,localRead_exact,Reading.Holds]

def Fits (base : Int) (word : List (List (Reading k))) (seed : Config) : Prop :=
  ∀ (i : Fin word.length) (q : Reading k), q ∈ word[i.val] → q.Holds (base+i.val) seed

structure Program (k : Nat) where
  base : Int
  blocks : Array (Block k)

def Program.blockAt (program : Program k) (j : Int) : Block k :=
  let index := j-program.base+1
  if 0 ≤ index then program.blocks[index.toNat]?.getD 0 else 0

def Program.decode (program : Program k) : Config := place (blockRows k program.blockAt)

theorem Program.periodic (program : Program k) : Periodic 1 program.decode :=
  place_periodic _

private def solve (k : Nat) (base : Int) (word : List (List (Reading k))) : Option (Program k) := do
  let (start,tail) ← windowPackedSolve (edge k) (windowPoolFull (2^(2*(k+1)))) word
  pure ⟨base,(start.1::start.2::tail).toArray⟩

private theorem program_from_path (k : Nat) (base : Int) {word : List (List (Reading k))}
    {start finish : WindowPair (2^(2*(k+1)))} {tail : List (Block k)}
    (path : WindowPath (edge k) start word tail finish) :
    Fits base word (Program.decode ⟨base,(start.1::start.2::tail).toArray⟩) := by
  intro i
  let program : Program k := ⟨base,(start.1::start.2::tail).toArray⟩
  have pick (j : Nat) : program.blockAt (base+(j : Int)-1) = (start.1::start.2::tail)[j]?.getD 0 := by
    have index : base+(j : Int)-1-base+1 = j := by omega
    simp [Program.blockAt,program,index,List.getElem?_toArray]
  have checked := path.edge_at 0 [] i.isLt
  dsimp only at checked
  rw [List.getElem?_eq_getElem i.isLt,Option.getD_some] at checked
  have ready : edge k (program.blockAt (base+i.val-1)) (program.blockAt (base+i.val))
      (program.blockAt (base+i.val+1)) word[i.val] = true := by
    rw [pick i.val,show base+(i.val : Int) = base+((i.val+1 : Nat) : Int)-1 by omega,pick,
      show base+((i.val+1 : Nat) : Int)-1+1 = base+((i.val+2 : Nat) : Int)-1 by omega,pick]
    exact checked
  exact (edge_exact _ _ _ _).mp ready

private theorem solve_certificate (k : Nat) (base : Int) (word : List (List (Reading k))) :
    match solve k base word with
    | none => windowRun (edge k) (windowPairs (2^(2*(k+1)))) word = []
    | some program => program.base = base ∧ program.blocks.size = word.length+2 ∧ Fits base word program.decode := by
  have correct := windowPackedSolve_correct (edge k) (windowPoolFull (2^(2*(k+1)))) word
  cases found : windowPackedSolve (edge k) (windowPoolFull (2^(2*(k+1)))) word with
  | none =>
    rw [found] at correct
    rw [solve,found]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro finish present
    exact correct finish ((windowPackedRun_full _ _ _).mp present)
  | some result =>
    obtain ⟨start,tail⟩ := result
    rw [found] at correct
    obtain ⟨_,finish,path⟩ := correct
    rw [solve,found]
    exact ⟨rfl,by simp [path.amounts_length],program_from_path k base path⟩

private theorem complete_pool (k : Nat) (base : Int) (word : List (List (Reading k)))
    (seed : Config) (periodic : Periodic 1 seed) (fits : Fits base word seed) :
    ∃ finish, finish ∈ windowRun (edge k) (windowPairs (2^(2*(k+1)))) word := by
  let blocks := packBlock k (sample (p := 1) seed)
  have reads : place (blockRows k blocks) = seed := by
    change place (blockRows k (packBlock k (sample (p := 1) seed))) = _
    rw [blockRows_roundtrip,place_sample seed periodic]
  have law (j : Fin word.length) :
      edge k (blocks (base+j.val-1)) (blocks (base+j.val)) (blocks (base+j.val+1)) word[j.val] = true := by
    rw [edge_exact,reads]
    exact fits j
  obtain ⟨tail,finish,path⟩ := windowPath_of_columns (edge k) blocks base word law
  exact ⟨finish,path.end_mem _ (windowPairs_complete _)⟩

/-- Reject an inconsistent set of readings before exposing a closed
program. Every admitted program stores one common initial witness. -/
def compile (k : Nat) (base : Int) (word : List (List (Reading k))) : Option (Program k) :=
  solve k base word

theorem compile_sound (k : Nat) (base : Int) (word : List (List (Reading k))) (program : Program k)
    (found : compile k base word = some program) : Fits base word program.decode := by
  have result := solve_certificate k base word
  rw [← show compile k base word = solve k base word from rfl,found] at result
  exact result.2.2

theorem compile_storage (k : Nat) (base : Int) (word : List (List (Reading k))) (program : Program k)
    (found : compile k base word = some program) : program.base = base ∧ program.blocks.size = word.length+2 := by
  have result := solve_certificate k base word
  rw [← show compile k base word = solve k base word from rfl,found] at result
  exact ⟨result.1,result.2.1⟩

theorem compile_exact (k : Nat) (base : Int) (word : List (List (Reading k))) :
    (compile k base word).isSome = true ↔ ∃ seed, Periodic 1 seed ∧ Fits base word seed := by
  cases found : compile k base word with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
    rintro ⟨seed,periodic,fits⟩
    obtain ⟨finish,present⟩ := complete_pool k base word seed periodic fits
    have result := solve_certificate k base word
    rw [← show compile k base word = solve k base word from rfl,found] at result
    change windowRun (edge k) (windowPairs (2^(2*(k+1)))) word = [] at result
    rw [result] at present
    exact List.not_mem_nil present
  | some program =>
    exact ⟨fun _ => ⟨program.decode,program.periodic,compile_sound _ _ _ _ found⟩,fun _ => rfl⟩

/-- Lower a signal receiver to a desired physical cell, retaining the
position and time while dropping every departure-template condition. -/
def Reading.ofSignal (k : Nat) (packet : HighLifeStripeOscillator.RightSignal)
    (timeBound : packet.time ≤ k+1) : Int × Reading k :=
  let site := packet.site
  let y := site.2%stride k
  let row : Fin (k+1) := ⟨y.toNat,by
    have hi : site.2%stride k < ((k+1 : Nat) : Int) := Int.emod_lt_of_pos site.2 (stride_pos k)
    have lo := Int.emod_nonneg site.2 (Int.ne_of_gt (stride_pos k))
    exact (Int.toNat_lt lo).mpr hi⟩
  (site.2/stride k,⟨row,residue 1 site.1,⟨packet.time,by omega⟩,
    Bool.xor packet.payload (packet.time%4 == 1 || packet.time%4 == 2)⟩)

theorem Reading.ofSignal_exact (k : Nat) (packet : HighLifeStripeOscillator.RightSignal)
    (timeBound : packet.time ≤ k+1) (seed : Config) :
    (ofSignal k packet timeBound).2.Holds (ofSignal k packet timeBound).1 seed ↔
      packet.observe (evolve highLife packet.time seed) = packet.payload := by
  have same : (ofSignal k packet timeBound).2.site (ofSignal k packet timeBound).1 = packet.site := by
    change (((residue 1 packet.site.1).val : Int),
      packet.site.2/stride k*stride k+((packet.site.2%stride k).toNat : Int)) = packet.site
    apply Prod.ext
    · unfold HighLifeStripeOscillator.RightSignal.site
      dsimp only
      rw [residue_repr]
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt (stride_pos k))),Int.add_comm,Int.emod_add_ediv']
  unfold Holds HighLifeStripeOscillator.RightSignal.observe
  rw [same]
  change evolve highLife packet.time seed packet.site =
      Bool.xor packet.payload (packet.time%4 == 1 || packet.time%4 == 2) ↔
    Bool.xor (evolve highLife packet.time seed packet.site) (packet.time%4 == 1 || packet.time%4 == 2) = packet.payload
  generalize evolve highLife packet.time seed packet.site = actual
  generalize packet.payload = want
  generalize (packet.time%4 == 1 || packet.time%4 == 2) = polarity
  revert actual want polarity
  decide +kernel

/-- A finite tree of witnessed strips, with one bound comparison at
each internal node. Blocks between strips never need storage. -/
inductive SparseProgram (k : Nat) where
  | strip (program : Program k)
  | join (cut : Int) (left right : SparseProgram k)

def SparseProgram.blockAt : SparseProgram k → Int → Block k
  | .strip program,j => program.blockAt j
  | .join cut left right,j => if j < cut then left.blockAt j else right.blockAt j

def SparseProgram.decode (program : SparseProgram k) : Config := place (blockRows k program.blockAt)

/-- The division into strips is provided by the caller. Each leaf gives
its consecutive center blocks, with an implicit one-block margin. -/
inductive Layout (k : Nat) where
  | strip (base : Int) (word : List (List (Reading k)))
  | join (cut : Int) (left right : Layout k)

def Layout.first : Layout k → Int
  | .strip base _ => base-1
  | .join _ left right => min left.first right.first

def Layout.last : Layout k → Int
  | .strip base word => base+word.length
  | .join _ left right => max left.last right.last

def Layout.Separated : Layout k → Prop
  | .strip _ _ => True
  | .join cut left right => left.last < cut ∧ cut ≤ right.first ∧ left.Separated ∧ right.Separated

def Layout.Holds : Layout k → Config → Prop
  | .strip base word,seed => Fits base word seed
  | .join _ left right,seed => left.Holds seed ∧ right.Holds seed

private theorem Layout.blocks_agree (layout : Layout k) (a b : Int → Block k)
    (agrees : ∀ j, layout.first ≤ j → j ≤ layout.last → a j = b j) :
    layout.Holds (place (blockRows k a)) ↔ layout.Holds (place (blockRows k b)) := by
  induction layout with
  | strip base word =>
    change Fits base word (place (blockRows k a)) ↔ Fits base word (place (blockRows k b))
    have same (i : Fin word.length) :
        (∀ q ∈ word[i.val], Reading.Holds q (base+i.val) (place (blockRows k a))) ↔
          ∀ q ∈ word[i.val], Reading.Holds q (base+i.val) (place (blockRows k b)) := by
      have fits := i.isLt
      simp only [Layout.first,Layout.last] at agrees
      rw [← edge_exact,← edge_exact,agrees (base+i.val-1) (by omega) (by omega),
        agrees (base+i.val) (by omega) (by omega),agrees (base+i.val+1) (by omega) (by omega)]
    exact ⟨fun yes i => (same i).mp (yes i),fun yes i => (same i).mpr (yes i)⟩
  | join cut left right ihL ihR =>
    have worksL (j) (lo : left.first ≤ j) (hi : j ≤ left.last) := agrees j
      (Int.le_trans (Int.min_le_left _ _) lo) (Int.le_trans hi (Int.le_max_left _ _))
    have worksR (j) (lo : right.first ≤ j) (hi : j ≤ right.last) := agrees j
      (Int.le_trans (Int.min_le_right _ _) lo) (Int.le_trans hi (Int.le_max_right _ _))
    exact and_congr (ihL worksL) (ihR worksR)

def Layout.compile : Layout k → Option (SparseProgram k)
  | .strip base word => (ReceiverPreimage.compile k base word).map .strip
  | .join cut left right =>
    if left.last < cut ∧ cut ≤ right.first then do
      let a ← left.compile
      let b ← right.compile
      pure (.join cut a b)
    else none

theorem Layout.compile_sound (layout : Layout k) (program : SparseProgram k)
    (found : layout.compile = some program) : layout.Separated ∧ layout.Holds program.decode := by
  induction layout generalizing program with
  | strip base word =>
    cases child : ReceiverPreimage.compile k base word with
    | none => simp [Layout.compile,child] at found
    | some result =>
      have equal : SparseProgram.strip result = program := by simpa [Layout.compile,child] using found
      subst program
      exact ⟨True.intro,ReceiverPreimage.compile_sound _ _ _ _ child⟩
  | join cut left right ihL ihR =>
    by_cases space : left.last < cut ∧ cut ≤ right.first
    · cases leftFound : left.compile with
      | none => simp [Layout.compile,space,leftFound] at found
      | some a =>
        cases rightFound : right.compile with
        | none => simp [Layout.compile,space,leftFound,rightFound] at found
        | some b =>
          have equal : SparseProgram.join cut a b = program := by
            simpa [Layout.compile,space,leftFound,rightFound,bind,pure] using found
          subst program
          obtain ⟨sepL,fitL⟩ := ihL _ leftFound
          obtain ⟨sepR,fitR⟩ := ihR _ rightFound
          let together := SparseProgram.join cut a b
          have keepsL (j : Int) (_ : left.first ≤ j) (hi : j ≤ left.last) :
              a.blockAt j = together.blockAt j := by
            simp [together,SparseProgram.blockAt,Int.lt_of_le_of_lt hi space.1]
          have keepsR (j : Int) (lo : right.first ≤ j) (_ : j ≤ right.last) :
              b.blockAt j = together.blockAt j := by
            simp [together,SparseProgram.blockAt,Int.not_lt.mpr (Int.le_trans space.2 lo)]
          exact ⟨⟨space.1,space.2,sepL,sepR⟩,
            (left.blocks_agree _ _ keepsL).mp fitL,(right.blocks_agree _ _ keepsR).mp fitR⟩
    · simp [Layout.compile,space] at found

theorem Layout.compile_exact (layout : Layout k) :
    layout.compile.isSome = true ↔ layout.Separated ∧ ∃ seed, Periodic 1 seed ∧ layout.Holds seed := by
  constructor
  · intro admitted
    cases found : layout.compile with
    | none => simp [found] at admitted
    | some program =>
      obtain ⟨space,fit⟩ := layout.compile_sound _ found
      exact ⟨space,program.decode,place_periodic _,fit⟩
  · rintro ⟨space,seed,periodic,fit⟩
    induction layout with
    | strip base word =>
      simpa [Layout.compile] using (ReceiverPreimage.compile_exact k base word).mpr ⟨seed,periodic,fit⟩
    | join cut left right ihL ihR =>
      obtain ⟨gapL,gapR,spaceL,spaceR⟩ := space
      have canL := ihL spaceL fit.1
      have canR := ihR spaceR fit.2
      cases leftFound : left.compile <;> cases rightFound : right.compile <;>
        simp_all [Layout.compile,bind,pure]

end CVLab.PeriodicColumns.ReceiverPreimage

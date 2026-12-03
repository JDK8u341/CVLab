import CVLab.ReflectedRowDegree
import CVLab.TravelingReturnClock
import CVLab.DelayedBlockExpressions
import CVLab.PeriodicWordCompare

namespace CVLab.HighLifeRowBlocks

open UniformRows (Signal replay)

/-- Both letters contain one live row within a four-row block. -/
def letter (b : Bool) (y : Int) : Bool := decide (y = if b then 1 else 3)

def row (word : Int → Bool) (y : Int) : Bool := letter (word (y/4)) (y%4)

private theorem row_at (word : Int → Bool) (i y : Int) (lo : 0 ≤ y) (hi : y < 4) :
    row word (4*i+y) = letter (word i) y := by
  unfold row
  rw [Int.add_comm (4*i) y,Int.add_mul_ediv_left _ _ (by decide),Int.ediv_eq_zero_of_lt lo hi,Int.zero_add,
    Int.add_mul_emod_self_left,Int.emod_eq_of_lt lo hi]

private def patch (left mid right : Bool) : Signal := fun y =>
  if y < 0 then letter left (y+4)
  else if y < 4 then letter mid y else letter right (y-4)

private theorem patch_exact (word : Int → Bool) (i y : Int) (lo : -4 ≤ y) (hi : y < 8) :
    patch (word (i-1)) (word i) (word (i+1)) y = row word (4*i+y) := by
  unfold patch
  split
  · rw [show 4*i+y = 4*(i-1)+(y+4) by omega,row_at word (i-1) (y+4) (by omega) (by omega)]
  · split
    · rw [row_at word i y (by omega) (by omega)]
    · rw [show 4*i+y = 4*(i+1)+(y-4) by omega,row_at word (i+1) (y-4) (by omega) (by omega)]

private theorem replay_offset (t : Nat) (s : Signal) (d x : Int) :
    replay true t (fun y => s (d+y)) x = replay true t s (d+x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    simp only [replay,UniformRows.tick,ih,
      show d+(x-1) = d+x-1 by omega,show d+(x+1) = d+x+1 by omega]

private theorem block_exact (word : Int → Bool) (i : Int) (y : Fin 4) (t : Nat) (bound : t ≤ 4) :
    replay true t (patch (word (i-1)) (word i) (word (i+1))) y.val =
      replay true t (row word) (4*i+y.val) := by
  rw [← replay_offset]
  apply UniformRows.replay_local
  intro x lower upper
  apply patch_exact
  · have := y.isLt
    omega
  · have := y.isLt
    omega

private theorem local_return : ∀ (a b c : Bool) (y : Fin 4),
    replay true 4 (patch a b c) y.val = letter b y.val := by decide +kernel

/-- Every bilateral block sequence returns after four generations. -/
theorem return_four (word : Int → Bool) : evolve highLife 4 (UniformRows.place (row word)) = UniformRows.place (row word) := by
  rw [show evolve highLife 4 (UniformRows.place (row word)) =
    UniformRows.place (replay true 4 (row word)) from UniformRows.replay_exact true (row word) 4]
  funext p
  let i := p.2/4
  have lo := Int.emod_nonneg p.2 (by decide : (4 : Int) ≠ 0)
  have hi := Int.emod_lt_of_pos p.2 (by decide : (0 : Int) < 4)
  let y : Fin 4 := ⟨(p.2%4).toNat,by omega⟩
  have addr : 4*i+(y.val : Int) = p.2 := by
    change 4*(p.2/4)+((p.2%4).toNat : Int) = p.2
    rw [Int.toNat_of_nonneg lo,Int.ediv_add_emod]
  change replay true 4 (row word) p.2 = row word p.2
  rw [← addr,← block_exact word i y 4 (by decide),local_return,
    row_at word i (y.val : Int) (by omega) (by have := y.isLt; omega)]

private def evenCode (mid : Bool) : Nat := if mid then 2 else 8

private def oddCode (left mid : Bool) : Nat :=
  if mid then 7 else if left then 12 else 13

/-- A mask for one physical four-row block. Phase two flips the source
    bit, so phase three uses the phase-one rule on the flipped letters. -/
def phaseCode (phase : Fin 4) (left mid : Bool) : Nat :=
  match phase.val with
  | 0 => evenCode mid
  | 1 => oddCode left mid
  | 2 => evenCode (!mid)
  | _ => oddCode (!left) (!mid)

private theorem phaseCode_exact : ∀ (t : Fin 4) (left mid right : Bool) (y : Fin 4),
    (phaseCode t left mid).testBit y.val = replay true t.val (patch left mid right) y.val :=
  by decide +kernel

def phase (t : Int) : Fin 4 :=
  ⟨TravelingReturnClock.phase 4 t,TravelingReturnClock.phase_lt 4 (by decide) t⟩

/-- A local read uses two letters, a four-bit mask, and a signed clock. -/
def read (word : Int → Bool) (t : Int) : Config := fun p =>
  let i := p.2/4
  (phaseCode (phase t) (word (i-1)) (word i)).testBit (p.2%4).toNat

theorem phase_read (word : Int → Bool) (t : Int) (x y : Int) :
    read word t (x,y) = evolve highLife (phase t).val (UniformRows.place (row word)) (x,y) := by
  have lo := Int.emod_nonneg y (by decide : (4 : Int) ≠ 0)
  have hi := Int.emod_lt_of_pos y (by decide : (0 : Int) < 4)
  let j : Fin 4 := ⟨(y%4).toNat,by omega⟩
  have toInt : (j.val : Int) = y%4 := Int.toNat_of_nonneg lo
  have bound : (phase t).val ≤ 4 := Nat.le_of_lt (phase t).isLt
  have sample := block_exact word (y/4) j (phase t).val bound
  rw [toInt,Int.ediv_add_emod] at sample
  change (phaseCode (phase t) (word (y/4-1)) (word (y/4))).testBit j.val = _
  rw [phaseCode_exact (phase t) (word (y/4-1)) (word (y/4)) (word (y/4+1)) j,toInt]
  exact sample.trans (congrFun (UniformRows.replay_exact true (row word) (phase t).val).symm (x,y))

theorem read_exact (word : Int → Bool) (t : Int) :
    read word t = TravelingReturnClock.run highLife 4 (0,0) t (UniformRows.place (row word)) := by
  funext p
  simpa [phase,TravelingReturnClock.run,TravelingReturnClock.displacement,shift,sub] using
    phase_read word t p.1 p.2

private theorem stationary_return (word : Int → Bool) :
    returns highLife 4 (0,0) (UniformRows.place (row word)) := by
  rw [returns,return_four]
  funext p
  simp [UniformRows.place,shift,sub]

theorem read_nat (word : Int → Bool) (t : Nat) :
    read word t = evolve highLife t (UniformRows.place (row word)) := by
  rw [read_exact,TravelingReturnClock.run_nat highLife (by decide) (stationary_return word)]

theorem read_advance (word : Int → Bool) (time : Int) (extra : Nat) :
    read word (time+extra) = evolve highLife extra (read word time) := by
  rw [read_exact,read_exact,TravelingReturnClock.run_add highLife (by decide) (stationary_return word)]
  rw [TravelingReturnClock.run_nat highLife (by decide)
    (TravelingReturnClock.run_returns highLife (by decide) (stationary_return word) time)]

theorem recover_zero (word : Int → Bool) (i : Int) :
    read word 0 (0,4*i+1) = word i := by
  have start := read_nat word 0
  rw [evolve] at start
  change read word 0 = _ at start
  rw [start,show UniformRows.place (row word) (0,4*i+1) = row word (4*i+1) from rfl,
    row_at word i 1 (by decide) (by decide)]
  cases word i <;> rfl

theorem recover (word : Int → Bool) (time i : Int) :
    Bool.xor (read word time (0,4*i+1)) (decide (2 ≤ (phase time).val)) = word i := by
  have index : (4*i+1)/4 = i := by
    rw [Int.add_comm (4*i) 1,Int.add_mul_ediv_left _ _ (by decide)]
    simp
  have cell : (4*i+1)%4 = 1 := by
    rw [Int.add_comm (4*i) 1,Int.add_mul_emod_self_left]
    rfl
  have marker : ∀ (t : Fin 4) (left mid : Bool),
      Bool.xor ((phaseCode t left mid).testBit 1) (decide (2 ≤ t.val)) = mid := by decide +kernel
  change Bool.xor
    ((phaseCode (phase time) (word ((4*i+1)/4-1)) (word ((4*i+1)/4))).testBit ((4*i+1)%4).toNat)
    (decide (2 ≤ (phase time).val)) = word i
  rw [index,cell]
  exact marker _ _ _

theorem read_two (word : Int → Bool) : read word 2 = UniformRows.place (row fun i => !word i) := by
  funext p
  have low := Int.emod_nonneg p.2 (by decide : (4 : Int) ≠ 0)
  have high := Int.emod_lt_of_pos p.2 (by decide : (0 : Int) < 4)
  let j : Fin 4 := ⟨(p.2%4).toNat,by omega⟩
  have bits : ∀ (b : Bool) (y : Fin 4), (evenCode b).testBit y.val = letter b y.val := by decide +kernel
  change (evenCode (!word (p.2/4))).testBit j.val = letter (!word (p.2/4)) (p.2%4)
  rw [bits,show (j.val : Int) = p.2%4 from Int.toNat_of_nonneg low]

theorem no_earlier_return (word : Int → Bool) (t : Nat) (positive : 0 < t) (short : t < 4) :
    evolve highLife t (UniformRows.place (row word)) ≠ UniformRows.place (row word) := by
  intro same
  have tCases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
  have row₂ : ∀ a b c : Bool, (oddCode a b).testBit 2 ≠ letter c 2 := by decide +kernel
  obtain rfl | rfl | rfl := tCases
  · have observed := congrFun ((read_nat word 1).trans same) (0,2)
    change (oddCode (word (-1)) (word 0)).testBit 2 = letter (word 0) 2 at observed
    exact row₂ _ _ _ observed
  · have observed := congrFun ((read_nat word 2).trans same) (0,1)
    change read word 2 (0,1) = _ at observed
    rw [read_two] at observed
    change letter (!word 0) 1 = letter (word 0) 1 at observed
    exact (by decide +kernel : ∀ b, letter (!b) 1 ≠ letter b 1) _ observed
  · have observed := congrFun ((read_nat word 3).trans same) (0,2)
    change (oddCode (!word (-1)) (!word 0)).testBit 2 = letter (word 0) 2 at observed
    exact row₂ _ _ _ observed

/-- At phase one, changing only the left neighbor changes the first
    physical row of the middle letter. -/
theorem left_neighbor_visible :
    read (fun _ => false) 1 (0,0) = true ∧
    read (fun i => decide (i = -1)) 1 (0,0) = false := by decide +kernel

theorem life_counterexample :
    evolve life 4 (UniformRows.place (row fun _ => false)) (0,3) = false := by
  exact (congrFun (UniformRows.replay_exact false (row fun _ => false) 4) (0,3)).trans (by decide +kernel)

/-- Closed expressions share a finite period array as the clock changes. -/
structure Program where
  period : Array Bool
  nonempty : 0 < period.size
  clock : Int

def Program.word (program : Program) : Int → Bool :=
  DelayedBlocks.IndexedArray.periodicAt program.period program.nonempty

def Program.decode (program : Program) : Config := read program.word program.clock

def Program.advance (program : Program) (extra : Int) : Program :=
  {program with clock := program.clock+extra}

theorem Program.advance_nat (program : Program) (extra : Nat) :
    (program.advance extra).decode = evolve highLife extra program.decode :=
  read_advance program.word program.clock extra

theorem Program.at_marker (program : Program) (i : Int) :
    Bool.xor (program.decode (0,4*i+1)) (decide (2 ≤ (phase program.clock).val)) = program.word i :=
  recover program.word program.clock i

def phaseOdd (t : Fin 4) : Bool := decide (t.val%2 = 1)

def phaseBit (t : Fin 4) (b : Bool) : Bool := Bool.xor b (decide (2 ≤ t.val))

private theorem code_normal : ∀ (t : Fin 4) (a b : Bool),
    phaseCode t a b =
      (if phaseOdd t then oddCode (phaseBit t a) (phaseBit t b) else evenCode (phaseBit t b)) :=
  by decide +kernel

private theorem odd_marker (word : Int → Bool) (time : Int) :
    read word time (0,2) = phaseOdd (phase time) := by
  have marker : ∀ (t : Fin 4) (a b : Bool), (phaseCode t a b).testBit 2 = phaseOdd t := by decide +kernel
  exact marker _ _ _

private theorem letter_marker (word : Int → Bool) (time i : Int) :
    read word time (0,4*i+1) = phaseBit (phase time) (word i) := by
  have mark := recover word time i
  have cancel (x b : Bool) : Bool.xor (Bool.xor x b) b = x := by cases x <;> cases b <;> rfl
  exact (cancel _ _).symm.trans (congrArg (fun b => phaseBit (phase time) b) mark)

theorem read_eq (a b : Int → Bool) (s t : Int) :
    read a s = read b t ↔
      phaseOdd (phase s) = phaseOdd (phase t) ∧
      ∀ i, phaseBit (phase s) (a i) = phaseBit (phase t) (b i) := by
  constructor
  · intro equal
    constructor
    · rw [← odd_marker a s,← odd_marker b t,equal]
    · intro i
      rw [← letter_marker a s i,← letter_marker b t i,equal]
  · rintro ⟨parity,letters⟩
    funext p
    simp only [read,code_normal,parity,letters]

@[nospecialize] def Program.compare (a b : Program) : Bool :=
  let s := phase a.clock
  let t := phase b.clock
  phaseOdd s == phaseOdd t &&
    (List.range (a.period.size+b.period.size)).all
      (fun (i : Nat) => phaseBit s (a.word i) == phaseBit t (b.word i))

theorem Program.compare_exact (a b : Program) : a.compare b = true ↔ a.decode = b.decode := by
  rw [Program.decode,Program.decode,read_eq]
  simp only [Program.compare,Bool.and_eq_true_iff,beq_iff_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨parity,checked⟩
    refine ⟨parity,?_⟩
    apply PeriodicWordCompare.periodic_agree_int _ _ _ _ a.nonempty b.nonempty _ _ checked
    · intro i
      simp [Program.word,DelayedBlocks.IndexedArray.periodicAt,Int.add_emod]
    · intro i
      simp [Program.word,DelayedBlocks.IndexedArray.periodicAt,Int.add_emod]
  · rintro ⟨parity,letters⟩
    exact ⟨parity,fun i _ => letters i⟩

end CVLab.HighLifeRowBlocks

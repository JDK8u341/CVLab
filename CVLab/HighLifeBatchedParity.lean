import CVLab.HighLifeCrossCoefficient
import CVLab.PackedRowParity

namespace CVLab.UniformRows.PackedParity

private theorem clear_first (row : Signal) (edge : Int) (time : Nat) :
    rightClear row edge (time+1) = (!row (edge-2) && rightClear (tick true row) (edge-1) time) := by
  induction time with
  | zero => simp [rightClear,replay]
  | succ t ih =>
    have loc : edge-((t+1+2 : Nat) : Int) = edge-1-((t+2 : Nat) : Int) := by omega
    rw [rightClear,ih,rightClear,replay_first,loc,Bool.and_assoc]

private def clearRead (mask : Nat) : (t : Nat) → Vector Nat (2*t+1) → Nat × Nat
  | 0, v => (mask,v[0])
  | t+1, v =>
    let prior := clearRead mask t (level v)
    ((mask ^^^ v[2*(t+1)]) &&& prior.1,prior.2)

private theorem clearRead_output (mask t : Nat) (v : Vector Nat (2*t+1)) :
    (clearRead mask t v).2 = packedRead t v := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih (level v)

private theorem clearRead_sound (mask seed : Nat) (time : Nat) (on : mask.testBit seed = true)
    (row : Int → Nat) :
    (clearRead mask time (crop time row)).1.testBit seed =
      rightClear (fun y => (row y).testBit seed) ((time : Int)+2) time := by
  induction time generalizing row with
  | zero => exact on
  | succ t ih =>
    rw [clearRead,level_crop,clear_first,Nat.testBit_and,Nat.testBit_xor,on,ih,
      show (fun y => (wideTick row y).testBit seed) = tick true (fun y => (row y).testBit seed) from
        funext (wideTick_bit row seed),Bool.true_xor]
    have right : (crop (t+1) row)[2*(t+1)] = row (((t+1 : Nat) : Int)+2-2) := by
      simp only [crop,Vector.getElem_ofFn,Fin.val_mk]
      rw [show ((2*(t+1) : Nat) : Int)-((t+1 : Nat) : Int) = ((t+1 : Nat) : Int)+2-2 by omega]
    rw [right,show ((t+1 : Nat) : Int)+2-1 = (t : Int)+2 by omega]

private def ones (dim : Nat) := 2^(2^dim)-1

private def batchBit (dim upper pos : Nat) : Nat :=
  if pos < dim then inputWord dim pos
  else if upper.testBit (pos-dim) then ones dim else 0

private theorem batchBit_exact (dim upper pos seed : Nat) (inside : seed < 2^dim) :
    (batchBit dim upper pos).testBit seed = (2^dim*upper+seed).testBit pos := by
  rw [Nat.testBit_two_pow_mul_add upper inside]
  by_cases early : pos < dim
  · simp only [batchBit,if_pos early,inputWord_bit dim pos seed early inside]
  · simp only [batchBit,if_neg early]
    split
    · rename_i live
      simp [ones,inside,live]
    · rename_i dead
      simp [Bool.eq_false_iff.mpr dead]

private def coupledRow (r dim upper : Nat) (penultimate : Bool) (y : Int) : Nat :=
  if y = -(r : Int) then (if penultimate then ones dim else 0)
  else if 1-(r : Int) ≤ y ∧ y ≤ (r : Int)+1 then batchBit dim upper (y-1+(r : Int)).toNat else 0

private theorem coupledRow_exact (r dim upper seed : Nat) (inside : seed < 2^dim) (p : Bool) :
    (fun y => (coupledRow r dim upper p y).testBit seed) =
      fun y => put (coreRow r (2^dim*upper+seed)) (-((r+1 : Nat) : Int)) p (y-1) := by
  funext y
  have first : y = -(r : Int) ↔ y-1 = -((r+1 : Nat) : Int) := by omega
  have middle : (1-(r : Int) ≤ y ∧ y ≤ (r : Int)+1) ↔
      -(r : Int) ≤ y-1 ∧ y-1 ≤ (r : Int) := by omega
  by_cases l : y = -(r : Int)
  · rw [coupledRow,if_pos l,put,if_pos (first.mp l)]
    cases p <;> simp [ones,inside]
  · rw [coupledRow,if_neg l,put,if_neg (fun x => l (first.mpr x)),coreRow]
    by_cases inCore : 1-(r : Int) ≤ y ∧ y ≤ (r : Int)+1
    · rw [if_pos inCore,if_pos (middle.mp inCore),batchBit_exact dim upper _ seed inside]
    · simp only [if_neg inCore,if_neg (fun x => inCore (middle.mpr x)),Nat.zero_testBit]

private theorem replay_shift (s : Signal) (offset : Int) (time : Nat) :
    replay true time (fun y => s (y+offset)) = fun y => replay true time s (y+offset) := by
  induction time with
  | zero => rfl
  | succ t ih =>
    funext y
    simp only [replay,ih,tick]
    rw [show y-1+offset = y+offset-1 by omega,show y+1+offset = y+offset+1 by omega]

private theorem clear_shift (s : Signal) (offset edge : Int) (time : Nat) :
    rightClear (fun y => s (y+offset)) edge time = rightClear s (edge+offset) time := by
  induction time with
  | zero => rfl
  | succ t ih =>
    simp only [rightClear,ih,replay_shift]
    rw [show edge-((t+2 : Nat) : Int)+offset = edge+offset-((t+2 : Nat) : Int) by omega]

private theorem clear_put (r word : Nat) :
    rightClear (put (coreRow r word) (-((r+1 : Nat) : Int)) false) ((r+2 : Nat) : Int) (r+1) =
      rightClear (coreRow r word) ((r+2 : Nat) : Int) (r+1) := by
  have same : put (coreRow r word) (-((r+1 : Nat) : Int)) false = coreRow r word := by
    funext y
    by_cases atLeft : y = -((r+1 : Nat) : Int)
    · subst y
      simp only [put,if_true,coreRow,
        if_neg (show ¬ (-(r : Int) ≤ -((r+1 : Nat) : Int) ∧ -((r+1 : Nat) : Int) ≤ (r : Int)) by omega)]
    · simp only [put,if_neg atLeft]
  rw [same]

/-- Replay a batch of low-bit completions of one fixed high-bit suffix.
    The guard and two child outputs share their local triangle. -/
def crossBatch (r dim upper : Nat) : Bool :=
  let zero := clearRead (ones dim) (r+1) (crop (r+1) (coupledRow r dim upper false))
  let one := packedRead (r+1) (crop (r+1) (coupledRow r dim upper true))
  wordParity dim (zero.1 &&& (zero.2 ^^^ one))

theorem crossBatch_exact (r dim upper : Nat) :
    crossBatch r dim upper = seedParity dim (fun low => crossDifference r (2^dim*upper+low)) := by
  unfold crossBatch
  rw [wordParity_exact]
  apply seedParity_congr
  intro i bound
  have on : (ones dim).testBit i = true := by simp [ones,bound]
  simp only [Nat.testBit_and,Nat.testBit_xor,clearRead_sound (ones dim) i (r+1) on,
    clearRead_output,crop_sound,coupledRow_exact r dim upper i bound]
  rw [show (fun y : Int => put (coreRow r (2^dim*upper+i)) (-((r+1 : Nat) : Int)) false (y-1)) =
      (fun y : Int => put (coreRow r (2^dim*upper+i)) (-((r+1 : Nat) : Int)) false (y+(-1))) from
      funext fun _ => rfl,
      show (fun y : Int => put (coreRow r (2^dim*upper+i)) (-((r+1 : Nat) : Int)) true (y-1)) =
      (fun y : Int => put (coreRow r (2^dim*upper+i)) (-((r+1 : Nat) : Int)) true (y+(-1))) from
      funext fun _ => rfl,
    clear_shift,replay_shift,replay_shift,
    show ((r+1 : Nat) : Int)+2+(-1) = ((r+2 : Nat) : Int) by omega,clear_put]
  exact (high_cross_difference (coreRow r (2^dim*upper+i)) (r+1)).symm

private theorem clear_prefix (r steps upper low : Nat) (fits : low < 2^(2*steps))
    (active : prefixClear (r+steps) (2^(2*steps)*upper+low) = true) :
    prefixClear r upper = true := by
  induction steps generalizing low with
  | zero => simpa [show low = 0 by omega] using active
  | succ s ih =>
    have shape : 2^(2*(s+1)) = 4*2^(2*s) := by
      rw [show 2*(s+1) = 2+2*s by omega,Nat.pow_add]
    have shifted : (2^(2*(s+1))*upper+low) >>> 2 = 2^(2*s)*upper+low/4 := by
      rw [shape,Nat.mul_assoc,Nat.shiftRight_eq_div_pow]
      exact Nat.mul_add_div (by decide : 0 < 4) _ _
    have reduced : low/4 < 2^(2*s) := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr
      rwa [shape,Nat.mul_comm 4] at fits
    have unfolded := Bool.and_eq_true_iff.mp
      (show prefixClear (r+s+1) (2^(2*(s+1))*upper+low) = true from active)
    have retained : prefixClear (r+s) ((2^(2*(s+1))*upper+low) >>> 2) = true := unfolded.1
    rw [shifted] at retained
    exact ih _ reduced retained

private theorem zero_batch (r steps upper : Nat) (blocked : prefixClear r upper = false) :
    crossBatch (r+steps) (2*steps) upper = false := by
  rw [crossBatch_exact]
  have all : seedParity (2*steps) (fun _ => false) = false := by
    rw [seedParity_count]
    rw [List.filter_eq_nil_iff.mpr (fun _ _ no => Bool.noConfusion no)]
    rfl
  rw [← all]
  apply seedParity_congr
  intro seed fits
  have closed : prefixClear (r+steps) (2^(2*steps)*upper+seed) = false := by
    apply Bool.eq_false_iff.mpr
    intro clear
    have before := clear_prefix r steps upper seed fits clear
    rw [blocked] at before
    contradiction
  simp only [cross_word,closed,Bool.false_and]

def batchParity (bound remaining : Nat) (words : List Nat) : Bool :=
  words.foldl (fun odd upper => Bool.xor odd (crossBatch (bound+remaining) (2*remaining) upper)) false

def crossBatches (bound remaining : Nat) : Bool := batchParity bound remaining (clearWords bound)

theorem crossBatches_exact (bound remaining : Nat) : crossBatches bound remaining = crossCoreParity (bound+remaining) := by
  let color := crossBatch (bound+remaining) (2*remaining)
  unfold crossBatches batchParity
  change (clearWords bound).foldl (fun odd upper => Bool.xor odd (color upper)) false = _
  rw [(clearWords_perm bound).foldl_eq' (fun a _ b _ count => by
    exact (Bool.xor_assoc count (color a) (color b)).trans
      ((congrArg (Bool.xor count) (Bool.xor_comm _ _)).trans (Bool.xor_assoc _ _ _).symm)) false]
  rw [crossCoreParity_exact,← seedParity_fold,
    show 2*(bound+remaining)+1 = 2*remaining+(2*bound+1) by omega,seedParity_split]
  have terms : (fun upper => seedParity (2*remaining)
      (fun i => crossDifference (bound+remaining) (2^(2*remaining)*upper+i))) = color := by
    funext upper
    exact (crossBatch_exact (bound+remaining) (2*remaining) upper).symm
  rw [terms,seedParity_fold]
  rw [List.foldl_filter]
  congr 1
  funext odd upper
  by_cases kept : prefixClear bound upper = true
  · rw [if_pos kept]
  · simp only [if_neg kept]
    change _ = Bool.xor odd (color upper)
    simp [color,zero_batch bound remaining upper (Bool.eq_false_iff.mpr kept)]

/-- This split keeps kernel reduction local to one independent group of batches. -/
theorem batchParity_split (bound remaining size : Nat) (words : List Nat) :
    batchParity bound remaining words = Bool.xor
      (batchParity bound remaining (words.take size)) (batchParity bound remaining (words.drop size)) := by
  let f := crossBatch (bound+remaining) (2*remaining)
  have init (xs : List Nat) (seed : Bool) :
      xs.foldl (fun odd x => Bool.xor odd (f x)) seed =
        Bool.xor seed (xs.foldl (fun odd x => Bool.xor odd (f x)) false) := by
    induction xs generalizing seed with
    | nil => simp
    | cons x tail ih =>
      simp only [List.foldl_cons,Bool.false_xor]
      rw [ih (Bool.xor seed (f x)),ih (f x),Bool.xor_assoc]
  unfold batchParity
  rw [← List.take_append_drop size words,List.foldl_append,init]
  simp only [List.take_append_drop,f]

/-- The low two bits select the two differentiated slots. The remaining
    bits fill the central interval, leaving the extreme left and the
    penultimate right positions fixed at zero. -/
def mixedInput (r seed : Nat) (i : Fin (2*(r+2)+1)) : Bool :=
  if i.val = 0 || i.val == 2*r+3 then false
  else if i.val = 1 then seed.testBit 0
  else if i.val = 2*r+4 then seed.testBit 1
  else seed.testBit i.val

private theorem mixedInput_core (r core low : Nat) (fits : low < 4) :
    windowReadout true (r+2) (mixedInput r (4*core+low)) =
      replay true (r+2)
        (put (put (coreRow r core) (-((r+1 : Nat) : Int)) (low.testBit 0))
          ((r+2 : Nat) : Int) (low.testBit 1)) 0 := by
  unfold windowReadout
  apply replay_local true (r+2)
  intro y lo hi
  obtain ⟨i,rfl⟩ := windowAddress_onto (r+2) y (by omega) (by omega)
  rw [fromWindow_read]
  have range := i.isLt
  have read (j : Nat) : (4*core+low).testBit j =
      if j < 2 then low.testBit j else core.testBit (j-2) :=
    Nat.testBit_two_pow_mul_add (i := 2) core fits j
  by_cases cutL : i.val = 0
  · have y : windowAddress (r+2) i = -((r+2 : Nat) : Int) := by simp [windowAddress,cutL]
    rw [y]
    have off : ¬ (-(r : Int) ≤ -((r+2 : Nat) : Int) ∧ -((r+2 : Nat) : Int) ≤ (r : Int)) := by omega
    simp only [mixedInput,cutL,decide_true,Bool.true_or,if_true,put,coreRow,if_neg off,
      if_neg (show -((r+2 : Nat) : Int) ≠ ((r+2 : Nat) : Int) by omega),
      if_neg (show -((r+2 : Nat) : Int) ≠ -((r+1 : Nat) : Int) by omega)]
  · by_cases cutR : i.val = 2*r+3
    · have y : windowAddress (r+2) i = (r : Int)+1 := by unfold windowAddress; omega
      rw [y]
      simp only [mixedInput,cutR,beq_self_eq_true,Bool.or_true,if_true,put,coreRow,
        if_neg (show (r : Int)+1 ≠ ((r+2 : Nat) : Int) by omega),
        if_neg (show (r : Int)+1 ≠ -((r+1 : Nat) : Int) by omega),
        if_neg (show ¬ (-(r : Int) ≤ (r : Int)+1 ∧ (r : Int)+1 ≤ (r : Int)) by omega)]
    · have go : ((decide (i.val = 0)) || (i.val == 2*r+3)) = false := by simp [cutL,cutR]
      simp only [mixedInput,go,Bool.false_eq_true,if_false]
      by_cases left : i.val = 1
      · have y : windowAddress (r+2) i = -((r+1 : Nat) : Int) := by unfold windowAddress; omega
        rw [if_pos left,y,read]
        simp only [if_pos (by decide : 0 < 2),put,
          if_neg (show -((r+1 : Nat) : Int) ≠ ((r+2 : Nat) : Int) by omega),if_true]
      · by_cases right : i.val = 2*r+4
        · have y : windowAddress (r+2) i = ((r+2 : Nat) : Int) := by unfold windowAddress; omega
          rw [if_neg left,if_pos right,y,read]
          simp only [if_pos (by decide : 1 < 2),put,if_true]
        · have safe : -(r : Int) ≤ windowAddress (r+2) i ∧ windowAddress (r+2) i ≤ (r : Int) := by
            unfold windowAddress
            omega
          have below : windowAddress (r+2) i ≠ -((r+1 : Nat) : Int) := by omega
          have above : windowAddress (r+2) i ≠ ((r+2 : Nat) : Int) := by omega
          have row : (windowAddress (r+2) i+(r : Int)).toNat = i.val-2 := by
            unfold windowAddress
            omega
          rw [if_neg left,if_neg right,put,if_neg above,put,if_neg below,coreRow,if_pos safe,row,read,
            if_neg (show ¬ i.val < 2 by omega)]

theorem crossCoreParity_window (r : Nat) :
    crossCoreParity r = seedParity (2*r+3) (fun seed => windowReadout true (r+2) (mixedInput r seed)) := by
  rw [crossCoreParity_exact,← seedParity_fold,show 2*r+3 = 2+(2*r+1) by omega,
    seedParity_split 2 (2*r+1)]
  apply congrArg (seedParity (2*r+1))
  funext core
  change crossDifference r core = _
  simp only [seedParity]
  rw [mixedInput_core r core 0 (by decide),mixedInput_core r core 1 (by decide),
    mixedInput_core r core 2 (by decide),mixedInput_core r core 3 (by decide)]
  rfl

end CVLab.UniformRows.PackedParity

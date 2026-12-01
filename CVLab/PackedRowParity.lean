import CVLab.HighLifeRowDegree

namespace CVLab.UniformRows.PackedParity

def inputWord : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, slot =>
    let block := 2^k
    if slot = k then (2^block-1) <<< block
    else
      let prior := inputWord k slot
      prior ||| (prior <<< block)

private theorem inputWord_high (dim slot seed : Nat) (above : 2^dim ≤ seed) :
    (inputWord dim slot).testBit seed = false := by
  induction dim generalizing seed with
  | zero => simp [inputWord]
  | succ k ih =>
    have split : 2^(k+1) = 2^k+2^k := by rw [Nat.pow_succ]; omega
    rw [split] at above
    by_cases here : slot = k
    · simp [inputWord,here,Nat.testBit_shiftLeft,show ¬ seed-2^k < 2^k by omega]
    · simp [inputWord,here,Nat.testBit_shiftLeft,ih seed (by omega),ih (seed-2^k) (by omega)]

theorem inputWord_bit (dim slot seed : Nat) (slotBound : slot < dim) (below : seed < 2^dim) :
    (inputWord dim slot).testBit seed = seed.testBit slot := by
  induction dim generalizing seed with
  | zero => omega
  | succ k ih =>
    have split : 2^(k+1) = 2^k+2^k := by rw [Nat.pow_succ]; omega
    rw [split] at below
    have difference : seed-2^k < 2^k := by omega
    by_cases here : slot = k
    · subst slot
      simp only [inputWord,if_true,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true difference,
        Bool.and_true]
      by_cases low : seed < 2^k
      · rw [Nat.testBit_lt_two_pow low,decide_eq_false (by omega : ¬ 2^k ≤ seed)]
      · have form : seed = 2^k+(seed-2^k) := by omega
        have sample := Nat.testBit_two_pow_add_eq (seed-2^k) k
        rw [← form,Nat.testBit_lt_two_pow difference] at sample
        rw [sample,decide_eq_true (by omega : 2^k ≤ seed)]
        rfl
    · simp only [inputWord,if_neg here,Nat.testBit_or,Nat.testBit_shiftLeft]
      have smaller : slot < k := by omega
      by_cases low : seed < 2^k
      · rw [ih _ smaller low,decide_eq_false (by omega : ¬ 2^k ≤ seed)]
        simp
      · have form : seed = 2^k+(seed-2^k) := by omega
        rw [inputWord_high _ _ _ (by omega),decide_eq_true (by omega : 2^k ≤ seed),ih _ smaller difference]
        simp only [Bool.true_and,Bool.false_or]
        have sample := Nat.testBit_two_pow_add_gt smaller (seed-2^k)
        rw [← form] at sample
        exact sample.symm

def wordParity : Nat → Nat → Bool
  | 0, w => w.testBit 0
  | k+1, w => wordParity k (w ^^^ (w >>> (2^k)))

def seedParity : Nat → (Nat → Bool) → Bool
  | 0, read => read 0
  | k+1, read => seedParity k (fun seed => Bool.xor (read seed) (read ((2^k)+seed)))

theorem wordParity_exact (dim : Nat) (w : Nat) : wordParity dim w = seedParity dim w.testBit := by
  induction dim generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [wordParity,ih,seedParity]
    apply congrArg (seedParity k)
    funext seed
    simp only [Nat.testBit_xor,Nat.testBit_shiftRight]

theorem seedParity_congr (dim : Nat) (a b : Nat → Bool) (agree : ∀ seed < 2^dim, a seed = b seed) :
    seedParity dim a = seedParity dim b := by
  induction dim generalizing a b with
  | zero => exact agree 0 (by decide)
  | succ k ih =>
    simp only [seedParity]
    apply ih
    intro seed below
    rw [agree seed (by rw [Nat.pow_succ]; omega),agree (2^k+seed) (by rw [Nat.pow_succ]; omega)]

private def xorOn {α : Type} (indices : List α) (f : α → Bool) : Bool :=
  indices.foldr (fun x prior => Bool.xor (f x) prior) false

private theorem xorOn_append {α : Type} (a b : List α) (f : α → Bool) :
    xorOn (a++b) f = Bool.xor (xorOn a f) (xorOn b f) := by
  induction a with
  | nil => simp [xorOn]
  | cons x rest ih =>
    change Bool.xor (f x) (xorOn (rest++b) f) = Bool.xor (Bool.xor (f x) (xorOn rest f)) (xorOn b f)
    rw [ih,Bool.xor_assoc]

private theorem xorOn_map {α β : Type} (indices : List α) (address : α → β) (f : β → Bool) :
    xorOn (indices.map address) f = xorOn indices (fun x => f (address x)) := by
  induction indices with
  | nil => rfl
  | cons y tail ih =>
    change Bool.xor (f (address y)) (xorOn (tail.map address) f) = _
    rw [ih]
    rfl

private theorem xorOn_pointwise {α : Type} (indices : List α) (f g : α → Bool) :
    xorOn indices (fun x => Bool.xor (f x) (g x)) = Bool.xor (xorOn indices f) (xorOn indices g) := by
  induction indices with
  | nil => rfl
  | cons y tail ih =>
    change Bool.xor (Bool.xor (f y) (g y)) (xorOn tail fun x => Bool.xor (f x) (g x)) =
      Bool.xor (Bool.xor (f y) (xorOn tail f)) (Bool.xor (g y) (xorOn tail g))
    rw [ih]
    cases f y <;> cases g y <;> cases xorOn tail f <;> cases xorOn tail g <;> decide

private theorem xorOn_count {α : Type} (indices : List α) (f : α → Bool) :
    xorOn indices f = decide ((indices.filter f).length%2 = 1) := by
  induction indices with
  | nil => rfl
  | cons y tail ih =>
    change Bool.xor (f y) (xorOn tail f) = _
    rw [ih]
    cases live : f y
    · simp [live]
    · simp only [live,Bool.true_xor,List.filter_cons,if_true,List.length_cons]
      by_cases odd : (tail.filter f).length%2 = 1
      · simp [odd,show ((tail.filter f).length+1)%2 ≠ 1 by omega]
      · simp [odd,show ((tail.filter f).length+1)%2 = 1 by omega]

theorem seedParity_count (dim : Nat) (f : Nat → Bool) :
    seedParity dim f = decide (((List.range (2^dim)).filter f).length%2 = 1) := by
  rw [← xorOn_count]
  induction dim generalizing f with
  | zero => simp [seedParity,xorOn,show List.range 1 = [0] by decide]
  | succ k ih =>
    rw [seedParity,ih,xorOn_pointwise,show 2^(k+1) = 2^k+2^k by rw [Nat.pow_succ]; omega,
      List.range_add,xorOn_append,xorOn_map]

theorem seedParity_xor (dim : Nat) (f g : Nat → Bool) :
    seedParity dim (fun i => Bool.xor (f i) (g i)) = Bool.xor (seedParity dim f) (seedParity dim g) := by
  simp only [seedParity_count,← xorOn_count,xorOn_pointwise]

theorem seedParity_split (low high : Nat) (f : Nat → Bool) :
    seedParity (low+high) f = seedParity high (fun upper => seedParity low (fun i => f (2^low*upper+i))) := by
  induction high generalizing f with
  | zero => simp only [Nat.add_zero,seedParity,Nat.mul_zero,Nat.zero_add]
  | succ h ih =>
    rw [show low+(h+1) = low+h+1 by omega,seedParity,ih,seedParity]
    apply congrArg (seedParity h)
    funext upper
    rw [seedParity_xor]
    congr 1
    apply congrArg (seedParity low)
    funext i
    simp only [Nat.pow_add,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem seedParity_fold (dim : Nat) (f : Nat → Bool) :
    seedParity dim f = (List.range (2^dim)).foldl (fun odd x => Bool.xor odd (f x)) false := by
  have fold (list : List Nat) (start : Bool) :
      list.foldl (fun odd x => Bool.xor odd (f x)) start = Bool.xor start (xorOn list f) := by
    induction list generalizing start with
    | nil => simp [xorOn]
    | cons a tail ih =>
      change tail.foldl (fun odd x => Bool.xor odd (f x)) (Bool.xor start (f a)) =
        Bool.xor start (Bool.xor (f a) (xorOn tail f))
      rw [ih,Bool.xor_assoc]
  rw [fold,Bool.false_xor,seedParity_count,xorOn_count]

def wideTick (row : Int → Nat) (y : Int) : Nat :=
  row y ^^^ (row (y-1) ||| row (y+1))

private theorem high_or (a b c : Bool) : law true a b c = Bool.xor b (a || c) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem wideTick_bit (row : Int → Nat) (seed : Nat) (y : Int) :
    (wideTick row y).testBit seed = tick true (fun z => (row z).testBit seed) y := by
  simp [wideTick,tick,high_or]

def crop (time : Nat) (row : Int → Nat) : Vector Nat (2*time+1) :=
  Vector.ofFn fun i => row ((i.val : Int)-(time : Int))

def level {n : Nat} (values : Vector Nat (n+2)) : Vector Nat n :=
  Vector.ofFn fun (i : Fin n) =>
    values[i.val+1] ^^^ (values[i.val] ||| values[i.val+2])

theorem level_crop (time : Nat) (row : Int → Nat) :
    level (crop (time+1) row) = crop time (wideTick row) := by
  apply Vector.ext
  intro i hi
  simp only [level,crop,Vector.getElem_ofFn,wideTick]
  erw [Vector.getElem_ofFn,Vector.getElem_ofFn,Vector.getElem_ofFn,Vector.getElem_ofFn]
  simp only [Fin.val_mk]
  rw [show ((i+1 : Nat) : Int)-((time+1 : Nat) : Int) = (i : Int)-(time : Int) by omega,
    show (i : Int)-((time+1 : Nat) : Int) = (i : Int)-(time : Int)-1 by omega,
    show ((i+2 : Nat) : Int)-((time+1 : Nat) : Int) = (i : Int)-(time : Int)+1 by omega]

def packedRead : (time : Nat) → Vector Nat (2*time+1) → Nat
  | 0, values => values[0]
  | t+1, values => packedRead t (level values)

theorem replay_first (time : Nat) (row : Signal) :
    replay true time (tick true row) = replay true (time+1) row := by
  induction time with
  | zero => rfl
  | succ t ih => rw [replay,ih]; rfl

theorem crop_sound (time : Nat) (row : Int → Nat) (seed : Nat) :
    (packedRead time (crop time row)).testBit seed =
      replay true time (fun y => (row y).testBit seed) 0 := by
  induction time generalizing row with
  | zero => rfl
  | succ t ih =>
    rw [packedRead,level_crop,ih,
      show (fun y => (wideTick row y).testBit seed) = tick true (fun y => (row y).testBit seed) from
        funext (wideTick_bit row seed),replay_first]

def assignment {time dim : Nat} (select : Fin (2*time+1) → Option (Fin dim)) (seed : Nat)
    (i : Fin (2*time+1)) : Bool :=
  (select i).elim false (fun slot => seed.testBit slot.val)

def certificate (time dim : Nat) (select : Fin (2*time+1) → Option (Fin dim)) : Bool :=
  wordParity dim (packedRead time (Vector.ofFn fun i =>
    (select i).elim 0 (fun slot => inputWord dim slot.val)))

theorem certificate_semantics (time dim : Nat) (select : Fin (2*time+1) → Option (Fin dim)) :
    certificate time dim select = seedParity dim (fun seed => windowReadout true time (assignment select seed)) := by
  let values : Fin (2*time+1) → Nat := fun i => (select i).elim 0 (fun slot => inputWord dim slot.val)
  let row (y : Int) : Nat :=
    if fit : 0 ≤ y+(time : Int) ∧ y+(time : Int) < ((2*time+1 : Nat) : Int) then
      values ⟨(y+(time : Int)).toNat,(Int.toNat_lt fit.1).mpr fit.2⟩
    else 0
  have matchCrop : crop time row = Vector.ofFn values := by
    apply Vector.ext
    intro i hi
    have card : i < 2*time+1 := hi
    simp only [crop,Vector.getElem_ofFn,row]
    have eq : (i : Int)-(time : Int)+(time : Int) = (i : Int) := by omega
    have fit : 0 ≤ (i : Int)-(time : Int)+(time : Int) ∧
        (i : Int)-(time : Int)+(time : Int) < ((2*time+1 : Nat) : Int) := by omega
    rw [dif_pos fit]
    apply congrArg values
    apply Fin.ext
    simp [eq]
  unfold certificate
  change wordParity dim (packedRead time (Vector.ofFn values)) = _
  rw [← matchCrop,wordParity_exact]
  apply seedParity_congr
  intro seed limit
  rw [crop_sound]
  unfold windowReadout
  congr 1
  funext y
  unfold fromWindow row
  split
  · rename_i fit
    have atInput (i : Fin (2*time+1)) : (values i).testBit seed = assignment select seed i := by
      cases picked : select i with
      | none => simp [values,assignment,picked]
      | some slot => simp [values,assignment,picked,inputWord_bit dim slot.val seed slot.isLt limit]
    exact atInput _
  · exact Nat.zero_testBit _

end CVLab.UniformRows.PackedParity

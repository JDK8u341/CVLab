import CVLab.HighLifeRowBlocks
import CVLab.SharedProgram

namespace CVLab.HighLifeRowBlocks

theorem read_block (word : Int → Bool) (clock x i : Int) (r : Fin 4) :
    read word clock (x,4*i+r.val) =
      (phaseCode (phase clock) (word (i-1)) (word i)).testBit r.val := by
  have low : 0 ≤ (r.val : Int) := by omega
  have high : (r.val : Int) < 4 := by have := r.isLt; omega
  have quotient : (4*i+r.val)/4 = i := by
    rw [Int.add_comm (4*i) (r.val : Int),Int.add_mul_ediv_left _ _ (by decide),
      Int.ediv_eq_zero_of_lt low high,Int.zero_add]
  have remainder : (4*i+r.val)%4 = r.val := by
    rw [Int.add_comm (4*i) (r.val : Int),Int.add_mul_emod_self_left,Int.emod_eq_of_lt low high]
  simp [read,quotient,remainder]

theorem phaseCode_eq_iff : ∀ (t : Fin 4) (a b c d : Bool),
    phaseCode t a b = phaseCode t c d ↔
      b = d ∧ (phaseOdd t = true → phaseBit t b = false → a = c) := by decide +kernel

theorem phaseCode_same_except_first : ∀ (t : Fin 4) (a b c : Bool) (r : Fin 4),
    r.val ≠ 0 → (phaseCode t a b).testBit r.val = (phaseCode t c b).testBit r.val :=
  by decide +kernel

/-- An indexed fragment with a one-path reader and a cached last letter.
    The incoming bit supplies the predecessor of the first letter. -/
structure Fragment (n : Nat) where
  private pair : Bool → Nat → Bool × Bool
  last? : Option Bool
  private pair_exact : ∀ before i, i < n → pair before i =
    (if i = 0 then before else (pair false (i-1)).2, (pair false i).2)
  private last_exact : last? = if n = 0 then none else some (pair false (n-1)).2

namespace Fragment

def symbol (a : Fragment n) (i : Nat) : Bool := (a.pair false i).2

def exit (a : Fragment n) (before : Bool) : Bool := a.last?.getD before

theorem exit_exact (a : Fragment n) (before : Bool) :
    a.exit before = if n = 0 then before else a.symbol (n-1) := by
  rw [exit,a.last_exact]
  split <;> rfl

def empty : Fragment 0 :=
  ⟨fun before _ => (before,false),none,(fun _ _ h => by omega),rfl⟩

def single (b : Bool) : Fragment 1 :=
  ⟨fun before _ => (before,b),some b,fun before i hi => by
    rw [show i = 0 by omega]; rfl,rfl⟩

@[noinline] private def appendPair (a : Fragment m) (b : Fragment n) (before : Bool) (i : Nat) :
    Bool × Bool :=
  if i < m then a.pair before i else b.pair (a.exit before) (i-m)

private theorem appendPair_second (a : Fragment m) (b : Fragment n) (before : Bool) (i : Nat)
    (inside : i < m+n) :
    (appendPair a b before i).2 = if i < m then a.symbol i else b.symbol (i-m) := by
  by_cases left : i < m
  · simp only [appendPair,if_pos left]
    rw [a.pair_exact before i left]
    rfl
  · simp only [appendPair,if_neg left]
    rw [b.pair_exact _ _ (by omega)]
    rfl

def append (a : Fragment m) (b : Fragment n) : Fragment (m+n) where
  pair := appendPair a b
  last? := b.last?.or a.last?
  pair_exact before i inside := by
    have result := appendPair_second a b false i inside
    change appendPair a b before i =
      (if i = 0 then before else (appendPair a b false (i-1)).2, (appendPair a b false i).2)
    by_cases left : i < m
    · simp only [appendPair,if_pos left,a.pair_exact before i left]
      by_cases zero : i = 0
      · simp [zero]
      · simp [zero,show i-1 < m by omega]
    · rw [result,if_neg left,appendPair,if_neg left,b.pair_exact _ _ (by omega)]
      apply Prod.ext
      · by_cases start : i = m
        · subst i
          by_cases vacant : m = 0
          · simp [vacant,exit_exact]
          · rw [Nat.sub_self]
            simp [vacant,exit_exact,appendPair,show m-1 < m by omega,symbol]
        · simp [show i ≠ 0 by omega,show i-m ≠ 0 by omega,appendPair,show ¬ i-1 < m by omega,
            show i-m-1 = i-1-m by omega]
            <;> change b.symbol _ = _
            <;> rw [b.pair_exact _ _ (by omega)]
            <;> rfl
      · rfl
  last_exact := by
    by_cases emptyRight : n = 0
    · subst n
      rw [b.last_exact,if_pos rfl]
      change a.last? = if m = 0 then none else some (appendPair a b false (m-1)).2
      by_cases zero : m = 0
      · simp [a.last_exact,zero]
      · simp [a.last_exact,zero,appendPair,show m-1 < m by omega]
    · have positive : m+n ≠ 0 := by omega
      rw [b.last_exact,if_neg emptyRight,if_neg positive]
      change some (b.pair false (n-1)).2 = some (appendPair a b false (m+n-1)).2
      rw [appendPair_second a b false _ (by omega),if_neg (show ¬ m+n-1 < m by omega),
        show m+n-1-m = n-1 by omega]
      rfl

theorem at_append (a : Fragment m) (b : Fragment n) (i : Nat) (inside : i < m+n) :
    (a.append b).symbol i = if i < m then a.symbol i else b.symbol (i-m) :=
  appendPair_second a b false i inside

theorem exit_append (a : Fragment m) (b : Fragment n) (incoming : Bool) :
    (a.append b).exit incoming = b.exit (a.exit incoming) := by
  change (b.last?.or a.last?).getD incoming = b.last?.getD (a.last?.getD incoming)
  cases b.last? <;> rfl

/-- Evaluate the mask at one address without scanning either child. -/
def code (a : Fragment n) (time : Fin 4) (before : Bool) (i : Fin n) : Nat :=
  let info := a.pair before i.val
  phaseCode time info.1 info.2

theorem code_exact (a : Fragment n) (time : Fin 4) (before : Bool) (i : Fin n) :
    a.code time before i =
      phaseCode time (if i.val = 0 then before else a.symbol (i.val-1)) (a.symbol i.val) := by
  unfold code
  rw [a.pair_exact before i.val i.isLt]
  rfl

theorem code_append_left (a : Fragment m) (b : Fragment n) (time : Fin 4) (before : Bool) (i : Fin m) :
    (a.append b).code time before (i.castAdd n) = a.code time before i := by
  simp [code,append,appendPair,Fin.castAdd,i.isLt]

theorem code_append_right (a : Fragment m) (b : Fragment n) (time : Fin 4) (before : Bool) (i : Fin n) :
    (a.append b).code time before (i.natAdd m) = b.code time (a.exit before) i := by
  simp only [code,append,appendPair,Fin.coe_natAdd,
    if_neg (show ¬ m+i.val < m by omega),Nat.add_sub_cancel_left]

theorem code_context_eq (a : Fragment n) (time : Fin 4) (u v : Bool) (i : Fin n) :
    a.code time u i = a.code time v i ↔
      (i.val = 0 → phaseOdd time = true → phaseBit time (a.symbol i.val) = false → u = v) := by
  rw [code_exact,code_exact,phaseCode_eq_iff]
  by_cases first : i.val = 0 <;> simp [first]

theorem code_context_same_rows (a : Fragment n) (time : Fin 4) (u v : Bool) (i : Fin n) (r : Fin 4)
    (above : r.val ≠ 0) : (a.code time u i).testBit r.val = (a.code time v i).testBit r.val := by
  rw [code_exact,code_exact]
  exact phaseCode_same_except_first _ _ _ _ _ above

/-- Insert into a bilateral source word, using the environment outside the interval. -/
def insert (a : Fragment n) (outside : Int → Bool) (i : Int) : Bool :=
  if 0 ≤ i ∧ i < (n : Int) then a.symbol i.toNat else outside i

theorem read_insert (a : Fragment n) (outside : Int → Bool) (clock x : Int) (i : Fin n) (r : Fin 4) :
    read (a.insert outside) clock (x,4*(i.val : Int)+r.val) =
      (a.code (phase clock) (outside (-1)) i).testBit r.val := by
  rw [read_block,code_exact]
  have here : a.insert outside i.val = a.symbol i.val := by
    simp [insert,show (i.val : Int) < (n : Int) by have := i.isLt; omega]
  rw [here]
  by_cases start : i.val = 0
  · simp [start,insert]
  · have fits : 0 ≤ (i.val : Int)-1 ∧ (i.val : Int)-1 < (n : Int) := by have := i.isLt; omega
    simp only [insert,if_pos fits,if_neg start,show ((i.val : Int)-1).toNat = i.val-1 by omega]

theorem symbol_assoc (a : Fragment m) (b : Fragment n) (c : Fragment p)
    (i : Nat) (inside : i < m+n+p) :
    ((a.append b).append c).symbol i = (a.append (b.append c)).symbol i := by
  rw [at_append (a.append b) c i inside,at_append a (b.append c) i (by omega)]
  by_cases left : i < m
  · rw [if_pos left,if_pos (show i < m+n by omega),at_append _ _ i (by omega),if_pos left]
  · rw [if_neg left,at_append _ _ (i-m) (by omega)]
    by_cases mid : i < m+n
    · rw [if_pos mid,at_append _ _ i mid,if_neg left,if_pos (show i-m < n by omega)]
    · rw [if_neg mid,if_neg (show ¬ i-m < n by omega),show i-m-n = i-(m+n) by omega]

theorem code_assoc (a : Fragment m) (b : Fragment n) (c : Fragment p)
    (clock : Fin 4) (incoming : Bool) (i : Fin (m+n+p)) :
    ((a.append b).append c).code clock incoming i =
      (a.append (b.append c)).code clock incoming (i.cast (Nat.add_assoc m n p)) := by
  rw [code_exact,code_exact]
  simp only [Fin.coe_cast]
  rw [symbol_assoc _ _ _ _ i.isLt,symbol_assoc _ _ _ _ (Nat.lt_of_le_of_lt (Nat.sub_le ..) i.isLt)]

/-- Replacing an equal-length middle fragment can change a suffix mask
    precisely when the suffix observes a changed exit bit. -/
theorem replace_suffix_eq (left : Fragment m) (old new : Fragment n) (right : Fragment p)
    (t : Fin 4) (before : Bool) (i : Fin p) :
    ((left.append old).append right).code t before (i.natAdd (m+n)) =
        ((left.append new).append right).code t before (i.natAdd (m+n)) ↔
      (i.val = 0 → phaseOdd t = true → phaseBit t (right.symbol i.val) = false →
        old.exit (left.exit before) = new.exit (left.exit before)) := by
  rw [code_append_right,code_append_right,exit_append,exit_append,code_context_eq]

theorem replace_prefix (left : Fragment m) (old new : Fragment n) (right : Fragment p)
    (t : Fin 4) (before : Bool) (i : Fin m) :
    ((left.append old).append right).code t before ((i.castAdd n).castAdd p) =
      ((left.append new).append right).code t before ((i.castAdd n).castAdd p) := by
  simp only [code_append_left]

private def residue (n : Nat) (nonempty : 0 < n) (i : Int) : Fin n :=
  ⟨(i%(n : Int)).toNat,by
    have lo := Int.emod_nonneg i (show (n : Int) ≠ 0 by omega)
    have hi := Int.emod_lt_of_pos i (show 0 < (n : Int) by omega)
    omega⟩

def periodicWord (a : Fragment n) (nonempty : 0 < n) (i : Int) : Bool :=
  a.symbol (residue n nonempty i).val

/-- Close the seam with the last letter, using a signed periodic address. -/
def periodicRead (a : Fragment n) (nonempty : 0 < n) (clock : Int) : Config := fun p =>
  let i := residue n nonempty (p.2/4)
  (a.code (phase clock) (a.exit false) i).testBit (p.2%4).toNat

private theorem periodic_before (a : Fragment n) (nonempty : 0 < n) (i : Int) :
    a.periodicWord nonempty (i-1) =
      if (residue n nonempty i).val = 0 then a.exit false else a.symbol ((residue n nonempty i).val-1) := by
  let q := i%(n : Int)
  have lo : 0 ≤ q := Int.emod_nonneg i (by omega)
  have hi : q < (n : Int) := Int.emod_lt_of_pos i (by omega)
  have pred : (i-1)%(n : Int) = (q-1)%(n : Int) := by
    rw [Int.sub_emod i 1 (n : Int),Int.sub_emod q 1 (n : Int)]
    simp [q]
  change a.symbol ((i-1)%(n : Int)).toNat =
    if q.toNat = 0 then a.exit false else a.symbol (q.toNat-1)
  rw [pred]
  by_cases zero : q.toNat = 0
  · have qzero : q = 0 := by omega
    have last : (-1 : Int)%(n : Int) = (n : Int)-1 := by
      rw [← Int.add_emod_self (a := -1) (b := (n : Int))]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [if_pos zero,qzero,Int.zero_sub,last,exit_exact,if_neg (by omega)]
    congr 1
    omega
  · rw [if_neg zero,Int.emod_eq_of_lt (by omega) (by omega)]
    congr 1
    omega

theorem periodicRead_exact (a : Fragment n) (nonempty : 0 < n) (clock : Int) :
    a.periodicRead nonempty clock = read (a.periodicWord nonempty) clock := by
  funext p
  simp only [periodicRead,read]
  rw [code_exact,periodic_before]
  rfl

theorem periodicRead_evolve (a : Fragment n) (nonempty : 0 < n) (clock : Nat) :
    a.periodicRead nonempty clock =
      evolve highLife clock (UniformRows.place (row (a.periodicWord nonempty))) := by
  rw [periodicRead_exact,read_nat]

theorem periodic_first_code_eq (a b : Fragment n) (nonempty : 0 < n) (t : Fin 4) :
    a.code t (a.exit false) ⟨0,nonempty⟩ = b.code t (b.exit false) ⟨0,nonempty⟩ ↔
      a.symbol 0 = b.symbol 0 ∧
      (phaseOdd t = true → phaseBit t (a.symbol 0) = false → a.exit false = b.exit false) := by
  simp only [code_exact,if_pos rfl,phaseCode_eq_iff,if_true]

def doublingSize (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => doublingSize n k + doublingSize n k

/-- Capture the previous fragment twice without rebuilding either copy. -/
def double (a : Fragment n) : (k : Nat) → Fragment (doublingSize n k)
  | 0 => a
  | k+1 => let half := a.double k; half.append half

theorem doublingSize_eq (n k : Nat) : doublingSize n k = n*2^k := by
  induction k with
  | zero => simp [doublingSize]
  | succ k ih => simp [doublingSize,ih,Nat.pow_succ,Nat.mul_assoc,Nat.mul_two,Nat.mul_add]

theorem double_symbol (a : Fragment n) (k i : Nat) (inside : i < doublingSize n k) :
    (a.double k).symbol i = a.symbol (i%n) := by
  induction k generalizing i with
  | zero =>
    rw [double,Nat.mod_eq_of_lt (show i < n from inside)]
  | succ k ih =>
    rw [double,at_append _ _ _ inside]
    by_cases left : i < doublingSize n k
    · rw [if_pos left,ih i left]
    · have fits : i-doublingSize n k < doublingSize n k := by
        simp only [doublingSize] at inside
        omega
      rw [if_neg left,ih _ fits]
      have offset : (i-doublingSize n k)%n = i%n := by
        have sum : i-doublingSize n k+doublingSize n k = i :=
          Nat.sub_add_cancel (Nat.le_of_not_lt left)
        have period : doublingSize n k % n = 0 := by simp [doublingSize_eq]
        calc
          (i-doublingSize n k)%n = (i-doublingSize n k+doublingSize n k)%n := by
            rw [Nat.add_mod,period,Nat.add_zero,Nat.mod_mod]
          _ = i%n := by rw [sum]
      rw [offset]

theorem doublingSize_pos (n k : Nat) (positive : 0 < n) : 0 < doublingSize n k := by
  rw [doublingSize_eq]
  exact Nat.mul_pos positive (Nat.pow_pos (by decide))

theorem periodicRead_double (a : Fragment n) (positive : 0 < n) (k : Nat) (clock : Int) :
    (a.double k).periodicRead (doublingSize_pos n k positive) clock =
      a.periodicRead positive clock := by
  let big := doublingSize n k
  have bigPos := doublingSize_pos n k positive
  have divides : (n : Int) ∣ (big : Int) :=
    ⟨((2^k : Nat) : Int),by simp [big,doublingSize_eq]⟩
  have same : (a.double k).periodicWord bigPos = a.periodicWord positive := by
    funext i
    have position : (residue big bigPos i).val % n = (residue n positive i).val := by
      apply Int.ofNat_inj.mp
      rw [Int.ofNat_emod]
      simp only [residue,Fin.val_mk]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg i (by omega : (big : Int) ≠ 0)),
          Int.toNat_of_nonneg (Int.emod_nonneg i (by omega : (n : Int) ≠ 0)),
          Int.emod_emod_of_dvd _ divides]
    change (a.double k).symbol (residue big bigPos i).val = a.symbol (residue n positive i).val
    rw [double_symbol _ _ _ (residue big bigPos i).isLt,position]
  rw [periodicRead_exact,periodicRead_exact,same]

end Fragment

/-- A typed path to one occurrence in an existing fragment. Siblings are
    already compiled views and are shared when a new value fills the hole. -/
inductive Context (hole : Nat) : Nat → Type where
  | here : Context hole hole
  | left : Context hole m → Fragment n → Context hole (m+n)
  | right : Fragment m → Context hole n → Context hole (m+n)

def Context.plug (ctx : Context k n) (value : Fragment k) : Fragment n :=
  match ctx with
  | .here => value
  | .left ctx suffix => (ctx.plug value).append suffix
  | .right firstPart ctx => firstPart.append (ctx.plug value)

def Context.compose (outer : Context m n) (inner : Context k m) : Context k n :=
  match outer with
  | .here => inner
  | .left ctx suffix => .left (ctx.compose inner) suffix
  | .right firstPart ctx => .right firstPart (ctx.compose inner)

theorem Context.plug_compose (outer : Context m n) (inner : Context k m) (value : Fragment k) :
    (outer.compose inner).plug value = outer.plug (inner.plug value) := by
  induction outer with
  | here => rfl
  | left ctx right ih => simp [Context.compose,Context.plug,ih]
  | right left ctx ih => simp [Context.compose,Context.plug,ih]

def Context.offset (ctx : Context k n) : Nat :=
  match ctx with
  | .here => 0
  | .left ctx _ => ctx.offset
  | .right (m := m) _ ctx => m+ctx.offset

theorem Context.fits (ctx : Context k n) : ctx.offset+k ≤ n := by
  induction ctx with
  | here => simp [offset]
  | left ctx _ fits => simp only [offset]; omega
  | right _ ctx fits => simp only [offset]; omega

theorem Context.symbol_inside (ctx : Context k n) (a : Fragment k) (i : Nat) (inside : i < k) :
    (ctx.plug a).symbol (ctx.offset+i) = a.symbol i := by
  induction ctx with
  | here => simp [offset,plug]
  | @left m p ctx sibling ih =>
    have bound := ctx.fits
    rw [offset,plug,Fragment.at_append _ _ _ (by omega),if_pos (show ctx.offset+i < m by omega),ih]
  | @right m p sibling ctx ih =>
    rw [offset,plug,Fragment.at_append _ _ _ (by have := ctx.fits; omega),
      if_neg (show ¬ m+ctx.offset+i < m by omega),show m+ctx.offset+i-m = ctx.offset+i by omega,ih]

theorem Context.symbol_outside (ctx : Context k n) (a b : Fragment k) (i : Nat) (inside : i < n)
    (outside : i < ctx.offset ∨ ctx.offset+k ≤ i) : (ctx.plug a).symbol i = (ctx.plug b).symbol i := by
  induction ctx generalizing i with
  | here =>
    simp [offset] at outside
    omega
  | @left m p ctx sibling ih =>
    simp only [offset] at outside
    rw [plug,plug,Fragment.at_append _ _ i inside,Fragment.at_append _ _ i inside]
    by_cases left : i < m
    · rw [if_pos left,if_pos left,ih i left outside]
    · rw [if_neg left,if_neg left]
  | @right m p sibling ctx ih =>
    simp only [offset] at outside
    rw [plug,plug,Fragment.at_append _ _ i inside,Fragment.at_append _ _ i inside]
    by_cases left : i < m
    · rw [if_pos left,if_pos left]
    · rw [if_neg left,if_neg left,ih (i-m) (by omega) (by omega)]

theorem Context.code_outside (ctx : Context k n) (a b : Fragment k)
    (t : Fin 4) (before : Bool) (i : Fin n) (outside : i.val < ctx.offset ∨ ctx.offset+k < i.val) :
    (ctx.plug a).code t before i = (ctx.plug b).code t before i := by
  rw [Fragment.code_exact,Fragment.code_exact,ctx.symbol_outside a b i.val i.isLt (by omega)]
  by_cases first : i.val = 0
  · simp [first]
  · rw [if_neg first,if_neg first,ctx.symbol_outside a b (i.val-1)
      (Nat.lt_of_le_of_lt (Nat.sub_le ..) i.isLt) (by omega)]

theorem Context.code_after_eq (ctx : Context k n) (a b : Fragment k) (nonempty : 0 < k)
    (t : Fin 4) (before : Bool) (fits : ctx.offset+k < n) :
    (ctx.plug a).code t before ⟨ctx.offset+k,fits⟩ = (ctx.plug b).code t before ⟨ctx.offset+k,fits⟩ ↔
      (phaseOdd t = true → phaseBit t ((ctx.plug a).symbol (ctx.offset+k)) = false →
        a.exit before = b.exit before) := by
  have mid := ctx.symbol_outside a b (ctx.offset+k) fits (Or.inr (Nat.le_refl _))
  have last (v : Fragment k) : (ctx.plug v).symbol (ctx.offset+k-1) = v.exit before := by
    rw [show ctx.offset+k-1 = ctx.offset+(k-1) by omega,ctx.symbol_inside v (k-1) (by omega),
      Fragment.exit_exact,if_neg (show k ≠ 0 by omega)]
  simp only [Fragment.code_exact,phaseCode_eq_iff,if_neg (show ctx.offset+k ≠ 0 by omega),
      ← mid,last,eq_self,true_and]

/-- Typed shared computations accept views as inputs, retaining reference
    identity independently of the lengths and contents of those views. -/
inductive Operation : List Nat → Nat → Type where
  | empty : Operation [] 0
  | literal : Bool → Operation [] 1
  | append : Operation [m,n] (m+n)

def interpret : SharedProgram.Interpreter Operation Fragment
  | _,_,.empty,.nil => Fragment.empty
  | _,_,.literal b,.nil => Fragment.single b
  | _,_,.append,.cons left (.cons right .nil) => left.append right

end CVLab.HighLifeRowBlocks

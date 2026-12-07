import CVLab.PersistentEndpointParity
import CVLab.ResidueRangeCounts

namespace CVLab.PersistentEndpointParity

open ResidueRangeCounts (lowBit residue_split quotient_split)

/-- Every residue node stores a coordinate tree for the surviving
quotients. An edit copies one residue path and one coordinate path
at each of its levels. -/
inductive Residues (width : Nat) where
  | empty
  | node (quotients : Signed width) (even odd : Residues width)

def Residues.current (trie : Residues width) : Signed width :=
  match trie with
  | .empty => .empty width
  | .node root _ _ => root

private def Residues.child (trie : Residues width) (bit : Bool) : Residues width :=
  match trie with
  | .empty => .empty
  | .node _ even odd => if bit then odd else even

def Residues.toggle (trie : Residues width) : Nat → Int → Residues width × Nat
  | 0,e =>
    let changed := trie.current.toggle e
    (.node changed.1 (trie.child false) (trie.child true),changed.2+1)
  | depth+1,e =>
    let changed := trie.current.toggle e
    let even := trie.child false
    let odd := trie.child true
    if lowBit e then
      let next := odd.toggle depth (e/2)
      (.node changed.1 even next.1,changed.2+1+next.2)
    else
      let next := even.toggle depth (e/2)
      (.node changed.1 next.1 odd,changed.2+1+next.2)

theorem Residues.toggle_work (trie : Residues width) (depth : Nat) (e : Int) :
    (trie.toggle depth e).2 = (depth+1)*(width+2) := by
  induction depth generalizing trie e with
  | zero => simp [toggle,Signed.toggle_work]
  | succ depth ih =>
    simp only [toggle]
    split <;> simp only [Signed.toggle_work,ih,Nat.add_mul,Nat.one_mul] <;> omega

theorem Residues.toggle_current (trie : Residues width) (depth : Nat) (e : Int) :
    (trie.toggle depth e).1.current = (trie.current.toggle e).1 := by
  cases depth with
  | zero => rfl
  | succ depth => unfold toggle; split <;> rfl

private theorem Residues.toggle_child (trie : Residues width) (depth : Nat) (e : Int) (bit : Bool) :
    (trie.toggle (depth+1) e).1.child bit =
      if lowBit e = bit then ((trie.child bit).toggle depth (e/2)).1 else trie.child bit := by
  cases bit <;> cases h : lowBit e <;> simp [toggle,child,h]

/-- Prefix parity in one residue. The cut is in quotient coordinates. -/
def Residues.before : Residues width → Nat → Int → Int → Bool
  | trie,0,_,stop => trie.current.before stop
  | trie,bits+1,r,stop => (trie.child (lowBit r)).before bits (r/2) stop

private theorem empty_before (width bits : Nat) (r stop : Int) :
    (Residues.empty : Residues width).before bits r stop = false := by
  induction bits generalizing r with
  | zero => simp [Residues.before,Residues.current,Signed.before,Signed.empty,Root.empty,Root.before]
  | succ bits ih => simp [Residues.before,Residues.child,ih]

private def beforeSelect (bits : Nat) (r stop e : Int) : Bool :=
  decide (e%(2^bits : Nat) = r%(2^bits : Nat) ∧ e/(2^bits : Nat) < stop)

private theorem beforeSelect_succ (bits : Nat) (r stop e : Int) :
    beforeSelect (bits+1) r stop e =
      (decide (lowBit e = lowBit r) && beforeSelect bits (r/2) stop (e/2)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beforeSelect,Bool.and_eq_true,decide_eq_true_eq,residue_split,quotient_split,and_assoc]

theorem Residues.before_toggle (trie : Residues width) (depth bits : Nat) (r stop e : Int)
    (covered : bits ≤ depth) (fits : Fits width e) :
    (trie.toggle depth e).1.before bits r stop = Bool.xor (trie.before bits r stop) (beforeSelect bits r stop e) := by
  induction bits generalizing depth trie r e with
  | zero =>
    rw [before,before,trie.toggle_current,Signed.before_toggle _ _ _ fits]
    simp [beforeSelect]
  | succ bits ih =>
    cases depth with
    | zero => omega
    | succ depth =>
      rw [before,before,trie.toggle_child,beforeSelect_succ]
      by_cases same : lowBit e = lowBit r
      · rw [if_pos same,ih _ _ _ _ (by omega) (fits_half fits)]
        simp only [same,decide_true,Bool.true_and]
      · simp only [if_neg same,decide_eq_false same,Bool.false_and,Bool.xor_false]

/-- Find the shared coordinate index once for a series of ranges in the same class. -/
def Residues.locate : Residues width → Nat → Int → Signed width
  | .empty,_,_ => .empty width
  | .node root _ _,0,_ => root
  | .node _ even odd,bits+1,r =>
    if lowBit r then odd.locate bits (r/2) else even.locate bits (r/2)

theorem Residues.locate_before (trie : Residues width) (bits : Nat) (r stop : Int) :
    (trie.locate bits r).before stop = trie.before bits r stop := by
  induction bits generalizing trie r with
  | zero => cases trie <;> rfl
  | succ bits ih =>
    cases trie with
    | empty =>
      rw [empty_before]
      simp [locate,Signed.before,Signed.empty,Root.empty,Root.before]
    | node root even odd => cases choice : lowBit r <;> simp [before,child,locate,choice,ih]

def Residues.readRange (trie : Residues width) (bits : Nat) (r lo hi : Int) : Bool :=
  (trie.locate bits r).readRange lo hi

private theorem Residues.readRange_before (trie : Residues width) (bits : Nat) (r lo hi : Int) :
    trie.readRange bits r lo hi = Bool.xor (trie.before bits r (hi+1)) (trie.before bits r lo) := by
  simp only [readRange,Signed.readRange,locate_before]

private def rangeSelect (bits : Nat) (r lo hi e : Int) : Bool :=
  decide (e%(2^bits : Nat) = r%(2^bits : Nat) ∧ lo ≤ e/(2^bits : Nat) ∧ e/(2^bits : Nat) ≤ hi)

theorem Residues.readRange_toggle (trie : Residues width) (depth bits : Nat) (r lo hi e : Int)
    (covered : bits ≤ depth) (fits : Fits width e) (order : lo ≤ hi) :
    (trie.toggle depth e).1.readRange bits r lo hi = Bool.xor (trie.readRange bits r lo hi) (rangeSelect bits r lo hi e) := by
  rw [readRange_before,readRange_before,before_toggle _ _ _ _ _ _ covered fits,before_toggle _ _ _ _ _ _ covered fits]
  have consolidate (a b c d : Bool) : Bool.xor (Bool.xor a b) (Bool.xor c d) =
      Bool.xor (Bool.xor a c) (Bool.xor b d) := by revert a b c d; decide +kernel
  rw [consolidate]
  apply congrArg (Bool.xor _)
  unfold beforeSelect rangeSelect
  by_cases residue : e%(2^bits : Nat) = r%(2^bits : Nat)
  · by_cases earlier : e/(2^bits : Nat) < lo
    · simp [residue,earlier,show e/(2^bits : Nat) < hi+1 by omega,show ¬ lo ≤ e/(2^bits : Nat) by omega]
    · have lower : lo ≤ e/(2^bits : Nat) := by omega
      simp [residue,earlier,lower,show e/(2^bits : Nat) < hi+1 ↔ e/(2^bits : Nat) ≤ hi by omega]
  · simp [residue]

def oddCount (edits : List Int) (select : Int → Bool) : Bool := decide (edits.countP select%2 = 1)

theorem oddCount_cons (e : Int) (edits : List Int) (select : Int → Bool) :
    oddCount (e::edits) select = Bool.xor (oddCount edits select) (select e) := by
  cases chosen : select e with
  | false => simp [oddCount,List.countP_cons,chosen]
  | true =>
    apply Bool.eq_iff_iff.mpr
    simp only [oddCount,List.countP_cons,chosen,if_true,Bool.xor_true,Bool.not_eq_true',
      decide_eq_true_eq,decide_eq_false_iff_not]
    omega

/-- A history is a proof-only witness. The runtime structure keeps
the parity summaries and active addresses, with no list of edits. -/
structure Residues.Meaning (trie : Residues width) (depth : Nat) (edits : List Int) : Prop where
  before : ∀ bits ≤ depth, ∀ r stop, trie.before bits r stop = oddCount edits (beforeSelect bits r stop)
  range : ∀ bits ≤ depth, ∀ r lo hi, lo ≤ hi → trie.readRange bits r lo hi = oddCount edits (rangeSelect bits r lo hi)
  fold : ∀ select, trie.current.fold select = oddCount edits select

theorem Residues.empty_meaning (width depth : Nat) : (Residues.empty : Residues width).Meaning depth [] := by
  constructor
  · intro bits _ r stop; simp [empty_before,oddCount]
  · intro bits _ r lo hi _; simp [readRange_before,empty_before,oddCount]
  · intro select; simp [current,Signed.fold,Signed.empty,Root.fold,Root.empty,oddCount]

theorem Residues.Meaning.toggle {trie : Residues width} (meaning : trie.Meaning depth edits) (e : Int)
    (fits : Fits width e) : ((trie.toggle depth e).1).Meaning depth (e::edits) := by
  constructor
  · intro bits covered r stop
    rw [before_toggle _ _ _ _ _ _ covered fits,meaning.before bits covered,oddCount_cons]
  · intro bits covered r lo hi order
    rw [readRange_toggle _ _ _ _ _ _ _ covered fits order,meaning.range bits covered r lo hi order,oddCount_cons]
  · intro select
    rw [toggle_current,Signed.fold_toggle _ _ _ fits,meaning.fold,oddCount_cons]

theorem Residues.Meaning.prefix_exact {trie : Residues width} (meaning : trie.Meaning depth edits) (stop : Int) :
    trie.before 0 0 stop = oddCount edits (fun e => decide (e < stop)) := by
  rw [meaning.before 0 (Nat.zero_le _)]
  apply congrArg (oddCount edits)
  funext e
  simp [beforeSelect]

theorem Residues.Meaning.range_exact {trie : Residues width} (meaning : trie.Meaning depth edits)
    (bits : Nat) (covered : bits ≤ depth) (r lo hi : Int) (order : lo ≤ hi) :
    trie.readRange bits r lo hi =
      oddCount ((edits.filter (fun e => decide (e%(2^bits : Nat) = r%(2^bits : Nat)))).map (·/(2^bits : Nat)))
        (fun q => decide (lo ≤ q ∧ q ≤ hi)) := by
  rw [meaning.range bits covered r lo hi order]
  simp only [oddCount,List.countP_map,List.countP_filter,Function.comp_apply]
  apply congrArg (fun n : Nat => decide (n%2 = 1))
  apply List.countP_congr
  intro e _
  simp only [rangeSelect,Bool.and_eq_true,decide_eq_true_eq]
  exact and_comm

end CVLab.PersistentEndpointParity

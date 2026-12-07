import CVLab.ElasticEndpointParity
import CVLab.ResidueRangeCounts

namespace CVLab.PersistentEndpointParity

open ResidueRangeCounts (lowBit residue_split quotient_split)

/-- The signed coordinate operations required by a residue partition.
Both fixed and independently growing coordinates use the same code and proofs. -/
@[nospecialize] class ResidueCoordinates (α : Type) where
  empty : α
  before : α → Int → Bool
  fold : α → (Int → Bool) → Bool
  toggle : α → Int → α × Nat
  fits : Int → Prop
  fits_half : ∀ e, fits e → fits (e/2)
  empty_before : ∀ cut, before empty cut = false
  empty_fold : ∀ read, fold empty read = false
  toggle_before : ∀ root e cut, fits e →
    before (toggle root e).1 cut = Bool.xor (before root cut) (decide (e < cut))
  toggle_fold : ∀ root e read, fits e →
    fold (toggle root e).1 read = Bool.xor (fold root read) (read e)

instance (width : Nat) : ResidueCoordinates (Signed width) where
  empty := Signed.empty width
  before := Signed.before
  fold := Signed.fold
  toggle := Signed.toggle
  fits := Fits width
  fits_half := fun _ => PersistentEndpointParity.fits_half
  empty_before := by intro cut; simp [Signed.before,Signed.empty,Root.empty,Root.before]
  empty_fold := by intro read; simp [Signed.fold,Signed.empty,Root.empty,Root.fold]
  toggle_before := Signed.before_toggle
  toggle_fold := Signed.fold_toggle

instance : ResidueCoordinates ElasticSigned where
  empty := ElasticSigned.empty
  before := ElasticSigned.before
  fold := ElasticSigned.fold
  toggle := ElasticSigned.toggle
  fits := fun _ => True
  fits_half := fun _ _ => True.intro
  empty_before := ElasticSigned.empty_before
  empty_fold := ElasticSigned.empty_fold
  toggle_before := fun root e cut _ => root.toggle_before e cut
  toggle_fold := fun root e read _ => root.toggle_fold e read

def ResidueCoordinates.readRange [ResidueCoordinates α] (root : α) (lo hi : Int) : Bool :=
  Bool.xor (before root (hi+1)) (before root lo)

variable {α : Type} [ResidueCoordinates α]

/-- Every residue node stores a coordinate tree for the surviving
quotients. An edit copies one residue path and one coordinate path
at each of its levels. -/
inductive Residues (α : Type) where
  | empty
  | node (quotients : α) (even odd : Residues α)

def Residues.current (trie : Residues α) : α :=
  match trie with
  | .empty => ResidueCoordinates.empty
  | .node root _ _ => root

private def Residues.child (trie : Residues α) (bit : Bool) : Residues α :=
  match trie with
  | .empty => .empty
  | .node _ even odd => if bit then odd else even

def Residues.toggle (trie : Residues α) : Nat → Int → Residues α × Nat
  | 0,e =>
    let changed := ResidueCoordinates.toggle trie.current e
    (.node changed.1 (trie.child false) (trie.child true),changed.2+1)
  | depth+1,e =>
    let changed := ResidueCoordinates.toggle trie.current e
    let even := trie.child false
    let odd := trie.child true
    if lowBit e then
      let next := odd.toggle depth (e/2)
      (.node changed.1 even next.1,changed.2+1+next.2)
    else
      let next := even.toggle depth (e/2)
      (.node changed.1 next.1 odd,changed.2+1+next.2)

/-- Sum a charge only over the coordinate roots on one residue path. -/
def Residues.pathWork (trie : Residues α) (charge : α → Int → Nat) : Nat → Int → Nat
  | 0,e => charge trie.current e+1
  | depth+1,e => charge trie.current e+1+(trie.child (lowBit e)).pathWork charge depth (e/2)

theorem Residues.toggle_work (trie : Residues α) (depth : Nat) (e : Int) :
    (trie.toggle depth e).2 = trie.pathWork (fun root point => (ResidueCoordinates.toggle root point).2) depth e := by
  induction depth generalizing trie e with
  | zero => rfl
  | succ depth ih =>
    cases choice : lowBit e <;> simp [toggle,pathWork,choice,ih]

theorem Residues.pathWork_constant (trie : Residues α) (charge : Nat) (depth : Nat) (e : Int) :
    trie.pathWork (fun _ _ => charge) depth e = (depth+1)*(charge+1) := by
  induction depth generalizing trie e with
  | zero => simp [pathWork]
  | succ depth ih =>
    rw [pathWork,ih]
    simp only [Nat.add_mul,Nat.one_mul]
    omega

theorem Residues.pathWork_mono (trie : Residues α) (charge bound : α → Int → Nat)
    (le : ∀ root e, charge root e ≤ bound root e) (depth : Nat) (e : Int) :
    trie.pathWork charge depth e ≤ trie.pathWork bound depth e := by
  induction depth generalizing trie e with
  | zero => exact Nat.add_le_add_right (le _ _) 1
  | succ depth ih => exact Nat.add_le_add (Nat.add_le_add_right (le _ _) 1) (ih _ _)

theorem Residues.toggle_current (trie : Residues α) (depth : Nat) (e : Int) :
    (trie.toggle depth e).1.current = (ResidueCoordinates.toggle trie.current e).1 := by
  cases depth with
  | zero => rfl
  | succ depth => unfold toggle; split <;> rfl

private theorem Residues.toggle_child (trie : Residues α) (depth : Nat) (e : Int) (bit : Bool) :
    (trie.toggle (depth+1) e).1.child bit =
      if lowBit e = bit then ((trie.child bit).toggle depth (e/2)).1 else trie.child bit := by
  cases bit <;> cases h : lowBit e <;> simp [toggle,child,h]

/-- Prefix parity in one residue. The cut is in quotient coordinates. -/
def Residues.before : Residues α → Nat → Int → Int → Bool
  | trie,0,_,stop => ResidueCoordinates.before trie.current stop
  | trie,bits+1,r,stop => (trie.child (lowBit r)).before bits (r/2) stop

private theorem empty_before (bits : Nat) (r stop : Int) :
    (Residues.empty : Residues α).before bits r stop = false := by
  induction bits generalizing r with
  | zero => exact ResidueCoordinates.empty_before (α := α) stop
  | succ bits ih => simp [Residues.before,Residues.child,ih]

private def beforeSelect (bits : Nat) (r stop e : Int) : Bool :=
  decide (e%(2^bits : Nat) = r%(2^bits : Nat) ∧ e/(2^bits : Nat) < stop)

private theorem beforeSelect_succ (bits : Nat) (r stop e : Int) :
    beforeSelect (bits+1) r stop e =
      (decide (lowBit e = lowBit r) && beforeSelect bits (r/2) stop (e/2)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beforeSelect,Bool.and_eq_true,decide_eq_true_eq,residue_split,quotient_split,and_assoc]

theorem Residues.before_toggle (trie : Residues α) (depth bits : Nat) (r stop e : Int)
    (covered : bits ≤ depth) (fits : ResidueCoordinates.fits (α := α) e) :
    (trie.toggle depth e).1.before bits r stop = Bool.xor (trie.before bits r stop) (beforeSelect bits r stop e) := by
  induction bits generalizing depth trie r e with
  | zero =>
    rw [before,before,trie.toggle_current,ResidueCoordinates.toggle_before _ _ _ fits]
    simp [beforeSelect]
  | succ bits ih =>
    cases depth with
    | zero => omega
    | succ depth =>
      rw [before,before,trie.toggle_child,beforeSelect_succ]
      by_cases same : lowBit e = lowBit r
      · rw [if_pos same,ih _ _ _ _ (by omega) (ResidueCoordinates.fits_half (α := α) e fits)]
        simp only [same,decide_true,Bool.true_and]
      · simp only [if_neg same,decide_eq_false same,Bool.false_and,Bool.xor_false]

/-- Find the shared coordinate index once for a series of ranges in the same class. -/
def Residues.locate : Residues α → Nat → Int → α
  | .empty,_,_ => ResidueCoordinates.empty
  | .node root _ _,0,_ => root
  | .node _ even odd,bits+1,r =>
    if lowBit r then odd.locate bits (r/2) else even.locate bits (r/2)

private theorem Residues.locate_child (trie : Residues α) (bits : Nat) (r : Int) :
    trie.locate (bits+1) r = (trie.child (lowBit r)).locate bits (r/2) := by
  cases trie <;> cases h : lowBit r <;> simp [locate,child,h]

/-- Every indexed residue class off the edited path keeps its original
coordinate root, including its specific representation and width. -/
theorem Residues.locate_other (trie : Residues α) (depth bits : Nat) (r e : Int)
    (covered : bits ≤ depth) (different : e%(2^bits : Nat) ≠ r%(2^bits : Nat)) :
    (trie.toggle depth e).1.locate bits r = trie.locate bits r := by
  induction bits generalizing depth trie r e with
  | zero => simp at different
  | succ bits ih =>
    cases depth with
    | zero => omega
    | succ depth =>
      rw [locate_child,locate_child,toggle_child]
      by_cases same : lowBit e = lowBit r
      · rw [if_pos same]
        refine ih _ _ _ _ (by omega) (fun eq => ?_)
        exact different ((residue_split e r bits).mpr ⟨same,eq⟩)
      · rw [if_neg same]

theorem Residues.locate_before (trie : Residues α) (bits : Nat) (r stop : Int) :
    ResidueCoordinates.before (trie.locate bits r) stop = trie.before bits r stop := by
  induction bits generalizing trie r with
  | zero => cases trie <;> rfl
  | succ bits ih =>
    cases trie with
    | empty =>
      rw [empty_before]
      exact ResidueCoordinates.empty_before (α := α) stop
    | node root even odd => cases choice : lowBit r <;> simp [before,child,locate,choice,ih]

def Residues.readRange (trie : Residues α) (bits : Nat) (r lo hi : Int) : Bool :=
  ResidueCoordinates.readRange (trie.locate bits r) lo hi

private theorem Residues.readRange_before (trie : Residues α) (bits : Nat) (r lo hi : Int) :
    trie.readRange bits r lo hi = Bool.xor (trie.before bits r (hi+1)) (trie.before bits r lo) := by
  simp only [readRange,ResidueCoordinates.readRange,locate_before]

private def rangeSelect (bits : Nat) (r lo hi e : Int) : Bool :=
  decide (e%(2^bits : Nat) = r%(2^bits : Nat) ∧ lo ≤ e/(2^bits : Nat) ∧ e/(2^bits : Nat) ≤ hi)

theorem Residues.readRange_toggle (trie : Residues α) (depth bits : Nat) (r lo hi e : Int)
    (covered : bits ≤ depth) (fits : ResidueCoordinates.fits (α := α) e) (order : lo ≤ hi) :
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
structure Residues.Meaning (trie : Residues α) (depth : Nat) (edits : List Int) : Prop where
  before : ∀ bits ≤ depth, ∀ r stop, trie.before bits r stop = oddCount edits (beforeSelect bits r stop)
  range : ∀ bits ≤ depth, ∀ r lo hi, lo ≤ hi → trie.readRange bits r lo hi = oddCount edits (rangeSelect bits r lo hi)
  fold : ∀ select, ResidueCoordinates.fold trie.current select = oddCount edits select

theorem Residues.empty_meaning (α : Type) [ResidueCoordinates α] (depth : Nat) : (Residues.empty : Residues α).Meaning depth [] := by
  constructor
  · intro bits _ r stop; simp [empty_before,oddCount]
  · intro bits _ r lo hi _; simp [readRange_before,empty_before,oddCount]
  · intro select; simpa only [current,oddCount,List.countP_nil] using ResidueCoordinates.empty_fold (α := α) select

theorem Residues.Meaning.toggle {trie : Residues α} (meaning : trie.Meaning depth edits) (e : Int)
    (fits : ResidueCoordinates.fits (α := α) e) : ((trie.toggle depth e).1).Meaning depth (e::edits) := by
  constructor
  · intro bits covered r stop
    rw [before_toggle _ _ _ _ _ _ covered fits,meaning.before bits covered,oddCount_cons]
  · intro bits covered r lo hi order
    rw [readRange_toggle _ _ _ _ _ _ _ covered fits order,meaning.range bits covered r lo hi order,oddCount_cons]
  · intro select
    rw [toggle_current,ResidueCoordinates.toggle_fold _ _ _ fits,meaning.fold,oddCount_cons]

theorem Residues.Meaning.prefix_exact {trie : Residues α} (meaning : trie.Meaning depth edits) (stop : Int) :
    trie.before 0 0 stop = oddCount edits (fun e => decide (e < stop)) := by
  rw [meaning.before 0 (Nat.zero_le _)]
  apply congrArg (oddCount edits)
  funext e
  simp [beforeSelect]

theorem Residues.Meaning.range_exact {trie : Residues α} (meaning : trie.Meaning depth edits)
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

import CVLab.PersistentEndpointParity

namespace CVLab.PersistentEndpointParity

/-- Minimum dyadic address depth. In particular, address zero fits a leaf. -/
def addressWidth (i : Nat) : Nat := if i = 0 then 0 else i.log2+1

theorem addressWidth_le (i width : Nat) : addressWidth i ≤ width ↔ i < 2^width := by
  by_cases zero : i = 0
  · simp [addressWidth,zero,Nat.two_pow_pos]
  · rw [addressWidth,if_neg zero]
    exact Nat.log2_lt zero

structure ElasticRoot where
  width : Nat
  tree : Root width

def ElasticRoot.empty : ElasticRoot := ⟨0,Root.empty 0⟩

def ElasticRoot.before (root : ElasticRoot) (stop : Nat) : Bool := root.tree.before stop

def ElasticRoot.fold (root : ElasticRoot) (start : Nat) (read : Nat → Bool) : Bool := root.tree.fold start read

def ElasticRoot.total (root : ElasticRoot) : Bool := root.tree.1

def ElasticRoot.toggle (root : ElasticRoot) (i : Nat) : ElasticRoot × Nat :=
  let extra := addressWidth i-root.width
  let grown := root.tree.grow extra
  let toggled := grown.1.toggle i
  (⟨root.width+extra,toggled.1⟩,grown.2+toggled.2)

theorem ElasticRoot.toggle_width (root : ElasticRoot) (i : Nat) :
    (root.toggle i).1.width = max root.width (addressWidth i) := by
  simp only [toggle]
  omega

theorem ElasticRoot.toggle_work_le (root : ElasticRoot) (i : Nat) :
    (root.toggle i).2 ≤ max root.width (addressWidth i)+1+(addressWidth i-root.width) := by
  have grow := root.tree.grow_bound (addressWidth i-root.width)
  have changePath := (root.tree.grow (addressWidth i-root.width)).1.toggle_work i
  simp only [toggle,changePath]
  omega

private theorem depthFits (width i : Nat) : i < 2^(width+(addressWidth i-width)) :=
  (addressWidth_le i _).mp (by omega)

theorem ElasticRoot.toggle_total (root : ElasticRoot) (i : Nat) : (root.toggle i).1.total = !root.total := by
  simp only [toggle,total,Root.toggle_total,Root.grow_total]

theorem ElasticRoot.toggle_before (root : ElasticRoot) (i stop : Nat) :
    (root.toggle i).1.before stop = Bool.xor (root.before stop) (decide (i < stop)) := by
  simp only [toggle,before,Root.before_toggle _ _ _ (depthFits _ _),Root.grow_before]

theorem ElasticRoot.toggle_fold (root : ElasticRoot) (i start : Nat) (read : Nat → Bool) :
    (root.toggle i).1.fold start read = Bool.xor (root.fold start read) (read (start+i)) := by
  simp only [toggle,fold,Root.fold_toggle _ _ _ _ (depthFits _ _),Root.grow_fold]

/-- The positive and negative ranges grow independently. -/
structure ElasticSigned where
  positive : ElasticRoot
  negative : ElasticRoot

def ElasticSigned.empty : ElasticSigned := ⟨ElasticRoot.empty,ElasticRoot.empty⟩

def ElasticSigned.side (root : ElasticSigned) (e : Int) : ElasticRoot :=
  if 0 ≤ e then root.positive else root.negative

def signedAddress (e : Int) : Nat := if 0 ≤ e then e.toNat else (-e-1).toNat

theorem signed_width_iff (e : Int) (width : Nat) : addressWidth (signedAddress e) ≤ width ↔ Fits width e := by
  rw [addressWidth_le]
  have positive : (0 : Int) < ((2^width : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos width
  by_cases sign : 0 ≤ e
  · simp only [signedAddress,Fits,if_pos sign]; omega
  · simp only [signedAddress,Fits,if_neg sign]; omega

def ElasticSigned.toggle (root : ElasticSigned) (e : Int) : ElasticSigned × Nat :=
  let next := (root.side e).toggle (signedAddress e)
  if 0 ≤ e then (⟨next.1,root.negative⟩,next.2) else (⟨root.positive,next.1⟩,next.2)

theorem ElasticSigned.toggle_negative_same (root : ElasticSigned) (e : Int) (sign : 0 ≤ e) :
    (root.toggle e).1.negative = root.negative := by simp [toggle,sign]

theorem ElasticSigned.toggle_positive_same (root : ElasticSigned) (e : Int) (sign : e < 0) :
    (root.toggle e).1.positive = root.positive := by simp [toggle,Int.not_le.mpr sign]

theorem ElasticSigned.toggle_work_le (root : ElasticSigned) (e : Int) :
    let w := (root.side e).width
    let k := addressWidth (signedAddress e)
    (root.toggle e).2 ≤ max w k+1+(k-w) := by
  unfold toggle
  split <;> exact ElasticRoot.toggle_work_le _ _

def ElasticSigned.before (root : ElasticSigned) (stop : Int) : Bool :=
  Bool.xor root.negative.total (if 0 ≤ stop then root.positive.before stop.toNat
    else root.negative.before (-stop).toNat)

theorem ElasticSigned.empty_before (stop : Int) : empty.before stop = false := by
  simp [before,empty,ElasticRoot.empty,ElasticRoot.total,ElasticRoot.before,Root.empty,Root.before]

theorem ElasticSigned.toggle_before (root : ElasticSigned) (e stop : Int) :
    (root.toggle e).1.before stop = Bool.xor (root.before stop) (decide (e < stop)) := by
  by_cases posEdge : 0 ≤ e <;> by_cases posCut : 0 ≤ stop
  · have matchCut : (e.toNat < stop.toNat) = (e < stop) := propext (by omega)
    simp only [before,toggle,side,signedAddress,if_pos posEdge,if_pos posCut,ElasticRoot.toggle_before,
      matchCut,Bool.xor_assoc]
  · simp only [before,toggle,side,signedAddress,if_pos posEdge,if_neg posCut,
      decide_eq_false (by omega : ¬e < stop),Bool.xor_false]
  · simp only [before,toggle,side,signedAddress,if_neg posEdge,if_pos posCut,ElasticRoot.toggle_total,
      decide_eq_true (by omega : e < stop),Bool.xor_true]
    cases root.negative.total <;> cases root.positive.before stop.toNat <;> rfl
  · have matchCut : decide ((-e-1).toNat < (-stop).toNat) = !(decide (e < stop)) := by
      by_cases before : e < stop
      · rw [decide_eq_true before,decide_eq_false (show ¬ (-e-1).toNat < (-stop).toNat by omega)]
        rfl
      · rw [decide_eq_false before,decide_eq_true (show (-e-1).toNat < (-stop).toNat by omega)]
        rfl
    simp only [before,toggle,side,signedAddress,if_neg posEdge,if_neg posCut,ElasticRoot.toggle_total,
      ElasticRoot.toggle_before,matchCut]
    cases root.negative.total <;> cases root.negative.before (-stop).toNat <;> cases decide (e < stop) <;> rfl

def ElasticSigned.fold (root : ElasticSigned) (read : Int → Bool) : Bool :=
  Bool.xor (root.positive.fold 0 (fun x => read x)) (root.negative.fold 0 (fun x => read (-1-x)))

theorem ElasticSigned.empty_fold (read : Int → Bool) : empty.fold read = false := rfl

theorem ElasticSigned.toggle_fold (root : ElasticSigned) (e : Int) (read : Int → Bool) :
    (root.toggle e).1.fold read = Bool.xor (root.fold read) (read e) := by
  by_cases pos : 0 ≤ e
  · simp only [fold,toggle,side,signedAddress,if_pos pos,ElasticRoot.toggle_fold,Nat.zero_add,
      Int.toNat_of_nonneg pos]
    rw [Bool.xor_assoc,Bool.xor_comm (read e),← Bool.xor_assoc]
  · simp only [fold,toggle,side,signedAddress,if_neg pos,ElasticRoot.toggle_fold,Nat.zero_add,Bool.xor_assoc]
    rw [show (-1-(((-e-1).toNat : Nat) : Int)) = e by omega]

end CVLab.PersistentEndpointParity

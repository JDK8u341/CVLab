import CVLab.FiniteCutCompact

namespace CVLab.FiniteCapacityFlow.BinaryCut

open CutReuse

/-- The four losses of an ordered pair of visible Boolean inputs. -/
structure Table where
  ff : Nat
  ft : Nat
  tf : Nat
  tt : Nat
  deriving Repr

def Table.eval (f : Table) (x y : Bool) : Nat :=
  if x then (if y then f.tt else f.tf) else (if y then f.ft else f.ff)

def Table.Submodular (f : Table) : Prop := f.ff+f.tt ≤ f.ft+f.tf

instance (f : Table) : Decidable f.Submodular := inferInstanceAs (Decidable (_ ≤ _))

def Table.flipLeft (f : Table) : Table := ⟨f.tf,f.tt,f.ff,f.ft⟩

theorem Table.flipLeft_eval (f : Table) (x y : Bool) :
    f.flipLeft.eval x y = f.eval (!x) y := by cases x <;> cases y <;> rfl

theorem Table.flipLeft_submodular (f : Table) :
    f.flipLeft.Submodular ↔ f.ft+f.tf ≤ f.ff+f.tt := by
  simp [Table.flipLeft,Table.Submodular,Nat.add_comm]

def price (arcs : List WeightedArc) (side : Nat → Bool) : Nat :=
  (arcs.map (fun a => a.crossing side)).sum

theorem price_append (a b : List WeightedArc) (side : Nat → Bool) :
    price (a++b) side = price a side+price b side := by
  induction a with
  | nil => simp [price]
  | cons head rest ih => simpa [price,Nat.add_assoc] using congrArg (head.crossing side+·) ih

theorem Network.price_exact (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n)
    (side : Nat → Bool) : (FiniteCapacityFlow.Network.ofArcs n arcs).cutCost side = price arcs side :=
  FiniteCapacityFlow.Network.cutCost_ofArcs n arcs bounded side

private theorem edge_uncross (a : WeightedArc) (x y : Nat → Bool) :
    a.crossing (fun i => x i && y i)+a.crossing (fun i => x i || y i) ≤ a.crossing x+a.crossing y := by
  cases xt : x a.tail <;> cases xh : x a.head <;> cases yt : y a.tail <;> cases yh : y a.head <;>
    simp [WeightedArc.crossing,xt,xh,yt,yh]

theorem price_uncross (arcs : List WeightedArc) (x y : Nat → Bool) :
    price arcs (fun i => x i && y i)+price arcs (fun i => x i || y i) ≤ price arcs x+price arcs y := by
  induction arcs with
  | nil => simp [price]
  | cons a rest ih =>
    have localBound := edge_uncross a x y
    simp only [price,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- The table is the minimum price conditional on its visible bits, up to an additive shift.
The witnesses may choose every hidden vertex independently for each visible assignment. -/
structure Represents (f : Table) (arcs : List WeightedArc) (source sink u v : Nat) : Prop where
  constants : ∃ addCut addTable : Nat,
    (∀ side, SourceSide source sink side →
      f.eval (side u) (side v)+addTable ≤ price arcs side+addCut) ∧
    (∀ a b : Bool, ∃ side, SourceSide source sink side ∧ side u = a ∧ side v = b ∧
      price arcs side+addCut = f.eval a b+addTable)

theorem Represents.submodular {f : Table} {arcs : List WeightedArc} {source sink u v : Nat}
    (model : Represents f arcs source sink u v) : f.Submodular := by
  obtain ⟨addCut,addTable,lower,exactAt⟩ := model.constants
  obtain ⟨x,xside,xu,xv,xprice⟩ := exactAt false true
  obtain ⟨y,yside,yu,yv,yprice⟩ := exactAt true false
  have both : SourceSide source sink (fun i => x i && y i) := by
    simp [SourceSide,xside.1,xside.2,yside.1,yside.2]
  have either : SourceSide source sink (fun i => x i || y i) := by
    simp [SourceSide,xside.1,xside.2,yside.1,yside.2]
  have meet := lower _ both
  have join := lower _ either
  simp only [xu,xv,yu,yv,Table.eval,Bool.false_and,Bool.and_false,Bool.false_or,Bool.or_false,ite_true,
    Bool.false_eq_true,ite_false] at meet join xprice yprice
  have cut := price_uncross arcs x y
  unfold Table.Submodular
  omega

private def Table.rowFalse (f : Table) : Nat := min f.ff f.ft
private def Table.rowTrue (f : Table) : Nat := min f.tf f.tt
private def Table.colFalse (f : Table) : Nat := min (f.ff-f.rowFalse) (f.tf-f.rowTrue)
private def Table.colTrue (f : Table) : Nat := min (f.ft-f.rowFalse) (f.tt-f.rowTrue)

private def Table.crossForward (f : Table) : Nat := f.tf-f.rowTrue-f.colFalse
private def Table.crossBackward (f : Table) : Nat := f.ft-f.rowFalse-f.colTrue

/-- Remove row and column minima, then encode the remaining off-diagonal losses.
Zero capacity terms are omitted. The construction uses no hidden vertices. -/
def Table.arcs (f : Table) (source sink u v : Nat) : List WeightedArc :=
  [⟨source,u,f.rowFalse⟩,⟨u,sink,f.rowTrue⟩,⟨source,v,f.colFalse⟩,⟨v,sink,f.colTrue⟩,
   ⟨u,v,f.crossForward⟩,⟨v,u,f.crossBackward⟩].filter fun a => 0 < a.capacity

private theorem erase_zero_price (arcs : List WeightedArc) (side : Nat → Bool) :
    price (arcs.filter fun a => 0 < a.capacity) side = price arcs side := by
  induction arcs with
  | nil => rfl
  | cons a rest ih =>
    by_cases on : 0 < a.capacity
    · simp [List.filter_cons,on,price] at ih ⊢
      rw [ih]
    · have zero : a.capacity = 0 := by omega
      simp [List.filter_cons,on,price,WeightedArc.crossing,zero] at ih ⊢
      exact ih

theorem Table.arcs_exact (f : Table) (valid : f.Submodular) (source sink u v : Nat)
    (side : Nat → Bool) (terminal : SourceSide source sink side) :
    price (f.arcs source sink u v) side = f.eval (side u) (side v) := by
  unfold Table.Submodular at valid
  unfold Table.arcs
  rw [erase_zero_price]
  cases first : side u <;> cases second : side v <;>
    simp only [price,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,WeightedArc.crossing,
      terminal.1,terminal.2,first,second,Bool.and_true,Bool.and_false,Bool.true_and,Bool.false_and,Bool.not_true,
      Bool.not_false,ite_true,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.add_zero,Table.eval] <;>
    simp only [Table.rowFalse,Table.rowTrue,Table.colFalse,Table.colTrue,Table.crossForward,Table.crossBackward] <;> omega

theorem Table.arcs_bounded (f : Table) {n source sink u v : Nat}
    (hs : source < n) (ht : sink < n) (hu : u < n) (hv : v < n) :
    ∀ a ∈ f.arcs source sink u v, a.bounded n := by
  intro a used
  have before := (List.mem_filter.mp used).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at before
  rcases before with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by assumption,by assumption⟩

theorem Table.arcs_length_le (f : Table) (source sink u v : Nat) :
    (f.arcs source sink u v).length ≤ 6 := List.length_filter_le _ _

theorem Table.representable_iff (f : Table) :
    (∃ arcs : List WeightedArc, Represents f arcs 0 1 2 3) ↔ f.Submodular := by
  constructor
  · rintro ⟨_,model⟩
    exact model.submodular
  · intro valid
    refine ⟨f.arcs 0 1 2 3,⟨0,0,?_,?_⟩⟩
    · intro side terminal
      simp [f.arcs_exact valid 0 1 2 3 side terminal]
    · intro a b
      let side := fun i : Nat => if i = 0 then true else if i = 2 then a else if i = 3 then b else false
      have terminal : SourceSide 0 1 side := by simp [SourceSide,side]
      refine ⟨side,terminal,by simp [side],by simp [side],?_⟩
      rw [f.arcs_exact valid 0 1 2 3 side terminal]
      simp [side]

end CVLab.FiniteCapacityFlow.BinaryCut

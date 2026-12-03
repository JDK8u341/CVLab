import CVLab.NamedSeparatorGlue
import CVLab.NamedBalancedFold
import CVLab.NamedSeparatorReassociation

namespace CVLab.NamedSeparatorGlue

abbrev EdgeFactors (d m : Nat) := Fin m → Fin d → Fin d → Nat

def Expression.pieceWith : (e : Expression k r m) → EdgeFactors d m → Piece d k r m
  | .empty,_ => NamedSeparatorGlue.empty d k
  | .edge s t,w => NamedSeparatorGlue.edge s t (w 0)
  | .combine a b,w => NamedSeparatorGlue.combine
      (a.pieceWith (fun i => w (i.castAdd _))) (b.pieceWith (fun i => w (i.natAdd _)))
  | .introduce a,w => NamedSeparatorGlue.introduce (a.pieceWith w)
  | .reindex a names,w => NamedSeparatorGlue.reindex (a.pieceWith w) names
  | .hide a,w => retain (a.pieceWith w)

private def withWeights (P : Piece d k r m) (weights : EdgeFactors d m) : Piece d k r m :=
  fun i => ⟨(P i).source,(P i).target,weights i⟩

private theorem Expression.pieceWith_eq (e : Expression k r m) (f : Fin d → Fin d → Nat) (w : EdgeFactors d m) :
    e.pieceWith w = withWeights (e.piece f) w := by
  induction e with
  | empty => funext i; exact i.elim0
  | edge =>
    funext i
    have zero : i = 0 := Fin.ext (by have h := i.isLt; change i.val = 0; omega)
    subst i
    rfl
  | combine a b ha hb =>
    simp only [pieceWith,piece,ha,hb]
    funext i
    cases i using Fin.addCases <;>
      simp only [NamedSeparatorGlue.combine,Fin.addCases_left,Fin.addCases_right,Edge.map,withWeights]
  | introduce e prior =>
    simp only [pieceWith,piece,prior]
    rfl
  | reindex e names prior =>
    simp only [pieceWith,piece,prior]
    rfl
  | hide e prior =>
    simp only [pieceWith,piece,prior]
    rfl

open NamedTreeCounts (Counted localCode acceptCount)

abbrev TicketTest (P : Piece d k r m) :=
  (i : Fin m) → (s t : Fin d) → Fin ((P i).weight s t) → Bool

def Witness.ports {P : Piece d k r m} {b : Fin k → Fin d} (w : Witness P b) : Fin k ⊕ Fin r → Fin d :=
  Sum.elim b w.states

def Witness.accepts {P : Piece d k r m} {b : Fin k → Fin d} (w : Witness P b) (test : TicketTest P) : Prop :=
  ∀ i, test i (w.ports (P i).source) (w.ports (P i).target) ⟨w.tickets i,w.valid i⟩ = true

private def filterWeights {P : Piece d k r m} (test : TicketTest P) : EdgeFactors d m :=
  fun i s t => acceptCount (test i s t)

private def expandTicket {P : Piece d k r m} (test : TicketTest P) {b : Fin k → Fin d}
    (w : Witness (withWeights P (filterWeights test)) b) (i : Fin m) :=
  (localCode (test i (w.ports (P i).source) (w.ports (P i).target))).unrank ⟨w.tickets i,w.valid i⟩

private def expand {P : Piece d k r m} (test : TicketTest P) {b : Fin k → Fin d}
    (w : Witness (withWeights P (filterWeights test)) b) : {w : Witness P b // w.accepts test} :=
  ⟨⟨w.states,fun i => (expandTicket test w i).val.val,fun i => (expandTicket test w i).val.isLt⟩,
    fun i => (expandTicket test w i).property⟩

private def contractTicket {P : Piece d k r m} (test : TicketTest P) {b : Fin k → Fin d}
    (w : {w : Witness P b // w.accepts test}) (i : Fin m) :=
  (localCode (test i (w.val.ports (P i).source) (w.val.ports (P i).target))).rank
    ⟨⟨w.val.tickets i,w.val.valid i⟩,w.property i⟩

private def contract {P : Piece d k r m} (test : TicketTest P) {b : Fin k → Fin d}
    (w : {w : Witness P b // w.accepts test}) : Witness (withWeights P (filterWeights test)) b :=
  ⟨w.val.states,fun i => (contractTicket test w i).val,fun i => (contractTicket test w i).isLt⟩

private theorem contract_expand {P : Piece d k r m} (test : TicketTest P) {b : Fin k → Fin d}
    (w : Witness (withWeights P (filterWeights test)) b) : contract test (expand test w) = w := by
  refine Witness.extensional (contract test (expand test w)) w rfl (funext fun i => ?_)
  exact congrArg Fin.val ((localCode (test i (w.ports (P i).source) (w.ports (P i).target))).right_inv ⟨w.tickets i,w.valid i⟩)

private theorem expand_contract {P : Piece d k r m} (test : TicketTest P) {b : Fin k → Fin d}
    (w : {w : Witness P b // w.accepts test}) : expand test (contract test w) = w := by
  apply Subtype.ext
  refine Witness.extensional (expand test (contract test w)).val w.val rfl (funext fun i => ?_)
  exact congrArg (fun j => j.val.val)
    ((localCode (test i (w.val.ports (P i).source) (w.val.ports (P i).target))).left_inv
      ⟨⟨w.val.tickets i,w.val.valid i⟩,w.property i⟩)

open NamedBalancedFold (Radix)

/-- Numeric chart semantics given a proposed assignment. Capacity is defined
    for every row, including rows with no admissible assignment. -/
def Expression.scalar {d : Nat} : Expression k r m → EdgeFactors d m → (Fin r → Fin d → Bool) →
    (Fin k → Fin d) → (Fin r → Fin d) → (Fin m → Nat) → Radix
  | .empty,_,_,_,_,_ => Radix.unit
  | .edge s t,weights,_,boundary,_,tickets => ⟨weights 0 (boundary s) (boundary t),tickets 0⟩
  | .combine a b,w,p,s,states,tickets =>
    (a.scalar (fun i => w (i.castAdd _)) (fun i v => p (i.castAdd _) v) s
      (fun i => states (i.castAdd _)) (fun i => tickets (i.castAdd _))).join
      (b.scalar (fun i => w (i.natAdd _)) (fun i v => p (i.natAdd _) v) s
        (fun i => states (i.natAdd _)) (fun i => tickets (i.natAdd _)))
  | .introduce e,w,p,s,states,tickets =>
    e.scalar w p (fun i => s i.castSucc) states tickets
  | .reindex e names,w,p,s,states,tickets =>
    e.scalar w p (s ∘ names) states tickets
  | .hide e,w,p,s,states,tickets =>
    let child next := e.scalar w (fun i v => p i.succ v) (Fin.lastCases next s) (fun i => states i.succ) tickets
    let weights (next : Fin d) := if p 0 next then (child next).capacity else 0
    ⟨WeightedChoiceCode.total d weights,WeightedChoiceCode.before weights (states 0) + (child (states 0)).rank⟩

theorem Expression.scalar_capacity_irrelevant (e : Expression k r m) (weights : EdgeFactors d m)
    (pins : (Fin r → Fin d → Bool)) (b : Fin k → Fin d) (a a' : Fin r → Fin d) (t t' : Fin m → Nat) :
    (e.scalar weights pins b a t).capacity = (e.scalar weights pins b a' t').capacity := by
  induction e with
  | empty => rfl
  | edge => rfl
  | combine p q hp hq =>
    simp only [scalar,Radix.join]
    congr 1
    · exact hp _ _ _ _ _ _ _
    · exact hq _ _ _ _ _ _ _
  | introduce p hp => exact hp _ _ _ _ _ _ _
  | reindex p names hp => exact hp _ _ _ _ _ _ _
  | hide p hp =>
    simp only [scalar]
    congr 1
    funext next
    split
    · exact hp _ _ _ _ _ _ _
    · rfl

end CVLab.NamedSeparatorGlue

namespace CVLab.NamedSeparatorGlue.VertexMasks

open NamedTreeCounts (Code Counted acceptCount unrankPair)

abbrev Pins (d r : Nat) := Fin r → Fin d → Bool

def Satisfies {P : Piece d k r m} {b : Fin k → Fin d} (pins : Pins d r) (a : Witness P b) : Prop :=
  ∀ j, pins j (a.states j) = true

structure Chart (P : Piece d k r m) (pins : Pins d r) where
  row : Vector Nat (d^k)
  code : (i : Fin (d^k)) →
    Code {w : Witness P ((boundaryCode d k).unrank i) // Satisfies pins w} (row.get i)

private theorem rowGet (f : Fin n → Nat) (i : Fin n) : (Vector.ofFn f).get i = f i :=
  Vector.getElem_ofFn i.isLt

def Chart.atBoundary {P : Piece d k r m} {pins : Pins d r} (c : Chart P pins) (b : Fin k → Fin d) :
    Counted {a : Witness P b // Satisfies pins a} :=
  let index := (boundaryCode d k).rank b
  ⟨c.row.get index,(boundaryCode d k).left_inv b ▸ c.code index⟩

/-- Keep the codec lazy so count-only routing cannot traverse its witness tree. -/
private def acceptIf (test : Bool) (count : Nat) (code : Unit → Code A count) :
    Counted {_a : A // test = true} :=
  if h : test = true then
    ⟨count,⟨fun a => (code ()).rank a.val,fun i => ⟨(code ()).unrank i,h⟩,
      fun a => Subtype.ext ((code ()).left_inv a.val),fun i => (code ()).right_inv i⟩⟩
  else Counted.empty (fun a => h a.property)

def Chart.countAtBoundary {P : Piece d k r m} {pins : Pins d r}
    (c : Chart P pins) (b : Fin k → Fin d) : Nat :=
  c.row.get ((boundaryCode d k).rank b)

private def Chart.maskedAtBoundary {P : Piece d k r m} {pins : Pins d r}
    (c : Chart P pins) (b : Fin k → Fin d) (allowed : Bool) :
    Counted {_a : {w : Witness P b // Satisfies pins w} // allowed = true} :=
  acceptIf allowed (c.countAtBoundary b) (fun _ => (c.atBoundary b).code)

private def trail (pins : Pins d (r+1)) : Pins d r := fun j => pins j.succ

private def hideStates {P : Piece d (k+1) r m} {b : Fin k → Fin d} (pins : Pins d (r+1))
    (c : Chart P (trail pins)) :
    Counted {a : Witness (retain P) b // Satisfies pins a} :=
  let choice (s : Fin d) := c.maskedAtBoundary (Fin.lastCases s b) (pins 0 s)
  let code := Code.choice fun s => (choice s).code
  ⟨WeightedChoiceCode.total d (fun s => (choice s).count),
    code.transport
      (fun ⟨s,a⟩ => ⟨hide P ⟨s,a.val.val⟩,fun j => by
        cases j using Fin.cases
        · exact a.property
        · rename_i j
          simpa only [hide,Fin.cases_succ] using a.val.property j⟩)
      (fun a =>
        let parts := expose P a.val
        ⟨parts.1,⟨⟨parts.2,fun j => a.property j.succ⟩,a.property 0⟩⟩)
      (fun ⟨s,a⟩ => by
        have own := expose_hide P (⟨s,a.val.val⟩ : retainedWitness P b)
        have eq (x : retainedWitness P b)
            (px : Satisfies (trail pins) x.2) (hx : pins 0 x.1 = true)
            (y : retainedWitness P b)
            (py : Satisfies (trail pins) y.2) (hy : pins 0 y.1 = true)
            (same : x = y) :
            (⟨x.1,⟨⟨x.2,px⟩,hx⟩⟩ : (s : Fin d) × {a : {w : Witness P (Fin.lastCases s b) //
              Satisfies (trail pins) w} // pins 0 s = true}) = ⟨y.1,⟨⟨y.2,py⟩,hy⟩⟩ := by
          cases same
          rfl
        exact eq _ _ _ _ _ _ own)
      (fun a => Subtype.ext (hide_expose P a.val))⟩

/-- A hidden name's own mask is charged at the projection that binds it. -/
def Chart.hide {P : Piece d (k+1) r m} (pins : Pins d (r+1)) (c : Chart P (trail pins)) :
    Chart (retain P) pins :=
  let entry := fun i => hideStates (b := (boundaryCode d k).unrank i) pins c
  let row := Vector.ofFn fun i => (entry i).count
  ⟨row,fun i => (rowGet _ i).symm ▸ (entry i).code⟩

private def leftPins (r' : Nat) (pins : Pins d (r+r')) : Pins d r :=
  fun i => pins (i.castAdd r')

private def rightPins (r : Nat) (pins : Pins d (r+r')) : Pins d r' :=
  fun i => pins (i.natAdd r)

private def glueMasked {A : Piece d k r m} {B : Piece d k r' m'} {b : Fin k → Fin d}
    (pins : Pins d (r+r'))
    (data : {a : Witness A b // Satisfies (leftPins r' pins) a} ×
      {a : Witness B b // Satisfies (rightPins r pins) a}) :
    {a : Witness (combine A B) b // Satisfies pins a} :=
  ⟨glue A B (data.1.val,data.2.val),fun i => by
    cases i using Fin.addCases with
    | left j => simpa only [glue,Fin.addCases_left] using data.1.property j
    | right j => simpa only [glue,Fin.addCases_right] using data.2.property j⟩

def splitMasked {A : Piece d k r m} {B : Piece d k r' m'} {b : Fin k → Fin d}
    (pins : Pins d (r+r'))
    (data : {a : Witness (combine A B) b // Satisfies pins a}) :
    {a : Witness A b // Satisfies (leftPins r' pins) a} ×
      {a : Witness B b // Satisfies (rightPins r pins) a} :=
  let sides := split A B data.val
  (⟨sides.1,fun i => data.property (i.castAdd r')⟩,⟨sides.2,fun i => data.property (i.natAdd r)⟩)

private theorem split_glue_mask {A : Piece d k r m} {B : Piece d k r' m'} {b : Fin k → Fin d}
    (pins : Pins d (r+r'))
    (data : {a : Witness A b // Satisfies (leftPins r' pins) a} ×
      {a : Witness B b // Satisfies (rightPins r pins) a}) :
    splitMasked pins (glueMasked pins data) = data := by
  have h := split_glue A B (data.1.val,data.2.val)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

private theorem glue_split_mask {A : Piece d k r m} {B : Piece d k r' m'} {b : Fin k → Fin d}
    (pins : Pins d (r+r')) (data : {a : Witness (combine A B) b // Satisfies pins a}) :
    glueMasked pins (splitMasked pins data) = data :=
  Subtype.ext (glue_split A B data.val)

def Chart.combine {A : Piece d k r m} {B : Piece d k r' m'} (pins : Pins d (r+r'))
    (left : Chart A (leftPins r' pins)) (right : Chart B (rightPins r pins)) :
    Chart (combine A B) pins :=
  let row := Vector.ofFn fun i => left.row.get i * right.row.get i
  ⟨row,fun i =>
    let joined := (left.code i).product (right.code i)
    (rowGet _ i).symm ▸ joined.transport (glueMasked pins) (splitMasked pins)
      (split_glue_mask pins) (glue_split_mask pins)⟩

/-- The capacity and zero-based rank for an assignment at a fixed boundary row. -/
def Chart.score {P : Piece d k r m} {pins : Pins d r} (chart : Chart P pins) (row : Fin (d^k))
    (witness : {w : Witness P ((boundaryCode d k).unrank row) // Satisfies pins w}) : NamedBalancedFold.Radix :=
  ⟨chart.row.get row,((chart.code row).rank witness).val⟩

theorem Chart.combine_score {A : Piece d k r m} {B : Piece d k r' m'}
    (pins : Pins d (r+r')) (left : Chart A (leftPins r' pins)) (right : Chart B (rightPins r pins))
    (row : Fin (d^k))
    (witness : {w : Witness (NamedSeparatorGlue.combine A B) ((boundaryCode d k).unrank row) // Satisfies pins w}) :
    (left.combine pins right).score row witness =
      (left.score row (splitMasked pins witness).1).join (right.score row (splitMasked pins witness).2) := by
  unfold Chart.score Chart.combine
  simp only [NamedTreeCounts.rank_cast,NamedBalancedFold.Radix.join,Code.transport, Code.product,
    NamedTreeCounts.rankPair,Fin.cast,Fin.val_mk,rowGet]

private theorem split_associated_left {A : Piece d k a x} {B : Piece d k b y} {C : Piece d k c z}
    {boundary : Fin k → Fin d} (w : Witness (NamedSeparatorGlue.combine (NamedSeparatorGlue.combine A B) C) boundary) :
    (split A (NamedSeparatorGlue.combine B C) (associateWitness A B C w)).1 =
      (split A B (split (NamedSeparatorGlue.combine A B) C w).1).1 := by
  simp only [associateWitness,split_glue]

private theorem split_associated_middle {A : Piece d k a x} {B : Piece d k b y} {C : Piece d k c z}
    {boundary : Fin k → Fin d} (w : Witness (NamedSeparatorGlue.combine (NamedSeparatorGlue.combine A B) C) boundary) :
    (split B C (split A (NamedSeparatorGlue.combine B C) (associateWitness A B C w)).2).1 =
      (split A B (split (NamedSeparatorGlue.combine A B) C w).1).2 := by
  simp only [associateWitness,split_glue]

private theorem split_associated_right {A : Piece d k a x} {B : Piece d k b y} {C : Piece d k c z}
    {boundary : Fin k → Fin d} (w : Witness (NamedSeparatorGlue.combine (NamedSeparatorGlue.combine A B) C) boundary) :
    (split B C (split A (NamedSeparatorGlue.combine B C) (associateWitness A B C w)).2).2 =
      (split (NamedSeparatorGlue.combine A B) C w).2 := by
  simp only [associateWitness,split_glue]

private theorem Chart.score_castPins {P : Piece d k r m} {left right : Pins d r}
    (same : left = right) (c : Chart P left) (row : Fin (d^k))
    (a : {w : Witness P ((boundaryCode d k).unrank row) // Satisfies right w})
    (b : {w : Witness P ((boundaryCode d k).unrank row) // Satisfies left w})
    (values : a.val = b.val) : (same ▸ c : Chart P right).score row a = c.score row b := by
  cases same
  rw [Subtype.ext values]

/-- The same three masked factors have equal ordered rank after a rotation.
    This uses the same private-name slots and the same local witnesses. -/
theorem Chart.combine_assoc_score {A : Piece d k a x} {B : Piece d k b y} {C : Piece d k c z}
    (outer : Pins d (a+(b+c)))
    (first : Chart A (leftPins (b+c) outer))
    (second : Chart B (leftPins c (rightPins a outer))) (third : Chart C (rightPins b (rightPins a outer)))
    (row : Fin (d^k))
    (w : Witness (NamedSeparatorGlue.combine (NamedSeparatorGlue.combine A B) C) ((boundaryCode d k).unrank row))
    (oldMask : Satisfies (fun i => outer (Fin.cast (Nat.add_assoc a b c) i)) w) :
    let old := fun i : Fin ((a+b)+c) => outer (Fin.cast (Nat.add_assoc a b c) i)
    let oldFirst : Chart A (leftPins b (leftPins c old)) := first
    let oldSecond : Chart B (rightPins a (leftPins c old)) := second
    let oldThird : Chart C (rightPins (a+b) old) := (show rightPins b (rightPins a outer) = rightPins (a+b) old by
      funext i state
      exact congrArg (fun j => outer j state) (Fin.ext ((Nat.add_assoc a b i.val).symm))) ▸ third
    let rightWitness := associateWitness A B C w
    let rightMask : Satisfies outer rightWitness := fun i => by
      rw [associateWitness_states]
      have same : Fin.cast (Nat.add_assoc a b c) (Fin.cast (Nat.add_assoc a b c).symm i) = i := Fin.ext rfl
      have checked := oldMask (Fin.cast (Nat.add_assoc a b c).symm i)
      change outer (Fin.cast (Nat.add_assoc a b c) (Fin.cast (Nat.add_assoc a b c).symm i)) _ = true at checked
      simpa only [same] using checked
    ((oldFirst.combine (leftPins c old) oldSecond).combine old oldThird).score row ⟨w,oldMask⟩ =
      (first.combine outer (second.combine (rightPins a outer) third)).score row ⟨rightWitness,rightMask⟩ := by
  dsimp only
  simp only [Chart.combine_score]
  rw [NamedBalancedFold.Radix.join_assoc]
  congr 1
  · apply congrArg (first.score row)
    apply Subtype.ext
    exact (split_associated_left w).symm
  · congr 1
    · apply congrArg (second.score row)
      apply Subtype.ext
      exact (split_associated_middle w).symm
    · apply Chart.score_castPins
      exact (split_associated_right w).symm

private def vacuous {P : Piece d k 0 m} (pins : Pins d 0) (c : Catalog P) : Chart P pins :=
  ⟨c.row,fun i => (c.code i).transport
    (fun data => ⟨data,fun j => j.elim0⟩) Subtype.val (fun _ => rfl) (fun _ => rfl)⟩

def Chart.reindex {P : Piece d k r m} {pins : Pins d r} (c : Chart P pins) (names : Fin k → Fin l) :
    Chart (reindex P names) pins :=
  let outer (i : Fin (d^l)) := (boundaryCode d l).unrank i ∘ names
  let row := Vector.ofFn fun i => c.countAtBoundary (outer i)
  ⟨row,fun i => (rowGet _ i).symm ▸ (c.atBoundary (outer i)).code.transport
    (fun w => ⟨mapWitness names w.val,w.property⟩) (fun w => ⟨unmapWitness names w.val,w.property⟩)
    (fun _ => rfl) (fun _ => rfl)⟩

def Chart.introduce {P : Piece d k r m} {pins : Pins d r} (c : Chart P pins) :
    Chart (introduce P) pins := c.reindex Fin.castSucc

def compile : (e : Expression k r m) → (weights : EdgeFactors d m) → (pins : Pins d r) → Chart (e.pieceWith weights) pins
  | .empty,_,pins => vacuous pins (Catalog.empty d k)
  | .edge a b,weights,pins => vacuous pins (Catalog.edge a b (weights 0))
  | .combine a b,weights,pins => Chart.combine pins
      (compile a (fun i => weights (i.castAdd _)) (leftPins _ pins))
      (compile b (fun i => weights (i.natAdd _)) (rightPins _ pins))
  | .introduce e,weights,pins => (compile e weights pins).introduce
  | .reindex e names,weights,pins => (compile e weights pins).reindex names
  | .hide e,weights,pins => (compile e weights (trail pins)).hide pins


def Chart.scoreAt {P : Piece d k r m} {pins : Pins d r} (chart : Chart P pins) (b : Fin k → Fin d)
    (witness : {w : Witness P b // Satisfies pins w}) : NamedBalancedFold.Radix :=
  let row := chart.atBoundary b
  ⟨row.count,(row.code.rank witness).val⟩

private theorem code_rank_boundary {P : Piece d k r m} {pins : Pins d r} {b₁ b₂ : Fin k → Fin d}
    (same : b₁ = b₂) (code : Code {w : Witness P b₁ // Satisfies pins w} c)
    (w : {w : Witness P b₂ // Satisfies pins w}) :
    ((same ▸ code : Code {w : Witness P b₂ // Satisfies pins w} c).rank w).val =
      (code.rank (same.symm ▸ w)).val := by
  cases same
  rfl

private theorem Chart.scoreAt_boundary {P : Piece d k r m} {pins : Pins d r} (c : Chart P pins)
    (b : Fin k → Fin d) (i : Fin (d^k)) (same : (boundaryCode d k).unrank i = b)
    (w : {w : Witness P ((boundaryCode d k).unrank i) // Satisfies pins w}) :
    c.scoreAt b (same ▸ w) = c.score i w := by
  have index : (boundaryCode d k).rank b = i := by rw [← same,Code.right_inv]
  unfold scoreAt Chart.atBoundary score
  dsimp only
  simp only [code_rank_boundary]
  have compare (j : Fin (d^k)) (sameKey : j = i) (pr : (boundaryCode d k).unrank j = b) :
      (NamedBalancedFold.Radix.mk (c.row.get j) ((c.code j).rank (pr.symm ▸ same ▸ w)).val) =
      (NamedBalancedFold.Radix.mk (c.row.get i) ((c.code i).rank w).val) := by
    subst j
    have back : (pr.symm ▸ same ▸ w :
        {w : Witness P ((boundaryCode d k).unrank i) // Satisfies pins w}) = w := by
      cases same
      rfl
    rw [back]
  exact compare _ index ((boundaryCode d k).left_inv b)

private theorem cast_back {A : Type} {F : A → Sort _} {a b : A} (h : a = b) (w : F b) :
    (h ▸ h.symm ▸ w : F b) = w := by
  cases h
  rfl

private theorem splitMasked_cast_left {A : Piece d k r m} {B : Piece d k s l}
    (pins : Pins d (r+s)) {a b : Fin k → Fin d} (h : a = b)
    (w : {w : Witness (NamedSeparatorGlue.combine A B) a // Satisfies pins w}) :
    (splitMasked pins (h ▸ w : {w : Witness (NamedSeparatorGlue.combine A B) b // Satisfies pins w})).1 =
      (h ▸ (splitMasked pins w).1 : {w : Witness A b // Satisfies (leftPins s pins) w}) := by
  cases h
  rfl

private theorem splitMasked_cast_right {A : Piece d k r m} {B : Piece d k s l}
    (pins : Pins d (r+s)) {a b : Fin k → Fin d} (h : a = b)
    (w : {w : Witness (NamedSeparatorGlue.combine A B) a // Satisfies pins w}) :
    (splitMasked pins (h ▸ w : {w : Witness (NamedSeparatorGlue.combine A B) b // Satisfies pins w})).2 =
      (h ▸ (splitMasked pins w).2 : {w : Witness B b // Satisfies (rightPins r pins) w}) := by
  cases h
  rfl

private theorem Chart.scoreAt_combine {A : Piece d k r m} {B : Piece d k s l}
    (pins : Pins d (r+s)) (p : Chart A (leftPins s pins)) (q : Chart B (rightPins r pins))
    (b : Fin k → Fin d) (w : {w : Witness (NamedSeparatorGlue.combine A B) b // Satisfies pins w}) :
    (p.combine pins q).scoreAt b w =
      (p.scoreAt b (splitMasked pins w).1).join (q.scoreAt b (splitMasked pins w).2) := by
  let key := (boundaryCode d k).rank b
  have h := (boundaryCode d k).left_inv b
  let original : {w : Witness (NamedSeparatorGlue.combine A B) ((boundaryCode d k).unrank key) //
      Satisfies pins w} := h.symm ▸ w
  have back : (h ▸ original : {w : Witness (NamedSeparatorGlue.combine A B) b // Satisfies pins w}) = w :=
    cast_back (F := fun boundary => {z : Witness (NamedSeparatorGlue.combine A B) boundary // Satisfies pins z}) h w
  calc
    _ = (p.combine pins q).scoreAt b (h ▸ original) := by rw [back]
    _ = _ := by
      rw [← back,splitMasked_cast_left,splitMasked_cast_right,scoreAt_boundary _ _ _ h,
        scoreAt_boundary _ _ _ h,scoreAt_boundary _ _ _ h,Chart.combine_score]

private def Chart.fromEntries {P : Piece d k r m} {pins : Pins d r}
    (entries : (b : Fin k → Fin d) → Counted {w : Witness P b // Satisfies pins w}) : Chart P pins :=
  let entry (i : Fin (d^k)) := entries ((boundaryCode d k).unrank i)
  let row := Vector.ofFn fun i => (entry i).count
  ⟨row,fun i => (rowGet _ i).symm ▸ (entry i).code⟩

private theorem Chart.fromEntries_score {P : Piece d k r m} {pins : Pins d r}
    (entries : (b : Fin k → Fin d) → Counted {w : Witness P b // Satisfies pins w}) (b : Fin k → Fin d)
    (w : {w : Witness P b // Satisfies pins w}) :
    (Chart.fromEntries entries).scoreAt b w = ⟨(entries b).count,((entries b).code.rank w).val⟩ := by
  let i := (boundaryCode d k).rank b
  have h := (boundaryCode d k).left_inv b
  let prior : {w : Witness P ((boundaryCode d k).unrank i) // Satisfies pins w} := h.symm ▸ w
  have back : (h ▸ prior : {w : Witness P b // Satisfies pins w}) = w :=
    cast_back (F := fun boundary => {z : Witness P boundary // Satisfies pins z}) h w
  have changeEntry (a b : Fin k → Fin d) (same : a = b) (w : {w : Witness P b // Satisfies pins w}) :
      (NamedBalancedFold.Radix.mk (entries a).count ((entries a).code.rank (same.symm ▸ w)).val) =
        ⟨(entries b).count,((entries b).code.rank w).val⟩ := by
    cases same
    rfl
  calc
    _ = (Chart.fromEntries entries).scoreAt b (h ▸ prior) := by rw [back]
    _ = (Chart.fromEntries entries).score i prior := scoreAt_boundary _ _ _ h _
    _ = _ := by
      simp only [Chart.fromEntries,Chart.score,NamedTreeCounts.rank_cast,Fin.cast,rowGet]
      exact changeEntry _ _ h w

theorem acceptIf_count (test : Bool) (n : Nat) (code : Unit → Code A n) :
    (acceptIf test n code).count = if test then n else 0 := by cases test <;> rfl

theorem acceptIf_rank (test : Bool) (n : Nat) (code : Unit → Code A n)
    (a : {_a : A // test = true}) :
    ((acceptIf test n code).code.rank a).val = ((code ()).rank a.val).val := by
  cases test with
  | false => exact False.elim (Bool.noConfusion a.property)
  | true => rfl

theorem Chart.countAt_hide {P : Piece d (k+1) r m} (pins : Pins d (r+1)) (c : Chart P (trail pins))
    (b : Fin k → Fin d) :
    (c.hide pins).countAtBoundary b = WeightedChoiceCode.total d
      (fun s => if pins 0 s then c.countAtBoundary (Fin.lastCases s b) else 0) := by
  unfold Chart.hide Chart.countAtBoundary
  rw [rowGet]
  simp only [hideStates,Chart.maskedAtBoundary,acceptIf_count,Chart.countAtBoundary,Code.left_inv]

private theorem Chart.scoreAt_hide {P : Piece d (k+1) r m} (pins : Pins d (r+1)) (c : Chart P (trail pins))
    (b : Fin k → Fin d) (w : {w : Witness (retain P) b // Satisfies pins w}) :
    (c.hide pins).scoreAt b w =
      let chosen := expose P w.val
      let counts := fun s => if pins 0 s then c.countAtBoundary (Fin.lastCases s b) else 0
      let localScore := c.scoreAt (Fin.lastCases chosen.1 b) ⟨chosen.2,by
        intro j
        change pins j.succ (w.val.states j.succ) = true
        exact w.property j.succ⟩
      ⟨WeightedChoiceCode.total d counts,WeightedChoiceCode.before counts chosen.1 + localScore.rank⟩ := by
  change (Chart.fromEntries (fun _ => hideStates pins c)).scoreAt b w = _
  rw [Chart.fromEntries_score]
  simp only [hideStates,Code.transport,Code.choice,WeightedChoiceCode.encode_val,Chart.maskedAtBoundary,acceptIf_count,
    acceptIf_rank,Chart.scoreAt]

private theorem Chart.scoreAt_reindex {P : Piece d k r m} {pins : Pins d r} (c : Chart P pins) (names : Fin k → Fin l)
    (b : Fin l → Fin d) (w : {w : Witness (NamedSeparatorGlue.reindex P names) b // Satisfies pins w}) :
    (c.reindex names).scoreAt b w = c.scoreAt (b ∘ names) ⟨unmapWitness names w.val,w.property⟩ := by
  let entries (b : Fin l → Fin d) :=
    (c.atBoundary (b ∘ names)).transport
      (fun w => ⟨mapWitness names w.val,w.property⟩)
      (fun (w : {w : Witness (NamedSeparatorGlue.reindex P names) b // Satisfies pins w}) =>
        ⟨unmapWitness names w.val,w.property⟩) (fun _ => rfl) (fun _ => rfl)
  change (Chart.fromEntries entries).scoreAt b w = _
  rw [Chart.fromEntries_score]
  rfl


private theorem Chart.countAt_combine {A : Piece d k r m} {B : Piece d k s l}
    (pins : Pins d (r+s)) (a : Chart A (leftPins s pins)) (b : Chart B (rightPins r pins))
    (outer : Fin k → Fin d) :
    (a.combine pins b).countAtBoundary outer = a.countAtBoundary outer * b.countAtBoundary outer :=
  Vector.getElem_ofFn ((boundaryCode d k).rank outer).isLt

private theorem Chart.countAt_reindex {P : Piece d k r m} {pins : Pins d r} (c : Chart P pins)
    (names : Fin k → Fin l) (b : Fin l → Fin d) :
    (c.reindex names).countAtBoundary b = c.countAtBoundary (b ∘ names) := by
  unfold Chart.countAtBoundary Chart.reindex
  rw [rowGet]
  dsimp only
  rw [Code.left_inv]
  rfl

private theorem scoreAt_empty (pins : Pins d 0) (b : Fin k → Fin d)
    (w : {w : Witness (empty d k) b // Satisfies pins w}) :
    (vacuous pins (Catalog.empty d k)).scoreAt b w = NamedBalancedFold.Radix.unit := by
  let i := (boundaryCode d k).rank b
  have cap : (vacuous pins (Catalog.empty d k)).row.get i = 1 :=
    Vector.getElem_replicate i.isLt
  let rank := ((vacuous pins (Catalog.empty d k)).atBoundary b).code.rank w
  have total : ((vacuous pins (Catalog.empty d k)).atBoundary b).count = 1 := cap
  have bound := rank.isLt
  have zero : rank.val = 0 := by omega
  change NamedBalancedFold.Radix.mk ((vacuous pins (Catalog.empty d k)).atBoundary b).count rank.val = _
  exact congrArg (fun pair : Nat × Nat => NamedBalancedFold.Radix.mk pair.1 pair.2)
    (Prod.ext (x := (_,rank.val)) (y := (1,0)) total zero)

private theorem scoreAt_edge (s t : Fin k) (w : Fin d → Fin d → Nat) (pins : Pins d 0) (b : Fin k → Fin d)
    (a : {z : Witness (edge s t w) b // Satisfies pins z}) :
    (vacuous pins (Catalog.edge s t w)).scoreAt b a = ⟨w (b s) (b t),a.val.tickets 0⟩ := by
  let i := (boundaryCode d k).rank b
  have h := (boundaryCode d k).left_inv b
  let prior : {z : Witness (edge s t w) ((boundaryCode d k).unrank i) // Satisfies pins z} := h.symm ▸ a
  have back : (h ▸ prior : {z : Witness (edge s t w) b // Satisfies pins z}) = a :=
    cast_back (F := fun boundary => {z : Witness (edge s t w) boundary // Satisfies pins z}) h a
  have ticket (x y : Fin k → Fin d) (eq : x = y) (z : {a : Witness (edge s t w) y // Satisfies pins a}) :
      ((eq.symm ▸ z : {a : Witness (edge s t w) x // Satisfies pins a}).val.tickets 0) = z.val.tickets 0 := by
    cases eq
    rfl
  calc
    _ = (vacuous pins (Catalog.edge s t w)).scoreAt b (h ▸ prior) := by rw [back]
    _ = (vacuous pins (Catalog.edge s t w)).score i prior := Chart.scoreAt_boundary _ _ _ h _
    _ = _ := by
      unfold Chart.score vacuous Catalog.edge
      dsimp only
      simp only [NamedTreeCounts.rank_cast,Code.transport,Fin.cast,rowGet]
      change NamedBalancedFold.Radix.mk (w ((boundaryCode d k).unrank i s) ((boundaryCode d k).unrank i t))
        (prior.val.tickets 0) = _
      have capacity := congrArg (fun b => w (b s) (b t)) h
      exact congrArg (fun pair : Nat × Nat => NamedBalancedFold.Radix.mk pair.1 pair.2)
        (Prod.ext (x := (_,prior.val.tickets 0)) (y := (_,a.val.tickets 0)) capacity (ticket _ _ h a))

theorem compile_scalar_capacity (e : Expression k r m) (weights : EdgeFactors d m)
    (pins : Pins d r) (b : Fin k → Fin d) (states : Fin r → Fin d) (tickets : Fin m → Nat) :
    (e.scalar weights pins b states tickets).capacity = (compile e weights pins).countAtBoundary b := by
  induction e with
  | empty => exact (Vector.getElem_replicate ((boundaryCode d _).rank b).isLt).symm
  | edge s t =>
    simp only [Expression.scalar,compile,Chart.countAtBoundary,vacuous,Catalog.edge,rowGet,Code.left_inv]
  | combine a b ha hb =>
    simp only [Expression.scalar,NamedBalancedFold.Radix.join,compile,Chart.countAt_combine,ha,hb,leftPins,rightPins]
    rfl
  | introduce e he =>
    simp only [Expression.scalar,compile,Chart.introduce,Chart.countAt_reindex]
    apply he
  | reindex e names he =>
    simp only [Expression.scalar,compile,Chart.countAt_reindex]
    apply he
  | hide e he =>
    simp only [Expression.scalar,compile,Chart.countAt_hide]
    congr 1
    funext x
    split
    · apply he
    · rfl

theorem compile_scalar (e : Expression k r m) (weights : EdgeFactors d m)
    (pins : Pins d r) (b : Fin k → Fin d) (w : {w : Witness (e.pieceWith weights) b // Satisfies pins w}) :
    e.scalar weights pins b w.val.states w.val.tickets = (compile e weights pins).scoreAt b w := by
  induction e with
  | empty => exact (scoreAt_empty pins b w).symm
  | edge s t => exact (scoreAt_edge s t (weights 0) pins b w).symm
  | combine a b ha hb =>
    rw [compile,Chart.scoreAt_combine]
    dsimp only [Expression.scalar]
    congr 1
    · exact ha _ _ _ (splitMasked pins w).1
    · exact hb _ _ _ (splitMasked pins w).2
  | introduce e he =>
    exact (he _ _ _ ⟨unmapWitness Fin.castSucc w.val,w.property⟩).trans
      (Chart.scoreAt_reindex (compile e weights pins) Fin.castSucc b w).symm
  | reindex e names he =>
    exact (he _ _ _ ⟨unmapWitness names w.val,w.property⟩).trans
      (Chart.scoreAt_reindex (compile e weights pins) names b w).symm
  | hide e he =>
    rw [compile,Chart.scoreAt_hide]
    let choice := expose (e.pieceWith weights) w.val
    let child (next : Fin d) := e.scalar weights (trail pins) (Fin.lastCases next b)
      (fun i => w.val.states i.succ) w.val.tickets
    have equalCounts : (fun next => if pins 0 next then (child next).capacity else 0) =
        fun next => if pins 0 next then (compile e weights (trail pins)).countAtBoundary (Fin.lastCases next b) else 0 := by
      funext next
      rw [compile_scalar_capacity]
    have allowed : Satisfies (trail pins) choice.2 := by
      intro j
      exact w.property j.succ
    have equalRank := congrArg NamedBalancedFold.Radix.rank
      (he weights (trail pins) (Fin.lastCases choice.1 b) ⟨choice.2,allowed⟩)
    change (⟨WeightedChoiceCode.total d (fun next => if pins 0 next then (child next).capacity else 0),
      WeightedChoiceCode.before (fun next => if pins 0 next then (child next).capacity else 0) choice.1 +
      (child choice.1).rank⟩ : NamedBalancedFold.Radix) = _
    rw [equalCounts]
    have rank : (child choice.1).rank = _ := equalRank
    rw [rank]

private theorem unrank_cast {n m : Nat} (codec : Code A n) (same : n = m) (i : Fin m) :
    (same ▸ codec : Code A m).unrank i = codec.unrank (Fin.cast same.symm i) := by
  cases same
  rfl

abbrev Port (r m : Nat) := Fin r ⊕ Fin m

def portValue {P : Piece d k r m} {b : Fin k → Fin d} (w : Witness P b) : Port r m → Nat
  | .inl i => (w.states i).val
  | .inr i => w.tickets i

structure PathChart {P : Piece d k r m} (pins : Pins d r) where
  chart : Chart P pins
  read : (i : Fin (d^k)) → Fin (chart.row.get i) → Port r m → Nat
  read_exact : ∀ i key p, read i key p = portValue ((chart.code i).unrank key).val p

private theorem joinedCount {A : Piece d k r m} {B : Piece d k r' m'}
    {pins : Pins d (r+r')} (left : PathChart (P := A) (fun i => pins (i.castAdd r')))
    (right : PathChart (P := B) (fun i => pins (i.natAdd r))) (i : Fin (d^k)) :
    (left.chart.combine pins right.chart).row.get i = left.chart.row.get i * right.chart.row.get i :=
  Vector.getElem_ofFn i.isLt

def PathChart.join {A : Piece d k r m} {B : Piece d k r' m'} (pins : Pins d (r+r'))
    (left : PathChart (P := A) (fun i => pins (i.castAdd r')))
    (right : PathChart (P := B) (fun i => pins (i.natAdd r))) :
    PathChart (P := combine A B) pins :=
  let compiled := left.chart.combine pins right.chart
  let portion i (key : Fin (compiled.row.get i)) := unrankPair (Fin.cast (joinedCount left right i) key)
  ⟨compiled,fun i key p =>
    let parts := portion i key
    match p with
    | .inl j => Fin.addCases (fun loc => left.read i parts.1 (.inl loc))
        (fun loc => right.read i parts.2 (.inl loc)) j
    | .inr j => Fin.addCases (fun loc => left.read i parts.1 (.inr loc))
        (fun loc => right.read i parts.2 (.inr loc)) j,
    fun i key p => by
      cases p with
      | inl j =>
        cases j using Fin.addCases with
        | left loc =>
          simp only [Fin.addCases_left,left.read_exact]
          simp only [compiled,Chart.combine,unrank_cast,Code.transport,Code.product,portValue,glue,Fin.addCases_left]
          change _ = (Fin.addCases (motive := fun _ => Fin d)
            ((left.chart.code i).unrank (portion i key).1).val.states
            ((right.chart.code i).unrank (portion i key).2).val.states
              (loc.castAdd r')).val
          rw [Fin.addCases_left]
        | right loc =>
          simp only [Fin.addCases_right,right.read_exact]
          simp only [compiled,Chart.combine,unrank_cast,Code.transport,Code.product,portValue,glue,Fin.addCases_right]
          change _ = (Fin.addCases (motive := fun _ => Fin d)
            ((left.chart.code i).unrank (portion i key).1).val.states
            ((right.chart.code i).unrank (portion i key).2).val.states
              (loc.natAdd r)).val
          rw [Fin.addCases_right]
      | inr j =>
        cases j using Fin.addCases with
        | left loc =>
          simp only [Fin.addCases_left,left.read_exact]
          simp only [compiled,Chart.combine,unrank_cast,Code.transport,Code.product,portValue,glue,Fin.addCases_left]
          change _ = (Fin.addCases (motive := fun _ => Nat)
            ((left.chart.code i).unrank (portion i key).1).val.tickets
            ((right.chart.code i).unrank (portion i key).2).val.tickets
              (loc.castAdd m'))
          rw [Fin.addCases_left]
        | right loc =>
          simp only [Fin.addCases_right,right.read_exact]
          simp only [compiled,Chart.combine,unrank_cast,Code.transport,Code.product,portValue,glue,Fin.addCases_right]
          change _ = (Fin.addCases (motive := fun _ => Nat)
            ((left.chart.code i).unrank (portion i key).1).val.tickets
            ((right.chart.code i).unrank (portion i key).2).val.tickets
              (loc.natAdd m))
          rw [Fin.addCases_right]⟩

private theorem portValue_cast {P : Piece d k r m} {a b : Fin k → Fin d} {pins : Pins d r}
    (same : a = b) (codec : Code {z : Witness P a // Satisfies pins z} capacity)
    (key : Fin capacity) (p : Port r m) :
    portValue ((same ▸ codec : Code {z : Witness P b // Satisfies pins z} capacity).unrank key).val p =
      portValue (codec.unrank key).val p := by
  cases same
  rfl

private theorem portValue_map {P : Piece d k r m} {b : Fin l → Fin d}
    (names : Fin k → Fin l) (w : Witness P (b ∘ names)) (p : Port r m) :
    portValue (mapWitness names w) p = portValue w p := by
  cases p <;> rfl

def PathChart.reindex {P : Piece d k r m} {pins : Pins d r}
    (child : PathChart (P := P) pins) (names : Fin k → Fin l) :
    PathChart (P := NamedSeparatorGlue.reindex P names) pins :=
  let compiled := child.chart.reindex names
  let old (i : Fin (d^l)) := (boundaryCode d k).rank ((boundaryCode d l).unrank i ∘ names)
  have count (i : Fin (d^l)) : compiled.row.get i = child.chart.row.get (old i) :=
    Vector.getElem_ofFn i.isLt
  ⟨compiled,fun i key p => child.read (old i) (Fin.cast (count i) key) p, fun i key p => by
    dsimp only
    rw [child.read_exact]
    simp only [compiled,Chart.reindex,unrank_cast,Code.transport,Chart.atBoundary,portValue_map,portValue_cast]
    rfl⟩

private def acceptedOrdinal (test : Bool) (count : Nat) (code : Unit → Code A count)
    (key : Fin (acceptIf test count code).count) : Fin count :=
  if h : test = true then Fin.cast (by simp [acceptIf,h]) key
  else False.elim (by have bound := key.isLt; simp [acceptIf,h,Counted.empty] at bound)

private theorem acceptedOrdinal_exact (test : Bool) (count : Nat) (code : Unit → Code A count)
    (key : Fin (acceptIf test count code).count) :
    ((acceptIf test count code).code.unrank key).val = (code ()).unrank (acceptedOrdinal test count code key) := by
  cases test
  · exact key.elim0
  · rfl

def PathChart.hide {P : Piece d (k+1) r m} (pins : Pins d (r+1))
    (child : PathChart (P := P) (trail pins)) : PathChart (P := retain P) pins :=
  let compiled := child.chart.hide pins
  let old (i : Fin (d^k)) (s : Fin d) := Fin.lastCases s ((boundaryCode d k).unrank i)
  let choice i s := child.chart.maskedAtBoundary (old i s) (pins 0 s)
  let counts i := fun s => (choice i s).count
  have count (i : Fin (d^k)) : compiled.row.get i = WeightedChoiceCode.total d (counts i) :=
    Vector.getElem_ofFn i.isLt
  let select (i : Fin (d^k)) (key : Fin (compiled.row.get i)) :=
    WeightedChoiceCode.decode (counts i) (Fin.cast (count i) key)
  ⟨compiled,fun i key p =>
    let selected := select i key
    let next := (boundaryCode d (k+1)).rank (old i selected.1)
    let ordinal := acceptedOrdinal (pins 0 selected.1) (child.chart.countAtBoundary (old i selected.1))
      (fun _ => (child.chart.atBoundary (old i selected.1)).code) selected.2
    match p with
    | .inl ⟨0,_⟩ => selected.1.val
    | .inl ⟨j+1,hj⟩ => child.read next ordinal (.inl ⟨j,Nat.lt_of_succ_lt_succ hj⟩)
    | .inr loc => child.read next ordinal (.inr loc),
    fun i key p => by
      cases p with
      | inl loc =>
        cases loc using Fin.cases with
        | zero =>
          simp only [Fin.cases_zero,compiled,Chart.hide,unrank_cast,hideStates,Code.transport,Code.choice,portValue,NamedSeparatorGlue.hide]
          rfl
        | succ loc =>
          simp only [Fin.cases_succ,child.read_exact,compiled,Chart.hide,unrank_cast,hideStates,Code.transport,
            Code.choice,portValue,NamedSeparatorGlue.hide,Chart.maskedAtBoundary,acceptedOrdinal_exact]
          symm
          let prev := old i (select i key).1
          let ordinal := acceptedOrdinal (pins 0 (select i key).1) (child.chart.countAtBoundary prev)
            (fun _ => (child.chart.atBoundary prev).code) (select i key).2
          exact portValue_cast ((boundaryCode d (k+1)).left_inv prev)
            (child.chart.code ((boundaryCode d (k+1)).rank prev)) ordinal (.inl loc)
      | inr loc =>
        simp only [child.read_exact,compiled,Chart.hide,unrank_cast,hideStates,Code.transport,Code.choice,
          portValue,NamedSeparatorGlue.hide,Chart.maskedAtBoundary,acceptedOrdinal_exact]
        symm
        let prev := old i (select i key).1
        let ordinal := acceptedOrdinal (pins 0 (select i key).1) (child.chart.countAtBoundary prev)
            (fun _ => (child.chart.atBoundary prev).code) (select i key).2
        exact portValue_cast ((boundaryCode d (k+1)).left_inv prev)
          (child.chart.code ((boundaryCode d (k+1)).rank prev)) ordinal (.inr loc)⟩

private def leafPath {P : Piece d k 0 m} (pins : Pins d 0) (c : Catalog P) :
    PathChart (P := P) pins :=
  let chart := vacuous pins c
  ⟨chart,fun i key port => portValue ((chart.code i).unrank key).val port,fun _ _ _ => rfl⟩

def PathChart.compile : (e : Expression k r m) → (weights : EdgeFactors d m) →
    (pins : Pins d r) → PathChart (P := e.pieceWith weights) pins
  | .empty,_,pins => leafPath pins (Catalog.empty d k)
  | .edge a b,weights,pins => leafPath pins (Catalog.edge a b (weights 0))
  | .combine a b,weights,pins => PathChart.join pins
      (PathChart.compile a (fun i => weights (i.castAdd _)) (leftPins _ pins))
      (PathChart.compile b (fun i => weights (i.natAdd _)) (rightPins _ pins))
  | .introduce e,weights,pins => (PathChart.compile e weights pins).reindex Fin.castSucc
  | .reindex e names,weights,pins => (PathChart.compile e weights pins).reindex names
  | .hide e,weights,pins => (PathChart.compile e weights (trail pins)).hide pins

theorem PathChart.compile_chart (e : Expression k r m) (weights : EdgeFactors d m)
    (pins : Pins d r) : (PathChart.compile e weights pins).chart = VertexMasks.compile e weights pins := by
  induction e with
  | empty => rfl
  | edge => rfl
  | combine a b ha hb =>
    simp only [PathChart.compile,VertexMasks.compile,PathChart.join,ha,hb]
  | introduce e prior =>
    simp only [PathChart.compile,VertexMasks.compile,PathChart.reindex,Chart.introduce,prior]
  | reindex e names prior =>
    simp only [PathChart.compile,VertexMasks.compile,PathChart.reindex,prior]
  | hide e prior =>
    simp only [PathChart.compile,VertexMasks.compile,PathChart.hide,prior]

end CVLab.NamedSeparatorGlue.VertexMasks

namespace CVLab.NamedSeparatorGlue

open NamedTreeCounts (Code Counted acceptCount localCode)
open VertexMasks (Pins)

abbrev ClosedWitness (P : Piece d k r m) := (b : Fin k → Fin d) × Witness P b

def NamesAllowed {P : Piece d k r m} (outer : Pins d k) (inner : Pins d r) (a : ClosedWitness P) : Prop :=
  (∀ j, outer j (a.1 j) = true) ∧ VertexMasks.Satisfies inner a.2

private def checkBoundary (outer : Pins d k) (b : Fin k → Fin d) : Bool :=
  (List.finRange k).all (fun j => outer j (b j))

private theorem checkBoundary_exact (outer : Pins d k) (b : Fin k → Fin d) :
    checkBoundary outer b = true ↔ ∀ j, outer j (b j) = true := by
  simp [checkBoundary,List.all_eq_true,List.finRange,List.mem_ofFn]

private theorem cast_heq {A : Type} {B : A → Type} {x y : A} (h : x = y) (w : B x) :
    HEq (h ▸ w : B y) w := by cases h; rfl

private def VertexMasks.Chart.close {P : Piece d k r m} {inner : Pins d r}
    (c : VertexMasks.Chart P inner) (outer : Pins d k) :
    Counted {a : ClosedWitness P // NamesAllowed outer inner a} :=
  let boundary := boundaryCode d k
  let Entry (b : Fin k → Fin d) :=
    {_w : {a : Witness P b // VertexMasks.Satisfies inner a} // checkBoundary outer b = true}
  let entry (i : Fin (d^k)) : Counted (Entry (boundary.unrank i)) :=
    VertexMasks.acceptIf (checkBoundary outer (boundary.unrank i)) (c.row.get i) (fun _ => c.code i)
  let all : Counted ((b : Fin k → Fin d) × Entry b) :=
    ⟨WeightedChoiceCode.total (d^k) (fun i => (entry i).count),
      (Code.choice (fun i => (entry i).code)).transport
        (fun ⟨i,w⟩ => ⟨boundary.unrank i,w⟩)
        (fun ⟨b,w⟩ => ⟨boundary.rank b,(boundary.left_inv b).symm ▸ w⟩)
        (fun ⟨i,w⟩ => Sigma.ext (boundary.right_inv i) (cast_heq _ w))
        (fun ⟨b,w⟩ => Sigma.ext (boundary.left_inv b) (cast_heq _ w))⟩
  all.transport
    (fun ⟨b,w⟩ => ⟨⟨b,w.val.val⟩,(checkBoundary_exact _ _).mp w.property,w.val.property⟩)
    (fun a => ⟨a.val.1,⟨⟨a.val.2,a.property.2⟩,(checkBoundary_exact _ _).mpr a.property.1⟩⟩)
    (fun _ => rfl) (fun _ => rfl)


/-- Closing an interface selects a boundary row before selecting a witness in that row. -/
def closeScores (outer : Pins d k) (boundary : Fin k → Fin d)
    (score : (Fin k → Fin d) → NamedBalancedFold.Radix) : NamedBalancedFold.Radix :=
  let codec := boundaryCode d k
  let counts := fun key =>
    let values := codec.unrank key
    if checkBoundary outer values then (score values).capacity else 0
  ⟨WeightedChoiceCode.total (d^k) counts,
    WeightedChoiceCode.before counts (codec.rank boundary) + (score boundary).rank⟩

def Expression.closedScalar (e : Expression k r m) (weights : EdgeFactors d m)
    (outer : Pins d k) (inner : Pins d r) (boundary : Fin k → Fin d)
    (states : Fin r → Fin d) (tickets : Fin m → Nat) : NamedBalancedFold.Radix :=
  closeScores outer boundary (fun b => e.scalar weights inner b states tickets)

private theorem across_cast_subtype {α : Type} {F : α → Type} {p : ∀ a, F a → Prop}
    {a b : α} (same : a = b) (w : {w : F a // p a w}) :
    (same ▸ w : {w : F b // p b w}).val = (same ▸ w.val : F b) := by
  cases same
  rfl

private theorem closeScalar_exact (e : Expression k r m) (weights : EdgeFactors d m)
    (outer : Pins d k) (inner : Pins d r)
    (w : {a : ClosedWitness (e.pieceWith weights) // NamesAllowed outer inner a}) :
    let catalog := (VertexMasks.compile e weights inner).close outer
    e.closedScalar weights outer inner w.val.1 w.val.2.states w.val.2.tickets =
      ⟨catalog.count,(catalog.code.rank w).val⟩ := by
  let chart := VertexMasks.compile e weights inner
  let counts := fun (key : Fin (d^k)) =>
    let values := (boundaryCode d k).unrank key
    if checkBoundary outer values then chart.countAtBoundary values else 0
  have counts_eq : counts = (fun key =>
      if checkBoundary outer ((boundaryCode d k).unrank key) then chart.row.get key else 0) := by
    funext key
    simp only [counts,VertexMasks.Chart.countAtBoundary,Code.right_inv]
  have localRank := congrArg NamedBalancedFold.Radix.rank
    (VertexMasks.compile_scalar e weights inner w.val.1 ⟨w.val.2,w.property.2⟩)
  simp only [Expression.closedScalar,closeScores,VertexMasks.compile_scalar_capacity,VertexMasks.Chart.close,
    Counted.transport,Code.transport,Code.choice,WeightedChoiceCode.encode_val,
    VertexMasks.acceptIf_count,VertexMasks.acceptIf_rank]
  dsimp only at localRank ⊢
  rw [show (fun key => if checkBoundary outer ((boundaryCode d k).unrank key) then
    (VertexMasks.compile e weights inner).countAtBoundary ((boundaryCode d k).unrank key) else 0) = counts from rfl,
    counts_eq,localRank]
  simp only [VertexMasks.Chart.scoreAt,VertexMasks.Chart.atBoundary,VertexMasks.code_rank_boundary]
  let start := w.val.1
  let old := (boundaryCode d k).unrank ((boundaryCode d k).rank start)
  let same : start = old := ((boundaryCode d k).left_inv start).symm
  let proof := (checkBoundary_exact outer start).mpr w.property.1
  have carried := across_cast_subtype
    (F := fun b => {v : Witness (e.pieceWith weights) b // VertexMasks.Satisfies inner v})
    (p := fun b _ => checkBoundary outer b = true)
    same ⟨⟨w.val.2,w.property.2⟩,proof⟩
  rw [show (same ▸ (⟨⟨w.val.2,w.property.2⟩,proof⟩ :
    {_v : {v : Witness (e.pieceWith weights) start // VertexMasks.Satisfies inner v} //
      checkBoundary outer start = true}) :
    {_v : {v : Witness (e.pieceWith weights) old // VertexMasks.Satisfies inner v} //
      checkBoundary outer old = true}).val = _ from carried]


def ConditionsHold {P : Piece d k r m} (outer : Pins d k) (inner : Pins d r)
    (test : TicketTest P) (a : ClosedWitness P) : Prop :=
  NamesAllowed outer inner a ∧ a.2.accepts test

def uniformWeights (e : Expression k r m) (w : Fin d → Fin d → Nat)
    (test : TicketTest (e.piece w)) : EdgeFactors d m :=
  fun i s t => acceptCount fun key : Fin (w s t) =>
    test i s t (Fin.cast (congrFun (congrFun (e.piece_weight w i) s) t).symm key)

private theorem uniformWeights_exact (e : Expression k r m) (w : Fin d → Fin d → Nat)
    (test : TicketTest (e.piece w)) : uniformWeights e w test = filterWeights test := by
  funext i s t
  have compare (n : Nat) (equal : (e.piece w i).weight s t = n) :
      (acceptCount fun key : Fin n => test i s t (Fin.cast equal.symm key)) = acceptCount (test i s t) := by
    cases equal
    rfl
  exact compare _ (congrFun (congrFun (e.piece_weight w i) s) t)


def ClosedWitness.state {P : Piece d k r m} (a : ClosedWitness P) : Fin (k+r) → Fin d :=
  Fin.addCases a.1 a.2.states

theorem ClosedWitness.state_flat {P : Piece d k r m} (a : ClosedWitness P) (p : Fin k ⊕ Fin r) :
    a.state (Sum.elim (Fin.castAdd r) (Fin.natAdd k) p) = a.2.ports p := by
  cases p <;> simp [ClosedWitness.state,Witness.ports]

/-- Direct readers for the same ordinals as the accompanying complete codec. -/
structure ClosedAccess (P : Piece d k r m) (condition : ClosedWitness P → Prop) where
  catalog : Counted {a : ClosedWitness P // condition a}
  state : Fin catalog.count → Fin (k+r) → Fin d
  mark : Fin catalog.count → Fin m → Nat
  state_exact : ∀ key i, state key i = (catalog.code.unrank key).val.state i
  mark_exact : ∀ key i, mark key i = (catalog.code.unrank key).val.2.tickets i

private def VertexMasks.PathChart.close {P : Piece d k r m} {inner : Pins d r}
    (c : VertexMasks.PathChart (P := P) inner) (outer : Pins d k) :
    ClosedAccess P (NamesAllowed outer inner) :=
  let ready := c.chart.close outer
  let boundary := boundaryCode d k
  let permits (i : Fin (d^k)) := checkBoundary outer (boundary.unrank i)
  let counts (i : Fin (d^k)) :=
    (VertexMasks.acceptIf (permits i) (c.chart.row.get i) (fun _ => c.chart.code i)).count
  let route (key : Fin ready.count) := WeightedChoiceCode.decode counts key
  let ordinal (key : Fin ready.count) := VertexMasks.acceptedOrdinal (permits (route key).1)
    (c.chart.row.get (route key).1) (fun _ => c.chart.code (route key).1) (route key).2
  have chosen (key : Fin ready.count) :
      (ready.code.unrank key).val = ⟨boundary.unrank (route key).1,
        ((c.chart.code (route key).1).unrank (ordinal key)).val⟩ := by
    simp only [ready,VertexMasks.Chart.close,Counted.transport,Code.transport,Code.choice]
    rw [VertexMasks.acceptedOrdinal_exact]
  let read (key : Fin ready.count) (port : VertexMasks.Port r m) :=
    c.read (route key).1 (ordinal key) port
  have read_exact (key : Fin ready.count) (port : VertexMasks.Port r m) :
      read key port = VertexMasks.portValue (ready.code.unrank key).val.2 port := by
    dsimp only [read]
    rw [c.read_exact]
    exact (congrArg (fun a : ClosedWitness P => VertexMasks.portValue a.2 port) (chosen key)).symm
  let privateAt (key : Fin ready.count) (j : Fin r) : Fin d :=
    ⟨read key (.inl j),by rw [read_exact]; exact ((ready.code.unrank key).val.2.states j).isLt⟩
  let state (key : Fin ready.count) : Fin (k+r) → Fin d :=
    Fin.addCases (boundary.unrank (route key).1) (privateAt key)
  ⟨ready,state,fun key j => read key (.inr j),
    fun key i => by
      cases i using Fin.addCases with
      | left j =>
        simp only [state,ClosedWitness.state,Fin.addCases_left]
        exact (congrArg (fun a : ClosedWitness P => a.1 j) (chosen key)).symm
      | right j =>
        simp only [state,ClosedWitness.state,Fin.addCases_right]
        exact Fin.ext (read_exact key (.inl j)),
    fun key j => read_exact key (.inr j)⟩

private def recoverRestricted {P : Piece d k r m} (test : TicketTest P)
    (ready : Counted {a : ClosedWitness (withWeights P (filterWeights test)) // NamesAllowed outer inner a}) :
    Counted {a : ClosedWitness P // ConditionsHold outer inner test a} :=
  ready.transport
    (fun a =>
      let recovered := expand test a.val.2
      ⟨⟨a.val.1,recovered.val⟩,a.property,recovered.property⟩)
    (fun a => ⟨⟨a.val.1,contract test ⟨a.val.2,a.property.2⟩⟩,a.property.1⟩)
    (fun a => Subtype.ext (congrArg (Sigma.mk a.val.1) (contract_expand test a.val.2)))
    (fun a => Subtype.ext (congrArg (Sigma.mk a.val.1)
      (congrArg Subtype.val (expand_contract test ⟨a.val.2,a.property.2⟩))))

private theorem restrictedPiece (e : Expression k r m) (w : Fin d → Fin d → Nat) (test : TicketTest (e.piece w)) :
    e.pieceWith (uniformWeights e w test) = withWeights (e.piece w) (filterWeights test) :=
  (e.pieceWith_eq w _).trans (congrArg (withWeights (e.piece w)) (uniformWeights_exact e w test))

/-- Filter tickets by edge identity and charge each vertex mask at its own binder.
    Boundary masks are checked when the complete expression is closed. -/
def restricted (e : Expression k r m) (w : Fin d → Fin d → Nat) (outer : Pins d k)
    (inner : Pins d r) (test : TicketTest (e.piece w)) :
    Counted {a : ClosedWitness (e.piece w) // ConditionsHold outer inner test a} :=
  let compiled := VertexMasks.compile e (uniformWeights e w test) inner
  recoverRestricted test (VertexMasks.Chart.close (restrictedPiece e w test ▸ compiled) outer)


private theorem closed_rank_cast {P Q : Piece d k r m} (same : P = Q) (chart : VertexMasks.Chart P inner)
    (outer : Pins d k) (w : {a : ClosedWitness Q // NamesAllowed outer inner a}) :
    let casted := (same ▸ chart : VertexMasks.Chart Q inner).close outer
    let old := chart.close outer
    (NamedBalancedFold.Radix.mk casted.count (casted.code.rank w).val) =
      ⟨old.count,(old.code.rank (same.symm ▸ w)).val⟩ := by
  cases same
  rfl

private theorem closed_witness_cast {P Q : Piece d k r m} (same : P = Q)
    (w : {a : ClosedWitness P // NamesAllowed outer inner a}) :
    let target : {a : ClosedWitness Q // NamesAllowed outer inner a} := same ▸ w
    target.val.1 = w.val.1 ∧ target.val.2.states = w.val.2.states ∧ target.val.2.tickets = w.val.2.tickets := by
  cases same
  exact ⟨rfl,rfl,rfl⟩

/-- Recover the filtered edge index from the corresponding original ticket. -/
def ticketOffset {n : Nat} (test : Fin n → Bool) (ticket : Fin n) : Nat :=
  WeightedChoiceCode.before (fun i => NamedTreeCounts.indicator (test i)) ticket

private theorem contractTicket_scalar {P : Piece d k r m} (test : TicketTest P) {b : Fin k → Fin d}
    (w : {w : Witness P b // w.accepts test}) (i : Fin m) :
    (contractTicket test w i).val =
      ticketOffset (test i (w.val.ports (P i).source) (w.val.ports (P i).target)) ⟨w.val.tickets i,w.val.valid i⟩ := by
  simp only [contractTicket,ticketOffset,localCode,Code.transport,Code.choice,Code.identity,WeightedChoiceCode.encode_val,
    id_eq,Fin.val_mk,Nat.add_zero]

theorem restricted_scalar (e : Expression k r m) (w : Fin d → Fin d → Nat) (outer : Pins d k)
    (inner : Pins d r) (test : TicketTest (e.piece w))
    (value : {a : ClosedWitness (e.piece w) // ConditionsHold outer inner test a}) :
    let catalog := restricted e w outer inner test
    let filtered := fun i =>
      let p := e.piece w i
      ticketOffset (test i (value.val.2.ports p.source) (value.val.2.ports p.target))
        ⟨value.val.2.tickets i,value.val.2.valid i⟩
    e.closedScalar (fun i s t => acceptCount (test i s t)) outer inner value.val.1 value.val.2.states filtered =
      ⟨catalog.count,(catalog.code.rank value).val⟩ := by
  let right := withWeights (e.piece w) (filterWeights test)
  let weights := uniformWeights e w test
  let same := restrictedPiece e w test
  let chart := VertexMasks.compile e weights inner
  let mapped : {a : ClosedWitness right // NamesAllowed outer inner a} :=
    ⟨⟨value.val.1,contract test ⟨value.val.2,value.property.2⟩⟩,value.property.1⟩
  let original : {a : ClosedWitness (e.pieceWith weights) // NamesAllowed outer inner a} := same.symm ▸ mapped
  have ⟨boundary,states,tickets⟩ := closed_witness_cast same.symm mapped
  have index : original.val.2.tickets = fun i =>
      let p := e.piece w i
      ticketOffset (test i (value.val.2.ports p.source) (value.val.2.ports p.target))
        ⟨value.val.2.tickets i,value.val.2.valid i⟩ := by
    funext i
    exact (congrFun tickets i).trans (contractTicket_scalar test ⟨value.val.2,value.property.2⟩ i)
  have scores := closeScalar_exact e weights outer inner original
  change e.closedScalar weights outer inner original.val.1 original.val.2.states original.val.2.tickets =
    ⟨(chart.close outer).count,((chart.close outer).code.rank original).val⟩ at scores
  let desired := fun i =>
    let p := e.piece w i
    ticketOffset (test i (value.val.2.ports p.source) (value.val.2.ports p.target))
      ⟨value.val.2.tickets i,value.val.2.valid i⟩
  have sameData :
      ((fun i s t => acceptCount (test i s t)),value.val.1,value.val.2.states,desired) =
        (weights,original.val.1,original.val.2.states,original.val.2.tickets) :=
    Prod.ext (uniformWeights_exact e w test).symm
      (Prod.ext boundary.symm (Prod.ext states.symm index.symm))
  exact (congrArg (fun data : EdgeFactors d m × (Fin k → Fin d) × (Fin r → Fin d) × (Fin m → Nat) =>
    e.closedScalar data.1 outer inner data.2.1 data.2.2.1 data.2.2.2) sameData).trans
      (scores.trans (closed_rank_cast same chart outer mapped).symm)

private theorem closedScalar_capacity (e : Expression k r m) (weights : EdgeFactors d m)
    (outer : Pins d k) (inner : Pins d r) (boundary : Fin k → Fin d) (states : Fin r → Fin d) (tickets : Fin m → Nat) :
    (e.closedScalar weights outer inner boundary states tickets).capacity =
      ((VertexMasks.compile e weights inner).close outer).count := by
  simp only [Expression.closedScalar,closeScores,VertexMasks.compile_scalar_capacity,VertexMasks.Chart.close,
    Counted.transport,VertexMasks.acceptIf_count,VertexMasks.Chart.countAtBoundary,Code.right_inv]

theorem restricted_scalar_capacity (e : Expression k r m) (w : Fin d → Fin d → Nat) (outer : Pins d k)
    (inner : Pins d r) (test : TicketTest (e.piece w)) (b : Fin k → Fin d) (s : Fin r → Fin d) (t : Fin m → Nat) :
    (e.closedScalar (fun i s t => acceptCount (test i s t)) outer inner b s t).capacity =
      (restricted e w outer inner test).count := by
  rw [show (fun i s t => acceptCount (test i s t)) = uniformWeights e w test from (uniformWeights_exact e w test).symm,
    closedScalar_capacity]
  unfold restricted recoverRestricted
  have move {P Q : Piece d k r m} (h : P = Q) (chart : VertexMasks.Chart P inner) :
      (VertexMasks.Chart.close (h ▸ chart : VertexMasks.Chart Q inner) outer).count =
        (chart.close outer).count := by cases h; rfl
  exact (move _ _).symm

private def ClosedAccess.recover {P : Piece d k r m} (test : TicketTest P)
    (a : ClosedAccess (withWeights P (filterWeights test)) (NamesAllowed outer inner)) :
    ClosedAccess P (ConditionsHold outer inner test) :=
  let pick (key : Fin a.catalog.count) (p : Fin k ⊕ Fin r) :=
    a.state key (Sum.elim (Fin.castAdd r) (Fin.natAdd k) p)
  have pick_exact (key : Fin a.catalog.count) (p : Fin k ⊕ Fin r) :
      pick key p = (a.catalog.code.unrank key).val.2.ports p :=
    (a.state_exact key _).trans (ClosedWitness.state_flat _ p)
  let mark (key : Fin a.catalog.count) (i : Fin m) :=
    let s := pick key (P i).source
    let t := pick key (P i).target
    let count := acceptCount (test i s t)
    let valid : a.mark key i < count := by
      dsimp only [count,s,t]
      rw [a.mark_exact,pick_exact,pick_exact]
      exact (a.catalog.code.unrank key).val.2.valid i
    ((localCode (test i s t)).unrank ⟨a.mark key i,valid⟩).val.val
  ⟨recoverRestricted test a.catalog,a.state,mark,a.state_exact,fun key i => by
    change mark key i = (expandTicket test (a.catalog.code.unrank key).val.2 i).val.val
    let witness := a.catalog.code.unrank key
    simp only [mark,expandTicket]
    have step (s t : Fin d) (j : Nat) (valid : j < acceptCount (test i s t))
        (sExact : s = witness.val.2.ports (P i).source) (tExact : t = witness.val.2.ports (P i).target)
        (jExact : j = witness.val.2.tickets i) :
        ((localCode (test i s t)).unrank ⟨j,valid⟩).val.val =
          ((localCode (test i (witness.val.2.ports (P i).source) (witness.val.2.ports (P i).target))).unrank
            ⟨witness.val.2.tickets i,witness.val.2.valid i⟩).val.val := by
      subst s t j
      rfl
    exact step _ _ _ _ (pick_exact key _) (pick_exact key _) (a.mark_exact key _)⟩

def restrictedAccessFrom (e : Expression k r m) (w : Fin d → Fin d → Nat) (outer : Pins d k)
    (inner : Pins d r) (test : TicketTest (e.piece w))
    (compiled : VertexMasks.PathChart (P := e.pieceWith (uniformWeights e w test)) inner) :
    ClosedAccess (e.piece w) (ConditionsHold outer inner test) :=
  let filtered : VertexMasks.PathChart (P := withWeights (e.piece w) (filterWeights test)) inner :=
    restrictedPiece e w test ▸ compiled
  (filtered.close outer).recover test

def restrictedAccess (e : Expression k r m) (w : Fin d → Fin d → Nat) (outer : Pins d k)
    (inner : Pins d r) (test : TicketTest (e.piece w)) :
    ClosedAccess (e.piece w) (ConditionsHold outer inner test) :=
  restrictedAccessFrom e w outer inner test (VertexMasks.PathChart.compile e (uniformWeights e w test) inner)

theorem restrictedAccess_catalog (e : Expression k r m) (w : Fin d → Fin d → Nat) (outer : Pins d k)
    (inner : Pins d r) (test : TicketTest (e.piece w)) :
    (restrictedAccess e w outer inner test).catalog = restricted e w outer inner test := by
  unfold restrictedAccess restrictedAccessFrom restricted ClosedAccess.recover VertexMasks.PathChart.close
  change recoverRestricted test (VertexMasks.Chart.close
    ((restrictedPiece e w test ▸ VertexMasks.PathChart.compile e (uniformWeights e w test) inner :
      VertexMasks.PathChart inner).chart) outer) = _
  have project {P Q : Piece d k r m} (same : P = Q) (a : VertexMasks.PathChart (P := P) inner) :
      (same ▸ a : VertexMasks.PathChart (P := Q) inner).chart = (same ▸ a.chart : VertexMasks.Chart Q inner) := by
    cases same
    rfl
  rw [project,VertexMasks.PathChart.compile_chart]

end CVLab.NamedSeparatorGlue

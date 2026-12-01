import CVLab.NamedSeparatorGlue

namespace CVLab.NamedSeparatorGlue

abbrev EdgeFactors (d m : Nat) := Fin m → Fin d → Fin d → Nat

def Expression.pieceWith : (e : Expression k r m) → EdgeFactors d m → Piece d k r m
  | .empty,_ => NamedSeparatorGlue.empty d k
  | .edge s t,w => NamedSeparatorGlue.edge s t (w 0)
  | .combine a b,w => NamedSeparatorGlue.combine
      (a.pieceWith (fun i => w (i.castAdd _))) (b.pieceWith (fun i => w (i.natAdd _)))
  | .introduce a,w => NamedSeparatorGlue.introduce (a.pieceWith w)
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

end CVLab.NamedSeparatorGlue

namespace CVLab.NamedSeparatorGlue.VertexMasks

open NamedTreeCounts (Code Counted acceptCount)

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

private def acceptIf (test : Bool) (c : Counted A) : Counted {_a : A // test = true} :=
  if h : test = true then c.transport (fun a => ⟨a,h⟩) Subtype.val (fun _ => rfl) (fun _ => rfl)
  else Counted.empty (fun a => h a.property)

private def trail (pins : Pins d (r+1)) : Pins d r := fun j => pins j.succ

private def hideStates {P : Piece d (k+1) r m} {b : Fin k → Fin d} (pins : Pins d (r+1))
    (c : Chart P (trail pins)) :
    Counted {a : Witness (retain P) b // Satisfies pins a} :=
  let choice (s : Fin d) := acceptIf (pins 0 s) (c.atBoundary (Fin.lastCases s b))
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

private def splitMasked {A : Piece d k r m} {B : Piece d k r' m'} {b : Fin k → Fin d}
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

private def vacuous {P : Piece d k 0 m} (pins : Pins d 0) (c : Catalog P) : Chart P pins :=
  ⟨c.row,fun i => (c.code i).transport
    (fun data => ⟨data,fun j => j.elim0⟩) Subtype.val (fun _ => rfl) (fun _ => rfl)⟩

private def promoteMasked {P : Piece d k r m} {pins : Pins d r} {boundary : Fin (k+1) → Fin d}
    (w : {a : Witness P (fun i => boundary i.castSucc) // Satisfies pins a}) :
    {a : Witness (introduce P) boundary // Satisfies pins a} :=
  ⟨⟨w.val.states,w.val.tickets,fun i => by simpa only [introduce,introduced_eval] using w.val.valid i⟩,
    w.property⟩

private def demoteMasked {P : Piece d k r m} {pins : Pins d r} {boundary : Fin (k+1) → Fin d}
    (w : {a : Witness (introduce P) boundary // Satisfies pins a}) :
    {a : Witness P (fun i => boundary i.castSucc) // Satisfies pins a} :=
  ⟨⟨w.val.states,w.val.tickets,fun i => by simpa only [introduce,introduced_eval] using w.val.valid i⟩,
    w.property⟩

def Chart.introduce {P : Piece d k r m} {pins : Pins d r} (c : Chart P pins) :
    Chart (introduce P) pins :=
  let entry (i : Fin (d^(k+1))) :=
    let b := (boundaryCode d (k+1)).unrank i
    c.atBoundary (fun j => b j.castSucc)
  let row := Vector.ofFn fun i => (entry i).count
  ⟨row,fun i => (rowGet _ i).symm ▸
    (entry i).code.transport promoteMasked demoteMasked (fun _ => rfl) (fun _ => rfl)⟩

def compile : (e : Expression k r m) → (weights : EdgeFactors d m) → (pins : Pins d r) → Chart (e.pieceWith weights) pins
  | .empty,_,pins => vacuous pins (Catalog.empty d k)
  | .edge a b,weights,pins => vacuous pins (Catalog.edge a b (weights 0))
  | .combine a b,weights,pins => Chart.combine pins
      (compile a (fun i => weights (i.castAdd _)) (leftPins _ pins))
      (compile b (fun i => weights (i.natAdd _)) (rightPins _ pins))
  | .introduce e,weights,pins => (compile e weights pins).introduce
  | .hide e,weights,pins => (compile e weights (trail pins)).hide pins

end CVLab.NamedSeparatorGlue.VertexMasks

namespace CVLab.NamedSeparatorGlue

open NamedTreeCounts (Code Counted acceptCount)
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
    VertexMasks.acceptIf (checkBoundary outer (boundary.unrank i)) ⟨c.row.get i,c.code i⟩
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

def ConditionsHold {P : Piece d k r m} (outer : Pins d k) (inner : Pins d r)
    (test : TicketTest P) (a : ClosedWitness P) : Prop :=
  NamesAllowed outer inner a ∧ a.2.accepts test

private def uniformWeights (e : Expression k r m) (w : Fin d → Fin d → Nat)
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

/-- Filter tickets by edge identity and charge each vertex mask at its own binder.
    Boundary masks are checked when the complete expression is closed. -/
def restricted (e : Expression k r m) (w : Fin d → Fin d → Nat) (outer : Pins d k)
    (inner : Pins d r) (test : TicketTest (e.piece w)) :
    Counted {a : ClosedWitness (e.piece w) // ConditionsHold outer inner test a} :=
  let weights := uniformWeights e w test
  let compiled := VertexMasks.compile e weights inner
  have same : e.pieceWith weights = withWeights (e.piece w) (filterWeights test) :=
    (e.pieceWith_eq w weights).trans (congrArg (withWeights (e.piece w)) (uniformWeights_exact e w test))
  let ready := (same ▸ compiled : VertexMasks.Chart (withWeights (e.piece w) (filterWeights test)) inner).close outer
  ready.transport
    (fun a =>
      let recovered := expand test a.val.2
      ⟨⟨a.val.1,recovered.val⟩,a.property,recovered.property⟩)
    (fun a => ⟨⟨a.val.1,contract test ⟨a.val.2,a.property.2⟩⟩,a.property.1⟩)
    (fun a => Subtype.ext (congrArg (Sigma.mk a.val.1) (contract_expand test a.val.2)))
    (fun a => Subtype.ext (congrArg (Sigma.mk a.val.1)
      (congrArg Subtype.val (expand_contract test ⟨a.val.2,a.property.2⟩))))

end CVLab.NamedSeparatorGlue

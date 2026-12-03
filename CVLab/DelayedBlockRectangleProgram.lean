import CVLab.DelayedBlockRectangleCover
import CVLab.SharedProgram

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

open SharedProgram

inductive Kind where
  | axis (n : Nat)
  | relation (l r : Nat)
  | bit

def Value : Kind → Type
  | .axis n => Slice n
  | .relation l r => Cover l r
  | .bit => Bool

inductive Op : List Kind → Kind → Type
  | constant (value : Slice n) : Op [] (.axis n)
  | literal (value : Cover l r) : Op [] (.relation l r)
  | join : Op [.axis n,.axis n] (.axis n)
  | mul : Op [.axis l,.relation l r] (.axis r)
  | chain : Op [.relation l m,.relation m r] (.relation l r)
  | disjoint : Op [.axis n,.axis n] .bit

def interpret : Interpreter Op Value
  | _,_,.constant a,.nil => a
  | _,_,.literal c,.nil => c
  | _,_,.join,.cons a (.cons b .nil) => append a b
  | _,_,.mul,.cons a (.cons c .nil) => project a c
  | _,_,.chain,.cons a (.cons b .nil) => compose a b
  | _,_,.disjoint,.cons a (.cons b .nil) => !(overlap a b)

abbrev Expr := SharedProgram.Program Op

def trace (p : Expr [] (.axis n)) (i : Fin n) : Bool := member (p.eval (Value := Value) interpret .nil) i

/-- The image of the input is computed once. Both multiplications refer to
    the same axis, while the two continuation relations are independent. -/
def branches (a : Slice l) (p : Cover l m) (q z : Cover m r) : Expr [] (.axis r) :=
  .node (.constant a) .nil <| .node (.literal p) .nil <|
  .node .mul (.cons (.there .here) (.cons .here .nil)) <|
  .node (.literal q) .nil <| .node .mul (.cons (.there .here) (.cons .here .nil)) <|
  .node (.literal z) .nil <| .node .mul (.cons (.there (.there (.there .here))) (.cons .here .nil)) <|
  .node .join (.cons (.there (.there .here)) (.cons .here .nil)) (.ret .here)

theorem branches_cost (a : Slice l) (p : Cover l m) (q z : Cover m r) :
    (branches a p q z).nodes = 8 ∧ (branches a p q z).edges = 8 := ⟨rfl,rfl⟩

theorem branches_read (a : Slice l) (p : Cover l m) (q z : Cover m r) (v : Fin r) :
    trace (branches a p q z) v =
      (member (project a (compose p q)) v || member (project a (compose p z)) v) := by
  change member (append (project (project a p) q) (project (project a p) z)) v = _
  rw [member_append,project_compose,project_compose]


theorem branches_physical (a : Slice l) (p : Cover l m) (q z : Cover m r) (v : Fin r)
    (graph : BooleanMatrix.Arcs l r) (certified : Certified (compose p q ++ compose p z) graph) :
    trace (branches a p q z) v = false ↔ Feasible (BooleanMatrix.layout graph) (BooleanMatrix.history graph (names a) [v]) := by
  rw [← BooleanMatrix.productBit_exact,← project_product _ _ certified,branches_read]
  have union (b c : Cover l r) :
      member (project a (b++c)) v = (member (project a b) v || member (project a c) v) := by
    simp [member,project,List.flatMap_append,List.any_append]
  rw [union]

/-- The upper template carries one bit and has a nonempty settled orbit. -/
def outputGlyph (on_ : Bool) : Glyph := if on_ then up else Glyph.blank

/-- Render a computed axis in separated solo block slots of the Life plane. -/
def lanes (a : Slice n) (b : IndexedStrips.Tight2.Block) : Glyph :=
  if h : b.2 = 0 ∧ 0 ≤ b.1 ∧ b.1 % 3 = 0 ∧ b.1.toNat / 3 < n then
    outputGlyph (member a ⟨b.1.toNat/3,h.2.2.2⟩)
  else Glyph.blank

theorem lane_name (a : Slice n) (i : Fin n) :
    lanes a (3*(i.val : Int),0) = outputGlyph (member a i) := by
  have eq : (3*(i.val : Int)).toNat/3 = i.val := by omega
  simp [lanes,eq,i.isLt,show (0 : Int) ≤ 3*(i.val : Int) by omega]

theorem lanes_legal (a : Slice n) : Legal false (lanes a) := by
  intro j i
  have hb (x : Glyph) : horizontal false x Glyph.blank = true ∧ horizontal false Glyph.blank x = true := by
    obtain ⟨x,y⟩ := x; cases x <;> cases y <;> decide
  have vb (x : Glyph) : vertical false x Glyph.blank = true ∧ vertical false Glyph.blank x = true := by
    obtain ⟨x,y⟩ := x; cases x <;> cases y <;> decide
  constructor
  · by_cases zero : i = 0
    · subst i
      have blank : lanes a (j,0+1) = Glyph.blank := by simp [lanes]
      rw [blank]; exact (hb _).1
    · have blank : lanes a (j,i) = Glyph.blank := by simp [lanes,zero]
      rw [blank]; exact (hb _).2
  · by_cases slot : j%3 = 0
    · have next : (j+1)%3 ≠ 0 := by omega
      have blank : lanes a (j+1,i) = Glyph.blank := by simp [lanes,next]
      rw [blank]; exact (vb _).1
    · have blank : lanes a (j,i) = Glyph.blank := by simp [lanes,slot]
      rw [blank]; exact (vb _).2

def render (atlas : Atlas false) (a : Slice n) (time : Nat) : Config :=
  let frame := atlas.atTime time
  IndexedStrips.Tight2.view (dx false) (dy false) frame.left (bottomAt false time) fun b => frame.read (lanes a b)

theorem render_exact (atlas : Atlas false) (a : Slice n) (time : Nat) :
    render atlas a time = forecast false (lanes a) time := by
  apply congrArg (IndexedStrips.Tight2.view (dx false) (dy false) (leftAt false time) (bottomAt false time))
  funext b
  exact atlas.atTime_read time _

structure Scene (n : Nat) where
  expr : Expr [] (.axis n)
  time : Nat

def Scene.decode (atlas : Atlas false) (p : Scene n) : Config :=
  render atlas (p.expr.eval (Value := Value) interpret .nil) p.time

/-- Decode a whole finite window after evaluating the shared axis once. -/
def Scene.window (atlas : Atlas false) (p : Scene n) (sites : List Point) : List Bool :=
  let a := p.expr.eval (Value := Value) interpret .nil
  let phase := atlas.atTime p.time
  let future := IndexedStrips.Tight2.view (dx false) (dy false) phase.left (bottomAt false p.time)
    (fun b => phase.read (lanes a b))
  sites.map future

theorem Scene.window_exact (atlas : Atlas false) (p : Scene n) (sites : List Point) :
    p.window atlas sites = sites.map (p.decode atlas) := rfl

theorem initial_bit (atlas : Atlas false) (expr : Expr [] (.axis n)) (i : Fin n) :
    (LifeIndependent.readInitial false ((Scene.mk expr 0).decode atlas) (3*(i.val : Int),0)).above = trace expr i := by
  unfold Scene.decode
  rw [render_exact,LifeIndependent.readInitial_forecast,lane_name]
  change (outputGlyph (trace expr i)).above = trace expr i
  cases trace expr i <;> rfl

def Scene.advance (p : Scene n) (steps : Nat) := {p with time := p.time+steps}

theorem Scene.advance_correct (atlas : Atlas false) (p : Scene n) (steps : Nat) :
    (p.advance steps).decode atlas = evolve (rule false) steps (p.decode atlas) := by
  let a := p.expr.eval (Value := Value) interpret .nil
  change render atlas a (p.time+steps) = evolve (rule false) steps (render atlas a p.time)
  rw [render_exact,render_exact,← evolve_forecast false _ (lanes_legal a) (p.time+steps),
    ← evolve_forecast false _ (lanes_legal a) p.time]
  exact evolve_add _ _ _ _

/-- Install one axis and one cover as closed literal inputs to a projection. -/
def applyCover (a : Slice l) (p : Cover l r) : Expr [] (.axis r) :=
  .node (.constant a) .nil <| .node (.literal p) .nil <|
  .node .mul (.cons (.there .here) (.cons .here .nil)) (.ret .here)

def appendCover (body : Expr Γ (.axis l)) (p : Cover l r) : Expr Γ (.axis r) :=
  body.bind (.node (.literal p) .nil <| .node .mul (.cons (.there .here) (.cons .here .nil)) (.ret .here))

theorem appendCover_eval (body : Expr Γ (.axis l)) (p : Cover l r) (env : Env Value Γ) :
    (appendCover body p).eval (Value := Value) interpret env = project (body.eval (Value := Value) interpret env) p := by
  unfold appendCover
  rw [SharedProgram.Program.eval_bind]
  rfl

theorem appendCover_rewrite (body : Expr Γ (.axis l)) (p : Cover l m) (q : Cover m r)
    (env : Env Value Γ) (v : Fin r) :
    member ((appendCover (appendCover body p) q).eval (Value := Value) interpret env) v =
      member ((appendCover body (compose p q)).eval (Value := Value) interpret env) v := by
  rw [appendCover_eval,appendCover_eval,appendCover_eval,project_compose]

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

import CVLab.DelayedBlockOrbits
import CVLab.SharedProgram

namespace CVLab.DelayedBlocks

namespace IndexedArray

def finiteAt (blank : α) (first : Int) (entries : Array α) (i : Int) : α :=
  if first ≤ i then entries[(i-first).toNat]?.getD blank else blank

def periodicAt (entries : Array α) (nonempty : 0 < entries.size) (i : Int) : α :=
  let period : Int := entries.size
  let offset := (i%period).toNat
  have positive : 0 < period := by omega
  have inside : offset < entries.size := by
    have a := Int.emod_nonneg i (show period ≠ 0 by omega)
    have b := Int.emod_lt_of_pos i positive
    omega
  entries[offset]

end IndexedArray

/-- A finite interval of payloads or a nonempty repeating word. Both describe
    slot data, with the first periodic entry anchored at slot zero. -/
inductive Layout where
  | finite (first : Int) (glyphs : Array Glyph)
  | periodic (glyphs : Array Glyph) (nonempty : 0 < glyphs.size)

def Layout.get : Layout → Int → Glyph
  | .finite first glyphs, i => IndexedArray.finiteAt Glyph.blank first glyphs i
  | .periodic glyphs nonempty, i => IndexedArray.periodicAt glyphs nonempty i

theorem Layout.get_periodic_shift (glyphs : Array Glyph) (nonempty : 0 < glyphs.size) (i : Int) :
    (Layout.periodic glyphs nonempty).get (i+(glyphs.size : Int)) = (Layout.periodic glyphs nonempty).get i := by
  simp [Layout.get,IndexedArray.periodicAt,Int.add_emod]

structure State (high : Bool) where
  layout : Layout
  time : Nat

def State.initial (high : Bool) (layout : Layout) : State high := ⟨layout,0⟩

def State.advance (state : State high) (time : Nat) : State high := ⟨state.layout,state.time+time⟩

theorem State.advance_fuse (state : State high) (first second : Nat) :
    (state.advance first).advance second = state.advance (first+second) := by
  simp [State.advance,Nat.add_assoc]

structure Sampler (high : Bool) where
  layout : Layout
  frame : Frame

def Sampler.read (view : Sampler high) : Config :=
  IndexedStrips.view (bandWidth high) view.frame.left fun i => view.frame.read (view.layout.get i)

def State.prepare (state : State high) (atlas : Atlas high) : Sampler high :=
  ⟨state.layout,atlas.atTime state.time⟩

def State.decode (state : State high) : Config := (state.prepare (Atlas.build high)).read

def State.readWindow (state : State high) (atlas : Atlas high) (sites : List Point) : List Bool :=
  let view := state.prepare atlas
  sites.map view.read

def Layout.initialPlane (high : Bool) (layout : Layout) : Config :=
  IndexedStrips.view (bandWidth high) (leftAt high 0) fun i => (layout.get i).seed

theorem State.prepare_exact (state : State high) (atlas : Atlas high) :
    (state.prepare atlas).read = evolve (rule high) state.time (state.layout.initialPlane high) := by
  rw [Layout.initialPlane,evolve_layout]
  change IndexedStrips.view (bandWidth high) (leftAt high state.time)
    (fun i => (atlas.atTime state.time).read (state.layout.get i)) = _
  apply congrArg (IndexedStrips.view (bandWidth high) (leftAt high state.time))
  funext i
  exact atlas.atTime_read state.time _

theorem State.readWindow_exact (state : State high) (atlas : Atlas high) (sites : List Point) :
    state.readWindow atlas sites = sites.map (evolve (rule high) state.time (state.layout.initialPlane high)) := by
  rw [State.readWindow,state.prepare_exact atlas]

theorem State.decode_advance (state : State high) (time : Nat) :
    (state.advance time).decode = evolve (rule high) time state.decode := by
  simp only [State.decode,State.prepare_exact,State.advance,evolve_add]

/-- The two marker cells recover the independent input fields at any slot. -/
def readInitialGlyph (high : Bool) (grid : Config) (i : Int) : Glyph :=
  let x := IndexedStrips.stride (bandWidth high)*i
  ⟨grid (x,-2),grid (x,2)⟩

theorem readInitialGlyph_exact (high : Bool) (layout : Layout) (i : Int) :
    readInitialGlyph high (layout.initialPlane high) i = layout.get i := by
  let x := IndexedStrips.stride (bandWidth high)*i
  have marker (y : Int) : IndexedStrips.localPoint (bandWidth high) i (x,y) = (0,y) := by
    simp [x,IndexedStrips.localPoint,sub]
  have inside (y : Int) :
      IndexedStrips.InStrip (bandWidth high) (leftAt high 0) (IndexedStrips.localPoint (bandWidth high) i (x,y)) := by
    rw [marker]
    change IndexedStrips.InStrip (bandWidth high) (leftAt high 0) (0,0)
    cases high <;> decide
  let frames := fun j => (layout.get j).seed
  change Glyph.mk (IndexedStrips.view (bandWidth high) (leftAt high 0) frames (x,-2))
    (IndexedStrips.view (bandWidth high) (leftAt high 0) frames (x,2)) = _
  rw [IndexedStrips.view_at _ _ i _ _ (inside (-2)),IndexedStrips.view_at _ _ i _ _ (inside 2),
    marker,marker]
  change Glyph.mk ((layout.get i).seed (0,-2)) ((layout.get i).seed (0,2)) = layout.get i
  cases layout.get i with
  | mk below above => cases below <;> cases above <;> decide

/-- The physical plane reads every lower/upper conjunction at its own slot. -/
theorem readSeamTwo_exact (high : Bool) (layout : Layout) (i : Int) :
    evolve (rule high) 2 (layout.initialPlane high) (IndexedStrips.stride (bandWidth high)*i+1,0) =
      ((layout.get i).below && (layout.get i).above) := by
  let point : Point := (IndexedStrips.stride (bandWidth high)*i+1,0)
  have located : IndexedStrips.localPoint (bandWidth high) i point = (1,0) := by
    unfold point IndexedStrips.localPoint sub
    congr 1
    omega
  have inside : IndexedStrips.InStrip (bandWidth high) (leftAt high 2)
      (IndexedStrips.localPoint (bandWidth high) i point) := by
    rw [located]
    cases high <;> decide
  rw [Layout.initialPlane,evolve_layout]
  change IndexedStrips.view (bandWidth high) (leftAt high 2)
    (fun j => evolve (rule high) 2 (layout.get j).seed) point = _
  rw [IndexedStrips.view_at _ _ i _ _ inside,located,Glyph.seam_two]

namespace Expressions

open SharedProgram

inductive Kind where
  | state | atlas | view | bit | samples

def Value (high : Bool) : Kind → Type
  | .state => State high
  | .atlas => Atlas high
  | .view => Sampler high
  | .bit => Bool
  | .samples => List Bool

inductive Op : List Kind → Kind → Type
  | seed (layout : Layout) : Op [] .state
  | atlas : Op [] .atlas
  | jump (time : Nat) : Op [.state] .state
  | prepare : Op [.atlas,.state] .view
  | point (p : Point) : Op [.view] .bit
  | pair : Op [.bit,.bit] .samples

def interpret (high : Bool) : Interpreter Op (Value high)
  | _,_,.seed layout,.nil => State.initial high layout
  | _,_,.atlas,.nil => Atlas.build high
  | _,_,.jump time,.cons state .nil => state.advance time
  | _,_,.prepare,.cons atlas (.cons state .nil) => state.prepare atlas
  | _,_,.point p,.cons view .nil => view.read p
  | _,_,.pair,.cons a (.cons b .nil) => [a,b]

abbrev Expr := Program Op

def fromLayout (layout : Layout) : Expr Γ .state := .node (.seed layout) .nil (.ret .here)

def advance (expr : Expr Γ .state) (time : Nat) : Expr Γ .state :=
  expr.bind (.node (.jump time) (.cons .here .nil) (.ret .here))

theorem eval_advance (high : Bool) (expr : Expr Γ .state) (env : Env (Value high) Γ) (t : Nat) :
    (advance expr t).eval (interpret high) env = (expr.eval (interpret high) env).advance t :=
  Program.eval_bind (interpret high) expr _ env

theorem eval_advance_fuse (high : Bool) (expr : Expr Γ .state) (env : Env (Value high) Γ) (a b : Nat) :
    (advance (advance expr a) b).eval (interpret high) env =
      (advance expr (a+b)).eval (interpret high) env := by
  simp only [eval_advance,State.advance_fuse]

def decode (high : Bool) (expr : Expr [] .state) : Config :=
  (expr.eval (interpret high) .nil).decode

theorem decode_advance (high : Bool) (expr : Expr [] .state) (time : Nat) :
    decode high (advance expr time) = evolve (rule high) time (decode high expr) := by
  simp only [decode,eval_advance,State.decode_advance]

/-- Both points refer to one prepared frame and one incoming atlas. -/
def pairAt (a b : Point) : Expr (.state::.atlas::Γ) .samples :=
  .node .prepare (.cons (.there .here) (.cons .here .nil))
    (.node (.point a) (.cons .here .nil)
      (.node (.point b) (.cons (.there .here) .nil)
        (.node .pair (.cons (.there .here) (.cons .here .nil)) (.ret .here))))

theorem pairAt_exact (high : Bool) (state : State high) (atlas : Atlas high)
    (env : Env (Value high) Γ) (a b : Point) :
    (pairAt a b).eval (interpret high)
      (@Env.cons Kind (Value high) .state (.atlas::Γ) state
        (@Env.cons Kind (Value high) .atlas Γ atlas env)) =
      [a,b].map (evolve (rule high) state.time (state.layout.initialPlane high)) := by
  change [(state.prepare atlas).read a,(state.prepare atlas).read b] = _
  rw [state.prepare_exact atlas]
  rfl

/-- A closed example builds one atlas and prepares one frame. -/
def queryPair (layout : Layout) (time : Nat) (a b : Point) : Expr [] .samples :=
  .node .atlas .nil ((advance (fromLayout layout) time).bind (pairAt a b))

theorem queryPair_exact (high : Bool) (layout : Layout) (time : Nat) (a b : Point) :
    (queryPair layout time a b).eval (interpret high) .nil =
      [a,b].map (evolve (rule high) time (layout.initialPlane high)) := by
  change ((advance (fromLayout layout) time).bind (pairAt a b)).eval (interpret high)
    (@Env.cons Kind (Value high) .atlas [] (Atlas.build high) .nil) = _
  rw [Program.eval_bind,eval_advance,pairAt_exact]
  change [a,b].map (evolve (rule high) (0+time) (layout.initialPlane high)) = _
  rw [Nat.zero_add]

theorem queryPair_cost (layout : Layout) (time : Nat) (a b : Point) :
    (queryPair layout time a b).nodes = 7 ∧ (queryPair layout time a b).edges = 7 := by
  exact ⟨rfl,rfl⟩

end Expressions

end CVLab.DelayedBlocks

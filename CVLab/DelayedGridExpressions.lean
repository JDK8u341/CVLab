import CVLab.DelayedBlockGrid
import CVLab.DelayedBlockExpressions

namespace CVLab.DelayedBlocks

/-- Each entry is a previously defined finite or periodic row. Rows can
    be reused, repeated periodically, or placed at an absolute index. -/
inductive GridLayout where
  | finite (first : Int) (rows : Array Layout)
  | periodic (rows : Array Layout) (nonempty : 0 < rows.size)

def GridLayout.row : GridLayout → Int → Layout
  | .finite first rows, j => IndexedArray.finiteAt (.finite 0 #[]) first rows j
  | .periodic rows nonempty, j => IndexedArray.periodicAt rows nonempty j

def GridLayout.get (layout : GridLayout) (j i : Int) : Glyph := (layout.row j).get i

def GridLayout.initialPlane (high : Bool) (layout : GridLayout) : Config :=
  gridView high (leftAt high 0) (bottomAt high 0) fun j i => (layout.get j i).seed

def tilePoint (high : Bool) (j i : Int) (localSite : Point) : Point :=
  (localSite.1+IndexedStrips.stride (bandWidth high)*i,localSite.2+(rowPeriod high : Int)*j)

private theorem read_tile (high : Bool) (left bottom : Int) (frames : Int → Int → Config)
    (j i : Int) (site : Point)
    (x : IndexedStrips.InStrip (bandWidth high) left site)
    (y : IndexedStrips.InStrip (bandHeight high) bottom (IndexedStrips.swapAxes site)) :
    gridView high left bottom frames (tilePoint high j i site) = frames j i site := by
  have hor : IndexedStrips.localPoint (bandWidth high) i (tilePoint high j i site) =
      (site.1,site.2+(rowPeriod high : Int)*j) := by simp [IndexedStrips.localPoint,tilePoint,sub]
  have ver : sub (IndexedStrips.swapAxes (tilePoint high j i site)) ((rowPeriod high : Int)*j,0) =
      (site.2,site.1+IndexedStrips.stride (bandWidth high)*i) := by
    simp [IndexedStrips.swapAxes,tilePoint,sub]
  rw [gridView_at high left bottom frames _ j i (by rwa [hor]) (by rwa [ver])]
  simp [tilePoint]

def readGridGlyph (high : Bool) (plane : Config) (j i : Int) : Glyph :=
  ⟨plane (tilePoint high j i (0,-2)),plane (tilePoint high j i (0,2))⟩

theorem readGridGlyph_exact (high : Bool) (layout : GridLayout) (j i : Int) :
    readGridGlyph high (layout.initialPlane high) j i = layout.get j i := by
  unfold readGridGlyph GridLayout.initialPlane
  rw [read_tile high _ _ _ j i (0,-2) (by cases high <;> decide) (by cases high <;> decide),
    read_tile high _ _ _ j i (0,2) (by cases high <;> decide) (by cases high <;> decide)]
  change Glyph.mk ((layout.get j i).seed (0,-2)) ((layout.get j i).seed (0,2)) = layout.get j i
  cases layout.get j i with
  | mk a b => cases a <;> cases b <;> decide

theorem readGridSeamTwo_exact (high : Bool) (layout : GridLayout) (j i : Int) :
    evolve (rule high) 2 (layout.initialPlane high) (tilePoint high j i (1,0)) =
      ((layout.get j i).below && (layout.get j i).above) := by
  rw [GridLayout.initialPlane,evolve_grid,
    read_tile high _ _ _ j i (1,0) (by cases high <;> decide) (by cases high <;> decide),Glyph.seam_two]

structure GridState (high : Bool) where
  layout : GridLayout
  time : Nat

def GridState.initial (high : Bool) (layout : GridLayout) : GridState high := ⟨layout,0⟩

def GridState.advance (state : GridState high) (t : Nat) : GridState high := ⟨state.layout,state.time+t⟩

theorem GridState.advance_fuse (state : GridState high) (a b : Nat) :
    (state.advance a).advance b = state.advance (a+b) := by
  simp [advance,Nat.add_assoc]

structure GridSampler (high : Bool) where
  layout : GridLayout
  frame : Frame
  bottom : Int

def GridSampler.read (sampler : GridSampler high) : Config :=
  gridView high sampler.frame.left sampler.bottom fun j i => sampler.frame.read (sampler.layout.get j i)

def GridState.prepare (state : GridState high) (atlas : Atlas high) : GridSampler high :=
  ⟨state.layout,atlas.atTime state.time,bottomAt high state.time⟩

def GridState.decode (state : GridState high) : Config := (state.prepare (Atlas.build high)).read

def GridState.readWindow (state : GridState high) (atlas : Atlas high) (sites : List Point) : List Bool :=
  let sampler := state.prepare atlas
  sites.map sampler.read

theorem GridState.prepare_exact (state : GridState high) (atlas : Atlas high) :
    (state.prepare atlas).read = evolve (rule high) state.time (state.layout.initialPlane high) := by
  rw [GridLayout.initialPlane,evolve_grid]
  change gridView high (leftAt high state.time) (bottomAt high state.time)
    (fun j i => (atlas.atTime state.time).read (state.layout.get j i)) = _
  apply congrArg (gridView high (leftAt high state.time) (bottomAt high state.time))
  funext j i
  exact atlas.atTime_read state.time _

theorem GridState.readWindow_exact (state : GridState high) (atlas : Atlas high) (sites : List Point) :
    state.readWindow atlas sites = sites.map (evolve (rule high) state.time (state.layout.initialPlane high)) := by
  rw [GridState.readWindow,state.prepare_exact atlas]

theorem GridState.decode_advance (state : GridState high) (t : Nat) :
    (state.advance t).decode = evolve (rule high) t state.decode := by
  simp only [GridState.decode,GridState.prepare_exact,GridState.advance,evolve_add]

namespace GridExpressions

open SharedProgram

inductive Kind where
  | row | state | sampler | samples

def Value (high : Bool) : Kind → Type
  | .row => Layout
  | .state => GridState high
  | .sampler => GridSampler high
  | .samples => List Bool

inductive Op : List Kind → Kind → Type
  | row (layout : Layout) : Op [] .row
  | rows (first : Int) : Op [.row,.row] .state
  | jump (t : Nat) : Op [.state] .state
  | prepare : Op [.state] .sampler
  | window (sites : List Point) : Op [.sampler] .samples

def interpret (high : Bool) : Interpreter Op (Value high)
  | _,_,.row layout,.nil => layout
  | _,_,.rows first,.cons a (.cons b .nil) => GridState.initial high (.finite first #[a,b])
  | _,_,.jump t,.cons state .nil => state.advance t
  | _,_,.prepare,.cons state .nil => state.prepare (Atlas.build high)
  | _,_,.window sites,.cons sampler .nil => sites.map sampler.read

abbrev Expr := Program Op

def rowExpr (layout : Layout) : Expr Γ .row := .node (.row layout) .nil (.ret .here)

/-- Two references to the same predecessor put one evaluated row into
    the two row slots. The primitive itself also accepts independent rows. -/
def shareRow (row : Expr Γ .row) (first : Int) : Expr Γ .state :=
  row.bind (.node (.rows first) (.cons .here (.cons .here .nil)) (.ret .here))

theorem shareRow_exact (high : Bool) (row : Expr Γ .row) (env : Env (Value high) Γ) (first : Int) :
    (shareRow row first).eval (interpret high) env =
      let layout := row.eval (interpret high) env
      GridState.initial high (.finite first #[layout,layout]) :=
  Program.eval_bind (interpret high) row _ env

def advance (expr : Expr Γ .state) (t : Nat) : Expr Γ .state :=
  expr.bind (.node (.jump t) (.cons .here .nil) (.ret .here))

theorem eval_advance (high : Bool) (expr : Expr Γ .state) (env : Env (Value high) Γ) (t : Nat) :
    (advance expr t).eval (interpret high) env = (expr.eval (interpret high) env).advance t :=
  Program.eval_bind (interpret high) expr _ env

theorem eval_advance_fuse (high : Bool) (expr : Expr Γ .state) (env : Env (Value high) Γ) (a b : Nat) :
    (advance (advance expr a) b).eval (interpret high) env =
      (advance expr (a+b)).eval (interpret high) env := by
  simp only [eval_advance,GridState.advance_fuse]

def decode (high : Bool) (expr : Expr [] .state) : Config :=
  (expr.eval (interpret high) .nil).decode

theorem decode_advance (high : Bool) (expr : Expr [] .state) (t : Nat) :
    decode high (advance expr t) = evolve (rule high) t (decode high expr) := by
  simp only [decode,eval_advance,GridState.decode_advance]

def window (expr : Expr Γ .state) (sites : List Point) : Expr Γ .samples :=
  expr.bind (.node .prepare (.cons .here .nil)
    (.node (.window sites) (.cons .here .nil) (.ret .here)))

theorem window_exact (high : Bool) (expr : Expr [] .state) (sites : List Point) :
    (window expr sites).eval (interpret high) .nil = sites.map (decode high expr) :=
  Program.eval_bind (interpret high) expr _ .nil

theorem shared_window_size (layout : Layout) (first : Int) (t : Nat) (sites : List Point) :
    (window (advance (shareRow (rowExpr (Γ := []) layout) first) t) sites).nodes = 5 ∧
    (window (advance (shareRow (rowExpr (Γ := []) layout) first) t) sites).edges = 5 := by
  exact ⟨rfl,rfl⟩

end GridExpressions

end CVLab.DelayedBlocks

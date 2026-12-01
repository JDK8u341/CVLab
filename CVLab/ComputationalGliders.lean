import CVLab.SharedProgram
import CVLab.DiagonalGliderLanes

namespace CVLab.ComputationalGliders

open SharedProgram

/-- Inclusive bounds in the lane and longitudinal slot coordinates. -/
structure Tile where
  laneLo : Int
  laneHi : Int
  rowLo : Int
  rowHi : Int

def Tile.hasSlot (tile : Tile) (lane row : Int) : Bool :=
  decide (tile.laneLo ≤ lane ∧ lane ≤ tile.laneHi ∧ tile.rowLo ≤ row ∧ row ≤ tile.rowHi)

def Tile.grid (tile : Tile) (enabled : Bool) : DiagonalGliderGrid :=
  ⟨fun _ => 0, fun lane row => enabled && tile.hasSlot lane row⟩

structure State where
  tile : Tile
  enabled : Bool
  age : Nat

/-- No array is allocated. Multiple observations can reuse the same clock. -/
structure View where
  tile : Tile
  enabled : Bool
  cycles : Int
  phase : Fin 4

def State.prepare (state : State) : View :=
  ⟨state.tile,state.enabled,state.age/4,⟨state.age%4,Nat.mod_lt _ (by decide)⟩⟩

def View.read (view : View) (site : Point) : Bool :=
  let offset := view.cycles
  let key := DiagonalGliderGrid.phaseKey (fun _ => 0) view.phase (sub site (offset,offset))
  key.elim false (fun name => view.enabled && view.tile.hasSlot name.1 name.2)

def State.decode (state : State) : Config := state.prepare.read

def State.advance (state : State) (time : Nat) : State :=
  { state with age := state.age+time }

theorem State.decode_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) (state : State) :
    state.decode = evolve rule state.age ((state.tile.grid state.enabled).decode 0) := by
  funext site
  exact DiagonalGliderGrid.observationKey_exact rule supported (state.tile.grid state.enabled) (state.age,site)

theorem State.decode_advance (rule : Rule) (supported : rule = life ∨ rule = highLife) (state : State) (time : Nat) :
    (state.advance time).decode = evolve rule time state.decode := by
  rw [State.decode_exact rule supported,State.decode_exact rule supported]
  exact evolve_add rule state.age time _

theorem State.decode_four (rule : Rule) (supported : rule = life ∨ rule = highLife) (state : State) :
    evolve rule 4 state.decode = shift (1,1) state.decode := by
  rw [← State.decode_advance rule supported]
  funext site
  have cycles : ((state.age+4 : Nat) : Int)/4 = (state.age : Int)/4+1 := by omega
  have phase : (⟨(state.age+4)%4,Nat.mod_lt _ (by decide)⟩ : Fin 4) =
      ⟨state.age%4,Nat.mod_lt _ (by decide)⟩ := by
    apply Fin.ext
    change (state.age+4)%4 = state.age%4
    omega
  simp only [State.decode,State.prepare,State.advance,View.read,shift,cycles,phase]
  rw [show sub site ((state.age : Int)/4+1,(state.age : Int)/4+1) =
      sub (sub site (1,1)) ((state.age : Int)/4,(state.age : Int)/4) by
    apply Prod.ext <;> simp only [sub,Prod.fst,Prod.snd] <;> omega]

theorem State.advance_fuse (state : State) (first second : Nat) :
    (state.advance first).advance second = state.advance (first+second) := by
  simp [advance,Nat.add_assoc]

/-- Sample a finite window given by its positions, keeping the requested order. -/
def View.readWindow (view : View) (sites : List Point) : List Bool :=
  sites.map view.read

theorem View.readWindow_exact (state : State) (sites : List Point) :
    state.prepare.readWindow sites = sites.map state.decode := rfl

theorem Tile.decode_marker (tile : Tile) (enabled : Bool) (lane row : Int) :
    (State.mk tile enabled 0).decode ((tile.grid enabled).readSite lane row) =
      (enabled && tile.hasSlot lane row) := by
  rw [State.decode_exact life (.inl rfl)]
  exact (tile.grid enabled).read lane row

inductive Kind where
  | bit | state | view | samples

def Value : Kind → Type
  | .bit => Bool
  | .state => State
  | .view => View
  | .samples => List Bool

inductive Op : List Kind → Kind → Type
  | literal (bit : Bool) : Op [] .bit
  | xor : Op [.bit,.bit] .bit
  | tile (bounds : Tile) : Op [.bit] .state
  | jump (time : Nat) : Op [.state] .state
  | prepare : Op [.state] .view
  | sample (site : Point) : Op [.view] .bit
  | pair : Op [.bit,.bit] .samples

def interpret : Interpreter Op Value
  | _,_,.literal bit,.nil => bit
  | _,_,.xor,.cons left (.cons right .nil) => Bool.xor left right
  | _,_,.tile bounds,.cons enabled .nil => ⟨bounds,enabled,0⟩
  | _,_,.jump time,.cons state .nil => state.advance time
  | _,_,.prepare,.cons state .nil => state.prepare
  | _,_,.sample site,.cons view .nil => view.read site
  | _,_,.pair,.cons left (.cons right .nil) => [left,right]

abbrev Expr := Program Op

def decode (expr : Expr [] .state) : Config :=
  (expr.eval interpret .nil).decode

theorem decode_total (expr : Expr [] .state) :
    ∃ config : Config, decode expr = config ∧ ∀ other, decode expr = other → other = config :=
  ⟨decode expr,rfl,fun _ eq => eq.symm⟩

def make (tile : Tile) (enabled : Bool) : Expr [] .state :=
  .node (.literal enabled) .nil (.node (.tile tile) (.cons .here .nil) (.ret .here))

def next (time : Nat) : Expr (.state::Γ) .state :=
  .node (.jump time) (.cons .here .nil) (.ret .here)

def advance (expr : Expr Γ .state) (time : Nat) : Expr Γ .state :=
  expr.bind (next time)

theorem eval_advance (expr : Expr Γ .state) (time : Nat) (env : Env Value Γ) :
    (advance expr time).eval interpret env = (expr.eval interpret env).advance time :=
  Program.eval_bind interpret expr (next time) env

theorem decode_advance (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (expr : Expr [] .state) (time : Nat) :
    decode (advance expr time) = evolve rule time (decode expr) := by
  unfold decode
  rw [eval_advance,State.decode_advance rule supported]

/-- Fuse adjacent jumps above any shared prefix. The prefix is executed once. -/
theorem eval_advance_fuse (expr : Expr Γ .state) (first second : Nat) (env : Env Value Γ) :
    (advance (advance expr first) second).eval interpret env =
      (advance expr (first+second)).eval interpret env := by
  simp only [eval_advance,State.advance_fuse]

theorem advance_nodes (expr : Expr Γ .state) (time : Nat) :
    (advance expr time).nodes = expr.nodes+1 :=
  Program.bind_nodes expr (next time)

/-- The two sample instructions share one prepared clock by referring to the
    same predecessor. Their operands have different indices as the context grows. -/
def samplePair (first second : Point) : Expr (.state::Γ) .samples :=
  .node .prepare (.cons .here .nil)
    (.node (.sample first) (.cons .here .nil)
      (.node (.sample second) (.cons (.there .here) .nil)
        (.node .pair (.cons (.there .here) (.cons .here .nil)) (.ret .here))))

theorem samplePair_exact (expr : Expr Γ .state) (env : Env Value Γ) (first second : Point) :
    (expr.bind (samplePair first second)).eval interpret env =
      [first,second].map (expr.eval interpret env).decode := by
  rw [Program.eval_bind]
  rfl

def independent : Expr [.bit,.bit] .bit :=
  .node .xor (.cons .here (.cons (.there .here) .nil)) (.ret .here)

def shared : Expr [.bit,.bit] .bit :=
  .node .xor (.cons .here (.cons .here .nil)) (.ret .here)

def bitInputs (left right : Bool) : Env Value [.bit,.bit] :=
  Env.cons (Value := Value) (s := Kind.bit) left (Env.cons (Value := Value) (s := Kind.bit) right .nil)

theorem shared_zero (left right : Bool) :
    shared.eval interpret (bitInputs left right) = false := by
  cases left <;> rfl

theorem independent_separated :
    independent.eval interpret (bitInputs true false) = true := rfl

end CVLab.ComputationalGliders

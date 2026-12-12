import CVLab.FrontSixthDisplacement

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.NaturalGraph

open SharedProgram
open Graph (Value)
open Dense Relative

/-- Interpret action nodes directly as natural numbers. Only a literal
    constructs a singleton input, and concatenation consumes two codes. -/
@[nospecialize] private def run (compile : Input → Nat) (join : Nat → Nat → Nat)
    (graph : Program (ActionProgram.Op high t) Γ .action) (codes : Env (Value Nat) Γ) : Nat :=
  graph.eval (Value := Value Nat) (s := .action)
    (Graph.project (fun bit n => compile [⟨bit,n⟩]) join) codes

def runPlaced (graph : Program (ActionProgram.Op high t) Γ .action) (codes : Env (Value Nat) Γ) :
    Nat := run Layout.compile Layout.append graph codes

def runRelative (graph : Program (ActionProgram.Op high t) Γ .action) (codes : Env (Value Nat) Γ) :
    Nat := run Universal.compile Universal.append graph codes

/-- A separate projection for callers that need an absolute cut while
    using relative codes. A concatenation only adds its two spans. -/
def runWidth (graph : Program (ActionProgram.Op high t) Γ .action) (lengths : Env (Value Nat) Γ) :
    Nat :=
  graph.eval (Value := Value Nat) (s := .action)
    (Graph.project (fun _ n => n) Nat.add) lengths

/-- The same reference is looked up in both environments, including
    when several operands use it. No assumption of distinct codes. -/
private theorem simulate (compile : Input → Nat) (join : Nat → Nat → Nat)
    (leaf : Bool → Nat → α) (op : α → α → α) (index : α → Nat)
    (block : ∀ bit n, compile [⟨bit,n⟩] = index (leaf bit n))
    (concat : ∀ a b, index (op a b) = join (index a) (index b))
    (graph : Program (ActionProgram.Op high t) Γ .action)
    (codes : Env (Value Nat) Γ) (source : Env (Value α) Γ)
    (agree : ∀ r : Ref Γ .action, codes.lookup r = index (source.lookup r)) :
    run compile join graph codes = index
      (graph.eval (Value := Value α) (s := .action) (Graph.project leaf op) source) := by
  refine Graph.simulate (fun x a => x = index a) (fun bit n => compile [⟨bit,n⟩]) join
    leaf op block ?_ graph codes source ?_
  · intro x y a b s t
    rw [s,t,concat]
  · intro k r
    cases k with
    | action => exact agree r
    | history | response => trivial

private theorem expand (compile : Input → Nat) (join : Nat → Nat → Nat)
    (concat : ∀ a b, compile (a++b) = join (compile a) (compile b))
    (graph : Program (ActionProgram.Op high t) Γ .action)
    (codes : Env (Value Nat) Γ) (inputs : Env (Value Input) Γ)
    (agree : ∀ r : Ref Γ .action, codes.lookup r = compile (inputs.lookup r)) :
    run compile join graph codes = compile (Graph.expand graph inputs) :=
  simulate (α := Input) compile join (fun bit n => [⟨bit,n⟩]) List.append compile
    (fun _ _ => rfl) concat graph codes inputs agree

theorem runPlaced_exact (graph : Program (ActionProgram.Op high t) Γ .action)
    (codes : Env (Value Nat) Γ) (inputs : Env (Value Input) Γ)
    (agree : ∀ r : Ref Γ .action, codes.lookup r = Layout.compile (inputs.lookup r)) :
    runPlaced graph codes = Layout.compile (Graph.expand graph inputs) :=
  expand _ _ Layout.compile_append graph codes inputs agree

theorem runRelative_exact (graph : Program (ActionProgram.Op high t) Γ .action)
    (codes : Env (Value Nat) Γ) (inputs : Env (Value Input) Γ)
    (agree : ∀ r : Ref Γ .action, codes.lookup r = Universal.compile (inputs.lookup r)) :
    runRelative graph codes = Universal.compile (Graph.expand graph inputs) :=
  expand _ _ Universal.compile_append graph codes inputs agree

theorem runWidth_exact (graph : Program (ActionProgram.Op high t) Γ .action)
    (lengths : Env (Value Nat) Γ) (inputs : Env (Value Input) Γ)
    (agree : ∀ r : Ref Γ .action, lengths.lookup r = FrontStream.span (inputs.lookup r)) :
    runWidth graph lengths = FrontStream.span (Graph.expand graph inputs) :=
  expand _ _ span_append graph lengths inputs agree

theorem runPlaced_tokens (graph : Program (ActionProgram.Op high t) Γ .action)
    (codes : Env (Value Nat) Γ) (tokens : Env (Value Token) Γ)
    (agree : ∀ r : Ref Γ .action, codes.lookup r = Layout.ordinal (tokens.lookup r)) :
    runPlaced graph codes = Layout.ordinal (Token.run graph tokens) := by
  refine simulate Layout.compile Layout.append (fun bit n => Token.compile [⟨bit,n⟩])
    Token.append Layout.ordinal (fun _ _ => rfl) ?_ graph codes tokens agree
  intro a b
  rw [Layout.append,Layout.restore_ordinal,Layout.restore_ordinal]

theorem runRelative_words (graph : Program (ActionProgram.Op high t) Γ .action)
    (codes : Env (Value Nat) Γ) (words : Env (Value Word) Γ)
    (agree : ∀ r : Ref Γ .action, codes.lookup r = Universal.ordinal (words.lookup r)) :
    runRelative graph codes = Universal.ordinal (Graph.run graph words) :=
  simulate Universal.compile Universal.append (fun bit n => encode [⟨bit,n⟩])
    Word.append Universal.ordinal (fun _ _ => rfl) (fun a b => (Universal.append_ordinal a b).symm)
    graph codes words agree

open Universal (forget forget_compile forget_append)

/-- Dropping placement on every input reference or only on the output
    produces the same code, even if distinct input codes become equal. -/
theorem run_forget (graph : Program (ActionProgram.Op high t) Γ .action)
    (p r : Env (Value Nat) Γ)
    (agree : ∀ x : Ref Γ .action, r.lookup x = forget (p.lookup x)) :
    runRelative graph r = forget (runPlaced graph p) :=
  simulate Universal.compile Universal.append (fun bit n => Layout.compile [⟨bit,n⟩])
    Layout.append forget (fun _ _ => (forget_compile _).symm) forget_append graph r p agree

def placed (graph : Program (ActionProgram.Op high t) [] .action) := runPlaced graph .nil

def relative (graph : Program (ActionProgram.Op high t) [] .action) := runRelative graph .nil

def width (graph : Program (ActionProgram.Op high t) [] .action) := runWidth graph .nil

theorem placed_exact (graph : Program (ActionProgram.Op high t) [] .action) :
    placed graph = Layout.compile (Graph.expand graph .nil) :=
  runPlaced_exact graph .nil .nil (fun r => nomatch r)

theorem relative_exact (graph : Program (ActionProgram.Op high t) [] .action) :
    relative graph = Universal.compile (Graph.expand graph .nil) :=
  runRelative_exact graph .nil .nil (fun r => nomatch r)

theorem width_exact (graph : Program (ActionProgram.Op high t) [] .action) :
    width graph = FrontStream.span (Graph.expand graph .nil) :=
  runWidth_exact graph .nil .nil (fun r => nomatch r)

theorem placed_tokens (graph : Program (ActionProgram.Op high t) [] .action) :
    placed graph = Layout.ordinal (Token.evaluate graph) :=
  runPlaced_tokens graph .nil .nil (fun r => nomatch r)

theorem relative_words (graph : Program (ActionProgram.Op high t) [] .action) :
    relative graph = Universal.ordinal (Graph.evaluate graph) :=
  runRelative_words graph .nil .nil (fun r => nomatch r)

/-- Forget placement at the output or at every action node. -/
theorem relative_of_placed (graph : Program (ActionProgram.Op high t) [] .action) :
    Universal.ordinal (Layout.restore (placed graph)).word = relative graph :=
  (run_forget graph .nil .nil (fun r => nomatch r)).symm

theorem placed_double (graph : Program (ActionProgram.Op high t) [] .action) (e : Nat) :
    Layout.power (placed graph) (2^e) = placed (graph.bind (ActionProgram.double high t e)) := by
  rw [placed_tokens,placed_tokens,Layout.power,Layout.restore_ordinal,Token.eval_double]

theorem relative_double (graph : Program (ActionProgram.Op high t) [] .action) (e : Nat) :
    Universal.power (relative graph) (2^e) = relative (graph.bind (ActionProgram.double high t e)) := by
  rw [relative_words,relative_words,Universal.power_ordinal,Universal.exact]
  exact Relative.of_eqv (Graph.replace_double graph e)

theorem placed_window (graph : Program (ActionProgram.Op high t) [] .action)
    (q : BlockProgram rule v) (late : 60 ≤ v) (row past : Int → Bool) (edge : Int)
    (initial : ∀ x, x < 0 → past x = row (edge+x))
    (covers : FrontStream.Covers row edge (Graph.expand graph .nil)) (n : Nat) :
    let a := Layout.restore (placed graph)
    let cut := edge + (a.width : Int)
    a.word.window q late (q.catalog.encode past) (samples row cut n) =
      samples (fun x => Obs rule v x row) (cut-v) n := by
  rw [placed_tokens,Layout.restore_ordinal]
  exact Token.eval_window graph q late row past edge initial covers n

/-- The true span is evaluated by addition on the original graph.
    A shortest relative representative need not place the cut correctly. -/
theorem relative_window (graph : Program (ActionProgram.Op high t) [] .action)
    (q : BlockProgram rule v) (late : 60 ≤ v) (row past : Int → Bool) (edge : Int)
    (initial : ∀ x, x < 0 → past x = row (edge+x))
    (covers : FrontStream.Covers row edge (Graph.expand graph .nil)) (n : Nat) :
    let cut := edge + (width graph : Int)
    (Universal.restore (relative graph)).window q late (q.catalog.encode past) (samples row cut n) =
      samples (fun x => Obs rule v x row) (cut-v) n := by
  rw [relative_exact,width_exact,Universal.compile]
  exact (Relative.Equiv.window (Universal.restore_ordinal _) q late _ _).trans
    (window_encode q late row past edge _ initial covers n)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.NaturalGraph

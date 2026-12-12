import CVLab.FrontSixthNaturalGraph
import CVLab.FrontSixthSide

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.ModularGraph

open SharedProgram
open Graph (Value)
open Relative

/-- Literal lengths are reduced immediately, even in dead branches of the graph. -/
def reduce (k : Nat) (pos : 0 < k) (n : Nat) : Fin k := ⟨n % k,Nat.mod_lt n pos⟩

theorem reduce_add (k : Nat) (pos : 0 < k) (a b : Nat) :
    reduce k pos (a+b) = reduce k pos a + reduce k pos b :=
  Fin.ext (Nat.add_mod a b k)

/-- A standalone span projection. Each action slot holds a residue, so
    even intermediate sums are reduced before reuse. -/
def runResidue (k : Nat) (pos : 0 < k) (graph : Program (ActionProgram.Op high t) Γ .action)
    (inputs : Env (Value (Fin k)) Γ) : Fin k :=
  graph.eval (Value := Value (Fin k)) (s := .action)
    (Graph.project (fun _ n => reduce k pos n) (· + ·)) inputs

abbrev Code (k : Nat) := Nat × Fin k

def join (x y : Code k) : Code k := (Universal.append x.1 y.1,x.2+y.2)

/-- Evaluate both coordinates in a single traversal. The residue is the
    only placement information carried alongside the relative action. -/
def run (k : Nat) (pos : 0 < k) (graph : Program (ActionProgram.Op high t) Γ .action)
    (inputs : Env (Value (Code k)) Γ) : Code k :=
  graph.eval (Value := Value (Code k)) (s := .action)
    (Graph.project (fun bit n => (Universal.compile [⟨bit,n⟩],reduce k pos n)) join) inputs

private theorem simulate (leaf : Bool → Nat → α) (op : α → α → α) (save : Input → α)
    (block : ∀ bit n, leaf bit n = save [⟨bit,n⟩])
    (concat : ∀ a b, save (a++b) = op (save a) (save b))
    (graph : Program (ActionProgram.Op high t) Γ .action)
    (values : Env (Value α) Γ) (inputs : Env (Value Input) Γ)
    (agree : ∀ r : Ref Γ .action, values.lookup r = save (inputs.lookup r)) :
    graph.eval (Value := Value α) (s := .action) (Graph.project leaf op) values =
      save (Graph.expand graph inputs) := by
  refine Graph.simulate (fun x a => x = save a) leaf op (fun bit n => [⟨bit,n⟩]) List.append
    block ?_ graph values inputs ?_
  · intro x y a b left right
    rw [left,right]
    exact (concat a b).symm
  · intro kind ref
    cases kind with
    | action => exact agree ref
    | history | response => trivial

theorem runResidue_exact (k : Nat) (pos : 0 < k)
    (graph : Program (ActionProgram.Op high t) Γ .action)
    (values : Env (Value (Fin k)) Γ) (inputs : Env (Value Input) Γ)
    (agree : ∀ r : Ref Γ .action, values.lookup r = reduce k pos (FrontStream.span (inputs.lookup r))) :
    runResidue k pos graph values = reduce k pos (FrontStream.span (Graph.expand graph inputs)) := by
  refine simulate (fun _ n => reduce k pos n) (· + ·) (fun a => reduce k pos (FrontStream.span a))
    (fun _ _ => rfl) ?_ graph values inputs agree
  intro a b
  simp only [span_append,reduce_add]

/-- Specification only. This uses the unreduced length of a literal input. -/
def save (k : Nat) (pos : 0 < k) (a : Input) : Code k :=
  (Universal.compile a,reduce k pos (FrontStream.span a))

theorem run_exact (k : Nat) (pos : 0 < k)
    (graph : Program (ActionProgram.Op high t) Γ .action)
    (values : Env (Value (Code k)) Γ) (inputs : Env (Value Input) Γ)
    (agree : ∀ r : Ref Γ .action, values.lookup r = save k pos (inputs.lookup r)) :
    run k pos graph values = save k pos (Graph.expand graph inputs) := by
  refine simulate (fun bit n => (Universal.compile [⟨bit,n⟩],reduce k pos n)) join (save k pos)
    (fun _ _ => rfl) ?_ graph values inputs agree
  intro a b
  simp only [save,join,Universal.compile_append,span_append,reduce_add]

def residue (k : Nat) (pos : 0 < k) (graph : Program (ActionProgram.Op high t) [] .action) : Fin k :=
  runResidue k pos graph .nil

def evaluate (k : Nat) (pos : 0 < k) (graph : Program (ActionProgram.Op high t) [] .action) : Code k :=
  run k pos graph .nil

theorem residue_exact (k : Nat) (pos : 0 < k)
    (graph : Program (ActionProgram.Op high t) [] .action) :
    (residue k pos graph).val = FrontStream.span (Graph.expand graph .nil) % k :=
  congrArg Fin.val (runResidue_exact k pos graph .nil .nil (fun r => nomatch r))

theorem evaluate_exact (k : Nat) (pos : 0 < k)
    (graph : Program (ActionProgram.Op high t) [] .action) :
    evaluate k pos graph = (NaturalGraph.relative graph,residue k pos graph) := by
  rw [evaluate,run_exact k pos graph .nil .nil (fun r => nomatch r),NaturalGraph.relative_exact,
    residue,runResidue_exact k pos graph .nil .nil (fun r => nomatch r)]
  rfl

theorem residue_placed (k : Nat) (pos : 0 < k)
    (graph : Program (ActionProgram.Op high t) [] .action) :
    (residue k pos graph).val = Universal.distance (NaturalGraph.placed graph) % k := by
  rw [NaturalGraph.placed_exact,Universal.distance,Dense.Layout.compile_span,residue_exact]

/-- Repetition keeps the action exponent intact and reduces the
    displacement multiplier before multiplication. -/
def power (k : Nat) (pos : 0 < k) (p : Code k) (n : Nat) : Code k :=
  (Universal.power p.1 n,reduce k pos n * p.2)

theorem evaluate_double (k : Nat) (pos : 0 < k)
    (graph : Program (ActionProgram.Op high t) [] .action) (e : Nat) :
    power k pos (evaluate k pos graph) (2^e) =
      evaluate k pos (graph.bind (ActionProgram.double high t e)) := by
  rw [evaluate_exact,evaluate_exact]
  refine Prod.ext (NaturalGraph.relative_double graph e) (Fin.ext ?_)
  simp only [power,Fin.val_mul,reduce,residue_placed,← NaturalGraph.placed_double,
    Universal.Side.power_mod]

def recover (p : Code k) : Nat := Universal.Side.align k (Universal.locate p.1) p.2.val

/-- Only the output needs a promised upper bound. -/
theorem recover_run (k : Nat) (pos : 0 < k)
    (graph : Program (ActionProgram.Op high t) Γ .action)
    (values : Env (Value (Code k)) Γ) (inputs : Env (Value Input) Γ)
    (agree : ∀ r : Ref Γ .action, values.lookup r = save k pos (inputs.lookup r))
    (small : FrontStream.span (Graph.expand graph inputs) ≤ M) (fits : Universal.Side.count M ≤ k) :
    recover (run k pos graph values) = FrontStream.span (Graph.expand graph inputs) := by
  rw [run_exact k pos graph values inputs agree]
  exact Universal.Side.span_exact small fits

theorem recover_exact (k : Nat) (pos : 0 < k)
    (graph : Program (ActionProgram.Op high t) [] .action)
    (small : FrontStream.span (Graph.expand graph .nil) ≤ M) (fits : Universal.Side.count M ≤ k) :
    recover (evaluate k pos graph) = FrontStream.span (Graph.expand graph .nil) :=
  recover_run k pos graph .nil .nil (fun r => nomatch r) small fits

theorem lift_exact (k : Nat) (pos : 0 < k)
    (graph : Program (ActionProgram.Op high t) [] .action)
    (small : FrontStream.span (Graph.expand graph .nil) ≤ M) (fits : Universal.Side.count M ≤ k) :
    let p := evaluate k pos graph
    Universal.lift? p.1 (recover p) = some (NaturalGraph.placed graph) := by
  dsimp only
  rw [recover_exact _ _ _ small fits,evaluate_exact,Universal.lift_some,NaturalGraph.placed_exact,
    NaturalGraph.relative_exact,Universal.forget_compile]
  exact ⟨rfl,Dense.Layout.compile_span _⟩

theorem window_exact (k : Nat) (pos : 0 < k)
    (graph : Program (ActionProgram.Op high t) [] .action)
    (small : FrontStream.span (Graph.expand graph .nil) ≤ M) (fits : Universal.Side.count M ≤ k)
    (q : BlockProgram rule v) (late : 60 ≤ v) (row past : Int → Bool) (edge : Int)
    (initial : ∀ x, x < 0 → past x = row (edge+x))
    (covers : FrontStream.Covers row edge (Graph.expand graph .nil)) (n : Nat) :
    let p := evaluate k pos graph
    let cut := edge + (recover p : Int)
    (Universal.restore p.1).window q late (q.catalog.encode past) (samples row cut n) =
      samples (fun x => Obs rule v x row) (cut-v) n := by
  dsimp only
  rw [recover_exact _ _ _ small fits,← NaturalGraph.width_exact,evaluate_exact]
  exact NaturalGraph.relative_window graph q late row past edge initial covers n

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.ModularGraph

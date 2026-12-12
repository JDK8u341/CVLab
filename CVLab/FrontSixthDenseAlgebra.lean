import CVLab.FrontSixthDenseCapacity
import CVLab.FrontSixthAllAgesRewrite

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

open SharedProgram
open Graph (Value)


/-- A placement length and exactly one of its observable actions. -/
structure Token where
  width : Nat
  ordinal : Nat
  valid : ordinal < count width
  deriving DecidableEq

namespace Token

def index (a : Token) : Fin (count a.width) := ⟨a.ordinal,a.valid⟩

def ofWord (a : Word) : Token := ⟨a.width,(rank a).val,(rank a).isLt⟩

def word (a : Token) : Word := get a.width a.index

theorem ext {a b : Token} (len : a.width = b.width) (idx : a.index.val = b.index.val) : a = b := by
  obtain ⟨u,i,_⟩ := a
  obtain ⟨v,j,_⟩ := b
  change u = v at len
  change i = j at idx
  subst v j
  rfl

theorem ofWord_word (a : Token) : ofWord a.word = a :=
  ext rfl (rank_get a.width a.index)

theorem equal_iff (a b : Word) : ofWord a = ofWord b ↔ a.Eqv b := by
  constructor
  · intro eq
    exact (rank_exact (a := a) (b := b) (congrArg width eq)).mp
      (congrArg (fun x => x.index.val) eq)
  · intro eq
    exact ext eq.1 ((rank_exact eq.1).mpr eq)

def compile (input : Input) : Token := ofWord (encode input)

def append (a b : Token) : Token := ofWord (a.word.append b.word)

def power (a : Token) (n : Nat) : Token := ofWord (a.word.power n)

theorem append_ofWord (a b : Word) :
    (ofWord a).append (ofWord b) = ofWord (a.append b) :=
  (equal_iff _ _).mpr ((get_rank a).append (get_rank b))

theorem power_ofWord (a : Word) (n : Nat) :
    (ofWord a).power n = ofWord (a.power n) :=
  (equal_iff _ _).mpr ((get_rank a).power n)

theorem compile_append (a b : Input) : compile (a++b) = (compile a).append (compile b) := by
  rw [compile,compile,compile,append_ofWord,eq_comm,equal_iff]
  refine ⟨?_,?_⟩
  · rw [Word.append_width]
    exact (span_append a b).symm
  · intro rule v q late code
    rw [Word.apply_append,apply_encode,apply_encode,apply_encode,q.advance_append]

theorem compile_power (a : Input) (n : Nat) : compile (copies a n) = (compile a).power n := by
  rw [compile,compile,power_ofWord,eq_comm,equal_iff]
  exact power_encode a n

theorem compile_replay (a : Token) : compile a.word.replay = a := by
  refine Eq.trans ?_ (ofWord_word a)
  apply (equal_iff _ _).mpr
  refine ⟨a.word.span,?_⟩
  intro rule t q late code
  rw [apply_encode,a.word.apply_replay]

theorem append_assoc (a b c : Token) : (a.append b).append c = a.append (b.append c) := by
  have assoc := congrArg compile (List.append_assoc a.word.replay b.word.replay c.word.replay)
  simpa only [compile_append,compile_replay] using assoc

theorem empty_append (a : Token) : (compile []).append a = a := by
  simpa only [List.nil_append,compile_replay] using (compile_append [] a.word.replay).symm

theorem append_empty (a : Token) : a.append (compile []) = a := by
  simpa only [List.append_nil,compile_replay] using (compile_append a.word.replay []).symm

theorem power_add (a : Token) (m n : Nat) :
    a.power (m+n) = (a.power m).append (a.power n) := by
  have h := congrArg compile (copies_add a.word.replay m n)
  simpa only [compile_append,compile_power,compile_replay] using h

/-- Store a canonical token at every action node, including shared intermediate results. -/
def run (graph : Program (ActionProgram.Op high t) Γ .action) (inputs : Env (Value Token) Γ) : Token :=
  graph.eval (Value := Value Token) (s := .action)
    (Graph.project (fun bit n => compile [⟨bit,n⟩]) append) inputs

theorem run_exact (graph : Program (ActionProgram.Op high t) Γ .action)
    (tokens : Env (Value Token) Γ) (words : Env (Value Word) Γ)
    (agree : ∀ r : Ref Γ .action, tokens.lookup r = ofWord (words.lookup r)) :
    run graph tokens = ofWord (Graph.run graph words) := by
  refine Graph.simulate (fun x w => x = ofWord w)
    (fun bit n => compile [⟨bit,n⟩]) append (fun bit n => encode [⟨bit,n⟩]) Word.append
    (fun _ _ => rfl) ?_ graph tokens words ?_
  · intro a b x y h k
    rw [h,k,append_ofWord]
  · intro sort r
    cases sort with
    | action => exact agree r
    | history | response => trivial

def evaluate (graph : Program (ActionProgram.Op high t) [] .action) : Token := run graph .nil

theorem eval_closed (graph : Program (ActionProgram.Op high t) [] .action) :
    evaluate graph = ofWord (Graph.evaluate graph) :=
  run_exact graph .nil .nil (fun r => nomatch r)

theorem eval_expand (graph : Program (ActionProgram.Op high t) [] .action) :
    evaluate graph = compile (Graph.expand graph .nil) :=
  (eval_closed graph).trans ((equal_iff _ _).mpr (Graph.eval_closed graph))

theorem eval_double (graph : Program (ActionProgram.Op high t) [] .action) (e : Nat) :
    (evaluate graph).power (2^e) = evaluate (graph.bind (ActionProgram.double high t e)) := by
  rw [eval_closed,eval_closed,power_ofWord,equal_iff]
  exact Graph.replace_double graph e

theorem eval_window (graph : Program (ActionProgram.Op high t) [] .action)
    (q : BlockProgram rule v) (late : 60 ≤ v) (row past : Int → Bool) (edge : Int)
    (initial : ∀ x, x < 0 → past x = row (edge+x))
    (covers : FrontStream.Covers row edge (Graph.expand graph .nil)) (n : Nat) :
    let cut := edge + ((evaluate graph).width : Int)
    (evaluate graph).word.window q late (q.catalog.encode past) (samples row cut n) =
      samples (fun x => Obs rule v x row) (cut-v) n := by
  rw [eval_closed]
  exact (Word.window_eqv (get_rank (Graph.evaluate graph)) q late _ _).trans
    (Graph.eval_window graph q late row past edge initial covers n)

end Token

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

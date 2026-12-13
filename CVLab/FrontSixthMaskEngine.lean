import CVLab.FrontSixthMaskPriorityPick
import CVLab.FrontSixthMaskPriorityRun
import CVLab.FrontSixthMaskPhysical

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

open ContiguousSeam.CountTransfer
open Universal (RightZero locate)


/-- Runtime fields have no mask index. A List-valued implicit argument
    to a dependent reader can still be evaluated by Lean's compiler.
    A priority code, lengths and the local decoder are needed. -/
structure Reader where
  len : Nat
  code : Fin 94
  depth : Nat
  query : Pair → Pair → Nat → Bool × Nat

namespace Reader

def accept (a : Reader) (l r : Pair) := Priority.Code.hit a.code l r

def run (b : Bool) (n : Nat) : Reader :=
  ⟨n,Priority.Code.runCode b n,0,fun l r i => (fastBit b n l r i,0)⟩

def append (a b : Reader) : Reader :=
  ⟨a.len+b.len,Priority.Code.compose a.code b.code,max a.depth b.depth + 1,fun l r i =>
    let c := Priority.Code.pick a.code b.code l r
    let ans := if i < a.len then a.query l c i else b.query c r (i-a.len)
    (ans.1,ans.2+1)⟩

variable {m u v : List Bool} {a b : Reader}

/-- Only successful queries have semantic content. The cost bound
    holds for every call, including calls outside the valid range. -/
structure Implements (a : Reader) (p : Piece m) : Prop where
  len : a.len = p.len
  code : a.code = Priority.Code.rank m
  depth : a.depth = p.depth
  query : ∀ l r, entry (table m) l r = true → a.query l r = p.query l r

theorem run_impl (b : Bool) (n : Nat) : (run b n).Implements (Piece.run b n) :=
  ⟨rfl,Priority.Code.runCode_eq b n,rfl,fun _ _ _ => rfl⟩

theorem Implements.append {p : Piece u} {q : Piece v} (x : a.Implements p) (y : b.Implements q) :
    (a.append b).Implements (p.append q) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Reader.append,Piece.append_length,x.len,y.len]
  · simp only [Reader.append,x.code,y.code,Priority.Code.rank_append]
  · simp only [Reader.append,x.depth,y.depth,Piece.append_depth]
  intro l r ok
  obtain ⟨front,back,_⟩ := p.best_spec q l r ok
  funext i
  simp only [Reader.append,Piece.append,Piece.descend,Piece.via_eq,x.code,y.code,
    Priority.Code.pick_best p q l r ok,x.len,x.query _ _ front,y.query _ _ back]

def Bounded (a : Reader) := ∀ l r i, (a.query l r i).2 ≤ a.depth

theorem Bounded.append (x : a.Bounded) (y : b.Bounded) : (a.append b).Bounded := by
  intro l r i
  simp only [Reader.append]
  split
  · exact Nat.succ_le_succ (Nat.le_trans (x ..) (Nat.le_max_left ..))
  · exact Nat.succ_le_succ (Nat.le_trans (y ..) (Nat.le_max_right ..))

end Reader

/-- Only proofs mention the full sequence. -/
structure Engine where
  data : Reader
  certified : ∃ m, ∃ p : Piece m, data.Implements p
  visits : data.Bounded

namespace Engine

variable {m u v : List Bool} {a b : Engine} {l r : Pair} {z : Nat}

def Models (a : Engine) (m : List Bool) : Prop := ∃ p : Piece m, a.data.Implements p

def run (b : Bool) (n : Nat) : Engine :=
  ⟨Reader.run b n,⟨_,_,Reader.run_impl b n⟩,fun _ _ _ => Nat.le_refl _⟩

def append (a b : Engine) : Engine :=
  ⟨a.data.append b.data,by
    obtain ⟨u,p,h⟩ := a.certified
    obtain ⟨v,q,k⟩ := b.certified
    exact ⟨_,_,h.append k⟩,a.visits.append b.visits⟩

theorem run_models (b : Bool) (n : Nat) : (run b n).Models (List.replicate n b) :=
  ⟨_,Reader.run_impl b n⟩

theorem Models.append (x : a.Models u) (y : b.Models v) : (a.append b).Models (u++v) := by
  obtain ⟨p,h⟩ := x
  obtain ⟨q,k⟩ := y
  exact ⟨_,h.append k⟩

theorem Models.len (x : a.Models m) : a.data.len = m.length := by
  obtain ⟨p,h⟩ := x
  exact h.len.trans p.length_eq

theorem Models.code (x : a.Models m) : a.data.code = Priority.Code.rank m := by
  obtain ⟨_,h⟩ := x
  exact h.code

theorem Models.hit (x : a.Models m) (l r : Pair) :
    a.data.accept l r = entry (table m) l r := by
  rw [Reader.accept,x.code,Priority.Code.hit_rank]

theorem Models.exact (x : a.Models m) (zero : RightZero z) (len : locate z = 8) (l r : Pair) :
    a.data.accept l r = true ↔ Physical z m l r := by rw [x.hit,physical_iff zero len]

def bits (a : Engine) (l r : Pair) (i : Nat) := (a.data.query l r i).1

theorem Models.sound (x : a.Models m) (ok : a.data.accept l r = true) :
    Fits m l r (a.bits l r) := by
  rw [x.hit] at ok
  obtain ⟨p,h⟩ := x
  unfold bits
  rw [h.query l r ok]
  exact p.sound l r ok

theorem Models.optimal (x : a.Models m) (ok : a.data.accept l r = true)
    {y : Nat → Bool} (valid : Fits m l r y) : Lex m.length (a.bits l r) y := by
  rw [x.hit] at ok
  obtain ⟨p,h⟩ := x
  unfold bits
  rw [h.query l r ok]
  exact p.optimal l r ok _ valid

theorem Models.same (x : a.Models m) (y : b.Models m) (ok : a.data.accept l r = true)
    (i : Nat) (inside : i < a.data.len+2) : a.bits l r i = b.bits l r i := by
  have yes : b.data.accept l r := by rwa [y.hit,← x.hit]
  rw [x.len] at inside
  exact (x.optimal ok (y.sound yes)).eq (y.optimal yes (x.sound ok)) _ inside

/-- Endpoints are checked once at construction. The mask, the chosen
    endpoints and the engine need not be passed again to query a bit. -/
structure Answer (a : Engine) (l r : Pair) where
  point : Nat → Bool × Nat
  accepted : a.data.accept l r
  eq : point = a.data.query l r

def solve (a : Engine) (l r : Pair) : Option (a.Answer l r) :=
  if ok : a.data.accept l r then some ⟨a.data.query l r,ok,rfl⟩ else none

theorem solve_iff (a : Engine) (l r : Pair) : (a.solve l r).isSome ↔ a.data.accept l r := by
  unfold solve
  split <;> simp [*]

theorem Models.solve_iff (x : a.Models m) (zero : RightZero z) (len : locate z = 8) (l r : Pair) :
    (a.solve l r).isSome ↔ Physical z m l r :=
  (a.solve_iff ..).trans (x.exact zero len l r)

namespace Answer

def input (s : a.Answer l r) (z i : Nat) := replay z (fun j => (s.point j).1) i

theorem joint (s : a.Answer l r) (x : a.Models m) (zero : RightZero z) (len : locate z = 8) :
    Joint ((clauses m).map Clause.request) (fun _ => z) (fun i => s.input z i.val) := by
  simp only [input,s.eq]
  exact replay_joint zero len (x.sound s.accepted).2.2

theorem same (s : a.Answer l r) (t : b.Answer l r) (x : a.Models m) (y : b.Models m)
    (z i : Nat) (inside : i < a.data.len+2) : s.input z i = t.input z i := by
  simp only [input,s.eq,t.eq,replay]
  have eq := x.same y s.accepted i inside
  unfold bits at eq
  rw [eq]

end Answer
end Engine
end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

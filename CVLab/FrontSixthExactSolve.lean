import CVLab.FrontSixthExactCache
import CVLab.SeparatorWitnessLimits

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram

open FrontStream (span)
open Universal (RightZero locate)

variable {n z : Nat} {d : Diagram n} {pins : List (Fin n)} {b : Fin n → Bool}

/-- Fix the actual spans of all specified inputs, including unused slots.
    Other inputs may have any span allowed by their action. -/
def Physical (d : Diagram n) (pins : List (Fin n)) (b : Fin n → Bool) (z : Nat) :=
  ∃ y, Joint (d.clauses.map Clause.request) (fun _ => z) y ∧
    ∀ i ∈ pins, span (y i) = 8 + (b i).toNat

theorem physical_iff (d : Diagram n) (pins : List (Fin n)) (b : Fin n → Bool)
    (zero : RightZero z) (len : locate z = 8) :
    d.Physical pins b z ↔ ∃ x, d.Solves pins b x := by
  constructor
  · rintro ⟨y,joint,fixed⟩
    refine ⟨_,extract len joint,?_⟩
    intro i mem
    rw [bits,fixed i mem]
    cases b i <;> decide
  · rintro ⟨x,ok,agree⟩
    refine ⟨inputs z x,(verify_iff _ _ _).mp ((verify_exact zero len _ x).mpr ok),?_⟩
    intro i mem
    rw [width zero len,agree i mem]

theorem unpinned (d : Diagram n) (b : Fin n → Bool) (z : Nat) :
    d.Physical [] b z ↔ Feasible (d.clauses.map Clause.request) (fun _ => z) := by
  simp [Physical,Feasible]

/-- A checked assignment is a total decoder. No second verification
    pass or choice from a purely existential proof is needed. -/
structure Solution (d : Diagram n) (pins : List (Fin n)) (b : Fin n → Bool) where
  value : Fin n → Bool
  valid : d.Solves pins b value

def Solution.witness (s : d.Solution pins b) (zero : RightZero z) (len : locate z = 8) :
    Witness (d.clauses.map Clause.request) (fun _ => z) 1 :=
  ⟨payload s.value,(verify_exact zero len _ _).mpr s.valid.1⟩

theorem Solution.pin (s : d.Solution pins b) (zero : RightZero z) (len : locate z = 8)
    {i : Fin n} (mem : i ∈ pins) :
    span ((s.witness zero len).decode i) = 8 + (b i).toNat := by
  change span (inputs z s.value i) = _
  rw [width zero len,s.valid.2 i mem]

theorem Solution.output (s : d.Solution pins b) (zero : RightZero z) (len : locate z = 8)
    {c : Clause n} (mem : c ∈ d.clauses) :
    Universal.lift? z 25 = some (Dense.Layout.compile
      (c.request.expand (s.witness zero len).decode)) :=
  placement zero (s.witness zero len).joint mem

structure Table (d : Diagram n) (pins : List (Fin n)) where
  data : SeparatorTree.WitnessTable d.tree (d.port pins)

def widthAt (d : Diagram n) (pins : List (Fin n)) := d.tree.width (d.port pins)

/-- Bound the width before computing any assignment vectors.
    Rejection here says nothing about satisfiability. -/
def prepare (d : Diagram n) (pins : List (Fin n)) (limit : Nat) : Option (d.Table pins) :=
  if d.widthAt pins ≤ limit then some ⟨d.tree.witnessTable (d.port pins) (d.inside pins)⟩ else none

theorem prepare_iff (d : Diagram n) (pins : List (Fin n)) (limit : Nat) :
    (d.prepare pins limit).isSome ↔ d.widthAt pins ≤ limit := by
  unfold prepare
  split <;> simp [*]

theorem costs {limit : Nat} {table : d.Table pins} (hit : d.prepare pins limit = some table) :
    table.data.work.rows ≤ d.tree.nodeCount * 2^limit ∧
    table.data.work.attempts ≤ d.tree.nodeCount * 2^(3*limit/2) := by
  have le := (d.prepare_iff pins limit).mp (by rw [hit]; rfl)
  rw [prepare,if_pos le] at hit
  obtain rfl := Option.some.inj hit
  unfold widthAt at le
  have rows := (d.tree.witnessTable_limits _ (d.inside pins)).1
  have tries := d.tree.witnessTable_distinct _ (d.inside pins) d.distinct (d.port_distinct pins)
  exact ⟨Nat.le_trans rows (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)),
    Nat.le_trans tries (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))⟩

def Table.solve (table : d.Table pins) (b : Fin n → Bool) : Option (d.Solution pins b) :=
  match hit : table.data.read (push b) with
  | none => none
  | some seed =>
    let ok := table.data.read_sound (push b) seed hit
    some ⟨patch pins b seed,d.patch_sound pins b seed ok.1 ok.2⟩

theorem Table.exact (table : d.Table pins) (b : Fin n → Bool) :
    (table.solve b).isSome ↔ ∃ x, d.Solves pins b x := by
  rw [← d.realizes_iff,← table.data.read_exact]
  unfold solve
  split <;> simp [*]

theorem Table.physical (table : d.Table pins) (b : Fin n → Bool)
    (zero : RightZero z) (len : locate z = 8) :
    (table.solve b).isSome ↔ d.Physical pins b z :=
  (table.exact b).trans (d.physical_iff pins b zero len).symm

/-- Demand evaluation also returns checked assignments. -/
def Cache.solve (cache : d.Cache pins) (b : Fin n → Bool) :
    Option (d.Solution pins b) × d.Cache pins × SeparatorTree.CacheWork :=
  match hit : cache.query b with
  | (none,next,work) => (none,next,work)
  | (some x,next,work) => (some ⟨x,cache.query_sound b (by rw [hit])⟩,next,work)

theorem Cache.solve_query (cache : d.Cache pins) (b : Fin n → Bool) :
    ((cache.solve b).1.map Solution.value,(cache.solve b).2) = cache.query b := by
  unfold solve
  split <;> simp [*]

theorem Cache.agrees (cache : d.Cache pins) (table : d.Table pins) (b : Fin n → Bool) :
    (cache.solve b).1.isSome = (table.solve b).isSome := by
  have h := congrArg (fun p => p.1.isSome) (cache.solve_query b)
  simp only [Option.isSome_map'] at h
  rw [h]
  exact Bool.eq_iff_iff.mpr ((cache.query_exact b).trans (table.exact b).symm)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram

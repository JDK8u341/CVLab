import CVLab.FrontSixthManyExactOne
import CVLab.SeparatorAttachmentWidth

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne

/-- A choice of parenthesization for local constraints. Leaves
    constrain variable identities, not spatial subregions of Life. -/
inductive Diagram (n : Nat) where
  | empty
  | atom (c : Clause n)
  | join (left right : Diagram n)

namespace Diagram

variable {n : Nat}

/-- Point labels only serve as variable addresses for the existing tables. -/
def addr (i : Fin n) : CVLab.Point := (i.val,0)

def push (b : Fin n → Bool) : Config := fun p =>
  if small : p.1.toNat < n then b ⟨p.1.toNat,small⟩ else false

theorem push_addr (b : Fin n → Bool) (i : Fin n) : push b (addr i) = b i := by
  simp [push,addr,i.isLt]

def pull (seed : Config) (i : Fin n) := seed (addr i)

theorem pull_push (b : Fin n → Bool) : pull (push b) = b := funext (push_addr b)

/-- Do not collapse the three operand occurrences when identities repeat.
    Only the set of table columns removes duplicates. -/
def sites (c : Clause n) :=
  regionUnion [addr c.i] (regionUnion [addr c.j] [addr c.k])

theorem mem_sites (c : Clause n) (p : CVLab.Point) :
    p ∈ sites c ↔ p = addr c.i ∨ p = addr c.j ∨ p = addr c.k := by
  simp [sites]

theorem sites_distinct (c : Clause n) : (sites c).Nodup :=
  regionUnion_distinct _ _ (by simp) (regionUnion_distinct _ _ (by simp) (by simp))

def leaf (c : Clause n) : LocalClause CVLab.Point where
  sites := sites c
  accepts := fun seed =>
    decide ((pull seed c.i).toNat + (pull seed c.j).toNat + (pull seed c.k).toNat = 1)
  localCongr := by
    intro x y agree
    simp only [pull,agree (addr c.i) (by simp [mem_sites]),agree (addr c.j) (by simp [mem_sites]),
      agree (addr c.k) (by simp [mem_sites])]

def tree : Diagram n → SeparatorTree CVLab.Point
  | .empty => .leaf ⟨[],fun _ => true,fun _ _ _ => rfl⟩
  | .atom c => .leaf (leaf c)
  | .join l r => .join l.tree r.tree

def clauses : Diagram n → List (Clause n)
  | .empty => []
  | .atom c => [c]
  | .join l r => l.clauses ++ r.clauses

theorem distinct (d : Diagram n) : d.tree.distinctScopes := by
  induction d with
  | empty => exact List.nodup_nil
  | atom c => exact sites_distinct c
  | join _ _ l r => exact ⟨l,r⟩

theorem accepts (d : Diagram n) (seed : Config) :
    d.tree.accepts seed ↔ Satisfies d.clauses (pull seed) := by
  induction d with
  | empty => simp [tree,SeparatorTree.accepts,Satisfies,clauses]
  | atom c => simp [tree,SeparatorTree.accepts,leaf,clauses,Satisfies,Clause.TrueAt]
  | join l r x y =>
    rw [tree,SeparatorTree.accepts,Bool.and_eq_true_iff,x,y]
    simp only [clauses,Satisfies,List.forall_mem_append]

theorem scope_addr (d : Diagram n) (p : CVLab.Point) (mem : p ∈ d.tree.scope) :
    ∃ i : Fin n, addr i = p := by
  induction d with
  | empty => contradiction
  | atom c =>
    rcases (mem_sites c _).mp mem with h | h | h <;> exact ⟨_,h.symm⟩
  | join l r x y => exact ((SeparatorTree.mem_join_scope ..).mp mem).elim x y

/-- Keep only pinned identities used by the diagram. The scope order
    removes repeated pins and is independent of the caller's list order. -/
def port (d : Diagram n) (pins : List (Fin n)) :=
  SeparatorTree.restrict d.tree.scope (pins.map addr)

theorem inside (d : Diagram n) (pins : List (Fin n)) :
    ∀ p ∈ d.port pins, p ∈ d.tree.scope :=
  fun _ h => (SeparatorTree.mem_restrict ..).mp h |>.1

theorem port_distinct (d : Diagram n) (pins : List (Fin n)) : (d.port pins).Nodup :=
  (d.tree.scope_nodup d.distinct).filter _

theorem mem_port (d : Diagram n) (pins : List (Fin n)) (p : CVLab.Point) :
    p ∈ d.port pins ↔ p ∈ d.tree.scope ∧ ∃ i ∈ pins, addr i = p := by
  simp [port]

def Solves (d : Diagram n) (pins : List (Fin n)) (b x : Fin n → Bool) :=
  Satisfies d.clauses x ∧ ∀ i ∈ pins, x i = b i

/-- Unused pinned identities still have to be returned to the caller. -/
def patch (pins : List (Fin n)) (b : Fin n → Bool) (seed : Config) (i : Fin n) : Bool :=
  if i ∈ pins then b i else pull seed i

theorem patch_sound (d : Diagram n) (pins : List (Fin n)) (b : Fin n → Bool) (seed : Config)
    (good : d.tree.accepts seed = true) (fixed : ∀ point ∈ d.port pins, seed point = push b point) :
    d.Solves pins b (patch pins b seed) := by
  have same : d.tree.accepts (push (patch pins b seed)) = d.tree.accepts seed := by
    apply d.tree.localCongr
    intro p h
    obtain ⟨i,rfl⟩ := d.scope_addr p h
    rw [push_addr,patch]
    split
    · rename_i mem
      rw [fixed _ ((mem_port ..).mpr ⟨h,i,mem,rfl⟩),push_addr]
    · rfl
  have sat := (d.accepts _).mp (same.trans good)
  rw [pull_push] at sat
  exact ⟨sat,fun i h => if_pos h⟩

theorem realizes_iff (d : Diagram n) (pins : List (Fin n)) (b : Fin n → Bool) :
    d.tree.realizes (d.port pins) (push b) ↔ ∃ x, d.Solves pins b x := by
  constructor
  · rintro ⟨seed,good,fixed⟩
    exact ⟨_,d.patch_sound pins b seed good fixed⟩
  · rintro ⟨x,sat,agree⟩
    refine ⟨push x,(d.accepts _).mpr (by rwa [pull_push]),?_⟩
    intro p h
    obtain ⟨i,mem,rfl⟩ := ((mem_port ..).mp h).2
    rw [push_addr,push_addr,agree i mem]

end Diagram
end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne

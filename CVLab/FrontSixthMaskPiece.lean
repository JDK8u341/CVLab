import CVLab.FrontSixthMaskGlue
import CVLab.FrontSixthMaskLex
import CVLab.FrontSixthMaskRun

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

open ContiguousSeam.CountTransfer

/-- For a fixed entrance, compare the selected words going to two exits.
    Only comparisons between reachable exits are used. -/
abbrev Order := PairTable (PairTable (PairTable Bool))

def orderByPair (f : Pair → Pair → Pair → Bool) : Order :=
  tabulatePairs fun l => tabulatePairs fun a => tabulatePairs (f l a)

def earlier (o : Order) (l a b : Pair) : Bool :=
  readPair (readPair (readPair o l) a) b

theorem earlier_tab (f : Pair → Pair → Pair → Bool) (l a b : Pair) :
    earlier (orderByPair f) l a b = f l a b := by
  simp only [earlier,orderByPair,read_tabulate_pairs]

/-- The explicit mask is a specification index. A point query returns
    the bit and the number of internal decisions actually followed. -/
structure Piece (m : List Bool) where
  len : Nat
  rel : Transfer
  order : Order
  depth : Nat
  query : Pair → Pair → Nat → Bool × Nat
  length_eq : len = m.length
  relation : rel = table m
  visits : ∀ l r i, (query l r i).2 ≤ depth
  sound : ∀ l r, entry (table m) l r = true → Fits m l r (fun i => (query l r i).1)
  optimal : ∀ l r, entry (table m) l r = true → ∀ y, Fits m l r y →
    Lex m.length (fun i => (query l r i).1) y
  ordered : ∀ l a b, entry (table m) l a = true → entry (table m) l b = true →
    (earlier order l a b = true ↔
      Lex m.length (fun i => (query l a i).1) (fun i => (query l b i).1))

namespace Piece

variable {m u v : List Bool}

def bits (a : Piece m) (l r : Pair) (i : Nat) := (a.query l r i).1

/-- Either an entire regular run or an entire interval of absent tests.
    The output is independent of the number of windows except for
    arithmetic on the length and queried index. -/
def run (b : Bool) (n : Nat) : Piece (List.replicate n b) where
  len := n
  rel := fastTable b n
  order := orderByPair fun _ => pairLE
  depth := 0
  query := fun l r i => (fastBit b n l r i,0)
  length_eq := (List.length_replicate ..).symm
  relation := fastTable_eq b n
  visits := fun _ _ _ => Nat.le_refl _
  sound := by
    intro l r ok
    rw [← fastTable_eq] at ok
    exact fastBit_sound b n l r ok
  optimal := by
    intro l r ok y fits i hi _ on
    rw [← fastTable_eq] at ok
    rw [List.length_replicate] at hi
    exact fastBit_min b n l r ok y fits i hi on
  ordered := by
    intro l a c ha hc
    rw [← fastTable_eq] at ha hc
    rw [earlier_tab,List.length_replicate]
    have h := lex_pair (fastBit_prefix b n l a c ha hc)
    rw [((fastTable_entry ..).mp ha).2,((fastTable_entry ..).mp hc).2] at h
    exact h

def empty : Piece [] := run false 0

theorem unique (a b : Piece m) (l r : Pair) (ok : entry (table m) l r = true)
    (i : Nat) (hi : i < m.length+2) : a.bits l r i = b.bits l r i :=
  (a.optimal l r ok _ (b.sound l r ok)).eq (b.optimal l r ok _ (a.sound l r ok)) i hi

/-- Only four possible middle pairs, tested for compatibility on both
    sides. Ties are broken by the complete prefix, not the pair's index. -/
def candidates (a : Piece u) (b : Piece v) (l r : Pair) :=
  seedOptions.filter fun c => entry a.rel l c && entry b.rel c r

theorem mem_candidates (a : Piece u) (b : Piece v) (l r c : Pair) :
    c ∈ candidates a b l r ↔ entry (table u) l c = true ∧ entry (table v) c r = true := by
  have mem : c ∈ seedOptions := by
    rcases c with ⟨x,y⟩
    cases x <;> cases y <;> decide
  simp [candidates,a.relation,b.relation,mem]

def best (a : Piece u) (b : Piece v) (l r : Pair) : Pair :=
  let cs := candidates a b l r
  (cs.find? (fun c => cs.all (earlier a.order l c))).getD (false,false)

theorem best_spec (a : Piece u) (b : Piece v) (l r : Pair)
    (ok : entry (table (u++v)) l r = true) :
    let c := best a b l r
    entry (table u) l c = true ∧ entry (table v) c r = true ∧
    ∀ d, entry (table u) l d = true → entry (table v) d r = true →
      Lex u.length (a.bits l c) (a.bits l d) := by
  rw [table_append] at ok
  obtain ⟨c,yes⟩ := (read_join ..).mp ok
  let cs := candidates a b l r
  have has : c ∈ cs := (mem_candidates ..).mpr yes
  have nonempty : cs ≠ [] := by intro h; rw [h] at has; contradiction
  let win := fun x => cs.all (earlier a.order l x)
  have possible : ∃ x ∈ cs, win x = true := by
    obtain ⟨x,hx,low⟩ := minimum cs u.length (a.bits l) nonempty
    refine ⟨x,hx,List.all_eq_true.mpr ?_⟩
    intro y hy
    exact (a.ordered l x y ((mem_candidates ..).mp hx).1 ((mem_candidates ..).mp hy).1).mpr
      (low _ hy)
  cases found : cs.find? win with
  | none =>
    obtain ⟨x,hx,good⟩ := possible
    exact False.elim (List.find?_eq_none.mp found _ hx good)
  | some x =>
    have eq : best a b l r = x := by
      change (cs.find? win).getD (false,false) = x
      rw [found]
      rfl
    rw [eq]
    have good := List.find?_some found
    change cs.all (earlier a.order l x) = true at good
    obtain ⟨left,right⟩ := (mem_candidates ..).mp (List.mem_of_find?_eq_some found)
    refine ⟨left,right,?_⟩
    intro d h k
    exact (a.ordered l x d left h).mp
      (List.all_eq_true.mp good d ((mem_candidates ..).mpr ⟨h,k⟩))

end Piece
end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

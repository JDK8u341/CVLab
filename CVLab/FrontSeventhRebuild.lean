import CVLab.FrontSeventhWindow

namespace CVLab.FrontSeventh.Window

open FrontStream (span)
open Tail (Input Row advance run seed)

/-- Suffix length of the prefix, suffix length of the window, and the
    distance of the first dead cell of the window from its right end.
    The latter is absent exactly on an all-live window. -/
abbrev Shape := Nat × Nat × Option Nat

def Describes (a u : Input) (s : Shape) : Prop :=
  run a = s.1 ∧ run u = s.2.1 ∧
  match s.2.2 with
  | none => run u = span u
  | some k => run u ≤ k ∧ k < span u ∧ starts u k

abbrev Tag (L : Nat) := Fin ((L-144)/8+2)

/-- Canonical length before the eighth cell. An open label joins the
    entire prefix to the external past. A silent run may be replaced by
    length zero. When the eighth cell is live, no label is needed. -/
def recover (L n : Nat) (tag : Tag L) : Nat :=
  if n = 0 then
    if tag.val = 0 then L-8 else if tag.val = 1 then 0 else 143+8*(tag.val-2)
  else n-1

def earlier (L n : Nat) (tag : Tag L) : Input :=
  let w := recover L n tag
  [⟨false,L-8-w⟩,⟨true,w⟩]

def prefixBlocks (L n : Nat) (tag : Tag L) : Input :=
  earlier L n tag ++ [⟨decide (0 < n),min 1 (L-7)⟩]

def windowBlocks (r j : Nat) : Option Nat → Input
  | none => [⟨true,r⟩]
  | some k => [⟨true,r-k-1⟩,⟨false,k+1-j⟩,⟨true,j⟩]

/-- A new representative with at most six blocks, computed from the
    supplied metadata only. It does not expand any of the lengths. -/
def rebuild (L : Nat) (s : Shape) (tag : Tag L) : Input :=
  prefixBlocks L s.1 tag ++ windowBlocks (min 7 L) s.2.1 s.2.2

theorem rebuild_size (L : Nat) (s : Shape) (tag : Tag L) : (rebuild L s tag).length ≤ 6 := by
  unfold rebuild
  cases s.2.2 <;> simp [prefixBlocks,earlier,windowBlocks]

private theorem window_ok (a u : Input) (s : Shape) (description : Describes a u s) :
    let v := windowBlocks (span u) s.2.1 s.2.2
    span v = span u ∧ Match u v := by
  obtain ⟨n,j,k⟩ := s
  cases k with
  | none =>
    simp only [Describes] at description
    have h := description.2.2
    refine ⟨?_,?_,Or.inl h⟩
    · exact Nat.add_zero _
    · change run u = 0 + span u
      omega
  | some k =>
    simp only [Describes] at description
    obtain ⟨_,last,le,lt,first⟩ := description
    dsimp only
    refine ⟨?_,?_,Or.inr ⟨k,le,lt,first,?_⟩⟩
    · change span u-k-1+(k+1-j+(j+0)) = span u
      omega
    · simp [windowBlocks,run,show k+1-j ≠ 0 by omega]
      exact last
    · intro past z lo hi
      change -((span u-k-1+(k+1-j+(j+0)) : Nat) : Int) ≤ z at lo
      simp only [windowBlocks,advance,List.foldl_cons,List.foldl_nil]
      split
      · split
        · rw [if_neg (by omega),decide_eq_true (by omega)]
        · rw [decide_eq_false (by omega)]
      · omega

private theorem recover_ok (L n w : Nat) (lim : w ≤ L-8) (rel : n = 0 ∨ n = w+1) :
    let q := recover L n (Tail.field L w)
    q ≤ L-8 ∧ Tail.field L q = Tail.field L w := by
  dsimp only
  rcases rel with h|h
  · rw [recover,if_pos h,Tail.field]
    split
    · simp only [if_true]
      constructor
      · omega
      · rw [Tail.field,if_pos (by omega)]
    · split
      · have w0 : (w-143)/8+2 ≠ 0 := by omega
        have w1 : (w-143)/8+2 ≠ 1 := by omega
        simp only [if_neg w0,if_neg w1,show 143+8*((w-143)/8+2-2) = w by omega]
        refine ⟨lim,?_⟩
        rw [Tail.field,if_neg (by omega),dif_pos (by omega)]
      · simp only [Nat.one_ne_zero,if_false,if_true]
        refine ⟨by omega,?_⟩
        rw [Tail.field,if_neg (by omega),dif_neg (by omega)]
  · rw [recover,if_neg (by omega),show n-1 = w by omega]
    exact ⟨lim,rfl⟩

/-- Consistency of two cuts one cell apart. If the boundary bit is
    live, the suffix count has gone up by exactly one. -/
private theorem adjacent (past future : Row) (L : Nat) (a u c : Input)
    (len : span a + span u = L) (tail : span u = min 7 L) (lc : span c = L-8)
    (left : 8 ≤ L → ∀ z : Int, z < -8 → seed past future (a ++ u) z = advance past c (8+z)) :
    run a = 0 ∨ run a = run c + 1 := by
  have aa := Tail.profile past a
  have cc := Tail.profile past c
  have lim := aa.bound
  have endc := cc.bound
  by_cases empty : run a = 0
  · exact Or.inl empty
  right
  have long : 8 ≤ L := by omega
  have wide : span u = 7 := by omega
  have rebase (z : Int) (lt : z < -1) :
      advance past a z = advance past c (z+1) := by
    have h := left long (z-7) (by omega)
    rw [seed,FrontPair.join,if_pos (by omega : z-7 < 0),
      show advance past (a++u) = advance (advance past a) u from List.foldl_append,
      (Tail.profile (advance past a) u).old _ (by omega),
      show (span u : Int)+(z-7) = z by omega,show (8 : Int)+(z-7) = z+1 by omega] at h
    exact h
  by_cases small : run a ≤ run c
  · have bad := rebase (-(run a : Int)-1) (by omega)
    rw [aa.stop (by omega),cc.live _ (by omega) (by omega)] at bad
    contradiction
  by_cases large : run c + 1 < run a
  · have bad := rebase (-(run c : Int)-2) (by omega)
    rw [aa.live _ (by omega) (by omega),
      show -(run c : Int)-2+1 = -(run c : Int)-1 by omega,cc.stop (by omega)] at bad
    contradiction
  omega

private theorem prefix_ok (L n w : Nat) (fit : n ≤ L-7) (lim : w ≤ L-8)
    (rel : n = 0 ∨ n = w+1) :
    let tag := Tail.field L w
    let c := earlier L n tag
    let b := prefixBlocks L n tag
    span c = L-8 ∧ span b = L-7 ∧ run b = n ∧ Tail.field L (run c) = tag := by
  let tag := Tail.field L w
  have info := recover_ok L n w lim rel
  let q := recover L n tag
  have bound : q ≤ L-8 := info.1
  have size : span (earlier L n tag) = L-8 := by
    change L-8-q+(q+0) = L-8
    omega
  have suffix : run (earlier L n tag) = q := by
    simp [earlier,run,q]
  refine ⟨size,?_,?_,?_⟩
  · rw [prefixBlocks,Tail.span_snoc]
    change span (earlier L n tag) + min 1 (L-7) = L-7
    omega
  · change run (earlier L n tag ++ [⟨decide (0 < n),min 1 (L-7)⟩]) = n
    rw [run,List.foldl_append]
    change (if decide (0 < n) then run (earlier L n tag) + min 1 (L-7)
      else if min 1 (L-7) = 0 then run (earlier L n tag) else 0) = n
    simp only [suffix,decide_eq_true_eq]
    split
    · unfold q recover
      rw [if_neg (by omega)]
      omega
    · split <;> omega
  · rw [suffix]
    exact info.2

private theorem prefix_before (past future : Row) (L n : Nat) (tag : Tag L)
    (v : Input) (width : span v = min 7 L) (long : 8 ≤ L)
    (z : Int) (lo : z < -8) :
    seed past future (prefixBlocks L n tag ++ v) z = advance past (earlier L n tag) (8+z) := by
  let bit : FrontStream.Block := ⟨decide (0 < n),min 1 (L-7)⟩
  have size : span (bit :: v) = 8 := by
    change min 1 (L-7) + span v = 8
    omega
  have h := (Tail.profile (advance past (earlier L n tag)) (bit :: v)).old z (by omega)
  rw [size] at h
  rw [prefixBlocks,List.append_assoc,seed,FrontPair.join,if_pos (by omega : z < 0)]
  change advance past (earlier L n tag ++ (bit :: v)) z = _
  rw [show advance past (earlier L n tag ++ (bit :: v)) =
      advance (advance past (earlier L n tag)) (bit :: v) from List.foldl_append]
  exact h

private theorem append_span (b v : Input) : span (b ++ v) = span b + span v := by
  induction b with
  | nil => simp [span]
  | cons x b ih =>
    change x.length+span (b++v) = x.length+span b+span v
    rw [ih,Nat.add_assoc]

/-- A bounded sparse representative, valid simultaneously for arbitrary
    contexts, either rule, all late ages and nonnegative offsets. -/
theorem rebuild_exact (L : Nat) (a u c : Input) (s : Shape)
    (len : span a + span u = L) (tail : span u = min 7 L)
    (lc : span c = L-8) (description : Describes a u s) (past future : Row)
    (left : 8 ≤ L → ∀ z : Int, z < -8 → seed past future (a ++ u) z = advance past c (8+z)) :
    let rebuilt := rebuild L s (Tail.field L (run c))
    span rebuilt = L ∧ ∀ (high : Bool) (t off : Nat), 77 ≤ t →
      read high t (seed past future (a++u)) ((off : Int)-t) =
        read high t (seed past future rebuilt) ((off : Int)-t) := by
  let tag := Tail.field L (run c)
  let b := prefixBlocks L s.1 tag
  let v := windowBlocks (min 7 L) s.2.1 s.2.2
  let d := earlier L s.1 tag
  have info := window_ok a u s description
  rw [tail] at info
  have endA := (Tail.profile past a).bound
  have endC := (Tail.profile past c).bound
  have adj := adjacent past future L a u c len tail lc left
  have n := description.1
  obtain ⟨ld,lb,last,more⟩ := prefix_ok L s.1 (run c) (by omega) (by omega) (by omega)
  have lv : span v = min 7 L := info.1
  have all : span b + span v = L := by
    change span b = L-7 at lb
    omega
  refine ⟨?_,?_⟩
  · change span (b ++ v) = L
    exact (append_span b v).trans all
  · intro high t off late
    exact equivalent high L a u b v c d len all tail lv (n.trans last.symm)
      info.2 lc ld more.symm past future left (prefix_before past future L s.1 tag v lv)
      t off late

end CVLab.FrontSeventh.Window

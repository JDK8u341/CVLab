import CVLab.FrontSeventhRebuild

namespace CVLab.FrontSeventh.Window

open FrontStream (Block span)
open Tail (Input Row advance run seed)

/-! A right fold retains the width cut so far. It does not need a preliminary
    length scan, nor does it expand even one run into a list of cells. -/

structure Split where
  left : Input
  right : Input
  width : Nat

private def extend (k : Nat) (b : Block) (s : Split) : Split :=
  if k ≤ s.width then ⟨b::s.left,s.right,s.width⟩
  else if b.length+s.width ≤ k then ⟨[],b::s.right,b.length+s.width⟩
  else
    let n := k-s.width
    ⟨[⟨b.value,b.length-n⟩],⟨b.value,n⟩::s.right,k⟩

def scan (k : Nat) (u : Input) : Split := u.foldr (extend k) ⟨[],[],0⟩

private def insert (p : Row) (b : Block) : Row :=
  fun z => if (b.length : Int)+z < 0 then p (b.length+z) else b.value

private theorem insert_split (b : Block) (n : Nat) (fit : n ≤ b.length) (p : Row) :
    insert (insert p ⟨b.value,b.length-n⟩) ⟨b.value,n⟩ = insert p b := by
  funext z
  simp only [insert]
  split
  · split
    · rw [if_pos (by omega)]
      congr 1
      omega
    · rw [if_neg (by omega)]
  · rw [if_neg (by omega)]

structure Correct (u : Input) (k : Nat) (s : Split) : Prop where
  right : span s.right = s.width
  left : span s.left + s.width = span u
  width : s.width = min k (span u)
  empty : s.width < k → s.left = []
  same : ∀ p : Row, advance p (s.left ++ s.right) = advance p u

theorem scan_correct (k : Nat) (u : Input) : Correct u k (scan k u) := by
  induction u with
  | nil => exact ⟨rfl,rfl,by simp [scan,span],fun _ => rfl,fun _ => rfl⟩
  | cons b u ih =>
    change Correct _ k (extend k b (scan k u))
    generalize scan k u = q at ih ⊢
    obtain ⟨a,r,m⟩ := q
    obtain ⟨ar,al,aw,empty,same⟩ := ih
    dsimp only at ar al aw empty same
    have len : span (b::u) = b.length+span u := rfl
    have cons (v : Input) (z : Block) : span (z :: v) = z.length+span v := rfl
    unfold extend
    split
    · rename_i full
      dsimp only at full
      refine ⟨ar,?_,?_,?_,fun p => same (insert p b)⟩
      · change span (b::a)+m = span (b::u)
        rw [cons]
        omega
      · dsimp only; omega
      · dsimp only; intro; omega
    · rename_i short
      dsimp only at short
      have h := empty (by omega)
      subst a
      simp only [List.nil_append] at same
      split
      · rename_i fit
        dsimp only at fit
        refine ⟨?_,?_,?_,fun _ => rfl,fun p => same (insert p b)⟩
        · exact (cons r b).trans (congrArg (b.length+·) ar)
        · change 0+(b.length+m) = span (b::u)
          omega
        · dsimp only; omega
      · rename_i exceeds
        dsimp only at exceeds
        refine ⟨?_,?_,?_,?_,?_⟩
        · change (k-m)+span r = k
          omega
        · change b.length-(k-m)+0+k = span (b::u)
          omega
        · dsimp only; omega
        · dsimp only; intro; omega
        · intro p
          change advance (insert (insert p ⟨b.value,b.length-(k-m)⟩) ⟨b.value,k-m⟩) r =
            advance (insert p b) u
          rw [insert_split b _ (by omega)]
          exact same _

private def blank : Row := fun _ => false

/-- Locate the first dead cell of a short window. Used only with n ≤ 7. -/
def first (u : Input) : Nat → Option Nat
  | 0 => none
  | k+1 => if advance blank u (-(k : Int)-1) then first u k else some k

private theorem first_info (u : Input) (n : Nat) (lim : n ≤ span u) :
    match first u n with
    | none => n ≤ run u
    | some k => run u ≤ k ∧ k < n ∧
        ∀ p : Row, ∀ z : Int, -(n : Int) ≤ z → z ≤ -(k : Int)-1 →
          advance p u z = decide (z < -(k : Int)-1) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have stats := Tail.profile blank u
    have prev := ih (by omega)
    rw [first]
    by_cases lit : advance blank u (-(n : Int)-1) = true
    · rw [if_pos lit]
      cases f : first u n with
      | none =>
        rw [f] at prev
        change n ≤ run u at prev
        change n+1 ≤ run u
        by_cases h : n = run u
        · rw [h,stats.stop (by omega)] at lit
          contradiction
        omega
      | some k =>
        rw [f] at prev
        dsimp only at prev ⊢
        refine ⟨prev.1,by omega,?_⟩
        intro p z lo hi
        by_cases old : -(n : Int) ≤ z
        · exact prev.2.2 p z old hi
        rw [advance_recent p blank u z (by omega) (by omega),
          show z = -(n : Int)-1 by omega,lit,decide_eq_true (by omega)]
    · have dark := lit
      rw [if_neg dark]
      dsimp only
      have short : run u ≤ n := by
        by_cases longer : n < run u
        · exact False.elim (dark (stats.live _ (by omega) (by omega)))
        omega
      refine ⟨short,by omega,?_⟩
      intro p z lo hi
      rw [advance_recent p blank u z (by omega) (by omega),
        show z = -(n : Int)-1 by omega,Bool.eq_false_iff.mpr dark,decide_eq_false (by omega)]

def shape (a u : Input) : Shape := (run a,run u,first u (span u))

theorem shape_exact (a u : Input) : Describes a u (shape a u) := by
  refine ⟨rfl,rfl,?_⟩
  have bound := (Tail.profile blank u).bound
  have info := first_info u (span u) (by omega)
  simp only [shape]
  cases f : first u (span u) <;> rw [f] at info <;> dsimp only at info ⊢
  · omega
  · exact info

/-- Compression is independent of time and rule. No list longer than the
    input plus a constant is constructed. -/
def compress (input : Input) : Input :=
  let a := scan 7 input
  let c := (scan 8 input).left
  rebuild (span input) (shape a.left a.right) (Tail.field (span input) (run c))

theorem compress_size (input : Input) : (compress input).length ≤ 6 :=
  rebuild_size _ _ _

private theorem old (past future : Row) (input : Input) (long : 8 ≤ span input)
    (z : Int) (lo : z < -8) :
    seed past future ((scan 7 input).left ++ (scan 7 input).right) z =
      advance past (scan 8 input).left (8+z) := by
  have a := scan_correct 7 input
  have c := scan_correct 8 input
  have len : span (scan 8 input).right = 8 := by rw [c.right,c.width,Nat.min_eq_left long]
  rw [seed,FrontPair.join,if_pos (by omega : z < 0),a.same,← c.same]
  have h := (Tail.profile (advance past (scan 8 input).left) (scan 8 input).right).old z (by omega)
  rw [len] at h
  exact (congrFun (show advance past ((scan 8 input).left ++ (scan 8 input).right) =
    advance (advance past (scan 8 input).left) (scan 8 input).right from List.foldl_append) z).trans h

end CVLab.FrontSeventh.Window

namespace CVLab.FrontSeventh

open FrontStream (span)
open Tail (Input Row seed)
open Window (scan scan_correct compress)

/-- The observable action from a single horizontal seed. The contexts
    are arbitrary. Nonnegative offsets are essential for appending. -/
def Equivalent (u v : Input) : Prop :=
  span u = span v ∧
  ∀ (past future : Row) (high : Bool) (t off : Nat), 77 ≤ t →
    read high t (seed past future u) ((off : Int)-t) =
      read high t (seed past future v) ((off : Int)-t)

theorem Window.compress_exact (u : Input) : Equivalent u (compress u) := by
  have a := scan_correct 7 u
  have c := scan_correct 8 u
  have pre := c.left
  rw [c.width] at pre
  have h (p q : Row) := Window.rebuild_exact (span u) (scan 7 u).left (scan 7 u).right
    (scan 8 u).left (Window.shape (scan 7 u).left (scan 7 u).right)
    ((congrArg (span (scan 7 u).left + ·) a.right).trans a.left)
    (a.right.trans a.width) (by omega) (Window.shape_exact _ _) p q (Window.old p q u)
  refine ⟨(h Window.blank Window.blank).1.symm,?_⟩
  intro p q high t off late
  have ok := (h p q).2 high t off late
  unfold seed at ok
  rw [a.same] at ok
  exact ok

end CVLab.FrontSeventh

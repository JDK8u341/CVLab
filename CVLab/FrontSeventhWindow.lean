import CVLab.FrontSeventhTail

namespace CVLab.FrontSeventh.Window

open FrontStream (span)
open Tail (Input Row seed advance run)

/-- The first dead cell lies k places before the end, numbered from zero.
    No restriction is imposed on the k cells that follow it. -/
def starts (u : Input) (k : Nat) : Prop :=
  ∀ (p : Row) (z : Int), -(span u : Int) ≤ z → z ≤ -(k : Int)-1 →
    advance p u z = decide (z < -(k : Int)-1)

/-- Short continuations agree on their first and last holes (if present).
    The pattern between these holes need not be stored. -/
def Match (u v : Input) : Prop :=
  run u = run v ∧ (run u = span u ∨
    ∃ k : Nat, run u ≤ k ∧ k < span u ∧ starts u k ∧ starts v k)

private theorem at_old (past future : Row) (a u : Input) (z : Int) (old : z < -(span u : Int)) :
    seed past future (a ++ u) z = advance past a (span u+z) := by
  rw [seed,FrontPair.join,if_pos (by omega : z < 0)]
  have append : advance past (a ++ u) = advance (advance past a) u :=
    List.foldl_append
  rw [append]
  exact (Tail.profile _ _).old _ old

private theorem at_tail (past future : Row) (a u : Input) (z : Int) (neg : z < 0) :
    seed past future (a ++ u) z = advance (advance past a) u z := by
  rw [seed,FrontPair.join,if_pos neg]
  exact congrFun (show advance past (a ++ u) = advance (advance past a) u from List.foldl_append) z

private theorem at_future (past future : Row) (a : Input) (z : Int) (pos : 0 ≤ z) :
    seed past future a z = future z := by
  rw [seed,FrontPair.join,if_neg (by omega : ¬ z < 0)]

/-- For a continuation of at most seven cells, both rules ignore all
    differences strictly between its first and last dead cells. -/
theorem short (high : Bool) (a u v : Input) (small : span u ≤ 7)
    (width : span u = span v) (right : Match u v)
    (past future : Row) (t : Nat) (late : 77 ≤ t) (x : Int) :
    read high t (seed past future (a ++ u)) x =
      read high t (seed past future (a ++ v)) x := by
  have old (z : Int) (hz : z < -(span u : Int)) :
      seed past future (a ++ u) z = seed past future (a ++ v) z := by
    rw [at_old _ _ _ _ _ hz,at_old _ _ _ _ _ (by omega),width]
  have live (z : Int) (lo : -(run u : Int) ≤ z) :
      seed past future (a ++ u) z = seed past future (a ++ v) z := by
    by_cases next : 0 ≤ z
    · rw [at_future _ _ _ _ next,at_future _ _ _ _ next]
    have endRun := right.1
    rw [at_tail _ _ _ _ _ (by omega),at_tail _ _ _ _ _ (by omega),
      (Tail.profile _ u).live _ lo (by omega),(Tail.profile _ v).live _ (by omega) (by omega)]
  rcases right with ⟨equal,full | ⟨k,low,hi,first,second⟩⟩
  · apply read_agrees
    intro z _ _
    by_cases early : z < -(span u : Int)
    · exact old z early
    exact live z (by omega)
  have leftU : seed past future (a ++ u) (-(k : Int)-1) = false := by
    rw [at_tail _ _ _ _ _ (by omega),first _ _ (by omega) (by omega)]
    exact decide_eq_false (by omega)
  have leftV : seed past future (a ++ v) (-(k : Int)-1) = false := by
    rw [at_tail _ _ _ _ _ (by omega),second _ _ (by omega) (by omega)]
    exact decide_eq_false (by omega)
  by_cases before : x ≤ -(k : Int)-1
  · apply side_agrees high false t late _ _ _ _ before leftU
    intro z le
    change z ≤ -(k : Int)-1 at le
    by_cases early : z < -(span u : Int)
    · exact old z early
    rw [at_tail _ _ _ _ _ (by omega),at_tail _ _ _ _ _ (by omega),
      first _ _ (by omega) le,second _ _ (by omega) le]
  by_cases after : -(run u : Int)-1 ≤ x
  · have lastU : seed past future (a ++ u) (-(run u : Int)-1) = false := by
      rw [at_tail _ _ _ _ _ (by omega)]
      exact (Tail.profile _ u).stop (by omega)
    apply side_agrees high true t late _ _ _ _ after lastU
    intro z ge
    change -(run u : Int)-1 ≤ z at ge
    by_cases middle : z = -(run u : Int)-1
    · rw [middle,lastU,at_tail _ _ _ _ _ (by omega),equal]
      exact ((Tail.profile _ v).stop (by omega)).symm
    exact live z (by omega)
  rw [dark_if_hole high t late _ _ _ (by omega) (by omega) leftU,
    dark_if_hole high t late _ _ _ (by omega) (by omega) leftV]

theorem advance_recent (p q : Row) (u : Input) (z : Int)
    (lo : -(span u : Int) ≤ z) (neg : z < 0) :
    advance p u z = advance q u z := by
  revert lo
  rw [← List.reverse_reverse u]
  generalize u.reverse = xs
  induction xs generalizing z with
  | nil =>
    change -((0 : Nat) : Int) ≤ z → p z = q z
    omega
  | cons b xs ih =>
    rw [List.reverse_cons,Tail.span_snoc]
    intro lo
    simp only [advance,List.foldl_append,List.foldl_cons,List.foldl_nil]
    split
    · exact ih _ (by omega) (by omega)
    · rfl

private theorem left_visible (a b u : Input) (past future : Row)
    (agree : run a = run b) (z : Int) (lo : -(span u : Int)-run a ≤ z) :
    seed past future (a ++ u) z = seed past future (b ++ u) z := by
  by_cases next : 0 ≤ z
  · rw [at_future _ _ _ _ next,at_future _ _ _ _ next]
  by_cases old : z < -(span u : Int)
  · rw [at_old _ _ _ _ _ old,at_old _ _ _ _ _ old,(Tail.profile _ a).live _ (by omega) (by omega),
      (Tail.profile _ b).live _ (by omega) (by omega)]
  rw [at_tail _ _ _ _ _ (by omega),at_tail _ _ _ _ _ (by omega)]
  exact advance_recent _ _ _ _ (by omega) (by omega)

private theorem left_hole (a u : Input) (past future : Row) (closed : run a < span a) :
    seed past future (a ++ u) (-(span u : Int)-run a-1) = false := by
  rw [at_old _ _ _ _ _ (by omega),show (span u : Int)+(-(span u : Int)-run a-1) =
    -(run a : Int)-1 by omega]
  exact (Tail.profile past a).stop closed

/-- The boundary case at -8 can be transferred to the exact eight-dead
    problem. Only the part strictly to the left of -8 enters its label. -/
private theorem replace (high : Bool) (a c : Input) (past future : Row)
    (dead : seed past future a (-8) = false)
    (before : ∀ z : Int, z < -8 → seed past future a z = advance past c (8+z))
    (t : Nat) (late : 77 ≤ t) :
    read high t (seed past future a) (0-t) =
      read high t (seed past future (Tail.pad c)) (0-t) := by
  apply side_agrees high false t late _ _ (-8) _ (by change (0 : Int)-t ≤ -8; omega) dead
  intro z left
  change z ≤ -8 at left
  by_cases atCut : z = -8
  · rw [atCut,dead,Tail.seed_pad,if_neg (by decide),if_pos (by decide)]
  rw [before z (by omega),Tail.seed_pad,if_pos (by omega)]

private theorem left_equivalent (high : Bool) (L : Nat) (a u b c d : Input)
    (widthA : span a + span u = L) (widthB : span b + span u = L)
    (tailA : span u = min 7 L) (left : run a = run b)
    (lc : span c = L-8) (ld : span d = L-8)
    (extra : Tail.field L (run c) = Tail.field L (run d))
    (past future : Row)
    (beforeA : 8 ≤ L → ∀ z : Int, z < -8 → seed past future (a ++ u) z = advance past c (8+z))
    (beforeB : 8 ≤ L → ∀ z : Int, z < -8 → seed past future (b ++ u) z = advance past d (8+z))
    (t off : Nat) (late : 77 ≤ t) :
    read high t (seed past future (a ++ u)) ((off : Int)-t) =
      read high t (seed past future (b ++ u)) ((off : Int)-t) := by
  have bound := (Tail.profile past a).bound
  by_cases full : run a = span a
  · apply read_agrees
    intro z _ _
    by_cases early : z < -(span u : Int)-run a
    · rw [at_old _ _ _ _ _ (by omega),at_old _ _ _ _ _ (by omega),
        (Tail.profile _ a).old _ (by omega),(Tail.profile _ b).old _ (by omega),
        show span a = span b by omega]
    exact left_visible a b u past future left z (by omega)
  let g := -(span u : Int)-run a-1
  have long : 8 ≤ L := by omega
  have pos : g ≤ -8 := by dsimp [g]; omega
  have deadA : seed past future (a ++ u) g = false := left_hole a u past future (by omega)
  have deadB : seed past future (b ++ u) g = false := by
    dsimp [g]
    rw [left]
    exact left_hole b u past future (by omega)
  by_cases inside : g ≤ (off : Int)-t
  · apply side_agrees high true t late _ _ g _ inside deadA
    intro z lower
    change g ≤ z at lower
    by_cases border : z = g
    · rw [border,deadA,deadB]
    exact left_visible a b u past future left z (by dsimp [g] at *; omega)
  by_cases covered : g ≤ (off : Int)-9
  · rw [dark_if_hole high t late _ _ g (by omega) (by omega) deadA,
      dark_if_hole high t late _ _ g (by omega) (by omega) deadB]
  have boundary : g = -8 := by omega
  rw [boundary] at deadA deadB
  have tag : Tail.save L (Tail.pad c) = Tail.save L (Tail.pad d) := by
    simpa only [Tail.save,Tail.pad,List.dropLast_concat] using extra
  rw [show off = 0 by omega,Int.natCast_zero,
    replace high _ _ _ _ deadA (beforeA long) t late,
    replace high _ _ _ _ deadB (beforeB long) t late]
  exact Tail.sufficient high L c d (by rw [Tail.span_pad]; omega)
    (by rw [Tail.span_pad]; omega) tag past future t 0 late

/-- For *any* word, keep the familiar seven-cell window, the incoming
    live length and the eight-dead label of the earlier prefix. The two
    cuts may fall inside different blocks and no normalization is assumed. -/
theorem equivalent (high : Bool) (L : Nat) (a u b v c d : Input)
    (widthA : span a + span u = L) (widthB : span b + span v = L)
    (tailA : span u = min 7 L) (tailB : span v = min 7 L)
    (left : run a = run b) (right : Match u v)
    (lc : span c = L-8) (ld : span d = L-8)
    (extra : Tail.field L (run c) = Tail.field L (run d))
    (past future : Row)
    (beforeA : 8 ≤ L → ∀ z : Int, z < -8 → seed past future (a ++ u) z = advance past c (8+z))
    (beforeB : 8 ≤ L → ∀ z : Int, z < -8 → seed past future (b ++ v) z = advance past d (8+z))
    (t off : Nat) (late : 77 ≤ t) :
    read high t (seed past future (a ++ u)) ((off : Int)-t) =
      read high t (seed past future (b ++ v)) ((off : Int)-t) := by
  refine Eq.trans ?_ (short high b u v (by omega) (by omega) right past future t late _)
  apply left_equivalent high L a u b c d widthA (by omega) tailA left lc ld extra past future beforeA
    _ t off late
  intro wide z lo
  rw [← beforeB wide z lo,at_old _ _ _ _ _ (by omega),at_old _ _ _ _ _ (by omega),tailA,tailB]

end CVLab.FrontSeventh.Window

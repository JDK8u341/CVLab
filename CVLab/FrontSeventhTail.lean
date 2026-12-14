import CVLab.FrontSeventhGuard

namespace CVLab.FrontSeventh.Tail

open FrontStream (Block span)
open PeriodicColumns.SeventhTerminal (pulse)

abbrev Input := List Block
abbrev Row := Int → Bool

/-- The same block semantics as FrontFifth.History.advancePast.
    Spelling out the fold keeps this module independent of the old catalog. -/
def advance (past : Row) (u : Input) : Row :=
  u.foldl (fun state b x =>
    if (b.length : Int)+x < 0 then state (b.length+x) else b.value) past

def seed (past future : Row) (u : Input) : Row := FrontPair.join (advance past u) future

def pad (u : Input) : Input := u ++ [⟨false,8⟩]

/-- The length of the live run immediately before the eight appended zeros. -/
def run (u : Input) : Nat :=
  u.foldl (fun n b => if b.value then n+b.length else if b.length = 0 then n else 0) 0

theorem span_snoc (u : Input) (b : Block) : span (u ++ [b]) = span u + b.length := by
  induction u with
  | nil => simp [span]
  | cons x u ih =>
    simp only [span,List.map_cons,List.cons_append,List.sum_cons] at ih ⊢
    rw [ih,Nat.add_assoc]

theorem span_pad (u : Input) : span (pad u) = span u + 8 := span_snoc u _

structure Profile (past row : Row) (w m : Nat) : Prop where
  bound : w ≤ m
  live : ∀ z : Int, -(w : Int) ≤ z → z < 0 → row z = true
  stop : w < m → row (-(w : Int)-1) = false
  old : ∀ z : Int, z < -(m : Int) → row z = past (m+z)

theorem profile (past : Row) (u : Input) :
    Profile past (advance past u) (run u) (span u) := by
  rw [← List.reverse_reverse u]
  generalize u.reverse = xs
  induction xs with
  | nil =>
    change Profile past past 0 0
    exact ⟨by decide,fun _ _ _ => False.elim (by omega),fun _ => False.elim (by omega),
      fun _ _ => by simp⟩
  | cons b xs ih =>
    rw [List.reverse_cons,span_snoc]
    generalize xs.reverse = v at ih ⊢
    obtain ⟨value,n⟩ := b
    have append : advance past (v ++ [⟨value,n⟩]) =
        fun z => if (n : Int)+z < 0 then advance past v (n+z) else value := by
      rw [advance,List.foldl_append]
      rfl
    have count : run (v ++ [⟨value,n⟩]) =
        if value then run v+n else if n = 0 then run v else 0 := by
      rw [run,List.foldl_append]
      rfl
    rw [append,count]
    have bound := ih.bound
    constructor
    · dsimp only; split
      · omega
      · split <;> omega
    · intro z lo hi
      dsimp only
      cases value
      · by_cases h : n = 0
        · subst n
          simp only [Bool.false_eq_true,if_false,if_pos rfl] at lo
          simpa [hi] using ih.live z lo hi
        · simp only [Bool.false_eq_true,if_false,if_neg h] at lo
          omega
      · simp only [if_true] at lo
        split
        · exact ih.live _ (by omega) (by omega)
        · rfl
    · dsimp only
      cases value
      · by_cases h : n = 0
        · subst n; simpa [show -(run v : Int)-1 < 0 by omega] using ih.stop
        · simp only [Bool.false_eq_true,if_false,if_neg h]
          intro _
          rw [if_neg (by omega)]
      · simp only [if_true]
        intro short
        rw [if_pos (by omega),show (n : Int)+(-((run v+n : Nat) : Int)-1) = -(run v : Int)-1 by omega]
        exact ih.stop (by omega)
    · intro z old
      dsimp only at old ⊢
      rw [if_pos (by omega),ih.old _ (by omega)]
      congr 1
      omega

theorem seed_pad (past future : Row) (u : Input) (z : Int) :
    seed past future (pad u) z =
      if z < -8 then advance past u (8+z) else if z < 0 then false else future z := by
  rw [seed,FrontPair.join,pad,advance,List.foldl_append]
  change (if z < 0 then (if (8 : Int)+z < 0 then advance past u (8+z) else false)
    else future z) = _
  by_cases older : z < -8
  · rw [if_pos (by omega),if_pos (by omega),if_pos older]
  · rw [if_neg older,if_neg (by omega : ¬ (8 : Int)+z < 0)]

/-- The word of width L ends with one distinguished eight-dead block.
    The open class (0) retains dependence on the supplied past. Class 1
    never emits a pulse. Class i+2 represents a closed run of width 143+8i. -/
def field (L w : Nat) : Fin ((L-144)/8+2) :=
  if w+8 = L then ⟨0,by omega⟩
  else if hit : w+8 < L ∧ 143 ≤ w ∧ w % 8 = 7 then
    ⟨(w-143)/8+2,by omega⟩
  else ⟨1,by omega⟩

def save (L : Nat) (input : Input) := field L (run input.dropLast)

private theorem save_pad (L : Nat) (u : Input) : save L (pad u) = field L (run u) := by
  rw [save,pad,List.dropLast_concat]

theorem open_read (high : Bool) (t : Nat) (past future : Row) (u : Input)
    (full : run u = span u) (x : Int) :
    read high t (seed past future (pad u)) x =
      read high t (seed past future (pad [⟨true,span u⟩])) x := by
  apply read_agrees
  intro z _ _
  rw [seed_pad,seed_pad]
  by_cases old : z < -8
  · rw [if_pos old,if_pos old]
    have h := profile past u
    change _ = if (span u : Int)+(8+z) < 0 then past (span u+(8+z)) else true
    split
    · exact h.old _ (by omega)
    · exact h.live _ (by omega) (by omega)
  · rw [if_neg old,if_neg old]

private theorem pad_dead (past future : Row) (u : Input) :
    seed past future (pad u) (-8) = false := by
  rw [seed_pad,if_neg (by decide),if_pos (by decide)]

/-- Once the observation is shifted by one or more places, the old
    prefix is hidden by central support or by half-line agreement. -/
theorem shifted (high : Bool) (t off : Nat) (late : 77 ≤ t) (pos : 0 < off)
    (past future : Row) (u v : Input) :
    read high t (seed past future (pad u)) ((off : Int)-t) =
      read high t (seed past future (pad v)) ((off : Int)-t) := by
  by_cases right : (-8 : Int) ≤ (off : Int)-t
  · apply side_agrees high true t late _ _ (-8) _ right (pad_dead past future u)
    intro z side
    change -8 ≤ z at side
    rw [seed_pad,seed_pad,if_neg (by omega : ¬ z < -8),if_neg (by omega : ¬ z < -8)]
  · rw [dark_if_hole high t late _ _ (-8) (by omega) (by omega) (pad_dead past future u),
        dark_if_hole high t late _ _ (-8) (by omega) (by omega) (pad_dead past future v)]

theorem closed_read (high : Bool) (t : Nat) (late : 77 ≤ t)
    (past future : Row) (u : Input) (closed : run u < span u) :
    read high t (seed past future (pad u)) (0-t) = pulse high (run u) t := by
  let a := -8-(run u : Int)
  have h := profile past u
  have live (z : Int) (lo : a ≤ z) (hi : z < a+run u) :
      seed past future (pad u) z = true := by
    dsimp [a] at lo hi
    rw [seed_pad,if_pos (by omega)]
    exact h.live _ (by omega) (by omega)
  have before : seed past future (pad u) (a-1) = false := by
    dsimp [a]
    rw [seed_pad,if_pos (by omega),show (8 : Int)+(-8-(run u : Int)-1) = -(run u : Int)-1 by omega]
    exact h.stop closed
  have after : seed past future (pad u) (a+run u) = false := by
    rw [show a+run u = -8 by dsimp [a]; omega]
    exact pad_dead past future u
  have answer := edge_signal high t late _ _ _ live before after
  rwa [show a+run u+8-t = 0-t by dsimp [a]; omega] at answer

/-- The closed zero-offset branch uses only comparisons and residue
    arithmetic. Other branches retain access to the two supplied contexts. -/
def decode (high : Bool) (L : Nat) (i : Fin ((L-144)/8+2))
    (past future : Row) (t off : Nat) : Bool :=
  if 0 < off then read high t (seed past future (pad [])) ((off : Int)-t)
  else if i.val = 0 then read high t (seed past future (pad [⟨true,L-8⟩])) ((off : Int)-t)
  else if i.val = 1 then false
  else pulse high (143 + 8*(i.val-2)) t

theorem decode_save (high : Bool) (L : Nat) (u : Input) (width : span (pad u) = L)
    (past future : Row) (t off : Nat) (late : 77 ≤ t) :
    decode high L (save L (pad u)) past future t off =
      read high t (seed past future (pad u)) ((off : Int)-t) := by
  rw [decode]
  split
  · exact shifted high t off late (by omega) past future [] u
  · rw [show off = 0 by omega,Int.natCast_zero,save_pad,field]
    rw [span_pad] at width
    have bound := (profile past u).bound
    split
    · simp only [if_pos rfl,show L-8 = span u by omega]
      exact (open_read high t past future u (by omega) _).symm
    · rw [closed_read high t late past future u (by omega)]
      split
      · rename_i hit
        simp only [if_neg (by omega : ¬ (run u-143)/8+2 = 0),
          if_neg (by omega : ¬ (run u-143)/8+2 = 1)]
        rw [show 143+8*((run u-143)/8+2-2) = run u by omega]
      · simp only [Nat.one_ne_zero,if_false,if_true]
        symm
        unfold pulse
        apply decide_eq_false
        split <;> omega

def Suffices (high : Bool) (L : Nat) {k : Nat} (f : Input → Fin k) : Prop :=
  ∀ u v : Input, span (pad u) = L → span (pad v) = L → f (pad u) = f (pad v) →
    ∀ (past future : Row) (t off : Nat), 77 ≤ t →
      read high t (seed past future (pad u)) ((off : Int)-t) =
        read high t (seed past future (pad v)) ((off : Int)-t)

theorem sufficient (high : Bool) (L : Nat) : Suffices high L (save L) := by
  intro u v lu lv same past future t off late
  rw [← decode_save high L u lu past future t off late,
      ← decode_save high L v lv past future t off late,same]

end CVLab.FrontSeventh.Tail

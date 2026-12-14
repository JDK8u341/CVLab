import CVLab.FrontSeventhCompress

namespace CVLab.FrontSeventh

open PeriodicColumns (rowSeed)
open FrontStream (span)
open Tail (Input Row seed advance run)
open Window (advance_recent compress compress_exact compress_size)

private theorem length_add (u v : Input) : span (u++v) = span u + span v := by
  induction u with
  | nil => simp [span]
  | cons b u ih =>
    change b.length+span (u++v) = b.length+span u+span v
    rw [ih,Nat.add_assoc]

private theorem advance_append (p : Row) (u v : Input) :
    advance p (u++v) = advance (advance p u) v := List.foldl_append

private def prepend (v : Input) (q : Row) : Row :=
  fun z => seed (fun _ => false) q v (z-span v)

private theorem recenter (p q : Row) (u v : Input) :
    seed p q (u++v) = fun z => seed p (prepend v q) u ((span v : Int)+z) := by
  funext z
  simp only [seed,FrontPair.join,advance_append,prepend,
    show (span v : Int)+z-span v = z by omega]
  by_cases old : z < -(span v : Int)
  · rw [if_pos (by omega : z < 0),if_pos (by omega : (span v : Int)+z < 0)]
    exact (Tail.profile _ _).old _ old
  rw [if_neg (by omega : ¬ (span v : Int)+z < 0)]
  split
  · exact advance_recent _ _ _ _ (by omega) (by omega)
  · rfl

private theorem translate (high : Bool) (t : Nat) (row : Row) (x d : Int) :
    read high t (fun z => row (d+z)) x = read high t row (d+x) := by
  have move : rowSeed 0 (fun z => row (d+z)) = shift (-d,0) (rowSeed 0 row) := by
    funext z
    simp only [rowSeed,shift,sub,Int.sub_zero,show z.1 - -d = d+z.1 by omega]
  rw [read_planar,read_planar,move,evolve_shift]
  simp only [shift,sub,Int.sub_zero,show x - -d = d+x by omega]

namespace Equivalent

theorem refl (u : Input) : Equivalent u u := ⟨rfl,fun _ _ _ _ _ _ => rfl⟩

theorem trans {u v w : Input} (h : Equivalent u v) (k : Equivalent v w) :
    Equivalent u w :=
  ⟨h.1.trans k.1,fun p q b t off late => (h.2 p q b t off late).trans (k.2 p q b t off late)⟩

theorem left (a : Input) {u v : Input} (h : Equivalent u v) :
    Equivalent (a++u) (a++v) := by
  refine ⟨by rw [length_add,length_add,h.1],?_⟩
  intro p q high t off late
  simp only [seed,advance_append]
  exact h.2 (advance p a) q high t off late

theorem right (a : Input) {u v : Input} (h : Equivalent u v) :
    Equivalent (u++a) (v++a) := by
  refine ⟨by rw [length_add,length_add,h.1],?_⟩
  intro p q high t off late
  rw [recenter,recenter p q v,translate,translate,
    show (span a : Int)+(off-t : Int) = ((span a+off : Nat) : Int)-t by omega]
  exact h.2 p (prepend a q) high t (span a+off) late

/-- Compatibility under arbitrary sparse concatenation. No fixed age,
    external row or rule is required when storing the parts. -/
theorem append {a b u v : Input} (h : Equivalent a b) (k : Equivalent u v) :
    Equivalent (a++u) (b++v) := (h.right u).trans (k.left b)

end Equivalent

namespace Action

def join (a b : Input) := compress (a++b)

theorem join_exact {a b u v : Input} (h : Equivalent a b) (k : Equivalent u v) :
    Equivalent (a++u) (join b v) :=
  (h.append k).trans (compress_exact _)

theorem join_size (a b : Input) : (join a b).length ≤ 6 := compress_size _

/-- Specification only. The executable `power` below never asks for
    more than nine literal copies, even at an enormous exponent. -/
def copies (u : Input) : Nat → Input
  | 0 => []
  | n+1 => u ++ copies u n

theorem copies_add (u : Input) (m n : Nat) :
    copies u (m+n) = copies u m ++ copies u n := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [Nat.succ_add,copies,ih,copies,List.append_assoc]

theorem copies_span (u : Input) (n : Nat) : span (copies u n) = n*span u := by
  induction n with
  | zero => simp [copies,span]
  | succ n ih => rw [copies,length_add,ih,Nat.succ_mul,Nat.add_comm]

theorem copies_size (u : Input) (n : Nat) : (copies u n).length = n*u.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem copies_congr {u v : Input} (same : Equivalent u v) (n : Nat) :
    Equivalent (copies u n) (copies v n) := by
  induction n with
  | zero => exact Equivalent.refl _
  | succ n ih => exact same.append ih

private def live (m : Nat) : Input := [⟨true,m⟩]

private theorem live_equiv (u : Input) (full : run u = span u) :
    Equivalent u (live (span u)) := by
  refine ⟨(Nat.add_zero _).symm,?_⟩
  intro p q high t off _
  have rows : seed p q u = seed p q (live (span u)) := by
    funext z
    have h := Tail.profile p u
    change (if z < 0 then advance p u z else q z) =
      (if z < 0 then (if (span u : Int)+z < 0 then p (span u+z) else true) else q z)
    split
    · split
      · exact h.old z (by omega)
      · exact h.live z (by omega) (by omega)
    · rfl
  rw [rows]

private theorem merge_live (m n : Nat) :
    Equivalent (live m ++ live n) (live (m+n)) := by
  refine ⟨by simp [live,span],?_⟩
  intro p q high t off _
  have same : advance p (live m ++ live n) = advance p (live (m+n)) := by
    funext z
    simp only [advance,live,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil,
      Int.natCast_add]
    split
    · split
      · rw [if_pos (by omega)]
        congr 1
        omega
      · rw [if_neg (by omega)]
    · rw [if_neg (by omega)]
  simp only [seed,same]

private theorem all_live (u : Input) (full : run u = span u) (n : Nat) :
    Equivalent (copies u n) (live (n*span u)) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact live_equiv [] rfl
  | succ n ih =>
    rw [copies,Nat.succ_mul,Nat.add_comm]
    exact ((live_equiv u full).append ih).trans (merge_live _ _)

/-- A common dead cell at least nine places back permits arbitrary changes
    to its left, even when the query moves to the right of the cut. -/
private theorem shield (a b : Row) (high : Bool) (t off : Nat) (late : 77 ≤ t) (g : Int)
    (far : g ≤ -9) (dead : a g = false) (eq : ∀ z, g ≤ z → a z = b z) :
    read high t a ((off : Int)-t) = read high t b ((off : Int)-t) := by
  by_cases right : g ≤ (off : Int)-t
  · exact side_agrees high true t late a b g _ right dead eq
  have hole := (eq g (Int.le_refl _)).symm.trans dead
  rw [dark_if_hole high t late a _ g (by omega) (by omega) dead,
      dark_if_hole high t late b _ g (by omega) (by omega) hole]

/-- The last nine copies contain a dead cell far enough back to be
    a shield. The prefixes may have arbitrary block structure. -/
theorem nine (u : Input) (gap : run u < span u) (a b : Input) (len : span a = span b) :
    Equivalent (a ++ copies u 9) (b ++ copies u 9) := by
  refine ⟨by rw [length_add,length_add,len],?_⟩
  intro p q high t off late
  let g := -(span (copies u 8) : Int) - run u - 1
  have wide := copies_span u 8
  have width : span (copies u 9) = span u + span (copies u 8) := length_add _ _
  have lo : -(span (copies u 9) : Int) ≤ g := by dsimp [g]; omega
  have far : g ≤ -9 := by dsimp [g]; omega
  apply shield _ _ high t off late g far
  · change seed p q (a ++ (u ++ copies u 8)) g = false
    rw [seed,FrontPair.join,if_pos (by omega : g < 0),advance_append,advance_append,
      (Tail.profile _ (copies u 8)).old g (by dsimp [g]; omega),
      show (span (copies u 8) : Int)+g = -(run u : Int)-1 by dsimp [g]; omega]
    exact (Tail.profile _ u).stop gap
  · intro z hz
    simp only [seed,FrontPair.join,advance_append]
    split
    · exact advance_recent _ _ _ _ (by omega) (by omega)
    · rfl

/-- Only the specification `copies` recurses on n. This encoder tests
    n once; the only unbounded arithmetic is on lengths and multiplicity. -/
def cap (u : Input) (n : Nat) : Input :=
  if run u = span u then live (n*span u)
  else if n ≤ 9 then copies u n
  else ⟨false,(n-9)*span u⟩ :: copies u 9

theorem cap_exact (u : Input) (n : Nat) : Equivalent (copies u n) (cap u n) := by
  rw [cap]
  split
  · exact all_live u (by assumption) n
  · rename_i gap
    split
    · exact Equivalent.refl _
    · have le := (Tail.profile (fun _ => false) u).bound
      have eq : copies u n = copies u (n-9) ++ copies u 9 := by
        rw [← copies_add,show n-9+9 = n by omega]
      rw [eq]
      exact nine u (by omega) _ [⟨false,(n-9)*span u⟩] (by rw [copies_span]; rfl)

theorem cap_size (u : Input) (n : Nat) : (cap u n).length ≤ 1+9*u.length := by
  rw [cap]
  split
  · simp [live]
  · split
    · rw [copies_size]
      have h := Nat.mul_le_mul_right u.length (show n ≤ 9 by assumption)
      omega
    · rw [List.length_cons,copies_size]
      omega

/-- Compress the base once, use a bounded number of copies, then compress
    the result. Intermediate block count is at most 55, after the first
    compression. No loop of length depending on the unbounded exponent. -/
def power (u : Input) (n : Nat) := compress (cap (compress u) n)

theorem power_exact (u : Input) (n : Nat) : Equivalent (copies u n) (power u n) :=
  ((copies_congr (compress_exact u) n).trans (cap_exact _ _)).trans (compress_exact _)

theorem power_size (u : Input) (n : Nat) :
    (cap (compress u) n).length ≤ 55 ∧ (power u n).length ≤ 6 :=
  ⟨by have := compress_size u; have := cap_size (compress u) n; omega,compress_size _⟩

theorem power_span (u : Input) (n : Nat) : span (power u n) = n*span u :=
  (power_exact u n).1.symm.trans (copies_span u n)

end Action
end CVLab.FrontSeventh

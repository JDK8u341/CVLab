import CVLab.FrontSeventhJump
import CVLab.FrontSeventhTail

namespace CVLab.FrontSeventh.Blocks

open PeriodicColumns
open FrontStream (span Covers)
open Tail (Input Row advance seed)

/-- Coordinates are relative to the cut: the input occupies [-span,0).
    Zero-length blocks and consecutive equal bits are both allowed. -/
def row (input : Input) := seed (fun _ => false) (fun _ => false) input

private theorem covers (past : Row) (u : Input) :
    Covers (advance past u) (-(span u : Int)) u := by
  induction u generalizing past with
  | nil => trivial
  | cons b u ih =>
    let p := advance past [b]
    change Covers (advance p u) (-(span (b::u) : Int)) (b :: u)
    have size : span (b::u) = b.length+span u := rfl
    rw [Covers,size]
    constructor
    · intro z left right
      rw [(Tail.profile p u).old _ (by omega)]
      change (if (b.length : Int)+(span u+z) < 0 then past _ else b.value) = _
      rw [if_neg (by omega)]
    · rw [show -((b.length+span u : Nat) : Int)+b.length = -(span u : Int) by omega]
      exact ih p

/-- Reject a dead block if it meets the closed query interval.
    This is a scan of compressed blocks, never of individual cells. -/
def scan (l h : Int) : Int → Input → Bool
  | _, [] => true
  | z, b :: u =>
    if b.value = false ∧ max l z ≤ h ∧ max l z < z+b.length then false
    else scan l h (z+b.length) u

private theorem scan_exact (p : Row) (l h a : Int) (u : Input) (ok : Covers p a u) :
    scan l h a u = true ↔ ∀ z, a ≤ z → z < a+span u → l ≤ z → z ≤ h → p z = true := by
  induction u generalizing a with
  | nil =>
    have empty : span [] = 0 := rfl
    rw [scan,empty]
    exact ⟨fun _ _ _ _ => False.elim (by omega),fun _ => rfl⟩
  | cons b u ih =>
    have size : span (b::u) = b.length+span u := rfl
    obtain ⟨first,rest⟩ := ok
    rw [scan,size]
    split
    · rename_i gap
      constructor
      · intro bad; contradiction
      · intro live
        have yes := live (max l a) (by omega) (by omega) (by omega) (by omega)
        rw [first _ (by omega) (by omega),gap.1] at yes
        contradiction
    · rename_i clear
      rw [ih (a+b.length) rest]
      constructor
      · intro after z atLeft atRight low high
        by_cases old : z < a+b.length
        · rw [first z atLeft old]
          cases dead : b.value
          · exact False.elim (clear ⟨dead,by omega,by omega⟩)
          · rfl
        exact after _ (by omega) (by omega) low high
      · exact fun before z lo hi => before z (by omega) (by omega)

def clear (input : Input) (l h : Int) : Bool :=
  let a := -(span input : Int)
  if a ≤ l ∧ h < 0 then scan l h a input else false

theorem clear_exact (input : Input) (l h : Int) (order : l ≤ h) :
    clear input l h = true ↔ ∀ z, l ≤ z → z ≤ h → row input z = true := by
  have onLeft (z : Int) (neg : z < 0) :
      row input z = advance (fun _ => false) input z := if_pos neg
  unfold clear
  dsimp only
  split
  · rename_i fits
    rw [scan_exact _ _ _ _ _ (covers (fun _ => false) input)]
    constructor
    · intro all z lo hi
      rw [onLeft _ (by omega)]
      exact all _ (by omega) (by omega) lo hi
    · intro all z lo hi lower upper
      rw [← onLeft _ (by omega)]
      exact all z lower upper
  · rename_i outside
    constructor
    · intro bad; contradiction
    · intro live
      by_cases beyond : 0 ≤ h
      · have bad := live h order (Int.le_refl _)
        rw [row,seed,FrontPair.join,if_neg (by omega : ¬ h < 0)] at bad
        contradiction
      have bad := live l (Int.le_refl _) order
      rw [onLeft _ (by omega),(Tail.profile _ input).old _ (by omega)] at bad
      contradiction

/-- No preprocessing. A bounded early cone handles t<77. Later, inspect
    blocks for the central interval, then at most nine bits at either end. -/
def jump (high : Bool) (input : Input) (t : Nat) (x : Int) : Bool :=
  if late : 77 ≤ t then
    Jump.withCore high (row input) t x late (clear input (x-t+9) (x+t-9))
      (clear_exact input _ _ (by omega))
  else (seventhCone (planarRule high) (row input) t x).seventh

theorem jump_exact (high : Bool) (input : Input) (t : Nat) (x : Int) :
    jump high input t x =
      read high t (seed (fun _ => false) (fun _ => false) input) x := by
  unfold jump
  split
  · rw [Jump.withCore_exact,← read_planar]; rfl
  · rw [seventhCone_exact]; rfl

end CVLab.FrontSeventh.Blocks

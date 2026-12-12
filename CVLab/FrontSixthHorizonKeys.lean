import CVLab.FrontSixthWindowReset

-- Check one finite replay certificate at a time to keep peak memory bounded.
set_option Elab.async false

namespace CVLab.FrontSixth.History.ActionRank.Horizon.Pulse

open FrontFifth.History (ShortCode baseAge)
open FrontFifth.History.ShortTail

/-- Twenty-nine choices of excess live length and elapsed dead tail.
    The four shorter tails support six choices each. -/
private def choices : Vector (Nat × Fin 7) 29 :=
  #v[(1,1),(3,1),(7,1),(8,1),(10,1),(12,1),
     (1,2),(3,2),(7,2),(8,2),(10,2),(12,2),
     (1,3),(3,3),(7,3),(8,3),(10,3),(12,3),
     (1,4),(3,4),(7,4),(8,4),(10,4),(12,4),
     (1,5),(3,5),(10,5),(12,5),(3,6)]

def a (i : Fin 29) : Nat := choices[i.val].1

def shape (i : Fin 29) : Profile :=
  ⟨choices[i.val].2,⟨0,Nat.zero_lt_succ _⟩⟩

theorem a_le_twelve (i : Fin 29) : a i ≤ 12 := by
  revert i
  decide +kernel

theorem a_le (i : Fin 29) : a i ≤ 16 := Nat.le_trans (a_le_twelve i) (by decide)

def sig (rule : Bool) (r : Fin 4) (offset : Nat) (i : Fin 29) : Signature :=
  key rule (baseAge r) (output (shape i) offset)

private def replay (rule : Bool) (r : Fin 4) (code : ShortCode) : Signature :=
  packedKey r (fun w => (rows rule r)[w.val]) code

private theorem replay_eq (rule : Bool) (r : Fin 4) (code : ShortCode) :
    replay rule r code = key rule (baseAge r) code :=
  packedKey_exact rule r _ (fun w => by simp only [rows,Vector.getElem_ofFn]) code

/- The old HighLife history has no early pulse in any of the 29 cases. -/
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem common_blank (i : Fin 29) :
    sig true 2 0 i = key true (baseAge 2) ⟨0,none⟩ := by
  rw [sig,← replay_eq,← replay_eq,← beq_iff_eq]
  revert i
  decide +kernel

theorem common (i : Fin 29) : sig true 2 0 i = sig true 2 0 0 :=
  (common_blank i).trans (common_blank 0).symm

/-- Ten samples of the sixth line distinguish all the pulses from one
    another and from darkness. The first four samples use HighLife at
    phase zero. Phase one needs two HighLife samples, phase two needs
    two Life samples and one HighLife sample, phase three one Life sample. -/
def observe (window : Bool → Fin 4 → Signature) : Nat :=
  let bit := fun (rule : Bool) (r : Fin 4) (j : Fin 7) =>
    (window rule r).2[j.val].2.toNat
  bit true 0 0 + 2*bit true 0 1 + 4*bit true 0 2 + 8*bit true 0 3 +
  16*bit true 1 0 + 32*bit true 1 1 + 64*bit false 2 0 + 128*bit false 2 1 +
  256*bit true 2 0 + 512*bit false 3 0

def patternAt (i : Fin 29) : Nat :=
  (#v[12,43,49,134,4,132,14,29,304,195,130,66,7,6,272,97,65,1,35,259,256,16,128,640,
      17,33,64,576,784] : Vector Nat 29)[i.val]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem observed (i : Fin 29) :
    observe (fun rule r => sig rule r (11+2*r.val-a i) i) = patternAt i := by
  simp only [sig,← replay_eq]
  revert i
  decide +kernel

theorem distinct (i j : Fin 29)
    (eq : ∀ rule (r : Fin 4), sig rule r (11+2*r.val-a i) i = sig rule r (11+2*r.val-a j) j) :
    i = j := by
  have injective : ∀ i j : Fin 29, patternAt i = patternAt j → i = j := by decide +kernel
  apply injective
  rw [← observed,← observed]
  exact congrArg observe (funext (fun rule => funext (eq rule)))

theorem nonblank (i : Fin 29) :
    ¬ ∀ rule (r : Fin 4), sig rule r (11+2*r.val-a i) i = key rule (baseAge r) ⟨0,none⟩ := by
  intro dark
  have nonzero : ∀ i, patternAt i ≠ 0 := by decide +kernel
  apply nonzero i
  rw [← observed]
  exact congrArg observe (funext (fun rule => funext (dark rule)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem previous (i : Fin 29) (r : Fin 4) (rule : Bool) :
    sig rule r (11+2*r.val+8-a i) i = key rule (baseAge r) ⟨0,none⟩ := by
  rw [sig,← replay_eq,← replay_eq,← beq_iff_eq]
  have options : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by revert r; decide
  rcases options with rfl | rfl | rfl | rfl <;> cases rule <;> revert i <;> decide +kernel

/-- Only the immediately preceding batch can still have an endpoint
    inside the offset cap. Its four-phase response is already dark. -/
theorem older (i : Fin 29) (r : Fin 4) (rule : Bool) (k : Nat) (pos : 1 ≤ k) :
    sig rule r (11+2*r.val+8*k-a i) i = key rule (baseAge r) ⟨0,none⟩ := by
  by_cases eq : k = 1
  · rw [eq,Nat.mul_one]
    exact previous i r rule
  · have := a_le_twelve i
    rw [sig,output_cap (shape i) _ 15 (by omega)]
    rfl

end CVLab.FrontSixth.History.ActionRank.Horizon.Pulse

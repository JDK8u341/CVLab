import CVLab.FrontSixthResetTable

-- Keep the shared row replay separate from the arithmetic checks.
set_option Elab.async false

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset

open FrontFifth.History (ShortCode baseAge)
open FrontFifth.History.ShortTail (output)

/-- Twelve sixth-line samples from five rule/phase pairs. In phase
    one Life uses offsets 0, 2, 3, 4 and 5, HighLife uses 0 and 1.
    Both use 0 and 1 in phase two. Only Life at 0 is needed in phase three. -/
def sample3 (w : Bool → Fin 4 → Vector Response 7) : Nat :=
  let bit := fun (rule : Bool) (r : Fin 4) (j : Fin 7) => (w rule r)[j.val].2.toNat
  bit false 1 0 + 2*bit false 1 2 + 4*bit false 1 3 + 8*bit false 1 4 + 16*bit false 1 5 +
  32*bit true 1 0 + 64*bit true 1 1 + 128*bit false 2 0 + 256*bit false 2 1 +
  512*bit true 2 0 + 1024*bit true 2 1 + 2048*bit false 3 0

theorem sample3_eq {a b : Bool → Fin 4 → Vector Response 7}
    (same : ∀ rule (r : Fin 4), 1 ≤ r.val → (r.val = 3 → rule = false) → a rule r = b rule r) :
    sample3 a = sample3 b := by
  simp only [sample3, same false 1 (by decide) (by decide), same true 1 (by decide) (by decide),
    same false 2 (by decide) (by decide), same true 2 (by decide) (by decide),
    same false 3 (by decide) (by decide)]

theorem sample3_dark : sample3 (signal 0 15) = 0 := by rfl

/-- Expected values in the order of the allowed bases of each tail.
    A full replay below checks every entry against the physical keys. -/
def expected3 (h : Fin 7) (a : Nat) : Nat :=
  let labels : Vector (List Nat) 7 :=
    #v[[16,10,66,5,142,14,526],[8,84,1120,258,6,262],
       [4,43,1633,384,259,131],[2,1028,1568,193,129,1],
       [64,515,512,32,257,2305],[33,1088,128,2176],[2593]]
  labels[h.val][(bases h).idxOf a]?.getD 0

private def replay3 (rule : Bool) (r : Fin 4) (code : ShortCode) : Signature :=
  packedKey r (fun w => (rows rule r)[w.val]) code

private theorem replay3_eq (rule : Bool) (r : Fin 4) (code : ShortCode) :
    replay3 rule r code = key rule (baseAge r) code :=
  packedKey_exact rule r _ (fun w => by simp only [rows,Vector.getElem_ofFn]) code

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem measured3 (h : Fin 7) (a : Nat) (ha : allowed h a) :
    sample3 (window h a) = expected3 h a := by
  have table : ∀ h : Fin 7, ∀ a ∈ bases h, sample3 (window h a) = expected3 h a := by
    unfold sample3
    simp only [window,signal,← replay3_eq]
    decide +kernel
  exact table h a ha

theorem sample3_sep (h j : Fin 7) (a b : Nat) (ha : allowed h a) (hb : allowed j b)
    (eq : sample3 (window h a) = sample3 (window j b)) : h = j ∧ a = b := by
  have sep : ∀ h j : Fin 7, ∀ a ∈ bases h, ∀ b ∈ bases j,
      expected3 h a = expected3 j b → h = j ∧ a = b := by decide +kernel
  rw [measured3 h a ha,measured3 j b hb] at eq
  exact sep h j a ha b hb eq

theorem sample3_lit (h : Fin 7) (a : Nat) (ha : allowed h a) : sample3 (window h a) ≠ 0 := by
  have lit : ∀ h : Fin 7, ∀ a ∈ bases h, expected3 h a ≠ 0 := by decide +kernel
  rw [measured3 h a ha]
  exact lit h a ha

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset

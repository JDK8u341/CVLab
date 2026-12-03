import CVLab.NamedTreeCounts

namespace CVLab.FiniteClockBlocks

open NamedTreeCounts (rankPair unrankPair unrankPair_rankPair rankPair_unrankPair)

/-- Widths may vanish. An empty horizon has no labels, including darkness. -/
def classes (H W V : Nat) : Nat :=
  if H = 0 then 0 else 1 + min 16 H * (W-1) + (H-16) * (W-V)

inductive Ticket (H W V : Nat) where
  | dark (h : 0 < H)
  | early (t : Fin (min 16 H)) (w : Fin (W-1))
  | late (t : Fin (H-16)) (w : Fin (W-V))
  deriving DecidableEq, Repr

/-- Zero labels darkness. Each following block uses row-major order on
    time and word, with its own alphabet width. -/
def rank {H W V : Nat} : Ticket H W V → Fin (classes H W V)
  | .dark h => ⟨0,by unfold classes; rw [if_neg (by omega)]; omega⟩
  | .early t w =>
    let pair := rankPair t w
    ⟨1+pair.val,by
      have := t.isLt
      have := pair.isLt
      unfold classes
      rw [if_neg (by omega)]
      omega⟩
  | .late t w =>
    let pair := rankPair t w
    ⟨1+min 16 H*(W-1)+pair.val,by
      have := t.isLt
      have := pair.isLt
      unfold classes
      rw [if_neg (by omega)]
      omega⟩

def unrank {H W V : Nat} (c : Fin (classes H W V)) : Ticket H W V :=
  have pos : 0 < H := by
    by_cases empty : H = 0
    · have := c.isLt; simp [classes,empty] at this
    · omega
  if dark : c.val = 0 then .dark pos
  else if early : c.val-1 < min 16 H*(W-1) then
    let pair := unrankPair (n := min 16 H) (m := W-1) ⟨c.val-1,early⟩
    .early pair.1 pair.2
  else
    let pair := unrankPair (n := H-16) (m := W-V)
      ⟨c.val-1-min 16 H*(W-1),by
        have bound := c.isLt
        simp only [classes,if_neg (show H ≠ 0 by omega)] at bound
        omega⟩
    .late pair.1 pair.2

theorem unrank_rank (ticket : Ticket H W V) : unrank (rank ticket) = ticket := by
  cases ticket with
  | dark h => simp [rank,unrank]
  | early t w =>
    have e : (1 + (rankPair t w).val) - 1 = (rankPair t w).val := by omega
    simp [rank,unrank,e,(rankPair t w).isLt,unrankPair_rankPair]
  | late t w =>
    let start := min 16 H*(W-1)
    have nz : 1+start+(rankPair t w).val ≠ 0 := by omega
    have past : ¬ (1+start+(rankPair t w).val)-1 < start := by omega
    have e : (1+start+(rankPair t w).val)-1-start = (rankPair t w).val := by omega
    simp only [rank,unrank,Fin.val_mk]
    simp only [← show start = min 16 H*(W-1) from rfl,dif_neg nz,dif_neg past,e]
    exact congrArg (fun p => Ticket.late p.1 p.2) (unrankPair_rankPair t w)

theorem rank_unrank (label : Fin (classes H W V)) : rank (unrank label) = label := by
  unfold unrank
  dsimp only
  split
  next dark => exact Fin.ext dark.symm
  next notDark =>
    split
    next early =>
      apply Fin.ext
      simp only [rank,rankPair_unrankPair]
      omega
    next late =>
      apply Fin.ext
      simp only [rank,rankPair_unrankPair]
      omega

end CVLab.FiniteClockBlocks

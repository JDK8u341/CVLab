import CVLab.FrontSixthMask

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

open ContiguousSeam.CountTransfer

variable {u v : List Bool} {l c r : Pair} {x y : Nat → Bool}

/-- The two bits starting at the cut belong to both children. -/
def tailAt (n : Nat) (x : Nat → Bool) (i : Nat) := x (n+i)

def pasteAt (n : Nat) (x y : Nat → Bool) (i : Nat) :=
  if i < n then x i else y (i-n)

theorem tail_paste (n : Nat) (x y : Nat → Bool) : tailAt n (pasteAt n x y) = y := by
  funext i
  rw [tailAt,pasteAt,if_neg (by omega),Nat.add_sub_cancel_left]

theorem paste_left {n : Nat} (eq : edgeBits x n = edgeBits y 0) (i : Nat) (hi : i < n+2) :
    pasteAt n x y i = x i := by
  rw [pasteAt]
  split
  · rfl
  rcases (show i = n ∨ i = n+1 by omega) with rfl | rfl
  · rw [Nat.sub_self]; exact (congrArg Prod.fst eq).symm
  · rw [Nat.add_sub_cancel_left]; exact (congrArg Prod.snd eq).symm

theorem edge_tail (n : Nat) (x : Nat → Bool) (i : Nat) :
    edgeBits (tailAt n x) i = edgeBits x (n+i) := by
  simp [tailAt,edgeBits,Nat.add_assoc]

theorem valid_append (u v : List Bool) (x : Nat → Bool) :
    Valid (u ++ v) x ↔ Valid u x ∧ Valid v (tailAt u.length x) := by
  induction u generalizing x with
  | nil => simp [Valid,fits,show tailAt 0 x = x by funext; simp [tailAt]]
  | cons a u ih =>
    have eq : tailAt u.length (fun i => x (i+1)) = tailAt (a::u).length x := by
      funext i
      simp [tailAt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    have rec' := ih (fun i => x (i+1))
    unfold Valid at *
    simp only [List.cons_append,List.map_cons,fits,rec',eq,and_assoc]

theorem fits_append (u v : List Bool) (l r : Pair) (x : Nat → Bool) :
    Fits (u ++ v) l r x ↔
      Fits u l (edgeBits x u.length) x ∧ Fits v (edgeBits x u.length) r (tailAt u.length x) := by
  simp only [Fits,valid_append,edge_tail,List.length_append,Nat.add_zero,true_and]
  exact ⟨fun h => ⟨⟨h.1,h.2.2.1⟩,h.2.1,h.2.2.2⟩,
    fun h => ⟨h.1.1,h.2.1,h.1.2,h.2.2⟩⟩

theorem Fits.paste (a : Fits u l c x) (b : Fits v c r y) :
    Fits (u ++ v) l r (pasteAt u.length x y) := by
  have same := paste_left (a.2.1.trans b.1.symm)
  have front : edgeBits (pasteAt u.length x y) 0 = l := by
    rw [← a.1,edgeBits,edgeBits,same _ (by omega),same _ (by omega)]
  have mid : edgeBits (pasteAt u.length x y) u.length = c := by
    rw [← a.2.1,edgeBits,edgeBits,same _ (by omega),same _ (by omega)]
  rw [fits_append,tail_paste,mid]
  exact ⟨⟨front,mid,(valid_congr u same).mpr a.2.2⟩,b⟩

theorem Fits.hit (a : Fits u l c x) : entry (table u) l c = true :=
  (table_iff ..).mpr ⟨x,a⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

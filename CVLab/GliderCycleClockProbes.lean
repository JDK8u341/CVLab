import CVLab.DelayedBlockRectangleGliderClock
import CVLab.RectangleGliderSlots

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.SingleClock

/-- The elapsed time is four times the nonnegative cycle count. -/
def frame (k : Nat) : Config := shift (k,k) (finitePattern glider0)

private theorem origin_iff (lane row : Int) : slot (oneSlot 0) lane row = true ↔ lane = 0 ∧ row = 0 := by
  unfold slot
  split
  next fits =>
    rw [oneSlot,← ofArcs_certified]
    simp only [List.mem_singleton,Prod.mk.injEq,Fin.ext_iff,Fin.val_zero]
    omega
  next outside => simp only [Bool.false_eq_true,false_iff]; omega

theorem frame_exact (k : Nat) : frame k = (prepare (oneSlot 0) (4*k)).read := by
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [read_iff_slotPoint]
  have div : 4*k/4 = k := by omega
  have mod : (⟨4*k%4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = 0 := by apply Fin.ext; change 4*k%4 = 0; omega
  simp only [mod,origin_iff]
  change finitePattern glider0 (sub p (k,k)) = true ↔ _
  rw [finitePattern,List.contains_iff_mem]
  constructor
  · intro hit
    refine ⟨0,0,sub p (k,k),⟨rfl,rfl⟩,hit,?_⟩
    apply Prod.ext <;> simp [slotPoint,sub,div] <;> omega
  · rintro ⟨_,_,q,⟨rfl,rfl⟩,hit,rfl⟩
    have eq : sub (slotPoint (4*k) 0 0 q) (k,k) = q := by
      apply Prod.ext <;> simp [slotPoint,sub,div] <;> omega
    rw [eq]; exact hit

def singlePoint (a : Nat) : Point := (a,(a : Int)+2)

def pairPoint (a : Nat) : Point := ((a : Int)+2,(a : Int)+1)

private theorem live_cells (k : Nat) (p : Point) :
    frame k p = true ↔
      (p.1 = k+1 ∧ p.2 = k) ∨ (p.1 = k+2 ∧ p.2 = k+1) ∨
      (p.1 = k ∧ p.2 = k+2) ∨ (p.1 = k+1 ∧ p.2 = k+2) ∨ (p.1 = k+2 ∧ p.2 = k+2) := by
  unfold frame shift finitePattern
  rw [List.contains_iff_mem]
  simp only [glider0,List.mem_cons,List.not_mem_nil,or_false,sub,Prod.mk.injEq]
  omega

theorem single_iff (k a : Nat) : frame k (singlePoint a) = true ↔ k = a := by
  rw [live_cells]; dsimp [singlePoint]; omega

theorem pair_iff (k a : Nat) : frame k (pairPoint a) = true ↔ k = a ∨ k = a+1 := by
  rw [live_cells]; dsimp [pairPoint]; omega

theorem frame_inj (a b : Nat) : frame a = frame b ↔ a = b := by
  constructor
  · intro eq
    apply (single_iff a b).mp
    rw [eq]
    exact (single_iff b b).mpr rfl
  · rintro rfl; rfl

/-- The five offsets have transverse displacements 1,1,-2,-1,0.
    Hence no diagonal through the translated glider admits three clocks. -/
private theorem three_hits (p : Point) (a b c : Nat)
    (ha : frame a p = true) (hb : frame b p = true) (hc : frame c p = true) :
    a = b ∨ a = c ∨ b = c := by
  rw [live_cells] at ha hb hc
  omega

private theorem hits_length {H : Nat} (q : Point) (hits : List (Fin H)) (unique : hits.Nodup)
    (on : ∀ i ∈ hits, frame i.val q = true) : hits.length ≤ 2 := by
  cases hits with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b tail =>
      cases tail with
      | nil => simp
      | cons c more =>
        have light := three_hits q a b c (on a (by simp)) (on b (by simp)) (on c (by simp))
        have ab : a ≠ b := fun e => (List.nodup_cons.mp unique).1 (by simp [e])
        have ac : a ≠ c := fun e => (List.nodup_cons.mp unique).1 (by simp [e])
        have bc : b ≠ c := fun e => (List.nodup_cons.mp (List.nodup_cons.mp unique).2).1 (by simp [e])
        rcases light with h|h|h
        · exact (ab (Fin.ext h)).elim
        · exact (ac (Fin.ext h)).elim
        · exact (bc (Fin.ext h)).elim

theorem two_hits (H : Nat) (q : Point) :
    ((List.finRange H).filter (fun i => frame i.val q)).length ≤ 2 :=
  hits_length q _ (List.filter_sublist.nodup (finRange_distinct H)) (fun _ h => (List.mem_filter.mp h).2)

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.SingleClock

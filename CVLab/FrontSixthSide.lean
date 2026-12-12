import CVLab.FrontSixthRightZero

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal.Side

open FrontStream (span)

/-- The relative code is available as side information. Encoders may
    inspect the entire original input, not just its layout class. -/
def Service (M : Nat) (α : Type) :=
  ∃ save : Input → α, ∃ recover : Nat → α → Nat,
    ∀ a, span a ≤ M → recover (compile a) (save a) = span a

def count (M : Nat) := M - 8 + 1

/-- Roll the residue forward to the first possible length at or after d. -/
def align (k d r : Nat) := d + (r + (k - d % k)) % k

theorem align_exact (lo : d ≤ w) (gap : w - d < k) :
    align k d (w % k) = w := by
  have pos : 0 < k := by omega
  have pad : (d + (k - d % k)) % k = 0 := by
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt d pos)), Nat.mod_self]
  rw [align,Nat.mod_add_mod,show w + (k - d % k) = (w-d) + (d + (k - d % k)) by omega,
    ← Nat.add_mod_mod, pad, Nat.add_zero, Nat.mod_eq_of_lt gap]
  omega

theorem slack_lt (h : (lift? z w).isSome) (small : w ≤ M) : w - locate z < count M := by
  rw [lift_iff] at h
  unfold count
  split at h
  · rename_i zero
    have := rightZero_min zero
    omega
  · omega

theorem distance_exact (small : distance x ≤ M) (fits : count M ≤ k) :
    align k (locate (forget x)) (distance x % k) = distance x := by
  have hit : lift? (forget x) (distance x) = some x := (lift_some _ _ _).mpr ⟨rfl,rfl⟩
  exact align_exact (locate_le x)
    (Nat.lt_of_lt_of_le (slack_lt (z := forget x) (by simp [hit]) small) fits)

theorem span_exact (small : span a ≤ M) (fits : count M ≤ k) :
    align k (locate (compile a)) (span a % k) = span a := by
  have len : distance (Dense.Layout.compile a) = span a := Dense.Layout.compile_span a
  rw [← len,← forget_compile]
  exact distance_exact (len.symm ▸ small) fits

/-- Reconstruct the entire layout code, including its physical cut. -/
theorem lift_exact (small : distance x ≤ M) (fits : count M ≤ k) :
    lift? (forget x) (align k (locate (forget x)) (distance x % k)) = some x := by
  rw [distance_exact small fits,lift_some]
  exact ⟨rfl,rfl⟩

/-- Reduced residues compose even at intermediate results outside the bound. -/
theorem append_mod (x y k : Nat) :
    distance (Dense.Layout.append x y) % k = (distance x % k + distance y % k) % k := by
  rw [distance_append,Nat.add_mod]

theorem power_mod (x n k : Nat) :
    distance (Dense.Layout.power x n) % k = (n % k * (distance x % k)) % k := by
  rw [distance_power,Nat.mul_mod]

theorem sufficient (fits : count M ≤ k) : Service M (Fin k) := by
  have pos : 0 < k := by unfold count at fits; omega
  exact ⟨fun a => ⟨span a % k,Nat.mod_lt _ pos⟩,fun z i => align k (locate z) i.val,
    fun _ small => span_exact small fits⟩

theorem realize (ok : (lift? z w).isSome) : ∃ a : Input, compile a = z ∧ span a = w := by
  let a := place (restore z) w ((lift_some_iff z w).mp ok)
  have replay : Equiv (encode a.replay) a := by
    intro rule t q late code
    change (encode a.replay).apply q late code = a.apply q late code
    rw [apply_encode,a.apply_replay]
  exact ⟨a.replay,((exact _ _).mpr (Equiv.trans replay (place_equiv _ _ _))).trans
    (ordinal_restore z),a.span⟩

theorem necessary (service : Service M (Fin k)) : count M ≤ k := by
  obtain ⟨save,recover,ok⟩ := service
  by_cases small : M < 8
  · have := (save []).isLt
    unfold count
    omega
  obtain ⟨z,zero,len⟩ := rightZero_eight
  have witness (i : Fin (count M)) : ∃ a : Input, compile a = z ∧ span a = 8+i.val := by
    apply realize
    rw [lift_iff,if_pos zero,len]
    omega
  let input := fun i => Classical.choose (witness i)
  have back (i : Fin (count M)) : recover z (save (input i)) = 8+i.val := by
    obtain ⟨act,len'⟩ : compile (input i) = z ∧ span (input i) = 8+i.val :=
      Classical.choose_spec (witness i)
    have bound := i.isLt
    unfold count at bound
    rw [← act,ok _ (by omega),len']
  let tag := fun i => save (input i)
  have unique (i j : Fin (count M)) (hit : tag i = tag j) : i = j := by
    have eq := (back i).symm.trans ((congrArg (recover z) hit).trans (back j))
    exact Fin.ext (Nat.add_left_cancel eq)
  have distinct : ((List.finRange (count M)).map tag).Nodup :=
    List.pairwise_map.mpr ((finRange_distinct _).imp (fun away hit => away (unique _ _ hit)))
  simpa only [List.length_map,List.length_finRange] using
    nodup_length_of_subset _ (List.finRange k) distinct (fun i _ => mem_finRange i)

theorem alphabet_iff (M k : Nat) : Service M (Fin k) ↔ count M ≤ k :=
  ⟨necessary,sufficient⟩

theorem bits_iff (M b : Nat) : Service M (BitVec b) ↔ count M ≤ 2^b := by
  rw [← alphabet_iff]
  constructor
  · rintro ⟨save,recover,ok⟩
    exact ⟨fun a => (save a).toFin,fun z i => recover z (BitVec.ofFin i),ok⟩
  · rintro ⟨save,recover,ok⟩
    exact ⟨fun a => BitVec.ofFin (save a),fun z i => recover z i.toFin,ok⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal.Side

import CVLab.RectangleGliderEquality
import CVLab.DelayedBlockRectangleRuleCapacity

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.Words

abbrev Word (l r : Nat) := Fin (2^(l*r))

/-- Lane is the fastest varying coordinate, so the index is row*l + lane. -/
def slotBit (l r : Nat) (w : Word l r) (lane row : Int) : Bool :=
  if 0 ≤ lane ∧ lane.toNat < l ∧ 0 ≤ row ∧ row.toNat < r then
    w.val.testBit (row.toNat*l + lane.toNat)
  else false

theorem slotBit_fin (w : Word l r) (u : Fin l) (v : Fin r) :
    slotBit l r w u.val v.val = w.val.testBit (v.val*l+u.val) := by
  simp [slotBit,u.isLt,v.isLt]

/-- Direct decoding uses a single geometry key and at most one word bit. -/
def wordPlane (l r : Nat) (w : Word l r) (t : Nat) (p : Point) : Bool :=
  (DiagonalGliderGrid.observationKey (fun _ => 0) (t,p)).elim false (fun ij => slotBit l r w ij.1 ij.2)

private def splitIndex {l r : Nat} (k : Fin (l*r)) : Fin l × Fin r :=
  have pos : 0 < l := by
    cases l with
    | zero => have bound := k.isLt; simp at bound
    | succ m => exact Nat.zero_lt_succ _
  (⟨k.val%l,Nat.mod_lt _ pos⟩,⟨k.val/l,(Nat.div_lt_iff_lt_mul pos).mpr (Nat.mul_comm l r ▸ k.isLt)⟩)

private theorem indexBound (u : Fin l) (v : Fin r) : v.val*l+u.val < l*r := by
  have bound := Nat.mul_le_mul_right l (Nat.succ_le_of_lt v.isLt)
  rw [Nat.succ_mul] at bound
  rw [Nat.mul_comm l r]
  omega

private theorem splitIndex_pair (u : Fin l) (v : Fin r) :
    splitIndex (l := l) (r := r) ⟨v.val*l+u.val,indexBound u v⟩ = (u,v) := by
  apply Prod.ext <;> apply Fin.ext
  · exact (Nat.mul_add_mod_self_right ..).trans (Nat.mod_eq_of_lt u.isLt)
  · have pos : 0 < l := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
    change (v.val*l+u.val)/l = v.val
    rw [Nat.mul_comm v.val l,Nat.mul_add_div pos,Nat.div_eq_of_lt u.isLt,Nat.add_zero]

private theorem index_splitIndex (k : Fin (l*r)) :
    (splitIndex k).2.val*l+(splitIndex k).1.val = k.val := by
  change (k.val/l)*l+k.val%l = k.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod k.val l

def packCover (c : Cover l r) : Word l r :=
  RuleCapacity.pack (fun i : Fin (l*r) => let uv := splitIndex i; entry c uv.1 uv.2)

theorem packCover_bit (c : Cover l r) (u : Fin l) (v : Fin r) :
    (packCover c).val.testBit (v.val*l+u.val) = entry c u v := by
  let k : Fin (l*r) := ⟨_,indexBound u v⟩
  exact (RuleCapacity.pack_bit _ k).trans (by simp [k,splitIndex_pair])

theorem slotBit_packCover (c : Cover l r) (x y : Int) :
    slotBit l r (packCover c) x y = slot c x y := by
  unfold slotBit slot
  split
  next h =>
    exact packCover_bit c ⟨x.toNat,h.2.1⟩ ⟨y.toNat,h.2.2.2⟩
  next => rfl

theorem wordPlane_pack (c : Cover l r) (t : Nat) :
    wordPlane l r (packCover c) t = (prepare c t).read := by
  funext p
  change (DiagonalGliderGrid.observationKey (fun _ => 0) (t,p)).elim false _ =
    (DiagonalGliderGrid.observationKey (fun _ => 0) (t,p)).elim false _
  cases hx : DiagonalGliderGrid.observationKey (fun _ => 0) (t,p) with
  | none => rfl
  | some ij => exact slotBit_packCover c ij.1 ij.2

/-- One realization by singleton rectangles, used as a completeness witness.
    Neither the point decoder nor the label decoder calls this construction. -/
def wordCover (l r : Nat) (w : Word l r) : Cover l r :=
  ofArcs (((List.finRange (l*r)).filter (fun k => w.val.testBit k.val)).map splitIndex)

theorem wordCover_entry (w : Word l r) (u : Fin l) (v : Fin r) :
    entry (wordCover l r w) u v = w.val.testBit (v.val*l+u.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [wordCover,← ofArcs_certified _ u v]
  simp only [List.mem_map,List.mem_filter,mem_finRange,true_and]
  constructor
  · rintro ⟨k,bit,h⟩
    have key := index_splitIndex k
    rw [h] at key
    rw [key]; exact bit
  · intro bit
    exact ⟨⟨_,indexBound u v⟩,bit,splitIndex_pair u v⟩

theorem word_ext (a b : Word l r)
    (same : ∀ (u : Fin l) (v : Fin r), a.val.testBit (v.val*l+u.val) = b.val.testBit (v.val*l+u.val)) : a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < l*r
  · let k : Fin (l*r) := ⟨j,hj⟩
    have bits := same (splitIndex k).1 (splitIndex k).2
    rwa [index_splitIndex k] at bits
  · have sz := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hj)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt sz),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt sz)]

theorem pack_wordCover (w : Word l r) : packCover (wordCover l r w) = w := by
  apply word_ext
  intro u v
  rw [packCover_bit,wordCover_entry]

theorem slot_wordCover (w : Word l r) (x y : Int) :
    slot (wordCover l r w) x y = slotBit l r w x y := by
  rw [← slotBit_packCover,pack_wordCover]

theorem wordCover_read (w : Word l r) (t : Nat) :
    (prepare (wordCover l r w) t).read = wordPlane l r w t := by
  rw [← wordPlane_pack,pack_wordCover]

theorem wordPlane_marker (w : Word l r) (t : Nat) (x y : Int) :
    wordPlane l r w t (marker t x y) = slotBit l r w x y := by
  rw [← wordCover_read,marker_slot,slot_wordCover]

theorem wordPlane_inj (a b : Word l r) (t : Nat) :
    wordPlane l r a t = wordPlane l r b t ↔ a = b := by
  constructor
  · intro same
    apply word_ext
    intro u v
    simpa only [wordPlane_marker,slotBit_fin] using congrFun same (marker t u.val v.val)
  · rintro rfl; rfl

def zeroWord (l r : Nat) : Word l r := ⟨0,Nat.two_pow_pos _⟩

theorem zero_dark (l r t : Nat) : wordPlane l r (zeroWord l r) t = (fun _ => false) := by
  funext p
  unfold wordPlane
  cases DiagonalGliderGrid.observationKey (fun _ => 0) (t,p) <;> simp [slotBit,zeroWord]

theorem wordPlane_dark_iff (w : Word l r) (t : Nat) :
    wordPlane l r w t = (fun _ => false) ↔ w.val = 0 := by
  rw [← zero_dark l r t,wordPlane_inj]
  exact ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩

theorem wordPlane_eq_shift (a : Word l r) (b : Word l' r') (s t : Nat) (sync : s%16 = t%16) :
    wordPlane l r a s = wordPlane l' r' b t ↔
      ∀ lane row, slotBit l r a lane row = slotBit l' r' b lane (row+rowShift s t) := by
  rw [← wordCover_read,← wordCover_read,plane_eq_iff_slot_shift _ _ _ _ sync]
  simp only [slot_wordCover]

theorem wordPlane_eq_iff (a : Word l r) (b : Word l' r') (s t : Nat) :
    wordPlane l r a s = wordPlane l' r' b t ↔
      (a.val = 0 ∧ b.val = 0) ∨ (s%16 = t%16 ∧
        ∀ lane row, slotBit l r a lane row = slotBit l' r' b lane (row+rowShift s t)) := by
  have eq := cross_time_equal_iff (wordCover l r a) (wordCover l' r' b) s t
  rw [← plane_dark_iff _ s,← plane_dark_iff _ t,wordCover_read,wordCover_read,wordPlane_dark_iff,wordPlane_dark_iff] at eq
  simpa only [slot_wordCover] using eq

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.Words

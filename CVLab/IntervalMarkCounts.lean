import Std

namespace CVLab

namespace IntervalMarkCounts

/-- The mathematical count of marked slots in a half-open interval. -/
def count (mark : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | width+1 => count mark start width + (mark (start+width)).toNat

theorem count_split (mark : Nat → Bool) (start l r : Nat) :
    count mark start (l+r) = count mark start l + count mark (start+l) r := by
  induction r with
  | zero => simp [count]
  | succ r ih =>
    change count mark start (l+r+1) = count mark start l + count mark (start+l) (r+1)
    rw [count,count,ih]
    simp only [Nat.add_assoc]

theorem count_le_width (mark : Nat → Bool) (start width : Nat) : count mark start width ≤ width := by
  induction width with
  | zero => exact Nat.le_refl _
  | succ w ih =>
    have bit : (mark (start+w)).toNat ≤ 1 := by cases mark (start+w) <;> decide
    simp only [count]
    omega

theorem count_positive (mark : Nat → Bool) (start width : Nat) :
    0 < count mark start width ↔ ∃ i, start ≤ i ∧ i < start+width ∧ mark i = true := by
  induction width with
  | zero => simp only [count,Nat.lt_irrefl,Nat.add_zero,false_iff]; omega
  | succ w ih =>
    simp only [count]
    by_cases hit : mark (start+w) = true
    · constructor
      · intro _
        exact ⟨start+w,by omega,by omega,hit⟩
      · intro _
        simp [hit]
    · have clearBit : mark (start+w) = false := Bool.eq_false_iff.mpr hit
      simp only [clearBit,Bool.toNat_false,Nat.add_zero,ih]
      constructor
      · rintro ⟨i,lo,hi,seen⟩
        exact ⟨i,lo,by omega,seen⟩
      · rintro ⟨i,lo,hi,seen⟩
        have different : i ≠ start+w := fun same => hit (same ▸ seen)
        exact ⟨i,lo,by omega,seen⟩

/-- If any two marked slots in the span are equal, its count is at most one. -/
theorem count_le_one (mark : Nat → Bool) (start width : Nat)
    (unique : ∀ i j, start ≤ i → i < j → j < start+width → mark i = true → mark j = true → False) :
    count mark start width ≤ 1 := by
  induction width with
  | zero => simp [count]
  | succ w ih =>
    cases last : mark (start+w) with
    | false =>
      simpa only [count,last,Bool.toNat_false,Nat.add_zero] using
        ih (fun i j lo before hi a b => unique i j lo before (by omega) a b)
    | true =>
      have none : count mark start w = 0 := by
        cases on : count mark start w with
        | zero => rfl
        | succ n =>
          have positive : 0 < count mark start w := by omega
          obtain ⟨i,lo,hi,seen⟩ := (count_positive mark start w).mp positive
          exact (unique i (start+w) lo hi (by omega) seen last).elim
      simp only [count,last,Bool.toNat_true,none,Nat.zero_add,Nat.le_refl]

theorem count_congr {a b : Nat → Bool} {s w : Nat}
    (same : ∀ i, s ≤ i → i < s+w → a i = b i) : count a s w = count b s w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [count,ih (fun i lo hi => same i lo (by omega)),same (s+w) (by omega) (by omega)]

theorem count_add_point (mark : Nat → Bool) (s w point : Nat) :
    count (fun i => mark i || i == point) s w =
      count mark s w + if s ≤ point ∧ point < s+w ∧ mark point = false then 1 else 0 := by
  by_cases inside : s ≤ point ∧ point < s+w
  · let a := point-s
    let b := s+w-(point+1)
    have left : s+a = point := by dsimp [a]; omega
    have right : s+(a+1) = point+1 := by omega
    have len : w = (a+1)+b := by dsimp [a,b]; omega
    have outside (i : Nat) (different : i ≠ point) : (mark i || i == point) = mark i := by
      simp [different]
    have before : count (fun i => mark i || i == point) s a = count mark s a :=
      count_congr (fun i _ hi => outside i (by omega))
    have after : count (fun i => mark i || i == point) (point+1) b = count mark (point+1) b :=
      count_congr (fun i lo _ => outside i (by omega))
    simp only [and_assoc,inside, true_and]
    have inside' : s ≤ point ∧ point < s+((a+1)+b) := by rw [← len]; exact inside
    rw [len, count_split _ s (a+1) b, count_split _ s (a+1) b, right,after,
      count_split _ s a 1, count_split _ s a 1,left,before]
    simp only [inside',true_and,count,Nat.add_zero,Nat.zero_add,beq_self_eq_true,Bool.or_true,Bool.toNat_true]
    cases active : mark point <;> simp only [active,Bool.toNat_false,Bool.toNat_true,Bool.true_eq_false,if_false,if_true] <;> omega
  · have unchanged : count (fun i => mark i || i == point) s w = count mark s w :=
      count_congr (fun i lo hi => by
        have different : i ≠ point := fun eq => inside ⟨eq ▸ lo,eq ▸ hi⟩
        simp [different])
    rw [unchanged]
    have absent : ¬ (s ≤ point ∧ point < s+w ∧ mark point = false) :=
      fun h => inside ⟨h.1,h.2.1⟩
    simp [absent]

/-- Right-to-left directory of the first marked slot at or after each index.
A value of `slots` means the suffix has no mark. -/
structure Next (mark : Nat → Bool) (slots : Nat) where
  positions : Vector Nat slots
  exactAt : ∀ (s : Fin slots) e, e ≤ slots →
    (positions.get s.rev < e ↔ ∃ i, s.val ≤ i ∧ i < e ∧ mark i = true)

private structure NextScan (mark : Nat → Bool) (slots done : Nat) where
  nearest : Nat
  positions : Vector Nat done
  latest : ∀ e ≤ slots, nearest < e ↔ ∃ i, slots-done ≤ i ∧ i < e ∧ mark i = true
  exactAt : ∀ (j : Fin done) e, e ≤ slots →
    (positions.get j < e ↔ ∃ i, slots-(j.val+1) ≤ i ∧ i < e ∧ mark i = true)

private def nextSweep {mark : Nat → Bool} (state : NextScan mark slots done) :
    (remaining : Nat) → done+remaining = slots → NextScan mark slots slots
  | 0, fits => (by omega : done = slots) ▸ state
  | remaining+1, fits =>
    let start := slots-(done+1)
    let nearest := if mark start then start else state.nearest
    have latest (e : Nat) (valid : e ≤ slots) :
        nearest < e ↔ ∃ i, start ≤ i ∧ i < e ∧ mark i = true := by
      by_cases on : mark start = true
      · simp only [nearest,on,if_true]
        exact ⟨fun before => ⟨start,Nat.le_refl _,before,on⟩,fun ⟨_,lo,hi,_⟩ => by omega⟩
      · have idle : nearest = state.nearest := if_neg on
        rw [idle,state.latest e valid]
        constructor
        · rintro ⟨i,lo,hi,seen⟩
          exact ⟨i,by dsimp [start]; omega,hi,seen⟩
        · rintro ⟨i,lo,hi,seen⟩
          have later : i ≠ start := fun same => on (same ▸ seen)
          exact ⟨i,by dsimp [start] at lo later; omega,hi,seen⟩
    let next : NextScan mark slots (done+1) :=
      ⟨nearest,state.positions.push nearest,latest,fun j e valid => by
        change (state.positions.push nearest)[j.val] < e ↔ _
        by_cases older : j.val < done
        · rw [Vector.getElem_push_lt older]
          exact state.exactAt ⟨j.val,older⟩ e valid
        · have same : j.val = done := by have := j.isLt; omega
          simpa only [same,Vector.getElem_push_eq] using latest e valid⟩
    nextSweep next remaining (by omega)
termination_by remaining => remaining

def Next.build (mark : Nat → Bool) (slots : Nat) : Next mark slots :=
  let initial : NextScan mark slots 0 :=
    ⟨slots,#v[],fun e valid => ⟨fun bad => by omega,fun ⟨i,lo,hi,_⟩ => by omega⟩,fun i => i.elim0⟩
  let final := nextSweep initial slots (by omega)
  ⟨final.positions,fun s e valid => by
    have index : slots-(s.rev.val+1) = s.val := by have := s.isLt; simp [Fin.rev]; omega
    simpa only [index] using final.exactAt s.rev e valid⟩

def Next.first (index : Next mark slots) (s : Fin slots) : Nat := index.positions.get s.rev

theorem Next.minimal (index : Next mark slots) (s : Fin slots) {i : Nat}
    (lo : s.val ≤ i) (hi : i < slots) (seen : mark i = true) :
    index.first s ≤ i :=
  Nat.le_of_lt_succ ((index.exactAt s (i+1) (by omega)).mpr ⟨i,lo,by omega,seen⟩)

theorem Next.first_marked (index : Next mark slots) (s : Fin slots) (valid : index.first s < slots) :
    s.val ≤ index.first s ∧ mark (index.first s) = true := by
  have earlier : index.positions.get s.rev < index.first s+1 := Nat.lt_succ_self _
  obtain ⟨i,lo,hi,seen⟩ := (index.exactAt s (index.first s+1) (by omega)).mp earlier
  have least := index.minimal s lo (by omega) seen
  have same : i = index.first s := by omega
  exact ⟨same ▸ lo,same ▸ seen⟩

structure Prefix (mark : Nat → Bool) (slots : Nat) where
  entries : Vector Nat (slots+1)
  exactAt : ∀ i : Fin (slots+1), entries.get i = count mark 0 i.val

private def Prefix.push (prior : Prefix mark slots) : Prefix mark (slots+1) :=
  let last := prior.entries.get ⟨slots,by omega⟩
  let next := last + (mark slots).toNat
  ⟨prior.entries.push next,fun i => by
    change (prior.entries.push next)[i.val] = _
    by_cases older : i.val < slots+1
    · rw [Vector.getElem_push_lt older]
      exact prior.exactAt ⟨i.val,older⟩
    · have index : i.val = slots+1 := by have := i.isLt; omega
      simp only [index,Vector.getElem_push_eq,next,last,prior.exactAt,count,Nat.zero_add]⟩

private def fill (prior : Prefix mark filled) : (remaining : Nat) → Prefix mark (filled+remaining)
  | 0 => prior
  | remaining+1 => (by omega : (filled+1)+remaining = filled+(remaining+1)) ▸ fill prior.push remaining
termination_by remaining => remaining

/-- A single prefix scan supports any interval query by two array reads. -/
def build (mark : Nat → Bool) (slots : Nat) : Prefix mark slots :=
  let empty : Prefix mark 0 := ⟨#v[0],fun i => by
    have zero : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    rfl⟩
  (Nat.zero_add slots) ▸ fill empty slots

def Prefix.query (index : Prefix mark slots) (start width : Nat) : Nat :=
  if fits : start+width ≤ slots then
    index.entries.get ⟨start+width,by omega⟩ - index.entries.get ⟨start,by omega⟩
  else 0

theorem Prefix.query_eq (index : Prefix mark slots) {start width : Nat} (fits : start+width ≤ slots) :
    index.query start width = count mark start width := by
  simp only [query,fits,dif_pos,index.exactAt,count_split,Nat.zero_add,Nat.add_sub_cancel_left]

end IntervalMarkCounts
end CVLab

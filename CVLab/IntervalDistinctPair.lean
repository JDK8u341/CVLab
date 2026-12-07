import Std

namespace CVLab

/-- The earliest exclusive right boundary of a span containing two distinct
slots, one from each of two predicates. The sentinel for a missing pair is
one beyond the final available boundary. -/
structure IntervalDistinctPair (left right : Nat → Bool) (slots : Nat) where
  ends : Vector Nat slots
  exactEnd : ∀ (start : Fin slots) (stop : Nat), stop ≤ slots →
    (ends.get start.rev ≤ stop ↔
      ∃ a b, start.val ≤ a ∧ a < stop ∧ start.val ≤ b ∧ b < stop ∧
        a ≠ b ∧ left a = true ∧ right b = true)

namespace IntervalDistinctPair

private structure Suffix (left right : Nat → Bool) (slots start : Nat) where
  leftSlot : Nat
  rightSlot : Nat
  stop : Nat
  exactLeft : ∀ e ≤ slots, leftSlot < e ↔ ∃ a, start ≤ a ∧ a < e ∧ left a = true
  exactRight : ∀ e ≤ slots, rightSlot < e ↔ ∃ a, start ≤ a ∧ a < e ∧ right a = true
  exactStop : ∀ e ≤ slots, stop ≤ e ↔
    ∃ a b, start ≤ a ∧ a < e ∧ start ≤ b ∧ b < e ∧ a ≠ b ∧ left a = true ∧ right b = true

private def Suffix.empty : Suffix left right slots slots :=
  ⟨slots,slots,slots+1,
    fun e bounds => ⟨fun h => by omega,fun ⟨_,lo,hi,_⟩ => by omega⟩,
    fun e bounds => ⟨fun h => by omega,fun ⟨_,lo,hi,_⟩ => by omega⟩,
    fun e bounds => ⟨fun h => by omega,fun ⟨_,_,lo,hi,_⟩ => by omega⟩⟩

private theorem firstSlot {p : Nat → Bool} {first start slots : Nat}
    (older : ∀ e ≤ slots, first < e ↔ ∃ a, start+1 ≤ a ∧ a < e ∧ p a = true)
    (e : Nat) (fits : e ≤ slots) :
    (if p start then start else first) < e ↔ ∃ a, start ≤ a ∧ a < e ∧ p a = true := by
  split
  · next hit =>
    exact ⟨fun h => ⟨start,Nat.le_refl _,h,hit⟩,fun ⟨_,lo,hi,_⟩ => by omega⟩
  · next miss =>
    rw [older e fits]
    exact ⟨fun ⟨a,lo,hi,seen⟩ => ⟨a,by omega,hi,seen⟩,fun ⟨a,lo,hi,seen⟩ =>
      ⟨a,by have ne : a ≠ start := fun eq => miss (eq ▸ seen); omega,hi,seen⟩⟩

private theorem endpoint {p : Nat → Bool} {s first e slots : Nat} (fits : e ≤ slots) :
    (if p s then first+1 else slots+1) ≤ e ↔ p s = true ∧ first < e := by
  cases h : p s <;> simp only [h,Bool.false_eq_true,Bool.false_and,ite_false,ite_true,true_and,false_and]
  · exact ⟨fun impossible => by omega,False.elim⟩
  · omega

private theorem min_le_or (a b e : Nat) : min a b ≤ e ↔ a ≤ e ∨ b ≤ e := by omega

private def Suffix.prepend (s : Nat) (older : Suffix left right slots (s+1)) :
    Suffix left right slots s :=
  let stopA := if left s then older.rightSlot+1 else slots+1
  let stopB := if right s then older.leftSlot+1 else slots+1
  ⟨if left s then s else older.leftSlot,if right s then s else older.rightSlot,
    min older.stop (min stopA stopB),firstSlot older.exactLeft,firstSlot older.exactRight,
    fun e fits => by
      simp only [min_le_or,stopA,stopB,endpoint fits,older.exactStop e fits,
        older.exactLeft e fits,older.exactRight e fits]
      constructor
      · rintro (⟨a,b,la,ha,lb,hb,ne,pa,pb⟩ | ⟨pa,b,lb,hb,pb⟩ | ⟨pb,a,la,ha,pa⟩)
        · exact ⟨a,b,by omega,ha,by omega,hb,ne,pa,pb⟩
        · exact ⟨s,b,by omega,by omega,by omega,hb,by omega,pa,pb⟩
        · exact ⟨a,s,by omega,ha,by omega,by omega,by omega,pa,pb⟩
      · rintro ⟨a,b,la,ha,lb,hb,ne,pa,pb⟩
        by_cases aStart : a = s
        · subst a
          exact .inr (.inl ⟨pa,b,by omega,hb,pb⟩)
        · by_cases bStart : b = s
          · subst b
            exact .inr (.inr ⟨pb,a,by omega,ha,pa⟩)
          · exact .inl ⟨a,b,by omega,ha,by omega,hb,ne,pa,pb⟩⟩

private structure Sweep (left right : Nat → Bool) (slots scanned : Nat) where
  suffix : Suffix left right slots (slots-scanned)
  ends : Vector Nat scanned
  exact : ∀ i : Fin scanned, ∀ e ≤ slots,
    (ends.get i ≤ e ↔
      ∃ a b, slots-(i.val+1) ≤ a ∧ a < e ∧ slots-(i.val+1) ≤ b ∧ b < e ∧
        a ≠ b ∧ left a = true ∧ right b = true)

private def sweep (left right : Nat → Bool) (slots : Nat) {scanned : Nat}
    (older : Sweep left right slots scanned) :
    (remaining : Nat) → scanned+remaining = slots → Sweep left right slots slots
  | 0, done => (by omega : scanned = slots) ▸ older
  | remaining+1, fits =>
    let start := slots-(scanned+1)
    let suffix := older.suffix
    let entry := Suffix.prepend start ((show slots-scanned = start+1 by omega) ▸ suffix)
    let next : Sweep left right slots (scanned+1) :=
      ⟨entry,older.ends.push entry.stop,fun i e valid => by
        change (older.ends.push entry.stop)[i.val] ≤ e ↔ _
        by_cases before : i.val < scanned
        · rw [Vector.getElem_push_lt before]
          exact older.exact ⟨i.val,before⟩ e valid
        · have same : i.val = scanned := by have bound := i.isLt; omega
          simp only [same,Vector.getElem_push_eq]
          exact entry.exactStop e valid⟩
    sweep left right slots next remaining (by omega)
termination_by remaining => remaining

/-- Scan slots right to left. At each position use the first occurrence of
each endpoint in the strict suffix, then retain the smaller right boundary. -/
def build (left right : Nat → Bool) (slots : Nat) : IntervalDistinctPair left right slots :=
  let index := sweep left right slots ⟨Suffix.empty,#v[],fun i => i.elim0⟩ slots (by omega)
  ⟨index.ends,fun s e fits => by
    have hs : slots-(s.rev.val+1) = s.val := by have bound := s.isLt; simp [Fin.rev]; omega
    simpa only [hs] using index.exact s.rev e fits⟩

end IntervalDistinctPair
end CVLab

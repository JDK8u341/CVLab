import CVLab.FrontSixthSpanBook

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Book

variable (book : Book placed M N)

/-- Check the span before computing the rank. A narrow field may still
    hold this particular rank. No reduction modulo the field size occurs. -/
@[nospecialize] def pack (w : Nat) (a : Word) : Option (BitVec w) :=
  if a.width ≤ M then
    let i := book.rank a
    if fits : i < 2^w then some (BitVec.ofFin ⟨i,fits⟩) else none
  else none

/-- All used ranks have a canonical representative. -/
@[nospecialize] def parse (bits : BitVec w) : Option Word :=
  if ok : bits.toNat < N then some (book.get ⟨bits.toNat,ok⟩) else none

theorem pack_some_iff (a : Word) (bits : BitVec w) :
    book.pack w a = some bits ↔ a.width ≤ M ∧ book.rank a = bits.toNat := by
  simp only [pack]
  split
  · rename_i small
    split
    · simp only [Option.some.injEq,small,true_and]
      exact ⟨fun eq => congrArg BitVec.toNat eq,fun eq => BitVec.eq_of_toNat_eq eq⟩
    · rename_i large
      have diff : book.rank a ≠ bits.toNat := fun e => large (e.symm ▸ bits.isLt)
      simp [diff]
  · rename_i large
    simp [large]

theorem pack_none_iff (w : Nat) (a : Word) :
    book.pack w a = none ↔ M < a.width ∨ 2^w ≤ book.rank a := by
  simp only [pack]
  split
  · split <;> simp <;> omega
  · simp; omega

theorem parse_none_iff (bits : BitVec w) :
    book.parse bits = none ↔ N ≤ bits.toNat := by
  unfold parse
  split <;> simp <;> omega

theorem parse_some_iff (bits : BitVec w) :
    (book.parse bits).isSome ↔ bits.toNat < N := by
  rw [Option.isSome_iff_ne_none,ne_eq,book.parse_none_iff,Nat.not_le]

theorem parse_valid (bits : BitVec w) (ok : bits.toNat < N) :
    book.parse bits = some (book.get ⟨bits.toNat,ok⟩) := by
  rw [parse,dif_pos ok]

/-- No accepted bit string is lost, including when the field cannot
    accommodate the entire book. -/
theorem pack_parse {bits : BitVec w} {a : Word} (ok : book.parse bits = some a) :
    a.width ≤ M ∧ book.pack w a = some bits := by
  unfold parse at ok
  split at ok
  · obtain rfl := Option.some.inj ok
    exact ⟨book.width _, (book.pack_some_iff _ _).mpr ⟨book.width _,book.rank_get _⟩⟩
  · contradiction

/-- Even a narrow field preserves the action whenever the writer succeeds. -/
theorem restore_packed {a : Word} {bits : BitVec w} (ok : book.pack w a = some bits) :
    ∃ b, book.parse bits = some b ∧
      (placed = true → b.width = a.width) ∧ Relative.Equiv b a := by
  obtain ⟨small,rank⟩ := (book.pack_some_iff a bits).mp ok
  have valid := book.bound a small
  rw [rank] at valid
  refine ⟨_,book.parse_valid bits valid,?_⟩
  apply (book.exact _ _ (book.width _) small).mp
  exact (book.rank_get _).trans rank.symm

theorem parse_pack (a : Word) (small : a.width ≤ M) (fits : N ≤ 2^w) :
    (book.pack w a).bind book.parse = some (book.get ⟨book.rank a,book.bound a small⟩) := by
  let bits : BitVec w := BitVec.ofFin ⟨book.rank a,Nat.lt_of_lt_of_le (book.bound a small) fits⟩
  rw [(book.pack_some_iff _ bits).mpr ⟨small,rfl⟩,Option.some_bind]
  exact book.parse_valid bits (book.bound a small)

theorem restore_pack (a : Word) (small : a.width ≤ M) (fits : N ≤ 2^w) :
    ∃ b, (book.pack w a).bind book.parse = some b ∧
      (placed = true → b.width = a.width) ∧ Relative.Equiv b a :=
  ⟨_,book.parse_pack a small fits,book.restore a small⟩

/-- A single successful round trip answers every query on the original
    input. The absolute cut distance is promised only by placed books. -/
theorem read_pack (input : Input) (small : FrontStream.span input ≤ M) (fits : N ≤ 2^w) :
    ∃ b, (book.pack w (encode input)).bind book.parse = some b ∧
      (placed = true → b.width = FrontStream.span input) ∧
      ∀ {rule t} (q : BlockProgram rule t) (late : 60 ≤ t) (past future : Int → Bool) (j : Nat),
        b.decode q late past future j = read rule t input past future j := by
  have ok : (encode input).width ≤ M := small
  refine ⟨book.get (book.save input),?_,book.span_save input small,book.read_save input small⟩
  rw [book.parse_pack _ ok fits,save]
  simp only [dif_pos ok]

/-- The checked writer covers the full domain precisely at the alphabet
    threshold from `Book.bits`. -/
theorem pack_all_iff (w : Nat) :
    (∀ a : Word, a.width ≤ M → (book.pack w a).isSome) ↔ N ≤ 2^w := by
  constructor
  · intro all
    apply Nat.le_of_not_lt
    intro h
    let i : Fin N := ⟨2^w,h⟩
    have ok := all (book.get i) (book.width i)
    rw [(book.pack_none_iff w _).mpr (Or.inr (Nat.le_of_eq (book.rank_get i).symm))] at ok
    contradiction
  · intro fits a small
    rw [Option.isSome_iff_ne_none,ne_eq,book.pack_none_iff]
    have := Nat.lt_of_lt_of_le (book.bound a small) fits
    omega

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Book

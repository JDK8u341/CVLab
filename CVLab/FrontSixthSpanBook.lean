import CVLab.FrontSixthRelativeAction

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

open FrontFifth.History (phaseOf)

/-- A single message for a word of any width up to M. The same message
    must serve both rules at every supported age. Placement additionally
    requires exact recovery of the distance from the start to the cut. -/
def Service (placed : Bool) (M : Nat) (α : Type) : Prop :=
  ∃ save : Input → α, ∃ distance : α → Nat,
    (placed = true → ∀ input, FrontStream.span input ≤ M →
      distance (save input) = FrontStream.span input) ∧
    ∀ rule t, 60 ≤ t → ∃ decode : α → (Int → Bool) → (Int → Bool) → Nat → Response,
      ∀ input, FrontStream.span input ≤ M → ∀ past future j,
        decode (save input) past future j = read rule t input past future j

/-- A finite partition of the observable actions. The parameter N counts
    the *used* messages. No table of those N entries is required. -/
structure Book (placed : Bool) (M N : Nat) where
  rank : Word → Nat
  get : Fin N → Word
  bound : ∀ a, a.width ≤ M → rank a < N
  width : ∀ i, (get i).width ≤ M
  rank_get : ∀ i, rank (get i) = i.val
  congr : ∀ a b, a.width ≤ M → b.width ≤ M → (placed = true → a.width = b.width) →
    Relative.Equiv a b → rank a = rank b
  restore : ∀ a, ∀ h : a.width ≤ M, let b := get ⟨rank a,bound a h⟩
    (placed = true → b.width = a.width) ∧ Relative.Equiv b a

namespace Book

variable (book : Book placed M N)

include book in
theorem positive : 0 < N := by
  have small : (encode []).width ≤ M := Nat.zero_le _
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (book.bound _ small)

theorem exact (a b : Word) (sa : a.width ≤ M) (sb : b.width ≤ M) :
    book.rank a = book.rank b ↔ (placed = true → a.width = b.width) ∧ Relative.Equiv a b := by
  refine ⟨fun eq => ?_,fun e => book.congr a b sa sb e.1 e.2⟩
  have x := book.restore a sa
  have y := book.restore b sb
  have same : book.get ⟨book.rank a,book.bound a sa⟩ = book.get ⟨book.rank b,book.bound b sb⟩ :=
    congrArg book.get (Fin.ext eq)
  dsimp only at x y
  rw [same] at x
  exact ⟨fun t => (x.1 t).symm.trans (y.1 t),Relative.Equiv.trans (Relative.Equiv.symm x.2) y.2⟩

/-- Out-of-domain inputs are sent to the first entry. The specification
    only requires service for inputs of width at most M. -/
def save (input : Input) : Fin N :=
  let a := encode input
  if h : a.width ≤ M then ⟨book.rank a,book.bound a h⟩ else ⟨0,book.positive⟩

theorem read_save (a : Input) (small : FrontStream.span a ≤ M) (q : BlockProgram rule t)
    (late : 60 ≤ t) (past future : Int → Bool) (j : Nat) :
    (book.get (book.save a)).decode q late past future j = read rule t a past future j := by
  have ok : (encode a).width ≤ M := small
  have same := Relative.Equiv.apply (book.restore (encode a) ok).2 q late
  simp only [save,dif_pos ok]
  rw [← decode_encode q late,Word.decode,Word.decode,same]

theorem span_save (a : Input) (small : FrontStream.span a ≤ M) (yes : placed = true) :
    (book.get (book.save a)).width = FrontStream.span a := by
  have ok : (encode a).width ≤ M := small
  simp only [save,dif_pos ok]
  exact (book.restore (encode a) ok).1 yes

include book in
theorem sufficient (fits : N ≤ k) : Service placed M (Fin k) := by
  let embed := fun i : Fin N => (⟨i.val,Nat.lt_of_lt_of_le i.isLt fits⟩ : Fin k)
  let un := fun z : Fin k => (⟨min z.val (N-1),by have := book.positive; omega⟩ : Fin N)
  have back (x : Fin N) : un (embed x) = x :=
    Fin.ext (Nat.min_eq_left (Nat.le_sub_one_of_lt x.isLt))
  refine ⟨fun a => embed (book.save a),fun z => (book.get (un z)).width,?_,?_⟩
  · intro yes a small
    simp only [back]
    exact book.span_save a small yes
  · intro rule t late
    let q := BlockProgram.prepare (t := t) (Compiled.prepare rule (phaseOf t))
    refine ⟨fun z => (book.get (un z)).decode q late,?_⟩
    intro a small past future j
    simp only [back]
    exact book.read_save a small q late past future j

include book in
theorem necessary (service : Service placed M (Fin k)) : N ≤ k := by
  obtain ⟨send,distance,position,serve⟩ := service
  have fit (i : Fin N) : FrontStream.span (book.get i).replay ≤ M := by
    rw [Word.span]
    exact book.width i
  let tag := fun i => send (book.get i).replay
  have unique (i j : Fin N) (hit : tag i = tag j) : i = j := by
    apply Fin.ext
    rw [← book.rank_get i,← book.rank_get j]
    apply book.congr _ _ (book.width _) (book.width _)
    · intro yes
      rw [← (book.get i).span,← (book.get j).span,← position yes _ (fit i),← position yes _ (fit j)]
      exact congrArg distance hit
    · apply (Relative.physical _ _).mpr
      intro rule t late past future offset
      obtain ⟨decode,ok⟩ := serve rule t late
      rw [← ok _ (fit i),← ok _ (fit j)]
      exact congrArg (fun z => decode z past future offset) hit
  have distinct : ((List.finRange N).map tag).Nodup :=
    List.pairwise_map.mpr ((finRange_distinct _).imp (fun away hit => away (unique _ _ hit)))
  simpa only [List.length_map,List.length_finRange] using
    nodup_length_of_subset _ (List.finRange k) distinct (fun i _ => mem_finRange i)

include book in
theorem alphabet (k : Nat) : Service placed M (Fin k) ↔ N ≤ k :=
  ⟨book.necessary,book.sufficient⟩

include book in
theorem bits (w : Nat) : Service placed M (BitVec w) ↔ N ≤ 2^w := by
  rw [← book.alphabet]
  constructor
  · rintro ⟨save,dist,whereAt,serve⟩
    refine ⟨fun a => (save a).toFin,fun i => dist (BitVec.ofFin i),whereAt,?_⟩
    intro rule t late
    obtain ⟨decode,ok⟩ := serve rule t late
    exact ⟨fun i => decode (BitVec.ofFin i),ok⟩
  · rintro ⟨save,dist,whereAt,serve⟩
    refine ⟨fun a => BitVec.ofFin (save a),fun i => dist i.toFin,whereAt,?_⟩
    intro rule t late
    obtain ⟨decode,ok⟩ := serve rule t late
    exact ⟨fun i => decode i.toFin,ok⟩

end Book
end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

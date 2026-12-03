import CVLab.HickersonPanelDiscriminator

namespace CVLab.Hickerson

/-- Read agreement in the rows belonging to the rest of the word. -/
private def AgreeFrom (origin : Point) (xs ys : List Label) :=
  ∀ p : Point, origin.2 ≤ p.2 → alphabet.render origin xs p = alphabet.render origin ys p

private theorem peel {origin : Point} {a : Label} {xs ys : List Label}
    (same : AgreeFrom origin (a::xs) (a::ys)) :
    AgreeFrom (add origin (alphabet.stride a)) xs ys := by
  intro p below
  have low : origin.2 ≤ p.2 := by
    have positive := alphabet.positive a
    change origin.2+(alphabet.stride a).2 ≤ p.2 at below
    omega
  have left := alphabet.render_after_prefix origin [a] xs p below
  have right := alphabet.render_after_prefix origin [a] ys p below
  exact left.symm.trans ((same p low).trans right)

private theorem compareHeads {origin : Point} {a b : Label} {xs ys : List Label}
    (same : AgreeFrom origin (a::xs) (b::ys)) (p : Point) (low : 0 ≤ p.2)
    (ha : p.2 < (alphabet.stride a).2) (hb : p.2 < (alphabet.stride b).2) :
    alphabet.draw a p = alphabet.draw b p := by
  have atP := same (add origin p) (by dsimp [add]; omega)
  rwa [alphabet.render_inside_head origin a xs p ha,alphabet.render_inside_head origin b ys p hb] at atP

/-- Once the previous label is fixed, only its legal successors need to be
    distinguished. All recursive calls use the shared new anchor. -/
private theorem tail_unique
    (prev : Label) (xs ys : List Label) (hx : TailLegal prev xs) (hy : TailLegal prev ys)
    (origin : Point) (same : AgreeFrom origin xs ys) : xs = ys := by
  induction xs generalizing prev ys origin with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys => exact (PanelDiscriminator.finish_no_edge prev b hx hy.1).elim
  | cons a xs ih =>
    cases ys with
    | nil => exact (PanelDiscriminator.finish_no_edge prev a hy hx.1).elim
    | cons b ys =>
      have equal : a = b := by
        apply Decidable.byContradiction
        intro diff
        obtain ⟨p,lo,ha,hb,sep⟩ := PanelDiscriminator.follower_witness prev a b hx.1 hy.1 diff
        exact sep (compareHeads same p lo ha hb)
      subst b
      exact congrArg (a::·) (ih a ys hx.2 hy.2 _ (peel same))

/-- Rendering at a common anchor is faithful on all completed legal words.
    The start witness may use the first seam. Later witnesses only use the
    common vertical extent of competing successors. -/
theorem render_injective (a b : Label) (xs ys : List Label) (ha : Legal a xs) (hb : Legal b ys)
    (origin : Point) (equal : alphabet.render origin (a::xs) = alphabet.render origin (b::ys)) :
    a::xs = b::ys := by
  have heads : a = b := by
    apply Decidable.byContradiction
    intro diff
    obtain ⟨p,sep⟩ := PanelDiscriminator.start_witness a b xs ys ha hb diff origin
    exact sep (congrFun equal (add origin p))
  subst b
  have same : AgreeFrom origin (a::xs) (a::ys) := fun p _ => congrFun equal p
  exact congrArg (a::·) (tail_unique a xs ys ha.2 hb.2 _ (peel same))

theorem render_eq_iff_word_eq (a b : Label) (xs ys : List Label) (ha : Legal a xs) (hb : Legal b ys)
    (origin : Point) : alphabet.render origin (a::xs) = alphabet.render origin (b::ys) ↔ a::xs = b::ys :=
  ⟨render_injective a b xs ys ha hb origin,congrArg (alphabet.render origin)⟩

/-- A finite decision for exact equality of these infinite planes. -/
theorem word_compare_exact (a b : Label) (xs ys : List Label) (ha : Legal a xs) (hb : Legal b ys)
    (origin : Point) : (a::xs == b::ys) = true ↔ alphabet.render origin (a::xs) = alphabet.render origin (b::ys) := by
  rw [beq_iff_eq,render_eq_iff_word_eq a b xs ys ha hb origin]

end CVLab.Hickerson

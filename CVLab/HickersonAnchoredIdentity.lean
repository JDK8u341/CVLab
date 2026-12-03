import CVLab.HickersonTopMarker
import CVLab.HickersonWordFaithful

namespace CVLab.Hickerson

namespace TopMarker

/-- Relative to the first live cell, these four addresses distinguish all
    pairs of distinct starts inside their common first-panel height, except
    A2/B2. That pair has identical marker offsets and an existing seam test. -/
def startSites : List Point := [(-2,2),(-1,4),(0,4),(1,2)]

private def distinguishes (a b : Label) (q : Point) : Bool :=
  let x := add (offset a) q
  let y := add (offset b) q
  decide (0 ≤ x.2 ∧ x.2 < (alphabet.stride a).2 ∧
    0 ≤ y.2 ∧ y.2 < (alphabet.stride b).2) && (alphabet.draw a x != alphabet.draw b y)

private def startLabels := (List.finRange 63).filter starts

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem checkStarts : startLabels.all (fun a => startLabels.all fun b =>
    decide (a = b ∨ PanelDiscriminator.exceptional a b) || startSites.any (distinguishes a b)) = true := by
  decide +kernel

theorem relative_start_witness (a b : Label) (ha : starts a = true) (hb : starts b = true)
    (distinct : a ≠ b) (ordinary : ¬ PanelDiscriminator.exceptional a b) :
    ∃ q ∈ startSites,
      (add (offset a) q).2 < (alphabet.stride a).2 ∧ (add (offset b) q).2 < (alphabet.stride b).2 ∧
      alphabet.draw a (add (offset a) q) ≠ alphabet.draw b (add (offset b) q) := by
  have tested := List.all_eq_true.mp (List.all_eq_true.mp checkStarts a
    (List.mem_filter.mpr ⟨mem_finRange a,ha⟩)) b (List.mem_filter.mpr ⟨mem_finRange b,hb⟩)
  have yes : startSites.any (distinguishes a b) = true := by simpa [distinct,ordinary] using tested
  obtain ⟨q,mem,hit⟩ := List.any_eq_true.mp yes
  simp only [distinguishes,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hit
  exact ⟨q,mem,hit.1.2.1,hit.1.2.2.2,hit.2⟩

end TopMarker

/-- The absolute rendered plane uniquely determines both the original stack
    origin and the completed legal word. -/
theorem render_eq_iff_origin_word (a b : Label) (xs ys : List Label) (ha : Legal a xs) (hb : Legal b ys)
    (o p : Point) :
    alphabet.render o (a::xs) = alphabet.render p (b::ys) ↔ o = p ∧ a::xs = b::ys := by
  constructor
  · intro same
    have base := TopMarker.same_marker a b xs ys ha.1 hb.1 o p same
    have offsets : TopMarker.offset a = TopMarker.offset b := by
      by_cases labels : a = b
      · rw [labels]
      by_cases exceptional : PanelDiscriminator.exceptional a b
      · rcases exceptional with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
      obtain ⟨q,_,insideA,insideB,apart⟩ := TopMarker.relative_start_witness a b ha.1 hb.1 labels exceptional
      have addr : add o (add (TopMarker.offset a) q) = add p (add (TopMarker.offset b) q) := by
        simpa [add,Int.add_assoc] using congrArg (fun x => add x q) base
      have agree := congrFun same (add o (add (TopMarker.offset a) q))
      rw [alphabet.render_inside_head o a xs _ insideA,addr,alphabet.render_inside_head p b ys _ insideB] at agree
      exact (apart agree).elim
    rw [offsets] at base
    have origin : o = p := by
      apply Prod.ext
      · simpa [add] using congrArg Prod.fst base
      · simpa [add] using congrArg Prod.snd base
    subst p
    exact ⟨rfl,render_injective a b xs ys ha hb o same⟩
  · rintro ⟨rfl,word⟩
    exact congrArg (alphabet.render o) word

end CVLab.Hickerson

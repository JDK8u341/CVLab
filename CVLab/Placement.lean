import CVLab.Locality

namespace CVLab

universe u

def adjacent {Label : Type u} (edge : Label → Label → Prop) : List Label → Prop
  | [] | [_] => True
  | a :: b :: tail => edge a b ∧ adjacent edge (b :: tail)

def place {Label : Type u} (stride : Label → Point) : Point → List Label → List (Label × Point)
  | _, [] => []
  | anchor, label :: tail => (label, anchor) :: place stride (add anchor (stride label)) tail

private theorem anchor_add_assoc (a b c : Point) : add (add a b) c = add a (add b c) := by
  apply Prod.ext <;> simp [add, Int.add_assoc]

/-- A checked displacement at each seam determines all anchors in the next phase. -/
theorem place_advance {Label : Type u} (edge : Label → Label → Prop)
    (advance : Label → Label) (stride delta : Label → Point)
    (seam : ∀ a b, edge a b → add (delta a) (stride (advance a)) = add (stride a) (delta b))
    (head : Label) (tail : List Label) (legal : adjacent edge (head :: tail)) (anchor : Point) :
    place stride (add anchor (delta head)) ((head :: tail).map advance) =
      (place stride anchor (head :: tail)).map (fun (s, p) => (advance s, add p (delta s))) := by
  induction tail generalizing head anchor with
  | nil => rfl
  | cons b tail ih =>
    have connected : edge head b := legal.1
    have nextAnchor : add (add anchor (delta head)) (stride (advance head)) =
        add (add anchor (stride head)) (delta b) := by
      rw [anchor_add_assoc, seam head b connected, ← anchor_add_assoc]
    let first := (advance head, add anchor (delta head))
    change first :: place stride (add (add anchor (delta head)) (stride (advance head)))
        ((b :: tail).map advance) =
      first :: (place stride (add anchor (stride head)) (b :: tail)).map
        (fun (s, p) => (advance s, add p (delta s)))
    rw [nextAnchor, ih b legal.2 (add anchor (stride head))]

def stackHeight {Label : Type u} (stride : Label → Point) (labels : List Label) : Int :=
  (labels.map fun label => (stride label).2).sum

theorem place_row_cover {Label : Type u} (stride : Label → Point) (labels : List Label)
    (anchor : Point) (y : Int) (lower : anchor.2 ≤ y) (upper : y < anchor.2 + stackHeight stride labels) :
    ∃ part ∈ place stride anchor labels, part.2.2 ≤ y ∧ y < part.2.2 + (stride part.1).2 := by
  induction labels generalizing anchor with
  | nil =>
    simp [stackHeight] at upper
    omega
  | cons label remaining ih =>
    by_cases first : y < anchor.2 + (stride label).2
    · exact ⟨(label, anchor), by simp [place], lower, first⟩
    · have rest : y < (add anchor (stride label)).2 + stackHeight stride remaining := by
        simp only [stackHeight, List.map_cons, List.sum_cons] at upper
        simp only [add, stackHeight]
        omega
      have later : (add anchor (stride label)).2 ≤ y := by simp only [add]; omega
      obtain ⟨part, member, bounds⟩ := ih (add anchor (stride label)) later rest
      exact ⟨part, List.mem_cons_of_mem _ member, bounds⟩

def rowAgreement (lo hi : Int) (a b : Config) : Prop :=
  ∀ p, lo ≤ p.2 → p.2 < hi → a p = b p

/-- Checking one surrounding row at either end suffices for a height-bounded output band. -/
theorem step_rowAgreement (rule : Rule) {lo hi : Int} {a b : Config}
    (sameInput : rowAgreement (lo - 1) (hi + 1) a b) :
    rowAgreement lo hi (step rule a) (step rule b) := by
  intro p low high
  apply step_local rule
  intro q near
  exact sameInput q (by omega) (by omega)

end CVLab

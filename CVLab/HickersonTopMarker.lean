import CVLab.Hickerson

namespace CVLab.Hickerson.TopMarker

/-- Local coordinates of the first live site of a permitted start.
    A2 and B2 are labels 4 and 10; C1 is label 14. -/
def offset (a : Label) : Point :=
  if a=14 then (-1,1) else if a=4 ∨ a=10 then (2,0) else (1,0)

/-- Row first, then column, as measured in the absolute lattice. -/
def BeforeEq (a b : Point) : Prop := a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)

instance (a b : Point) : Decidable (BeforeEq a b) :=
  inferInstanceAs (Decidable (a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)))

def IsFirst (c : Config) (p : Point) : Prop := c p = true ∧ ∀ q, c q = true → BeforeEq p q

theorem first_unique {c : Config} {p q : Point} (hp : IsFirst c p) (hq : IsFirst c q) : p=q := by
  have forward := hp.2 q hq.1
  have back := hq.2 p hp.1
  unfold BeforeEq at forward back
  apply Prod.ext <;> omega

/-- If an offset is above the first row it is negative. On rows 0 and 1
    we need inspect only columns -8 through 2: smaller columns fail the
    row-bit index guard, larger columns cannot precede the proposed site. -/
private theorem panel_first (a : Label) (start : starts a = true) :
    IsFirst (alphabet.draw a) (offset a) := by
  have shape : 0 ≤ (offset a).2 ∧ (offset a).2 ≤ 1 ∧ (offset a).1 ≤ 2 := by
    simp only [offset]; split <;> (first | decide | split <;> decide)
  have lit : ∀ label : Label, starts label = true → alphabet.draw label (offset label) = true := by decide +kernel
  refine ⟨lit a start,fun p hp => ?_⟩
  by_cases later : (offset a).2 < p.2
  · exact Or.inl later
  have boundsY : 0 ≤ p.2 := by
    apply Int.le_of_not_gt
    intro neg
    have off := alphabet.supported a p (Or.inl neg)
    rw [hp] at off
    contradiction
  have boundsX : -8 ≤ p.1 := by
    apply Int.le_of_not_gt
    intro neg
    have off : alphabet.draw a p = false := by
      change readBits ((panel a).bits p.2) (p.1+8) = false
      simp [readBits,show ¬ 0 ≤ p.1+8 from by omega]
    rw [hp] at off
    contradiction
  have check : ∀ label : Label, starts label = true → ∀ y : Fin 2,
      (y.val : Int) < (offset label).2 → (panel label).bits y.val = 0 := by decide +kernel
  by_cases earlier : p.2 < (offset a).2
  · let y : Fin 2 := ⟨p.2.toNat,by omega⟩
    have yEq : (y.val : Int) = p.2 := Int.toNat_of_nonneg boundsY
    have emptyRow := check a start y (by rwa [yEq])
    rw [yEq] at emptyRow
    change readBits ((panel a).bits p.2) (p.1+8) = true at hp
    simp [readBits,emptyRow] at hp
  · have sameY : (offset a).2 = p.2 := by omega
    refine Or.inr ⟨sameY,?_⟩
    by_cases large : 2 < p.1
    · omega
    let x : Fin 11 := ⟨(p.1+8).toNat,by omega⟩
    have xEq : (x.val : Int)-8 = p.1 := by dsimp [x]; omega
    have rowCheck : ∀ label : Label, starts label = true → ∀ i : Fin 11,
        alphabet.draw label ((i.val : Int)-8,(offset label).2) = true → (offset label).1 ≤ (i.val : Int)-8 := by
      decide +kernel
    apply xEq ▸ rowCheck a start x
    simpa [xEq,sameY] using hp

/-- The first live site of a panel is the first live site of every stack
    that starts with it. The tail occupies strictly later rows. -/
theorem render_first (head : Label) (tail : List Label) (origin localSite : Point)
    (within : localSite.2 < (alphabet.stride head).2) (top : IsFirst (alphabet.draw head) localSite) :
    IsFirst (alphabet.render origin (head::tail)) (add origin localSite) := by
  refine ⟨(alphabet.render_inside_head origin head tail localSite within).trans top.1,fun p lit => ?_⟩
  by_cases inside : (sub p origin).2 < (alphabet.stride head).2
  · have pos : add origin (sub p origin) = p := by apply Prod.ext <;> simp [add,sub] <;> omega
    have localRead := alphabet.render_inside_head origin head tail (sub p origin) inside
    rw [pos] at localRead
    have first := top.2 (sub p origin) (localRead.symm.trans lit)
    dsimp [BeforeEq,add,sub] at first ⊢
    omega
  · apply Or.inl
    dsimp [add,sub] at inside ⊢
    omega

/-- A legal start gives a physical marker regardless of the choice of tail. -/
theorem first_live (head : Label) (tail : List Label) (start : starts head = true) (origin : Point) :
    IsFirst (alphabet.render origin (head::tail)) (add origin (offset head)) :=
  render_first head tail origin (offset head)
    ((by decide +kernel : ∀ a : Label, starts a = true → (offset a).2 < (alphabet.stride a).2) head start)
    (panel_first head start)

/-- Equal physical planes have the same first live coordinate without
    supplying or assuming either original anchor. -/
theorem same_marker (a b : Label) (xs ys : List Label) (ha : starts a = true) (hb : starts b = true)
    (o p : Point) (same : alphabet.render o (a::xs) = alphabet.render p (b::ys)) :
    add o (offset a) = add p (offset b) := by
  have first := first_live a xs ha o
  rw [same] at first
  exact first_unique first (first_live b ys hb p)

end CVLab.Hickerson.TopMarker

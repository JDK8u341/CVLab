import CVLab.Dynamics

namespace CVLab

def finitePattern (cells : List Point) : Config := fun p => cells.contains p

theorem translate_finitePattern (cells : List Point) (d : Point) :
    finitePattern (cells.map fun p => add p d) = shift d (finitePattern cells) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [finitePattern, shift, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [add, sub, Int.add_sub_cancel] using hq
  · intro hp
    refine ⟨sub p d, hp, ?_⟩
    apply Prod.ext <;> simp [add, sub, Int.sub_add_cancel]

abbrev inRect (origin : Point) (width height : Nat) (p : Point) : Prop :=
  origin.1 ≤ p.1 ∧ p.1 < origin.1 + width ∧ origin.2 ≤ p.2 ∧ p.2 < origin.2 + height

def expandOrigin (origin : Point) : Point := (origin.1 - 1, origin.2 - 1)

def deadOutside (x : Config) (origin : Point) (w h : Nat) : Prop :=
  ∀ p, ¬ inRect origin w h p → x p = false

def rectPoint (origin : Point) {w h : Nat} (x : Fin w) (y : Fin h) : Point :=
  (origin.1 + x.val, origin.2 + y.val)

def checkRect (origin : Point) (w h : Nat) (a b : Config) : Bool :=
  (List.range h).all fun y => (List.range w).all fun x =>
    let p : Point := (origin.1 + x, origin.2 + y)
    a p == b p

theorem checkRect_at {origin : Point} {w h : Nat} {a b : Config}
    (check : checkRect origin w h a b = true) (x : Fin w) (y : Fin h) :
    a (rectPoint origin x y) = b (rectPoint origin x y) := by
  have row := List.all_eq_true.mp check y.val (List.mem_range.mpr y.isLt)
  exact beq_iff_eq.mp (List.all_eq_true.mp row x.val (List.mem_range.mpr x.isLt))

theorem checkRect_split {origin : Point} {w h₁ h₂ : Nat} {a b : Config}
    (upper : checkRect origin w h₁ a b = true)
    (lower : checkRect (origin.1, origin.2 + h₁) w h₂ a b = true) :
    checkRect origin w (h₁ + h₂) a b = true := by
  apply List.all_eq_true.mpr
  intro y hy
  by_cases first : y < h₁
  · exact List.all_eq_true.mp upper y (List.mem_range.mpr first)
  · have bound := List.mem_range.mp hy
    have second : y - h₁ < h₂ := by omega
    have row := List.all_eq_true.mp lower (y - h₁) (List.mem_range.mpr second)
    have line : origin.2 + (h₁ : Int) + ((y - h₁ : Nat) : Int) = origin.2 + y := by omega
    simpa only [line] using row

theorem moore_bounds {d : Point} (h : d ∈ moore) :
    -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 := by
  have check : moore.all (fun a => decide (-1 ≤ a.1 ∧ a.1 ≤ 1 ∧ -1 ≤ a.2 ∧ a.2 ≤ 1)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp check d h)

theorem finitePattern_dead_outside {cells : List Point} {origin : Point} {w h : Nat}
    (support : cells.all (fun p => decide (inRect origin w h p)) = true)
    {p : Point} (outside : ¬ inRect origin w h p) : finitePattern cells p = false := by
  apply Bool.eq_false_iff.mpr
  intro living
  have member := List.contains_iff_mem.mp living
  exact outside (of_decide_eq_true (List.all_eq_true.mp support p member))

theorem outside_add {origin p d : Point} {w h : Nat}
    (outside : ¬ inRect (expandOrigin origin) (w + 2) (h + 2) p)
    (bounds : -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1) :
    ¬ inRect origin w h (add p d) := by
  intro hInside
  apply outside
  simp only [add] at hInside
  simp only [expandOrigin]
  omega

theorem step_dead_outside (r : Rule) (quiescent : r false 0 = false)
    {x : Config} {origin : Point} {w h : Nat} (support : deadOutside x origin w h) :
    deadOutside (step r x) (expandOrigin origin) (w + 2) (h + 2) := by
  intro p outside
  have center := support (add p (0, 0)) (outside_add (d := (0, 0)) outside (by decide))
  have noNeighbors : (moore.filter fun d => x (add p d)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d hd
    rw [support _ (outside_add outside (moore_bounds hd))]
    decide
  have center' : x p = false := by simpa [add, Int.add_zero] using center
  simp [step, neighborCount, center', noNeighbors, quiescent]

theorem represented_in_rect {origin p : Point} {w h : Nat}
    (inside : inRect origin w h p) : ∃ x : Fin w, ∃ y : Fin h, rectPoint origin x y = p := by
  have hx : 0 ≤ p.1 - origin.1 := by omega
  have hy : 0 ≤ p.2 - origin.2 := by omega
  refine ⟨⟨(p.1 - origin.1).toNat, (Int.toNat_lt hx).2 (by omega)⟩,
    ⟨(p.2 - origin.2).toNat, (Int.toNat_lt hy).2 (by omega)⟩, ?_⟩
  apply Prod.ext
  · simp [rectPoint, Int.toNat_of_nonneg hx]; omega
  · simp [rectPoint, Int.toNat_of_nonneg hy]; omega

theorem checkRect_iff_eq {origin : Point} {w h : Nat} {a b : Config}
    (supportA : deadOutside a origin w h) (supportB : deadOutside b origin w h) :
    checkRect origin w h a b = true ↔ a = b := by
  constructor
  · intro check
    funext p
    by_cases inside : inRect origin w h p
    · obtain ⟨x, y, rfl⟩ := represented_in_rect inside
      exact checkRect_at check x y
    · rw [supportA p inside, supportB p inside]
  · rintro rfl
    apply List.all_eq_true.mpr
    intro y _
    apply List.all_eq_true.mpr
    intro x _
    exact beq_self_eq_true _

theorem certify_step (r : Rule) (quiescent : r false 0 = false)
    (origin : Point) (w h : Nat) (source target : List Point)
    (sourceSupport : source.all (fun p => decide (inRect origin w h p)) = true)
    (targetSupport : target.all (fun p => decide (inRect (expandOrigin origin) (w + 2) (h + 2) p)) = true)
    (check : checkRect (expandOrigin origin) (w + 2) (h + 2)
      (step r (finitePattern source)) (finitePattern target) = true) :
    step r (finitePattern source) = finitePattern target :=
  (checkRect_iff_eq
    (step_dead_outside r quiescent (fun _ => finitePattern_dead_outside sourceSupport))
    (fun _ => finitePattern_dead_outside targetSupport)).mp check

end CVLab

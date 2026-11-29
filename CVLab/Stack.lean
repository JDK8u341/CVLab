import CVLab.Placement

namespace CVLab

universe u

def emptyConfig : Config := fun _ => false

theorem step_empty (rule : Rule) (quiet : rule false 0 = false) : step rule emptyConfig = emptyConfig := by
  funext p
  simp [step, neighborCount, moore, emptyConfig, quiet]

theorem shift_add (a b : Point) (config : Config) : shift (add a b) config = shift a (shift b config) := by
  funext p
  have point : sub p (add a b) = sub (sub p a) b := by
    apply Prod.ext <;> simp [add, sub] <;> omega
  simp only [shift, point]

def joinRows (cut : Int) (above below : Config) : Config := fun p =>
  if p.2 < cut then above p else below p

theorem shift_joinRows (anchor : Point) (cut : Int) (above below : Config) :
    shift anchor (joinRows cut above below) =
      joinRows (anchor.2 + cut) (shift anchor above) (shift anchor below) := by
  funext p
  have bounds : (sub p anchor).2 < cut ↔ p.2 < anchor.2 + cut := by simp [sub]; omega
  simp [shift, joinRows, bounds]

structure StackAlphabet (Label : Type u) where
  stride : Label → Point
  draw : Label → Config
  positive : ∀ label, 0 < (stride label).2
  supported : ∀ label p, p.2 < 0 ∨ (stride label).2 ≤ p.2 → draw label p = false

namespace StackAlphabet

variable {Label : Type u} (alphabet : StackAlphabet Label)

def render : Point → List Label → Config
  | _, [] => emptyConfig
  | anchor, head :: tail => joinRows (anchor.2 + (alphabet.stride head).2)
      (shift anchor (alphabet.draw head)) (render (add anchor (alphabet.stride head)) tail)

def afterWord : Point → List Label → Point
  | anchor, [] => anchor
  | anchor, s :: rest => afterWord (add anchor (alphabet.stride s)) rest

theorem afterWord_row (anchor : Point) (earlier : List Label) :
    (alphabet.afterWord anchor earlier).2 = anchor.2 + stackHeight alphabet.stride earlier := by
  induction earlier generalizing anchor with
  | nil => simp [afterWord, stackHeight]
  | cons s rest ih =>
    simp only [afterWord, ih, stackHeight, List.map_cons, List.sum_cons, add, Int.add_assoc]

theorem render_after_prefix (anchor : Point) (earlier suffix : List Label) (p : Point)
    (below : (alphabet.afterWord anchor earlier).2 ≤ p.2) :
    alphabet.render anchor (earlier ++ suffix) p = alphabet.render (alphabet.afterWord anchor earlier) suffix p := by
  induction earlier generalizing anchor with
  | nil => rfl
  | cons s rest ih =>
    have after : ¬ p.2 < anchor.2 + (alphabet.stride s).2 := by
      simp only [afterWord, afterWord_row, add, stackHeight] at below
      have nonnegative : 0 ≤ (rest.map fun t => (alphabet.stride t).2).sum := by
        clear below ih
        induction rest with
        | nil => simp
        | cons t rest induct =>
          simp only [List.map_cons, List.sum_cons]
          have pos := alphabet.positive t
          omega
      omega
    simp only [List.cons_append, render, joinRows, if_neg after, afterWord]
    exact ih (add anchor (alphabet.stride s)) below

theorem render_below (anchor : Point) (word : List Label) (p : Point)
    (below : anchor.2 + stackHeight alphabet.stride word ≤ p.2) : alphabet.render anchor word p = false := by
  simpa [render, emptyConfig] using alphabet.render_after_prefix anchor word [] p
    (by simpa [afterWord_row] using below)

theorem render_inside_head (anchor : Point) (head : Label) (tail : List Label) (localPoint : Point)
    (inside : localPoint.2 < (alphabet.stride head).2) :
    alphabet.render anchor (head :: tail) (add anchor localPoint) = alphabet.draw head localPoint := by
  unfold render joinRows
  rw [if_pos (by simp [add]; omega)]
  have point : sub (add anchor localPoint) anchor = localPoint := by
    apply Prod.ext <;> simp [sub, add] <;> omega
  simp [shift, point]

theorem render_has_support (support : Label → List Point)
    (covers : ∀ s p, alphabet.draw s p = true → p ∈ support s) (anchor : Point) (word : List Label) :
    ∃ bounds : List Point, ∀ p, alphabet.render anchor word p = true → p ∈ bounds := by
  induction word generalizing anchor with
  | nil =>
    exact ⟨[], fun p lit => by simp [render, emptyConfig] at lit⟩
  | cons s tail ih =>
    obtain ⟨rest, good⟩ := ih (add anchor (alphabet.stride s))
    refine ⟨(support s).map (add anchor) ++ rest, ?_⟩
    intro p lit
    simp only [render, joinRows] at lit
    split at lit
    · apply List.mem_append_left _
      apply List.mem_map.mpr
      refine ⟨sub p anchor, covers s (sub p anchor) lit, ?_⟩
      apply Prod.ext <;> simp [add, sub] <;> omega
    · exact List.mem_append_right _ (good p lit)

theorem render_shift (first next : Point) (word : List Label) :
    shift first (alphabet.render next word) = alphabet.render (add first next) word := by
  induction word generalizing next with
  | nil => rfl
  | cons head tail ih =>
    simp only [render, shift_joinRows, ← shift_add, ih, add]
    simp only [Int.add_assoc]

def preceding : Option Label → Config
  | none => emptyConfig
  | some label => shift (sub (0, 0) (alphabet.stride label)) (alphabet.draw label)

def input (previous : Option Label) (anchor : Point) (head : Label) (tail : List Label) : Config :=
  joinRows anchor.2 (shift anchor (alphabet.preceding previous)) (alphabet.render anchor (head :: tail))

def window (previous : Option Label) (head : Label) (next : Option Label) : Config :=
  alphabet.input previous (0, 0) head next.toList

theorem input_shift (previous : Option Label) (anchor : Point) (head : Label) (tail : List Label) :
    shift anchor (alphabet.input previous (0, 0) head tail) = alphabet.input previous anchor head tail := by
  simp [input, shift_joinRows, ← shift_add, render_shift, add]

def leftHalo (previous : Option Label) : Int := if previous.isNone then -1 else 0

def bandStop (head : Label) (next : Option Label) : Int :=
  (alphabet.stride head).2 + if next.isNone then 1 else 0

def WindowProof (rule : Rule) (advance : Label → Label) (delta : Label → Point)
    (previous : Option Label) (head : Label) (next : Option Label) : Prop :=
  rowAgreement (leftHalo previous) (alphabet.bandStop head next)
    (step rule (alphabet.window previous head next)) (shift (delta head) (alphabet.draw (advance head)))

def Certified (rule : Rule) (advance : Label → Label) (delta : Label → Point) :
    Option Label → Label → List Label → Prop
  | previous, head, [] => alphabet.WindowProof rule advance delta previous head none
  | previous, head, next :: tail => alphabet.WindowProof rule advance delta previous head (some next) ∧
      Certified rule advance delta (some head) next tail

theorem input_suffix (previous : Option Label) (anchor : Point) (head next : Label) (tail : List Label)
    (p : Point) (low : anchor.2 + (alphabet.stride head).2 - 1 ≤ p.2) :
    alphabet.input previous anchor head (next :: tail) p =
      alphabet.input (some head) (add anchor (alphabet.stride head)) next tail p := by
  have positive := alphabet.positive head
  have within : ¬ p.2 < anchor.2 := by omega
  have cut : (add anchor (alphabet.stride head)).2 = anchor.2 + (alphabet.stride head).2 := rfl
  have previousAnchor : add (add anchor (alphabet.stride head)) (sub (0, 0) (alphabet.stride head)) = anchor := by
    apply Prod.ext <;> simp [add, sub] <;> omega
  simp only [input, render, joinRows, within, if_false, cut, preceding, ← shift_add, previousAnchor]

theorem input_window (previous : Option Label) (anchor : Point) (head : Label) (tail : List Label)
    (p : Point) (high : p.2 < anchor.2 + alphabet.bandStop head tail.head? + 1) :
    alphabet.input previous anchor head tail p = shift anchor (alphabet.window previous head tail.head?) p := by
  rw [window, input_shift]
  cases tail with
  | nil => rfl
  | cons next rest =>
    have positive := alphabet.positive next
    simp [bandStop] at high
    have firstRow : p.2 < (add anchor (alphabet.stride head)).2 + (alphabet.stride next).2 := by
      simp only [add]
      omega
    simp [input, render, joinRows, firstRow]

theorem phase_stack_step (rule : Rule) (quiet : rule false 0 = false) (edge : Label → Label → Prop)
    (advance : Label → Label) (delta : Label → Point)
    (flat : ∀ s, (delta s).2 = 0) (sameHeight : ∀ s, (alphabet.stride (advance s)).2 = (alphabet.stride s).2)
    (seam : ∀ a b, edge a b → add (delta a) (alphabet.stride (advance a)) = add (alphabet.stride a) (delta b))
    (previous : Option Label) (head : Label) (tail : List Label)
    (legal : adjacent edge (head :: tail)) (certified : alphabet.Certified rule advance delta previous head tail)
    (anchor : Point) (p : Point) (low : anchor.2 + leftHalo previous ≤ p.2) :
    step rule (alphabet.input previous anchor head tail) p =
      alphabet.render (add anchor (delta head)) ((head :: tail).map advance) p := by
  induction tail generalizing previous head anchor with
  | nil =>
    by_cases inside : p.2 < anchor.2 + alphabet.bandStop head none
    · have windowResult := certified (sub p anchor) (by simp [sub]; omega) (by simp [sub]; omega)
      have original : alphabet.input previous anchor head [] = shift anchor (alphabet.window previous head none) := by
        rw [window, input_shift]
        rfl
      rw [original, step_shift]
      simp only [shift] at windowResult ⊢
      have coord : sub (sub p anchor) (delta head) = sub p (add anchor (delta head)) := by
        apply Prod.ext <;> simp [add, sub] <;> omega
      rw [coord] at windowResult
      simp only [List.map_cons, List.map_nil, render, joinRows]
      have cut : (add anchor (delta head)).2 + (alphabet.stride (advance head)).2 =
          anchor.2 + (alphabet.stride head).2 := by simp [add, flat, sameHeight]
      rw [cut]
      split
      · simpa [shift] using windowResult
      · have outside : (alphabet.stride (advance head)).2 ≤ (sub p (add anchor (delta head))).2 := by
          simp [sub, add, flat, sameHeight]
          omega
        rw [alphabet.supported _ _ (Or.inr outside)] at windowResult
        exact windowResult
    · have endBound : anchor.2 + (alphabet.stride head).2 + 1 ≤ p.2 := by
        simp [bandStop] at inside
        omega
      have positive := alphabet.positive head
      have finished : agreeWithin 1 p (alphabet.input previous anchor head []) emptyConfig := by
        intro q near
        have after : ¬ q.2 < anchor.2 + (alphabet.stride head).2 := by omega
        have below : ¬ q.2 < anchor.2 := by omega
        simp [input, render, joinRows, after, below]
      rw [step_local rule finished, step_empty rule quiet]
      have after : ¬ p.2 < anchor.2 + (alphabet.stride head).2 := by omega
      simp [render, joinRows, add, flat, sameHeight, after]
  | cons next tail ih =>
    by_cases inside : p.2 < anchor.2 + (alphabet.stride head).2
    · have room : p.2 < anchor.2 + alphabet.bandStop head (some next) := by simpa [bandStop] using inside
      have inputAgreement : agreeWithin 1 p (alphabet.input previous anchor head (next :: tail))
          (shift anchor (alphabet.window previous head (some next))) := by
        intro q near
        exact alphabet.input_window previous anchor head (next :: tail) q (by simp; omega)
      rw [step_local rule inputAgreement, step_shift]
      have windowResult := certified.1 (sub p anchor) (by simp [sub]; omega) (by simp [sub]; omega)
      simpa [shift, render, joinRows, add, sub, flat, sameHeight, inside, Int.sub_sub] using windowResult
    · have nextRow : (add anchor (alphabet.stride head)).2 ≤ p.2 := by simp only [add]; omega
      have inputAgreement : agreeWithin 1 p (alphabet.input previous anchor head (next :: tail))
          (alphabet.input (some head) (add anchor (alphabet.stride head)) next tail) := by
        intro q near
        exact alphabet.input_suffix previous anchor head next tail q (by omega)
      rw [step_local rule inputAgreement, ih (some head) next legal.2 certified.2 _ (by simpa [leftHalo] using nextRow)]
      have nextAnchor : add (add anchor (delta head)) (alphabet.stride (advance head)) =
          add (add anchor (alphabet.stride head)) (delta next) := by
        apply Prod.ext
        · have x := congrArg Prod.fst (seam head next legal.1)
          simp only [add] at x ⊢
          omega
        · simp [add, flat, sameHeight]
      change _ = joinRows ((add anchor (delta head)).2 + (alphabet.stride (advance head)).2)
        (shift (add anchor (delta head)) (alphabet.draw (advance head)))
        (alphabet.render (add (add anchor (delta head)) (alphabet.stride (advance head)))
          ((next :: tail).map advance)) p
      rw [nextAnchor]
      simp [joinRows, add, flat, sameHeight, inside]

theorem render_step (rule : Rule) (quiet : rule false 0 = false) (edge : Label → Label → Prop)
    (advance : Label → Label) (delta : Label → Point)
    (flat : ∀ s, (delta s).2 = 0) (sameHeight : ∀ s, (alphabet.stride (advance s)).2 = (alphabet.stride s).2)
    (seam : ∀ a b, edge a b → add (delta a) (alphabet.stride (advance a)) = add (alphabet.stride a) (delta b))
    (head : Label) (tail : List Label) (legal : adjacent edge (head :: tail))
    (certified : alphabet.Certified rule advance delta none head tail) (anchor : Point) :
    step rule (alphabet.render anchor (head :: tail)) =
      alphabet.render (add anchor (delta head)) ((head :: tail).map advance) := by
  have topDead (a : Point) (s : Label) (rest : List Label) (p : Point) (above : p.2 < a.2) :
      alphabet.render a (s :: rest) p = false := by
    have positive := alphabet.positive s
    have beforeEnd : p.2 < a.2 + (alphabet.stride s).2 := by omega
    exact (if_pos beforeEnd).trans (alphabet.supported _ _ (Or.inl (by simp [sub]; omega)))
  have same : alphabet.input none anchor head tail = alphabet.render anchor (head :: tail) := by
    funext p
    by_cases above : p.2 < anchor.2
    · rw [topDead _ _ _ _ above]
      simp [input, joinRows, above, preceding, shift, emptyConfig]
    · simp [input, joinRows, above]
  funext p
  by_cases top : anchor.2 - 1 ≤ p.2
  · rw [← same]
    exact alphabet.phase_stack_step rule quiet edge advance delta flat sameHeight seam none head tail
      legal certified anchor p (by simpa [leftHalo] using top)
  · have clear : agreeWithin 1 p (alphabet.render anchor (head :: tail)) emptyConfig := by
      intro q near
      exact topDead _ _ _ _ (by omega)
    rw [step_local rule clear, step_empty rule quiet]
    exact (topDead _ _ _ _ (by simp [add, flat]; omega)).symm

end StackAlphabet

end CVLab

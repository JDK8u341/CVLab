import CVLab.SeparatedTravel
import CVLab.SlotInteraction

namespace CVLab

/-- Whenever a Moore stencil meets both supports, their cells must be at
    opposite corners of that stencil. -/
def OppositeCorners (left right : Config) : Prop :=
  ∀ a b, left a = true → right b = true → within 2 a b →
    (a.1-b.1 = 2 ∨ a.1-b.1 = -2) ∧ (a.2-b.2 = 2 ∨ a.2-b.2 = -2)

theorem OppositeCorners.symm {left right : Config} (h : OppositeCorners left right) : OppositeCorners right left := by
  intro a b liveA liveB near
  have both := h b a liveB liveA (by omega)
  omega

private theorem dead_with_two_corners (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (input : Config) (center a b : Point) (notA : center ≠ a) (notB : center ≠ b)
    (only : ∀ q, within 1 center q → input q = true → q = a ∨ q = b) :
    step rule input center = false := by
  have centerDead : input center = false := by
    apply Bool.eq_false_iff.mpr
    intro live
    exact (only center (by omega) live).elim notA notB
  have neighbors : neighborCount input center ≤ 2 := by
    change (moore.filter (fun d => input (add center d))).length ≤ [sub a center,sub b center].length
    apply nodup_length_of_subset
    · exact List.Pairwise.filter _ (by decide : moore.Nodup)
    · intro d member
      obtain ⟨listed,alive⟩ := List.mem_filter.mp member
      have radius := moore_bounds listed
      have near : within 1 center (add center d) := by simp only [add,Prod.fst,Prod.snd]; omega
      rcases only (add center d) near alive with first | second
      · apply List.mem_cons.mpr
        left
        rw [← first]
        apply Prod.ext <;> simp [add,sub] <;> omega
      · apply List.mem_cons.mpr
        right
        apply List.mem_singleton.mpr
        rw [← second]
        apply Prod.ext <;> simp [add,sub] <;> omega
  have quiet : ∀ k : Fin 3, rule false k.val = false := by
    rcases supported with rfl | rfl <;> decide +kernel
  rw [step,centerDead]
  exact quiet ⟨neighborCount input center,by omega⟩

/-- Life and HighLife can superpose supports meeting at opposite corners.
    Each mixed stencil contains just two live neighbors and a dead center. -/
theorem step_configOr_oppositeCorners {rule : Rule} (supported : rule = life ∨ rule = highLife)
    {left right : Config} (apart : OppositeCorners left right) :
    step rule (configOr left right) = configOr (step rule left) (step rule right) := by
  classical
  funext p
  have quiet : rule false 0 = false := by rcases supported with rfl | rfl <;> decide
  have absent (source : Config) (h : ¬ ∃ a, within 1 p a ∧ source a = true) :
      agreeWithin 1 p source emptyConfig := by
    intro a near
    exact Bool.eq_false_iff.mpr (fun live => h ⟨a,near,live⟩)
  by_cases readsLeft : ∃ a, within 1 p a ∧ left a = true
  · by_cases readsRight : ∃ b, within 1 p b ∧ right b = true
    · obtain ⟨a,ha,liveA⟩ := readsLeft
      obtain ⟨b,hb,liveB⟩ := readsRight
      have corners := apart a b liveA liveB (by omega)
      have aAway : p ≠ a := by intro bad; subst a; omega
      have bAway : p ≠ b := by intro bad; subst b; omega
      have onlyA (q : Point) (near : within 1 p q) (live : left q = true) : q = a := by
        have fit := apart q b live liveB (by omega)
        exact Prod.ext (by omega) (by omega)
      have onlyB (q : Point) (near : within 1 p q) (live : right q = true) : q = b := by
        have fit := apart a q liveA live (by omega)
        exact Prod.ext (by omega) (by omega)
      have mixed (q : Point) (near : within 1 p q) (live : configOr left right q = true) : q = a ∨ q = b := by
        exact (Bool.or_eq_true_iff.mp live).imp (onlyA q near) (onlyB q near)
      have blank := dead_with_two_corners rule supported (configOr left right) p a b aAway bAway mixed
      have l := dead_with_two_corners rule supported left p a b aAway bAway (fun q near h => Or.inl (onlyA q near h))
      have r := dead_with_two_corners rule supported right p a b aAway bAway (fun q near h => Or.inr (onlyB q near h))
      simp [configOr,blank,l,r]
    · have noRight := absent right readsRight
      have same : agreeWithin 1 p (configOr left right) left := by
        intro q near
        simp [configOr,noRight q near,emptyConfig]
      have dead := step_local rule noRight
      rw [step_empty rule quiet] at dead
      rw [step_local rule same]
      simp [configOr,dead,emptyConfig]
  · have noLeft := absent left readsLeft
    have same : agreeWithin 1 p (configOr left right) right := by
      intro q near
      simp [configOr,noLeft q near,emptyConfig]
    have dead := step_local rule noLeft
    rw [step_empty rule quiet] at dead
    rw [step_local rule same]
    simp [configOr,dead,emptyConfig]

theorem step_overlay_oppositeCorners {rule : Rule} (supported : rule = life ∨ rule = highLife)
    (pieces : List Config) (apart : pieces.Pairwise OppositeCorners) :
    step rule (overlay pieces) = overlay (pieces.map (step rule)) := by
  induction pieces with
  | nil =>
    have quiet : rule false 0 = false := by rcases supported with rfl | rfl <;> decide
    exact step_empty rule quiet
  | cons first rest ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp apart
    have compatible : OppositeCorners first (overlay rest) := by
      intro a b aliveA aliveB near
      obtain ⟨piece,member,live⟩ := overlay_live.mp aliveB
      exact head piece member a b aliveA live near
    change step rule (configOr first (overlay rest)) = configOr (step rule first) (overlay (rest.map (step rule)))
    rw [step_configOr_oppositeCorners supported compatible,ih tail]

theorem evolve_configOr_until_oppositeCorners {rule : Rule} (supported : rule = life ∨ rule = highLife)
    (left right : Config) (time : Nat)
    (apart : ∀ tick < time, OppositeCorners (evolve rule tick left) (evolve rule tick right)) :
    evolve rule time (configOr left right) = configOr (evolve rule time left) (evolve rule time right) := by
  induction time with
  | zero => rfl
  | succ tick previous =>
    rw [evolve,previous (fun n early => apart n (by omega)),step_configOr_oppositeCorners supported (apart tick (by omega))]
    rfl

end CVLab

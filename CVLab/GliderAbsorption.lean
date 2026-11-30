import CVLab.DiagonalGliderLanes

namespace CVLab

private theorem twoDiagonalNeighbors_dead (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (input : Config) (center : Point)
    (restricted : ∀ point, within 1 center point → input point = true →
      point = add center (-1,-1) ∨ point = add center (1,1)) : step rule input center = false := by
  have centerDead : input center = false := by
    apply Bool.eq_false_iff.mpr
    intro live
    rcases restricted center (by omega) live with a | b
    all_goals
      have different := congrArg Prod.fst (by assumption : center = _)
      simp only [add,Prod.fst,Prod.snd] at different
      omega
  have count : neighborCount input center ≤ 2 := by
    let allowed : List Point := [(-1,-1),(1,1)]
    change (moore.filter (fun offset => input (add center offset))).length ≤ allowed.length
    apply nodup_length_of_subset
    · exact List.Pairwise.filter _ (by decide : moore.Nodup)
    · intro d member
      obtain ⟨offset,active⟩ := List.mem_filter.mp member
      have span := moore_bounds offset
      have localSite : within 1 center (add center d) := by simp only [add]; omega
      have inject (target : Point) (same : add center d = add center target) : d = target := by
        have h := congrArg Prod.fst same
        have v := congrArg Prod.snd same
        simp only [add,Prod.fst,Prod.snd] at h v
        exact Prod.ext (by omega) (by omega)
      rcases restricted _ localSite active with left | right
      · simp [allowed,inject _ left]
      · simp [allowed,inject _ right]
  have quiet : ∀ n : Fin 3, rule false n.val = false := by
    rcases supported with rfl | rfl <;> decide +kernel
  rw [step,centerDead]
  exact quiet ⟨neighborCount input center,by omega⟩

/-- Two supports whose longitudinal coordinates are separated by four can
    share a stencil only at opposite corners. Their union updates exactly
    as two independent configurations in Life and HighLife. -/
theorem step_configOr_longitudinal (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {lower upper : Int} (gap : lower+4 ≤ upper) (left right : Config)
    (behind : ∀ p, left p = true → longitudinal p ≤ lower)
    (ahead : ∀ p, right p = true → upper ≤ longitudinal p) :
    step rule (configOr left right) = configOr (step rule left) (step rule right) := by
  classical
  funext center
  have quiet : rule false 0 = false := by rcases supported with rfl | rfl <;> decide
  have noSignal (input : Config) (absent : ¬ ∃ p, within 1 center p ∧ input p = true) :
      agreeWithin 1 center input emptyConfig := by
    intro p near
    exact Bool.eq_false_iff.mpr (fun live => absent ⟨p,near,live⟩)
  by_cases first : ∃ p, within 1 center p ∧ left p = true
  · by_cases second : ∃ p, within 1 center p ∧ right p = true
    · obtain ⟨a,aNear,aAlive⟩ := first
      obtain ⟨b,bNear,bAlive⟩ := second
      have restrictedA (p : Point) (near : within 1 center p) (live : left p = true) : p = add center (-1,-1) := by
        have boundA := behind p live
        have boundB := ahead b bAlive
        unfold longitudinal at boundA boundB
        apply Prod.ext <;> simp only [add,Prod.fst,Prod.snd] <;> omega
      have restrictedB (p : Point) (near : within 1 center p) (live : right p = true) : p = add center (1,1) := by
        have boundA := behind a aAlive
        have boundB := ahead p live
        unfold longitudinal at boundA boundB
        apply Prod.ext <;> simp only [add,Prod.fst,Prod.snd] <;> omega
      have one := twoDiagonalNeighbors_dead rule supported left center
        (fun p near live => Or.inl (restrictedA p near live))
      have two := twoDiagonalNeighbors_dead rule supported right center
        (fun p near live => Or.inr (restrictedB p near live))
      have combined := twoDiagonalNeighbors_dead rule supported (configOr left right) center (by
        intro p near live
        exact (Bool.or_eq_true_iff.mp live).imp (restrictedA p near) (restrictedB p near))
      simp [configOr,one,two,combined]
    · have dead := noSignal right second
      have same : agreeWithin 1 center (configOr left right) left := by
        intro p near
        simp [configOr,dead p near,emptyConfig]
      rw [step_local rule same]
      have next := step_local rule dead
      rw [step_empty rule quiet] at next
      simp [configOr,next,emptyConfig]
  · have dead := noSignal left first
    have same : agreeWithin 1 center (configOr left right) right := by
      intro p near
      simp [configOr,dead p near,emptyConfig]
    rw [step_local rule same]
    have next := step_local rule dead
    rw [step_empty rule quiet] at next
    simp [configOr,next,emptyConfig]

/-- The eater is positioned on the forward diagonal of a phase-zero glider. -/
def diagonalEater : List Point := [(3,4),(3,5),(4,4),(4,6),(5,6),(6,6),(6,7)]

private def eaterAfterOne : List Point := [(0,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,3)] ++ diagonalEater
private def eaterAfterTwo : List Point := [(0,2),(1,3),(2,1),(3,5),(4,3),(4,4),(4,6),(5,6),(6,6),(6,7)]
private def eaterAfterThree : List Point := (1,2) :: diagonalEater

private def eaterLayers : Fin 4 → List Point
  | 0 => glider0 ++ diagonalEater
  | 1 => eaterAfterOne
  | 2 => eaterAfterTwo
  | _ => eaterAfterThree

def eaterLocal (occupied : Bool) (phase : Fin 4) : Config :=
  finitePattern (if occupied then eaterLayers phase else diagonalEater)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checkedEaterSteps (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    step rule (finitePattern diagonalEater) = finitePattern diagonalEater ∧
    step rule (finitePattern (eaterLayers 0)) = finitePattern (eaterLayers 1) ∧
    step rule (finitePattern (eaterLayers 1)) = finitePattern (eaterLayers 2) ∧
    step rule (finitePattern (eaterLayers 2)) = finitePattern (eaterLayers 3) ∧
    step rule (finitePattern (eaterLayers 3)) = finitePattern diagonalEater := by
  have check (a b : List Point)
      (first : a.all (fun p => decide (inRect (0,0) 7 8 p)) = true)
      (second : b.all (fun p => decide (inRect (-1,-1) 9 10 p)) = true)
      (lifeCheck : checkRect (-1,-1) 9 10 (step life (finitePattern a)) (finitePattern b) = true)
      (highCheck : checkRect (-1,-1) 9 10 (step highLife (finitePattern a)) (finitePattern b) = true) :
      step rule (finitePattern a) = finitePattern b := by
    rcases supported with rfl | rfl
    · exact certify_step life (by decide) (0,0) 7 8 a b first second lifeCheck
    · exact certify_step highLife (by decide) (0,0) 7 8 a b first second highCheck
  refine ⟨check diagonalEater diagonalEater ?_ ?_ ?_ ?_,check (eaterLayers 0) (eaterLayers 1) ?_ ?_ ?_ ?_,
    check (eaterLayers 1) (eaterLayers 2) ?_ ?_ ?_ ?_,check (eaterLayers 2) (eaterLayers 3) ?_ ?_ ?_ ?_,
    check (eaterLayers 3) diagonalEater ?_ ?_ ?_ ?_⟩ <;> decide +kernel

theorem eaterLocal_phases (rule : Rule) (supported : rule = life ∨ rule = highLife) (bit : Bool) :
    step rule (eaterLocal bit 0) = eaterLocal bit 1 ∧
    step rule (eaterLocal bit 1) = eaterLocal bit 2 ∧
    step rule (eaterLocal bit 2) = eaterLocal bit 3 ∧
    step rule (eaterLocal bit 3) = finitePattern diagonalEater := by
  obtain ⟨still,one,two,three,four⟩ := checkedEaterSteps rule supported
  cases bit
  · exact ⟨still,still,still,still⟩
  · exact ⟨one,two,three,four⟩

theorem eaterLocal_zero (bit : Bool) :
    eaterLocal bit 0 = configOr (fun point => bit && finitePattern glider0 point) (finitePattern diagonalEater) := by
  funext point
  cases bit <;> apply Bool.eq_iff_iff.mpr <;>
    simp [configOr,eaterLocal,eaterLayers,finitePattern,List.contains_iff_mem,List.mem_append]

/-- Both inputs of the presence/absence interface reach exactly the same
    seven-cell whole-plane still life after the four-tick collision. -/
theorem diagonalEater_fourTicks (rule : Rule) (supported : rule = life ∨ rule = highLife) (bit : Bool) :
    evolve rule 4 (configOr (fun point => bit && finitePattern glider0 point) (finitePattern diagonalEater)) =
      finitePattern diagonalEater := by
  obtain ⟨one,two,three,four⟩ := eaterLocal_phases rule supported bit
  rw [← eaterLocal_zero]
  simp only [evolve,one,two,three,four]

theorem eaterLocal_bounds (bit : Bool) (phase : Fin 4) (site : Point) (active : eaterLocal bit phase site = true) :
    (-2 ≤ transverse site ∧ transverse site ≤ 1) ∧
      (if bit then phaseStart phase else 7) ≤ longitudinal site := by
  let points := if bit then eaterLayers phase else diagonalEater
  have certificate : ∀ (bit : Bool) (phase : Fin 4),
      (if bit then eaterLayers phase else diagonalEater).all (fun p => decide
        ((-2 ≤ transverse p ∧ transverse p ≤ 1) ∧ (if bit then phaseStart phase else 7) ≤ longitudinal p)) = true := by
    decide +kernel
  have listed : site ∈ points := List.contains_iff_mem.mp active
  exact of_decide_eq_true (List.all_eq_true.mp (certificate bit phase) site listed)

end CVLab

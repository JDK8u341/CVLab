import CVLab.PeriodicColumnDegree
import CVLab.PeriodicUniformJumps
import CVLab.ColumnErosionProfile
import CVLab.FrontierControlObstruction

namespace CVLab.PeriodicColumns

open CVLab.CausalColumnSeam (erodeColumn)
open CVLab.CausalColumnSeam.ExteriorCut

/-- The same vertical signal occupies every second column. -/
def stripePlane (lane : Fin 2) (line : Int → Bool) : Config :=
  place (p := 1) (fun y i => (i == lane) && line y)

theorem stripePlane_read (lane : Fin 2) (line : Int → Bool) (y : Int) :
    stripePlane lane line (lane.val,y) = line y := by
  simp [stripePlane,place,residue_repr]

theorem stripePlane_periodic (lane : Fin 2) (line : Int → Bool) :
    Periodic 1 (stripePlane lane line) := place_periodic _

theorem stripePlane_not_uniform (lane : Fin 2) (line : Int → Bool) (y : Int) (lit : line y = true) :
    ¬ Periodic 0 (stripePlane lane line) := by
  intro uniform
  have other : residue 1 ((lane.val : Int)+1) ≠ lane :=
    (by decide +kernel : ∀ i : Fin 2, residue 1 ((i.val : Int)+1) ≠ i) lane
  have same := uniform lane.val y
  change stripePlane lane line ((lane.val : Int)+1,y) = stripePlane lane line (lane.val,y) at same
  rw [stripePlane_read,lit] at same
  simp [stripePlane,place,other] at same

private theorem gateTwo_stripe (high : Bool) (lane i : Fin 2) (a b c : Bool) :
    gateTwo high (fun j =>
      let col := translate 1 i (smallTwo[j]).1
      let dy := (smallTwo[j]).2
      (col == lane) && (if dy = -1 then a else if dy = 0 then b else c)) =
      ((high || (i == lane)) && (a && b && c)) := by
  revert high lane i a b c
  decide +kernel

/-- The occupied parity survives by vertical erosion. On the other
parity HighLife sees twice each of those same three input cells. -/
theorem step_stripe (high : Bool) (lane : Fin 2) (line : Int → Bool) :
    step (planarRule high) (stripePlane lane line) =
      if high then uniformPlane (erodeColumn line) else stripePlane lane (erodeColumn line) := by
  rw [stripePlane,← tick_exact (encoding high)]
  funext ⟨x,y⟩
  let i := residue 1 x
  change readOut high y i (fun q => (q.2 == lane) && line q.1) = _
  rw [readOut_two]
  have input : (fun j : Fin 6 =>
      (translate 1 i (smallTwo[j]).1 == lane) && line (y+(smallTwo[j]).2)) =
      (fun j =>
        let col := translate 1 i (smallTwo[j]).1
        let dy := (smallTwo[j]).2
        (col == lane) && (if dy = -1 then line (y-1) else if dy = 0 then line y else line (y+1))) := by
    funext j
    have dy : (smallTwo[j]).2 = -1 ∨ (smallTwo[j]).2 = 0 ∨ (smallTwo[j]).2 = 1 :=
      (by decide +kernel : ∀ k : Fin 6, (smallTwo[k]).2 = -1 ∨ (smallTwo[k]).2 = 0 ∨ (smallTwo[k]).2 = 1) j
    dsimp only
    rcases dy with d | d | d <;> rw [d] <;> simp [Int.sub_eq_add_neg]
  change gateTwo high (fun j => (translate 1 i (smallTwo[j]).1 == lane) && line (y+(smallTwo[j]).2)) = _
  rw [input,gateTwo_stripe]
  cases high <;> rfl

private theorem step_erosion (t : Nat) (line : Int → Bool) :
    erodeColumn (ColumnProfile.erode t line) = ColumnProfile.erode (t+1) line := by
  funext y
  apply Bool.eq_iff_iff.mpr
  simp only [erodeColumn,Bool.and_eq_true,ColumnProfile.erode_exact,Int.natCast_succ]
  constructor
  · rintro ⟨⟨left,middle⟩,right⟩ j lo hi
    by_cases below : j < y-(t : Int)
    · exact left j (by omega) (by omega)
    · by_cases above : y+(t : Int) < j
      · exact right j (by omega) (by omega)
      · exact middle j (by omega) (by omega)
  · intro covers
    exact ⟨⟨fun j lo hi => covers j (by omega) (by omega),
      fun j lo hi => covers j (by omega) (by omega)⟩,
      fun j lo hi => covers j (by omega) (by omega)⟩

/-- The entire Life plane at any age is one vertical interval conjunction
per occupied residue. -/
theorem evolve_life_stripe (lane : Fin 2) (line : Int → Bool) (t : Nat) :
    evolve life t (stripePlane lane line) = stripePlane lane (ColumnProfile.erode t line) := by
  induction t with
  | zero =>
    have atZero : ColumnProfile.erode 0 line = line := by
      funext y
      apply Bool.eq_iff_iff.mpr
      simp only [ColumnProfile.erode_exact,Int.ofNat_zero,Int.sub_zero,Int.add_zero]
      exact ⟨fun all => all y (Int.le_refl _) (Int.le_refl _),
        fun bit j lo hi => (show j = y by omega) ▸ bit⟩
    rw [atZero]
    rfl
  | succ n ih =>
    rw [evolve,ih,show life = planarRule false from rfl,step_stripe]
    simp only [Bool.false_eq_true,if_false,step_erosion]

theorem evolve_highLife_stripe (lane : Fin 2) (line : Int → Bool) (t : Nat) :
    evolve highLife (t+1) (stripePlane lane line) =
      evolve highLife t (uniformPlane (erodeColumn line)) := by
  rw [show t+1 = 1+t by omega,evolve_add]
  change evolve highLife t (step (planarRule true) (stripePlane lane line)) = _
  rw [step_stripe]
  rfl

private theorem uniformPlane_injective {a b : Int → Bool} (same : uniformPlane a = uniformPlane b) : a = b :=
  funext fun y => congrFun same (0,y)

theorem stripePlane_injective (lane : Fin 2) {a b : Int → Bool}
    (same : stripePlane lane a = stripePlane lane b) : a = b := by
  funext y
  simpa only [stripePlane_read] using congrFun same (lane.val,y)

theorem life_stripe_image (lane : Fin 2) (t : Nat) (target : Int → Bool) :
    (∃ line, evolve life t (stripePlane lane line) = stripePlane lane target) ↔
      ColumnProfile.Spaced (2*t+1) target := by
  simp only [evolve_life_stripe,← ColumnProfile.erosion_image]
  exact exists_congr (fun _ => ⟨stripePlane_injective lane,congrArg (stripePlane lane)⟩)

theorem life_stripe_compile (lane : Fin 2) (t : Nat) (target : Int → Bool)
    (spacing : ColumnProfile.Spaced (2*t+1) target) :
    evolve life t (stripePlane lane (ColumnProfile.dilate t target)) = stripePlane lane target := by
  rw [evolve_life_stripe,ColumnProfile.dilate_preimage t target spacing]

/-- Exact image of one HighLife step from the striped sector. The
least source is obtained by dilating the vertical target by one. -/
theorem highLife_stripe_image (lane : Fin 2) (target : Int → Bool) :
    (∃ line, step highLife (stripePlane lane line) = uniformPlane target) ↔
      CausalColumnSeam.NoShortHoles target := by
  rw [← CausalColumnSeam.closing_iff_no_short_holes,← CausalColumnSeam.erosion_range]
  constructor
  · rintro ⟨line,same⟩
    change step (planarRule true) (stripePlane lane line) = _ at same
    rw [step_stripe] at same
    exact ⟨line,uniformPlane_injective same⟩
  · rintro ⟨line,rfl⟩
    refine ⟨line,?_⟩
    exact step_stripe true lane line

theorem highLife_stripe_compile (lane : Fin 2) (target : Int → Bool)
    (spacing : CausalColumnSeam.NoShortHoles target) :
    step highLife (stripePlane lane (CausalColumnSeam.dilateColumn target)) = uniformPlane target := by
  change step (planarRule true) _ = _
  rw [step_stripe,if_pos rfl,(CausalColumnSeam.closing_iff_no_short_holes target).mpr spacing]

theorem erode_live_interval (t : Nat) (lo hi : Int) :
    ColumnProfile.erode t (liveInterval lo hi) = liveInterval (lo+t) (hi-t) := by
  funext y
  apply Bool.eq_iff_iff.mpr
  simp only [ColumnProfile.erode_exact,liveInterval,decide_eq_true_eq]
  constructor
  · intro all
    have left := all (y-(t : Int)) (Int.le_refl _) (by omega)
    have right := all (y+(t : Int)) (by omega) (Int.le_refl _)
    omega
  · intro allowed j left right
    omega

theorem evolve_stripe_interval (lane : Fin 2) (lo hi : Int) (t : Nat) :
    evolve life t (stripePlane lane (liveInterval lo hi)) =
      stripePlane lane (liveInterval (lo+t) (hi-t)) := by
  rw [evolve_life_stripe,erode_live_interval]

/-- A deterministic reader that can only ask whether a source address is
dead must inspect every address in the interval on the fully live stripe. -/
theorem stripe_life_point_lower (query : BlockQuery) (lane : Fin 2) (t : Nat) (y : Int)
    (correct : ∀ holes : Int → Bool, query.run holes =
      evolve life t (stripePlane lane (fun j => !(holes j))) (lane.val,y)) :
    2*t+1 ≤ query.deadTrace.length := by
  have read (holes : Int → Bool) : query.run holes = ColumnProfile.erode t (fun j => !(holes j)) y := by
    rw [correct,evolve_life_stripe,stripePlane_read]
  have full : query.run (fun _ => false) = true := by
    rw [read,ColumnProfile.erode_exact]
    intros
    rfl
  have necessary (pos : Int) (lo : y-(t : Int) ≤ pos) (hi : pos ≤ y+(t : Int)) :
      pos ∈ query.deadTrace := by
    by_cases known : pos ∈ query.deadTrace
    · exact known
    · have clear (j : Int) (member : j ∈ query.deadTrace) : decide (j = pos) = false := by
        apply decide_eq_false
        intro same
        exact known (same ▸ member)
      have stayed := query.deadTrace_sound (fun j => decide (j = pos)) clear
      rw [full,read,ColumnProfile.erode_exact] at stayed
      have impossible := stayed pos lo hi
      simp at impossible
  let positions := (List.finRange (2*t+1)).map (fun k => y-(t : Int)+k.val)
  have distinct : positions.Nodup := by
    apply List.pairwise_map.mpr
    apply (finRange_distinct _).imp
    intro a b ne same
    exact ne (Fin.ext (by omega))
  have covered (pos : Int) (member : pos ∈ positions) : pos ∈ query.deadTrace := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp member
    have size := k.isLt
    exact necessary _ (by omega) (by omega)
  simpa only [positions,List.length_map,List.length_finRange] using
    nodup_length_of_subset positions query.deadTrace distinct covered

end CVLab.PeriodicColumns

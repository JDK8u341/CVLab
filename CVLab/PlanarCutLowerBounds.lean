import CVLab.PlanarTemporalCut
import CVLab.PlanarFrontDegree

namespace CVLab

private def flipX (p : Point) : Point := (-p.1,p.2)
private def flipDiagonal (p : Point) : Point := (p.2,p.1)
private def flipAntiDiagonal (p : Point) : Point := (-p.2,-p.1)

private theorem evolve_reindex (rule : Rule) (transform : Point → Point)
    (addition : ∀ p d, transform (add p d) = add (transform p) (transform d))
    (offsets : (moore.map transform).Perm moore) (time : Nat) (input : Config) :
    evolve rule time (input ∘ transform) = evolve rule time input ∘ transform := by
  induction time with
  | zero => rfl
  | succ time ih =>
    rw [evolve,evolve,ih]
    funext center
    have counts : neighborCount (evolve rule time input ∘ transform) center =
        neighborCount (evolve rule time input) (transform center) := by
      unfold neighborCount
      simpa only [List.filter_map,List.length_map,Function.comp_apply,addition] using
        (offsets.filter (fun d => evolve rule time input (add (transform center) d))).length_eq
    simp [step,Function.comp_apply,counts]

private theorem front_through_symmetry (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (transform : Point → Point) (inverse : ∀ site, transform (transform site) = site)
    (addition : ∀ p d, transform (add p d) = add (transform p) (transform d))
    (offsets : (moore.map transform).Perm moore) (time : Nat) (center site : Point)
    (front : (transform site).1 = (transform center).1+time)
    (vertical : (transform center).2-time ≤ (transform site).2 ∧ (transform site).2 ≤ (transform center).2+time) :
    ∃ first second : Config,
      (∀ other, other ≠ site → first other = second other) ∧
      evolve rule time first center = true ∧ evolve rule time second center = false := by
  have listed := (mem_planarFrontSites time ((transform center).1+time) (transform center).2
    (transform site)).mpr ⟨front,vertical⟩
  obtain ⟨one,two,agree,hits,misses⟩ := planar_front_site_essential rule supported time (transform center) _ listed
  refine ⟨finitePattern one ∘ transform,finitePattern two ∘ transform,?_,?_,?_⟩
  · intro other different
    exact agree _ (fun same => different (by simpa only [inverse] using congrArg transform same))
  · exact (congrFun (evolve_reindex rule transform addition offsets time _) center).trans hits
  · exact (congrFun (evolve_reindex rule transform addition offsets time _) center).trans misses

/-- Every cell on the perimeter of the backwards square has a one-cell
    witness. Each of the four sides follows from the leading-edge witness. -/
theorem planar_perimeter_essential (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (time : Nat) (center site : Point) (inside : within time center site)
    (boundary : site.1 = center.1+time ∨ site.1 = center.1-time ∨
      site.2 = center.2+time ∨ site.2 = center.2-time) :
    ∃ first second : Config,
      (∀ other, other ≠ site → first other = second other) ∧
      evolve rule time first center = true ∧ evolve rule time second center = false := by
  have flipInvolutive (p : Point) : flipX (flipX p) = p := by cases p; simp [flipX]
  have flipAdd (p d : Point) : flipX (add p d) = add (flipX p) (flipX d) := by
    simp [flipX,add,Int.neg_add]
  have diagInvolutive (p : Point) : flipDiagonal (flipDiagonal p) = p := by cases p; rfl
  have diagAdd (p d : Point) : flipDiagonal (add p d) = add (flipDiagonal p) (flipDiagonal d) := rfl
  have antiInvolutive (p : Point) : flipAntiDiagonal (flipAntiDiagonal p) = p := by cases p; simp [flipAntiDiagonal]
  have antiAdd (p d : Point) : flipAntiDiagonal (add p d) = add (flipAntiDiagonal p) (flipAntiDiagonal d) := by
    simp [flipAntiDiagonal,add,Int.neg_add]
  rcases boundary with right | left | upper | lower
  · exact front_through_symmetry rule supported id (fun _ => rfl) (fun _ _ => rfl)
      (by simp) time center site right ⟨inside.2.2.1,inside.2.2.2⟩
  · apply front_through_symmetry rule supported flipX flipInvolutive flipAdd (by decide +kernel) time center site
    · simp only [flipX]; omega
    · exact ⟨inside.2.2.1,inside.2.2.2⟩
  · exact front_through_symmetry rule supported flipDiagonal diagInvolutive diagAdd (by decide +kernel)
      time center site upper ⟨inside.1,inside.2.1⟩
  · apply front_through_symmetry rule supported flipAntiDiagonal antiInvolutive antiAdd (by decide +kernel) time center site
    · simp only [flipAntiDiagonal]; omega
    · simp only [flipAntiDiagonal]; omega

private def innerRow (time : Nat) (center : Point) (y : Int) : List Point :=
  (List.range (2*time-1)).map fun (index : Nat) => (center.1-time+1+(index : Int),y)

private theorem mem_innerRow {time : Nat} {center site : Point} {y : Int} (positive : 0 < time) :
    site ∈ innerRow time center y ↔ center.1-time < site.1 ∧ site.1 < center.1+time ∧ site.2 = y := by
  simp only [innerRow,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨index,small,rfl⟩
    simp only [Prod.fst,Prod.snd]
    exact ⟨by omega,by omega,trivial⟩
  · rintro ⟨lower,upper,height⟩
    refine ⟨(site.1-(center.1-time+1)).toNat,by omega,?_⟩
    apply Prod.ext <;> simp only [Prod.fst,Prod.snd] <;> omega

private theorem innerRow_nodup (time : Nat) (center : Point) (y : Int) :
    (innerRow time center y).Nodup := by
  unfold innerRow
  apply List.pairwise_map.mpr
  apply List.nodup_range.imp
  intro a b different same
  have eq := congrArg Prod.fst same
  simp only [Prod.fst] at eq
  omega

def planarPerimeter (time : Nat) (center : Point) : List Point :=
  if time = 0 then [center] else
    planarFrontSites time (center.1+time) center.2 ++ planarFrontSites time (center.1-time) center.2 ++
      innerRow time center (center.2+time) ++ innerRow time center (center.2-time)

private theorem perimeter_spec (time : Nat) (center site : Point) :
    site ∈ planarPerimeter time center ↔ within time center site ∧
      (site.1 = center.1+time ∨ site.1 = center.1-time ∨ site.2 = center.2+time ∨ site.2 = center.2-time) := by
  cases time with
  | zero =>
    simp only [planarPerimeter,if_true,List.mem_singleton,Int.ofNat_zero,Int.add_zero,Int.sub_zero]
    constructor
    · rintro rfl
      omega
    · rintro ⟨_,_⟩
      apply Prod.ext <;> omega
  | succ time =>
    simp only [planarPerimeter,Nat.succ_ne_zero,if_false,List.mem_append,mem_planarFrontSites,
      mem_innerRow (Nat.succ_pos time)]
    constructor <;> omega

theorem planarPerimeter_nodup (time : Nat) (center : Point) : (planarPerimeter time center).Nodup := by
  cases time with
  | zero => simp [planarPerimeter]
  | succ time =>
    simp only [planarPerimeter,Nat.succ_ne_zero,if_false,List.Nodup,List.pairwise_append]
    refine ⟨⟨⟨planarFrontSites_nodup ..,planarFrontSites_nodup ..,?_⟩,innerRow_nodup ..,?_⟩,
      innerRow_nodup ..,?_⟩
    all_goals
      intro p first q second same
      subst q
      simp only [List.mem_append,mem_planarFrontSites,mem_innerRow (Nat.succ_pos time)] at first second
      omega

theorem planarPerimeter_length (time : Nat) (center : Point) :
    (planarPerimeter time center).length = if time = 0 then 1 else 8*time := by
  cases time with
  | zero => rfl
  | succ time =>
    simp only [planarPerimeter,Nat.succ_ne_zero,if_false,List.length_append,planarFrontSites_length,
      innerRow,List.length_map,List.length_range]
    omega

/-- Any coordinate projection that preserves every suffix at the target
    must include the entire perimeter. For positive time this is 8t cells. -/
theorem planar_singleCut_size_lower (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (time : Nat) (center : Point) (cells : List Point)
    (sufficient : SufficientCut rule [(time,center)] (· ∈ cells)) :
    (if time = 0 then 1 else 8*time) ≤ cells.length := by
  rw [← planarPerimeter_length time center]
  apply nodup_length_of_subset _ _ (planarPerimeter_nodup time center)
  intro site member
  by_cases included : site ∈ cells
  · exact included
  have ⟨inside,boundary⟩ := (perimeter_spec time center site).mp member
  obtain ⟨one,two,agree,hits,misses⟩ := planar_perimeter_essential rule supported time center site inside boundary
  have results := sufficient one two (fun other listed => agree other (fun same => included (same ▸ listed)))
    (time,center) List.mem_cons_self
  simp [hits,misses] at results

end CVLab

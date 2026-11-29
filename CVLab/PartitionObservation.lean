import CVLab.NeighborSignatures
import CVLab.Locality

namespace CVLab

private def interiorOffsets (outside : Point → Bool) (p : Point) : List Point :=
  moore.filter fun d => !outside (add p d)

def interiorCapacity (outside : Point → Bool) (p : Point) : Nat :=
  (interiorOffsets outside p).length

private theorem count_interiorOffsets (outside : Point → Bool) (inside : Config) (p : Point) :
    maskedNeighborCount (fun q => !outside q) inside p =
      ((interiorOffsets outside p).filter fun d => inside (add p d)).length := by
  simp [maskedNeighborCount, interiorOffsets, Bool.and_comm]

private theorem filter_take_of_nodup {α : Type} [DecidableEq α]
    (sites : List α) (distinct : sites.Nodup) (k : Nat) :
    sites.filter (fun q => decide (q ∈ sites.take k)) = sites.take k := by
  have full := List.take_append_drop k sites
  have separate : ∀ q ∈ sites.take k, ∀ r ∈ sites.drop k, q ≠ r :=
    (List.pairwise_append.mp (full.symm ▸ distinct)).2.2
  calc
    sites.filter (fun q => decide (q ∈ sites.take k)) =
        (sites.take k ++ sites.drop k).filter (fun q => decide (q ∈ sites.take k)) :=
      congrArg (List.filter _) full.symm
    _ = sites.take k := by
      rw [List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
      · intro q inDrop inTake
        exact separate q (of_decide_eq_true inTake) q inDrop rfl
      · intro q inTake
        exact decide_eq_true inTake

private def countProbe (p : Point) (alive : Bool) (offsets : List Point) : Config :=
  fun q => if q = p then alive else decide (sub q p ∈ offsets)

private theorem countProbe_neighbor (p d : Point) (alive : Bool) (offsets : List Point) (member : d ∈ moore) :
    countProbe p alive offsets (add p d) = decide (d ∈ offsets) := by
  have cancel : sub (add p d) p = d := by
    apply Prod.ext <;> simp [add, sub] <;> omega
  have distinct : add p d ≠ p := by
    intro equal
    rw [equal, show sub p p = (0, 0) by simp [sub]] at cancel
    rw [← cancel] at member
    exact (by decide : (0, 0) ∉ moore) member
  simp [countProbe, distinct, cancel]

private theorem choose_interior (outside : Point → Bool) (p : Point) (alive : Bool)
    (k : Fin (interiorCapacity outside p + 1)) :
    ∃ inside : Config, inside p = alive ∧ maskedNeighborCount (fun q => !outside q) inside p = k.val := by
  let sites := interiorOffsets outside p
  let inside := countProbe p alive (sites.take k.val)
  have distinct : sites.Nodup := List.Sublist.nodup (List.filter_sublist) (by decide : moore.Nodup)
  have filtered : sites.filter (fun d => inside (add p d)) = sites.take k.val := by
    rw [← filter_take_of_nodup sites distinct k.val]
    apply List.filter_congr
    intro d present
    have measured := countProbe_neighbor p d alive (sites.take k.val) (List.mem_filter.mp present).1
    exact measured.trans (Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]))
  refine ⟨inside, by simp [inside, countProbe], ?_⟩
  rw [count_interiorOffsets]
  change (sites.filter fun d => inside (add p d)).length = k.val
  rw [filtered, List.length_take_of_le (Nat.le_of_lt_succ k.isLt)]

/-- A fragment's response to a center bit and every attainable interior neighbor count. -/
def partitionResponse (rule : Rule) (outside : Point → Bool) (fragment : Config) (p : Point)
    (alive : Bool) (count : Fin (interiorCapacity outside p + 1)) : Bool :=
  rule alive (maskedNeighborCount outside fragment p + count.val)

private theorem partition_step (rule : Rule) (outside : Point → Bool) (fragment inside : Config)
    (p : Point) (internal : outside p = false) :
    step rule (selectSites outside fragment inside) p =
      rule (inside p) (maskedNeighborCount outside fragment p +
        maskedNeighborCount (fun q => !outside q) inside p) := by
  simp only [step, neighborCount_select, selectSites, internal, Bool.false_eq_true, if_false]

theorem partition_contextual_at_iff_response (rule : Rule) (outside : Point → Bool) (a b : Config)
    (p : Point) (internal : outside p = false) :
    (∀ inside, step rule (selectSites outside a inside) p = step rule (selectSites outside b inside) p) ↔
    partitionResponse rule outside a p = partitionResponse rule outside b p := by
  constructor
  · intro same
    funext alive count
    obtain ⟨inside, center, measured⟩ := choose_interior outside p alive count
    simpa only [partition_step _ _ _ _ _ internal, center, measured, partitionResponse] using same inside
  · intro responses inside
    have bound : maskedNeighborCount (fun q => !outside q) inside p ≤ interiorCapacity outside p := by
      rw [count_interiorOffsets]
      exact List.length_filter_le _ _
    let count : Fin (interiorCapacity outside p + 1) := ⟨_, Nat.lt_succ_of_le bound⟩
    simpa only [partition_step _ _ _ _ _ internal, partitionResponse] using
      congrFun (congrFun responses (inside p)) count

/-- An arbitrary spatial partition has an exact one-step interface given by local response tables. -/
theorem partition_contextual_iff_responses (rule : Rule) (outside : Point → Bool) (a b : Config)
    (sites : List Point) (internal : ∀ p ∈ sites, outside p = false) :
    (∀ inside p, p ∈ sites → step rule (selectSites outside a inside) p =
      step rule (selectSites outside b inside) p) ↔
    (∀ p ∈ sites, partitionResponse rule outside a p = partitionResponse rule outside b p) := by
  constructor
  · intro same p present
    exact (partition_contextual_at_iff_response rule outside a b p (internal p present)).mp
      (fun inside => same inside p present)
  · intro same inside p present
    exact (partition_contextual_at_iff_response rule outside a b p (internal p present)).mpr (same p present) inside

/-- Local response certificates compose when replacing finitely many owned slots at once. -/
theorem slot_responses_preserve_step {Slot : Type} [DecidableEq Slot] (rule : Rule)
    (owner : Point → Option Slot) (background : Config) (a b : Slot → Config) (replace : List Slot)
    (p : Point) (observed : ∀ i ∈ replace, owner p ≠ some i)
    (checks : ∀ i ∈ replace,
      partitionResponse rule (fun q => decide (owner q = some i)) (a i) p =
        partitionResponse rule (fun q => decide (owner q = some i)) (b i) p) :
    step rule (ConstraintSystem.fill owner background a) p =
      step rule (ConstraintSystem.fill owner background (fun i => if i ∈ replace then b i else a i)) p := by
  induction replace with
  | nil => simp
  | cons slot rest ih =>
    let updated := fun i => if i ∈ rest then b i else a i
    have tail := ih (fun i hi => observed i (List.mem_cons_of_mem slot hi))
      (fun i hi => checks i (List.mem_cons_of_mem slot hi))
    let mask := fun q => decide (owner q = some slot)
    have here : partitionResponse rule mask (updated slot) p = partitionResponse rule mask (b slot) p := by
      by_cases present : slot ∈ rest
      · simp only [updated, if_pos present]
      · simpa only [updated, if_neg present] using checks slot (List.mem_cons_self)
    have before : selectSites mask (updated slot) (ConstraintSystem.fill owner background updated) =
        ConstraintSystem.fill owner background updated := by
      funext q
      cases owns : owner q with
      | none => simp [selectSites, mask, owns]
      | some i => by_cases same : i = slot <;> simp [selectSites, mask, ConstraintSystem.fill, owns, same]
    have after : selectSites mask (b slot) (ConstraintSystem.fill owner background updated) =
        ConstraintSystem.fill owner background (fun i => if i ∈ slot :: rest then b i else a i) := by
      funext q
      cases owns : owner q with
      | none => simp [selectSites, mask, ConstraintSystem.fill, owns]
      | some i => by_cases same : i = slot <;> simp [selectSites, mask, ConstraintSystem.fill, owns, same, updated]
    have inside : mask p = false := decide_eq_false (observed slot List.mem_cons_self)
    have current := (partition_contextual_at_iff_response rule mask (updated slot) (b slot) p inside).mpr
      here (ConstraintSystem.fill owner background updated)
    rw [before, after] at current
    exact tail.trans current

def exteriorCapacity (outside : Point → Bool) (p : Point) : Nat :=
  maskedNeighborCount outside (fun _ => true) p

private theorem count_le_exteriorCapacity (outside : Point → Bool) (fragment : Config) (p : Point) :
    maskedNeighborCount outside fragment p ≤ exteriorCapacity outside p := by
  simpa only [maskedNeighborCount, exteriorCapacity, Bool.and_true, List.filter_filter, Bool.and_comm] using
    (List.length_filter_le (fun d => fragment (add p d)) (moore.filter fun d => outside (add p d)))

private theorem capacity_sum (outside : Point → Bool) (p : Point) :
    exteriorCapacity outside p + interiorCapacity outside p = 8 := by
  have sum := neighborCount_select outside (fun _ => true) (fun _ => true) p
  have allTrue : selectSites outside (fun _ => true) (fun _ => true) = fun _ => true := by
    funext q
    simp [selectSites]
  rw [allTrue, count_interiorOffsets] at sum
  have full : (interiorOffsets outside p).filter (fun _ => true) = interiorOffsets outside p :=
    List.filter_eq_self.mpr (by simp)
  rw [full] at sum
  simpa [neighborCount, interiorCapacity, exteriorCapacity, moore] using sum.symm

private theorem exterior_response_iff_count_of_separation (rule : Rule)
    (outside : Point → Bool) (a b : Config) (p : Point) (limit : Nat) (small : exteriorCapacity outside p ≤ limit)
    (separates : ∀ i j : Fin (limit + 1), (∀ (alive : Bool) (k : Fin (9 - limit)),
      rule alive (i.val + k.val) = rule alive (j.val + k.val)) → i = j) :
    partitionResponse rule outside a p = partitionResponse rule outside b p ↔
      maskedNeighborCount outside a p = maskedNeighborCount outside b p := by
  constructor
  · intro same
    let left : Fin (limit + 1) := ⟨_, Nat.lt_succ_of_le (Nat.le_trans (count_le_exteriorCapacity outside a p) small)⟩
    let right : Fin (limit + 1) := ⟨_, Nat.lt_succ_of_le (Nat.le_trans (count_le_exteriorCapacity outside b p) small)⟩
    apply congrArg Fin.val (separates left right ?_)
    intro alive k
    have sum := capacity_sum outside p
    let count : Fin (interiorCapacity outside p + 1) := ⟨k.val, by have := k.isLt; omega⟩
    exact congrFun (congrFun same alive) count
  · intro counts
    funext alive k
    simp only [partitionResponse, counts]

theorem life_exterior_response_iff_count (outside : Point → Bool) (a b : Config) (p : Point)
    (small : exteriorCapacity outside p ≤ 4) :
    partitionResponse life outside a p = partitionResponse life outside b p ↔
      maskedNeighborCount outside a p = maskedNeighborCount outside b p :=
  exterior_response_iff_count_of_separation life outside a b p 4 small (by decide +kernel)

theorem highLife_exterior_response_iff_count (outside : Point → Bool) (a b : Config) (p : Point)
    (small : exteriorCapacity outside p ≤ 6) :
    partitionResponse highLife outside a p = partitionResponse highLife outside b p ↔
      maskedNeighborCount outside a p = maskedNeighborCount outside b p :=
  exterior_response_iff_count_of_separation highLife outside a b p 6 small (by decide +kernel)

private def quadrantExterior (p : Point) : Bool := decide (p.1 < 0 ∨ p.2 < 0)

private def cornerFour (p : Point) : Bool := decide (p ∈ [(0,-1), (1,-1), (-1,0), (-1,1)])

private def cornerFive (p : Point) : Bool := cornerFour p || decide (p = (-1,-1))

/-- At a quadrant corner, exterior counts four and five are interchangeable in Life and distinguishable in HighLife. -/
theorem quadrant_corner_life_highLife_response :
    exteriorCapacity quadrantExterior (0,0) = 5 ∧
    maskedNeighborCount quadrantExterior cornerFour (0,0) = 4 ∧
    maskedNeighborCount quadrantExterior cornerFive (0,0) = 5 ∧
    (∀ inside, step life (selectSites quadrantExterior cornerFour inside) (0,0) =
      step life (selectSites quadrantExterior cornerFive inside) (0,0)) ∧
    (∃ inside, step highLife (selectSites quadrantExterior cornerFour inside) (0,0) = false ∧
      step highLife (selectSites quadrantExterior cornerFive inside) (0,0) = true) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · apply (partition_contextual_at_iff_response life quadrantExterior cornerFour cornerFive (0,0) rfl).mpr
    funext alive count
    exact (by decide +kernel : ∀ alive count,
      partitionResponse life quadrantExterior cornerFour (0,0) alive count =
        partitionResponse life quadrantExterior cornerFive (0,0) alive count) alive count
  · exact ⟨fun p => decide (p = (1,0)), by decide +kernel, by decide +kernel⟩

private theorem quadrant_life_first_step_agrees (inside : Config) (p : Point)
    (px : 0 ≤ p.1) (py : 0 ≤ p.2) :
    step life (selectSites quadrantExterior cornerFour inside) p =
      step life (selectSites quadrantExterior cornerFive inside) p := by
  by_cases corner : p = (0,0)
  · subst p
    obtain ⟨_, _, _, oneStep, _⟩ := quadrant_corner_life_highLife_response
    exact oneStep inside
  · apply step_local life
    intro q near
    have away : q ≠ (-1,-1) := by
      intro diagonal
      subst q
      apply corner
      unfold within at near
      apply Prod.ext <;> simp only <;> omega
    simp [selectSites, cornerFive, away]

/-- Universal one-step agreement throughout the quadrant can break on the next autonomous update. -/
theorem quadrant_corner_life_two_step_separation :
    (∀ n < 2, ∀ inside p, 0 ≤ p.1 → 0 ≤ p.2 →
      evolve life n (selectSites quadrantExterior cornerFour inside) p =
        evolve life n (selectSites quadrantExterior cornerFive inside) p) ∧
    evolve life 2 (selectSites quadrantExterior cornerFour (fun _ => false)) (0,0) = false ∧
    evolve life 2 (selectSites quadrantExterior cornerFive (fun _ => false)) (0,0) = true := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro n early inside p px py
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · simp [evolve, selectSites, quadrantExterior, Int.not_lt.mpr px, Int.not_lt.mpr py]
  · exact quadrant_life_first_step_agrees inside p px py

private def twoCellExterior (p : Point) : Bool := decide (p ≠ (0,0) ∧ p ≠ (1,0))

/-- With only one interior neighbor, HighLife's one-step interface can identify distinct exterior counts. -/
theorem highLife_seven_exterior_count_collision :
    exteriorCapacity twoCellExterior (0,0) = 7 ∧
    maskedNeighborCount twoCellExterior (fun _ => false) (0,0) = 0 ∧
    maskedNeighborCount twoCellExterior cornerFour (0,0) = 4 ∧
    (∀ inside, step highLife (selectSites twoCellExterior (fun _ => false) inside) (0,0) =
      step highLife (selectSites twoCellExterior cornerFour inside) (0,0)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  apply (partition_contextual_at_iff_response highLife twoCellExterior (fun _ => false) cornerFour (0,0) rfl).mpr
  funext alive count
  exact (by decide +kernel : ∀ alive count,
    partitionResponse highLife twoCellExterior (fun _ => false) (0,0) alive count =
      partitionResponse highLife twoCellExterior cornerFour (0,0) alive count) alive count

end CVLab

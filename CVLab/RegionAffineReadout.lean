import CVLab.OverlappingAffineReadout
import CVLab.PatchFeedback

namespace CVLab

@[nospecialize] def regionUnion {α : Type} [BEq α] (left right : List α) : List α :=
  left ++ right.filter (fun p => !left.contains p)

@[simp] theorem mem_regionUnion {α : Type} [BEq α] [LawfulBEq α] (left right : List α) (p : α) :
    p ∈ regionUnion left right ↔ p ∈ left ∨ p ∈ right := by
  simp only [regionUnion,List.mem_append,List.mem_filter,Bool.not_eq_true',List.contains_eq_mem]
  by_cases yes : p ∈ left <;> simp [yes]

private theorem contains_regionUnion {α : Type} [BEq α] [LawfulBEq α] (a b : List α) (p : α) :
    (regionUnion a b).contains p = (a.contains p || b.contains p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,List.contains_iff_mem,mem_regionUnion]

theorem regionUnion_assoc {α : Type} [BEq α] [LawfulBEq α] (a b c : List α) :
    regionUnion (regionUnion a b) c = regionUnion a (regionUnion b c) := by
  have filterTwice : (c.filter fun p => !(regionUnion a b).contains p) =
      ((c.filter fun p => !b.contains p).filter fun p => !a.contains p) := by
    rw [List.filter_filter]
    congr 1
    funext p
    rw [contains_regionUnion]
    cases a.contains p <;> cases b.contains p <;> rfl
  simp only [regionUnion,List.filter_append,List.append_assoc] at filterTwice ⊢
  rw [filterTwice]

/-- Removing the same addresses from both sides commutes with the ordered
union. A retained address keeps its original position relative to others. -/
theorem regionUnion_filter {α : Type} [BEq α] [LawfulBEq α] (left right : List α) (keep : α → Bool) :
    (regionUnion left right).filter keep = regionUnion (left.filter keep) (right.filter keep) := by
  simp only [regionUnion,List.filter_append,List.filter_filter]
  apply congrArg (left.filter keep ++ ·)
  apply List.filter_congr
  intro point _
  have h : (left.filter keep).contains point = (left.contains point && keep point) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem,List.mem_filter,Bool.and_eq_true]
  rw [h]
  cases left.contains point <;> cases keep point <;> rfl

private theorem append_distinct_regions {α : Type} (left right : List α) (lo : left.Nodup) (hi : right.Nodup)
    (separate : ∀ p ∈ left, p ∉ right) : (left++right).Nodup := by
  induction left with
  | nil => exact hi
  | cons p more ih =>
    have h := List.nodup_cons.mp lo
    apply List.nodup_cons.mpr
    constructor
    · intro either
      exact (List.mem_append.mp either).elim h.1 (separate p List.mem_cons_self)
    · exact ih h.2 (fun q present => separate q (List.mem_cons_of_mem _ present))

theorem regionUnion_distinct {α : Type} [BEq α] [LawfulBEq α] (left right : List α)
    (lo : left.Nodup) (hi : right.Nodup) :
    (regionUnion left right).Nodup := by
  apply append_distinct_regions left _ lo (hi.filter _)
  intro p known impossible
  have flag := (List.mem_filter.mp impossible).2
  rw [List.contains_iff_mem.mpr known,Bool.not_true] at flag
  cases flag

private theorem partition_length {α : Type} (items : List α) (allow : α → Bool) :
    (items.filter fun x => !allow x).length + (items.filter allow).length = items.length := by
  induction items with
  | nil => rfl
  | cons next tail ih =>
    cases flag : allow next <;> simp [List.filter_cons,flag] <;> omega

theorem regionUnion_length (left right meet : List Point) (hi : right.Nodup) (both : meet.Nodup)
    (exactMeet : ∀ p, p ∈ meet ↔ p ∈ left ∧ p ∈ right) :
    (regionUnion left right).length+meet.length = left.length+right.length := by
  let hits := right.filter left.contains
  have found (p : Point) : p ∈ hits ↔ p ∈ meet := by
    simp only [hits,List.mem_filter,List.contains_iff_mem,exactMeet,and_comm]
  have size : hits.length = meet.length := Nat.le_antisymm
    (nodup_length_of_subset hits meet (hi.filter _) (fun p => (found p).mp))
    (nodup_length_of_subset meet hits both (fun p => (found p).mpr))
  have add := partition_length right left.contains
  change (right.filter fun p => !left.contains p).length+hits.length = right.length at add
  rw [size] at add
  simp only [regionUnion,List.length_append]
  omega

def regionDepends {α : Type} (sites : List α) (accept : (α → Bool) → Bool) : Prop :=
  ∀ a b, (∀ p ∈ sites, a p = b p) → accept a = accept b

def xorPlane (a b : Config) : Config := fun p => Bool.xor (a p) (b p)

def regionRigid (sites : List Point) (accept : Config → Bool) : Prop :=
  ∀ delta, (∀ seed, accept (xorPlane seed delta) = accept seed) → ∀ p ∈ sites, delta p = false

def compatibleRegions {α : Type} (left right : List α) (a b : α → Bool) : Prop :=
  ∀ p, p ∈ left → p ∈ right → a p = b p

@[nospecialize] def pasteRegion {α : Type} [DecidableEq α] (left : List α) (a b : α → Bool) : α → Bool :=
  fun p => if p ∈ left then a p else b p

theorem pasteRegion_left {α : Type} [DecidableEq α] (left : List α) (a b : α → Bool) (p : α) (inside : p ∈ left) :
    pasteRegion left a b p = a p := by simp only [pasteRegion,if_pos inside]

theorem pasteRegion_right {α : Type} [DecidableEq α] {left right : List α} {a b : α → Bool}
    (agrees : compatibleRegions left right a b) (p : α) (inside : p ∈ right) : pasteRegion left a b p = b p := by
  by_cases inLeft : p ∈ left
  · rw [pasteRegion_left left a b p inLeft,agrees p inLeft inside]
  · simp only [pasteRegion,if_neg inLeft]

theorem pasteRegion_accepts {α : Type} [DecidableEq α] {left right : List α} {f g : (α → Bool) → Bool}
    (lo : regionDepends left f) (hi : regionDepends right g)
    {a b : α → Bool} (goodA : f a = true) (goodB : g b = true) (same : compatibleRegions left right a b) :
    (f (pasteRegion left a b) && g (pasteRegion left a b)) = true := by
  rw [lo _ a (pasteRegion_left left a b),hi _ b (pasteRegion_right same),goodA,goodB]
  rfl

theorem regionDepends_and {α : Type} [BEq α] [LawfulBEq α] {left right : List α} {f g : (α → Bool) → Bool}
    (lo : regionDepends left f) (hi : regionDepends right g) :
    regionDepends (regionUnion left right) (fun s => f s && g s) := by
  intro a b same
  change (f a && g a) = (f b && g b)
  rw [lo a b (fun p known => same p ((mem_regionUnion ..).mpr (Or.inl known))),
    hi a b (fun p known => same p ((mem_regionUnion ..).mpr (Or.inr known)))]

theorem xorPlane_twice (a b : Config) : xorPlane (xorPlane a b) b = a := by
  funext p
  simp only [xorPlane,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

private theorem regionPeriod_iff_forward (f : Config → Bool) (delta : Config)
    (forward : ∀ s, f s = true → f (xorPlane s delta) = true) :
    ∀ s, f (xorPlane s delta) = f s := by
  intro s
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun accepted => by simpa only [xorPlane_twice] using forward (xorPlane s delta) accepted,forward s⟩

/-- Joint acceptance preserves rigidity when every accepted assignment
    on either side can be extended across the physical intersection. -/
theorem regionRigid_join {left right : List Point} {f g : Config → Bool}
    (lo : regionDepends left f) (hi : regionDepends right g)
    (loRigid : regionRigid left f) (hiRigid : regionRigid right g)
    (extendL : ∀ a, f a = true → ∃ b, g b = true ∧ compatibleRegions left right a b)
    (extendR : ∀ b, g b = true → ∃ a, f a = true ∧ compatibleRegions left right a b) :
    regionRigid (regionUnion left right) (fun s => f s && g s) := by
  intro delta stable
  have moves (a b) (goodA : f a = true) (goodB : g b = true) (same : compatibleRegions left right a b) :
      f (xorPlane a delta) = true ∧ g (xorPlane b delta) = true := by
    let together := pasteRegion left a b
    have joint : (f together && g together) = true := pasteRegion_accepts lo hi goodA goodB same
    have after : (f (xorPlane together delta) && g (xorPlane together delta)) = true :=
      (stable together).trans joint
    have first := lo (xorPlane together delta) (xorPlane a delta) (fun p known =>
      congrArg (fun bit => Bool.xor bit (delta p)) (pasteRegion_left left a b p known))
    have second := hi (xorPlane together delta) (xorPlane b delta) (fun p known =>
      congrArg (fun bit => Bool.xor bit (delta p)) (pasteRegion_right same p known))
    rw [first,second] at after
    exact Bool.and_eq_true_iff.mp after
  have leftPeriod := regionPeriod_iff_forward f delta (fun a yes => by
    obtain ⟨b,good,same⟩ := extendL a yes
    exact (moves a b yes good same).1)
  have rightPeriod := regionPeriod_iff_forward g delta (fun b yes => by
    obtain ⟨a,good,same⟩ := extendR b yes
    exact (moves a b good yes same).2)
  intro p comesFrom
  exact ((mem_regionUnion ..).mp comesFrom).elim (loRigid delta leftPeriod p) (hiRigid delta rightPeriod p)

private theorem idxOf_at_distinct (sites : List Point) (distinct : sites.Nodup)
    (i : Nat) (inside : i < sites.length) : sites.idxOf sites[i] = i := by
  induction sites generalizing i with
  | nil => simp at inside
  | cons first rest ih =>
    cases i with
    | zero => simp
    | succ i =>
      have tail : i < rest.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using inside
      have away : first ≠ rest[i] := fun same => (List.nodup_cons.mp distinct).1 (same ▸ List.getElem_mem tail)
      simp only [List.getElem_cons_succ,List.idxOf_cons,beq_iff_eq,cond_eq_if,if_neg away,
        ih (List.nodup_cons.mp distinct).2 i tail]

def packedRegionReadout (sites : List Point) (accept : Config → Bool) (bits : BitVec sites.length) : Bool :=
  accept (decodeSites sites bits.toFin)

theorem packedRegion_encode (sites : List Point) (accept : Config → Bool)
    (depends : regionDepends sites accept) (seed : Config) :
    packedRegionReadout sites accept (BitVec.ofFin (encodeSites sites seed)) = accept seed :=
  depends _ _ (fun _ member => decodeSites_encode_at sites seed member)

private theorem decodeSites_xor (sites : List Point) (a b : BitVec sites.length) :
    decodeSites sites (a ^^^ b).toFin = xorPlane (decodeSites sites a.toFin) (decodeSites sites b.toFin) := by
  funext p
  exact BitVec.getLsbD_xor

theorem packedRegion_noPeriod (sites : List Point) (distinct : sites.Nodup) (accept : Config → Bool)
    (depends : regionDepends sites accept) (rigid : regionRigid sites accept) :
    NoXorPeriod (packedRegionReadout sites accept) := by
  intro bits period
  let shiftBy := decodeSites sites bits.toFin
  have global (s : Config) : accept (xorPlane s shiftBy) = accept s := by
    let captured : BitVec sites.length := BitVec.ofFin (encodeSites sites s)
    let replaced := decodeSites sites captured.toFin
    have fitted : ∀ p ∈ sites, replaced p = s p := by
      intro p member
      exact decodeSites_encode_at sites s member
    have equal := period captured
    rw [packedRegionReadout,packedRegionReadout,decodeSites_xor] at equal
    change accept (xorPlane replaced shiftBy) = accept replaced at equal
    have lhs := depends (xorPlane replaced shiftBy) (xorPlane s shiftBy)
      (fun p member => congrArg (fun v => Bool.xor v (shiftBy p)) (fitted p member))
    rw [lhs,depends replaced s fitted] at equal
    exact equal
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  have fixed := rigid shiftBy global sites[i] (List.getElem_mem inside)
  change bits.getLsbD (sites.idxOf sites[i]) = false at fixed
  rw [idxOf_at_distinct sites distinct i inside] at fixed
  change bits.getLsbD i = (0#sites.length).getLsbD i
  rw [BitVec.getLsbD_zero]
  exact fixed

end CVLab

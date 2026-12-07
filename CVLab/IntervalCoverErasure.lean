import CVLab.IntervalBracketing

namespace CVLab.IntervalCover

variable {before after : Nat → Nat → Prop} {start length erasedStart erasedWidth : Nat}

/-- The selected cached leaves in their original slot order. -/
def cacheLeaves : {s w : Nat} → IntervalCover before s w → List (Nat × Nat)
  | _, _, .leaf _ => []
  | s, w, .cached _ _ => [(s,w)]
  | _, _, .join left right => cacheLeaves left ++ cacheLeaves right

theorem cacheLeaves_within (tree : IntervalCover before start length) {s w : Nat}
    (used : (s,w) ∈ tree.cacheLeaves) : start ≤ s ∧ 0 < w ∧ s+w ≤ start+length := by
  induction tree with
  | leaf => simp [cacheLeaves] at used
  | cached positive _ =>
    simp only [cacheLeaves,List.mem_singleton,Prod.mk.injEq] at used
    obtain ⟨rfl,rfl⟩ := used
    exact ⟨Nat.le_refl _,positive,Nat.le_refl _⟩
  | join left right ihLeft ihRight =>
    rw [cacheLeaves,List.mem_append] at used
    rcases used with fromLeft | fromRight
    · obtain ⟨_,_,_⟩ := ihLeft fromLeft
      exact ⟨by omega,by omega,by omega⟩
    · obtain ⟨_,_,_⟩ := ihRight fromRight
      exact ⟨by omega,by omega,by omega⟩

theorem cacheLeaves_allowed (tree : IntervalCover before start length) {s w : Nat}
    (used : (s,w) ∈ tree.cacheLeaves) : before s w := by
  induction tree with
  | leaf => simp [cacheLeaves] at used
  | cached _ available =>
    simp only [cacheLeaves,List.mem_singleton,Prod.mk.injEq] at used
    obtain ⟨rfl,rfl⟩ := used
    exact available
  | join _ _ ihLeft ihRight =>
    rw [cacheLeaves,List.mem_append] at used
    exact used.elim ihLeft ihRight

/-- A cached leaf with the given start can occur in at most one child. -/
def usesCache (s w : Nat) : {start length : Nat} → IntervalCover before start length → Bool
  | _, _, .leaf _ => false
  | start, length, .cached _ _ => s == start && w == length
  | start, _, .join (left := width) left right =>
    if s < start+width then usesCache s w left else usesCache s w right

theorem usesCache_iff (tree : IntervalCover before start length) (s w : Nat) :
    tree.usesCache s w = true ↔ (s,w) ∈ tree.cacheLeaves := by
  induction tree with
  | leaf => simp [usesCache,cacheLeaves]
  | cached => simp [usesCache,cacheLeaves]
  | @join start leftWidth rightWidth left right ihLeft ihRight =>
    simp only [usesCache,cacheLeaves,List.mem_append]
    by_cases goesLeft : s < start+leftWidth
    · rw [if_pos goesLeft,ihLeft]
      have absent : (s,w) ∉ right.cacheLeaves := fun hit => by
        have bounds := right.cacheLeaves_within hit
        omega
      simp [absent]
    · rw [if_neg goesLeft,ihRight]
      have absent : (s,w) ∉ left.cacheLeaves := fun hit => by
        have bounds := left.cacheLeaves_within hit
        omega
      simp [absent]

/-- Copy the selected plan with certificates for its cached leaves in a new snapshot. -/
def mapCaches : {start length : Nat} → (tree : IntervalCover before start length) →
    (∀ s w, (s,w) ∈ tree.cacheLeaves → after s w) → IntervalCover after start length
  | _, _, .leaf s, _ => .leaf s
  | s, w, .cached positive _, accepts => .cached positive (accepts s w (by simp [cacheLeaves]))
  | _, _, .join left right, accepts =>
    .join (mapCaches left (fun s w used => accepts s w (List.mem_append_left _ used)))
      (mapCaches right (fun s w used => accepts s w (List.mem_append_right _ used)))

theorem mapCaches_cost (tree : IntervalCover before start length)
    (accepts : ∀ s w, (s,w) ∈ tree.cacheLeaves → after s w) (price : Nat → Nat → Nat → Nat) :
    (tree.mapCaches accepts).cost price = tree.cost price := by
  induction tree with
  | leaf => rfl
  | cached => rfl
  | join _ _ ihLeft ihRight => simp only [mapCaches,cost,ihLeft,ihRight]

theorem mapCaches_cacheLeaves (tree : IntervalCover before start length)
    (accepts : ∀ s w, (s,w) ∈ tree.cacheLeaves → after s w) :
    (tree.mapCaches accepts).cacheLeaves = tree.cacheLeaves := by
  induction tree with
  | leaf => rfl
  | cached => rfl
  | join _ _ ihLeft ihRight => simp only [mapCaches,cacheLeaves,ihLeft,ihRight]

/-- Exactly one name is denied, with no change to availability elsewhere. -/
def Erases (before after : Nat → Nat → Prop) (s w : Nat) : Prop :=
  ∀ i j, after i j ↔ before i j ∧ (i,j) ≠ (s,w)

theorem erasure_compatible_iff (tree : IntervalCover before start length)
    (erases : Erases before after erasedStart erasedWidth) :
    (∀ s w, (s,w) ∈ tree.cacheLeaves → after s w) ↔ tree.usesCache erasedStart erasedWidth = false := by
  rw [Bool.eq_false_iff]
  change _ ↔ ¬ tree.usesCache erasedStart erasedWidth = true
  rw [tree.usesCache_iff]
  constructor
  · intro legal used
    exact ((erases erasedStart erasedWidth).mp (legal _ _ used)).2 rfl
  · intro absent s w used
    have different : (s,w) ≠ (erasedStart,erasedWidth) := by
      intro same
      rw [same] at used
      exact absent used
    exact (erases s w).mpr ⟨tree.cacheLeaves_allowed used,different⟩

/-- A minimum's value can be used without materializing a tree for the new type. -/
structure MinimumValue (available : Nat → Nat → Prop) (price : Nat → Nat → Nat → Nat)
    (start length : Nat) where
  value : Nat
  attained : ∃ tree : IntervalCover available start length, tree.cost price = value
  lowerBound : ∀ tree : IntervalCover available start length, value ≤ tree.cost price

theorem MinimumValue.eq_minimum (known : MinimumValue after price start length)
    (computed : Minimum after price start length) : known.value = computed.value := by
  obtain ⟨tree,exactCost⟩ := known.attained
  exact Nat.le_antisymm (computed.exactCost ▸ known.lowerBound computed.tree)
    (exactCost ▸ computed.minimal tree)

def Minimum.valueCertificate (known : Minimum before price start length) :
    MinimumValue before price start length :=
  ⟨known.value,⟨known.tree,known.exactCost.symm⟩,known.minimal⟩

theorem Minimum.lowerBound_afterErase (known : Minimum before price start length)
    (erases : Erases before after erasedStart erasedWidth) (tree : IntervalCover after start length) :
    known.value ≤ tree.cost price := by
  let accepts s w used := ((erases s w).mp (tree.cacheLeaves_allowed used)).1
  have bound := known.minimal (tree.mapCaches accepts)
  rwa [mapCaches_cost] at bound

theorem Minimum.value_eq_afterErase_iff (known : Minimum before price start length)
    (computed : Minimum after price start length) (erases : Erases before after erasedStart erasedWidth) :
    computed.value = known.value ↔
      ∃ plan : IntervalCover before start length, plan.cost price = known.value ∧
        plan.usesCache erasedStart erasedWidth = false := by
  constructor
  · intro same
    let accepts s w used := ((erases s w).mp (computed.tree.cacheLeaves_allowed used)).1
    let plan := computed.tree.mapCaches accepts
    refine ⟨plan,(mapCaches_cost _ accepts _).trans (computed.exactCost.symm.trans same),?_⟩
    apply Bool.eq_false_iff.mpr
    intro used
    have listed := (plan.usesCache_iff _ _).mp used
    rw [mapCaches_cacheLeaves _ accepts] at listed
    exact ((erases _ _).mp (computed.tree.cacheLeaves_allowed listed)).2 rfl
  · rintro ⟨plan,priceEq,safe⟩
    let accepts := (erasure_compatible_iff plan erases).mpr safe
    apply Nat.le_antisymm
    · simpa only [mapCaches_cost,priceEq] using computed.minimal (plan.mapCaches accepts)
    · exact computed.exactCost ▸ known.lowerBound_afterErase erases computed.tree

/-- Probe whether the chosen minimum still certifies the value after erasure.
The runtime path tests only a single descent in the original tree. -/
def Minimum.keepValueAfterErase (known : Minimum before price start length) (s w : Nat)
    (erases : Erases before after s w) : Option (MinimumValue after price start length) :=
  if used : known.tree.usesCache s w = false then
    some ⟨known.value,by
      let accepts := (erasure_compatible_iff known.tree erases).mpr used
      exact ⟨known.tree.mapCaches accepts,(mapCaches_cost known.tree accepts price).trans known.exactCost.symm⟩,
      known.lowerBound_afterErase erases⟩
  else none

@[simp] theorem Minimum.keepValueAfterErase_isSome (known : Minimum before price start length) (s w : Nat)
    (erases : Erases before after s w) :
    (known.keepValueAfterErase s w erases).isSome = !known.tree.usesCache s w := by
  cases used : known.tree.usesCache s w <;> simp [keepValueAfterErase,used]

theorem Minimum.keepValueAfterErase_value (known : Minimum before price start length) (s w : Nat)
    (erases : Erases before after s w) (reused : MinimumValue after price start length)
    (hit : known.keepValueAfterErase s w erases = some reused) : reused.value = known.value := by
  unfold keepValueAfterErase at hit
  split at hit
  · exact congrArg MinimumValue.value (Option.some.inj hit).symm
  · simp at hit

/-- The fallback is evaluated only when the chosen tree needs the erased leaf. -/
def Minimum.valueAfterErase (known : Minimum before price start length) (s w : Nat)
    (erases : Erases before after s w) (fallback : Unit → Minimum after price start length) :
    MinimumValue after price start length × Bool :=
  match known.keepValueAfterErase s w erases with
  | some saved => (saved,true)
  | none => ((fallback ()).valueCertificate,false)

@[simp] theorem Minimum.valueAfterErase_reused (known : Minimum before price start length) (s w : Nat)
    (erases : Erases before after s w) (fallback : Unit → Minimum after price start length) :
    (known.valueAfterErase s w erases fallback).2 = !known.tree.usesCache s w := by
  cases used : known.tree.usesCache s w <;> simp [valueAfterErase,keepValueAfterErase,used]

private def tiePrice (s l r : Nat) : Nat := if s = 1 ∧ l = 1 ∧ r = 1 then 5 else 0

private theorem tie_local_cost (tree : IntervalCover (fun _ _ => False) s w)
    (location : s = 1) (size : w = 2) : tree.cost tiePrice = 5 := by
  subst s
  have single {i j : Nat} (tree : IntervalCover (fun _ _ => False) i j) (size : j = 1) : tree.cost tiePrice = 0 := by
    cases tree with
    | leaf => rfl
    | cached _ impossible => exact impossible.elim
    | join left right =>
      have leftPositive := left.positive
      have rightPositive := right.positive
      omega
  cases tree with
  | leaf => omega
  | cached _ impossible => exact impossible.elim
  | @join _ a b left right =>
    have leftPositive := left.positive
    have rightPositive := right.positive
    have aOne : a = 1 := by omega
    have bOne : b = 1 := by omega
    rw [cost,single left aOne,single right bOne,aOne,bOne]
    decide

/-- The selected minimum may be invalidated while a different bracketing keeps
the same optimum. Even the price within the erased interval can rise. -/
theorem erased_cache_tie :
    ∃ original : Minimum (fun s w => s = 1 ∧ w = 2) tiePrice 0 3,
      original.tree.usesCache 1 2 = true ∧ original.value = 0 ∧
        ∃ erased : Minimum (fun _ _ => False) tiePrice 0 3,
          erased.value = 0 ∧ ∀ tree : IntervalCover (fun _ _ => False) 1 2, tree.cost tiePrice = 5 := by
  let selected : IntervalCover (fun s w => s = 1 ∧ w = 2) 0 3 :=
    .join (.leaf 0) (.cached (start := 1) (length := 2) (by decide) ⟨rfl,rfl⟩)
  let alternative : IntervalCover (fun _ _ => False) 0 3 :=
    .join (.join (.leaf 0) (.leaf 1)) (.leaf 2)
  exact ⟨⟨⟨selected,0,rfl⟩,fun _ => Nat.zero_le _⟩,rfl,rfl,
    ⟨⟨alternative,0,rfl⟩,fun _ => Nat.zero_le _⟩,rfl,fun tree => tie_local_cost tree rfl rfl⟩

end CVLab.IntervalCover

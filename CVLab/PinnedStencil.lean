import CVLab.Dynamics
import CVLab.SlotInteraction

namespace CVLab

universe u

/-- All already pinned live neighbors contribute to the base count. The
    remaining neighbor cells are distinct and carry independent Boolean inputs. -/
def pinnedStencilRead {Site : Type u} (rule : Rule) (base : Nat) (center : Option Bool)
    (unknownNeighbors : List Site) (centerInput : Bool) (read : Site → Bool) : Bool :=
  rule (center.getD centerInput) (base+(unknownNeighbors.filter read).length)

def pinnedCenterNeeded (rule : Rule) (base : Nat) (center : Option Bool) (unknowns : Nat) : Bool :=
  (List.range (unknowns+1)).any fun n =>
    rule (center.getD false) (base+n) != rule (center.getD true) (base+n)

def pinnedNeighborsNeeded (rule : Rule) (base : Nat) (center : Option Bool) (unknowns : Nat) : Bool :=
  (List.range unknowns).any fun n =>
    [false,true].any fun c => rule (center.getD c) (base+n) != rule (center.getD c) (base+n+1)

theorem pinnedCenterNeeded_iff (rule : Rule) (base : Nat) (center : Option Bool) (unknowns : Nat) :
    pinnedCenterNeeded rule base center unknowns = true ↔
      ∃ n ≤ unknowns, rule (center.getD false) (base+n) ≠ rule (center.getD true) (base+n) := by
  simp only [pinnedCenterNeeded,List.any_eq_true,List.mem_range,bne_iff_ne,Nat.lt_succ_iff]

theorem pinnedNeighborsNeeded_iff (rule : Rule) (base : Nat) (center : Option Bool) (unknowns : Nat) :
    pinnedNeighborsNeeded rule base center unknowns = true ↔
      ∃ n < unknowns, ∃ c : Bool, rule (center.getD c) (base+n) ≠ rule (center.getD c) (base+n+1) := by
  simp only [pinnedNeighborsNeeded,List.any_eq_true,List.mem_range,bne_iff_ne]
  constructor
  · rintro ⟨n,bounded,c,_,differs⟩
    exact ⟨n,bounded,c,differs⟩
  · rintro ⟨n,bounded,c,differs⟩
    exact ⟨n,bounded,c,by cases c <;> simp,differs⟩

private theorem countPicked {Site : Type u} [DecidableEq Site] (all picked : List Site)
    (distinct : all.Nodup) (pickedDistinct : picked.Nodup) (inside : ∀ site ∈ picked, site ∈ all) :
    (all.filter fun site => decide (site ∈ picked)).length = picked.length := by
  apply Nat.le_antisymm
  · apply nodup_length_of_subset _ _ (List.filter_sublist.nodup distinct)
    intro site listed
    exact of_decide_eq_true (List.mem_filter.mp listed).2
  · apply nodup_length_of_subset _ _ pickedDistinct
    intro site listed
    exact List.mem_filter.mpr ⟨inside site listed,decide_eq_true listed⟩

private theorem countPicked_take {Site : Type u} [DecidableEq Site] (all : List Site)
    (distinct : all.Nodup) (n : Nat) (enough : n ≤ all.length) :
    (all.filter fun site => decide (site ∈ all.take n)).length = n := by
  rw [countPicked all (all.take n) distinct (List.take_sublist _ _ |>.nodup distinct)
    (fun _ listed => List.take_sublist _ _ |>.subset listed),List.length_take_of_le enough]

def PinnedStencilDetermined {Site : Type u} (rule : Rule) (base : Nat) (center : Option Bool)
    (neighbors : List Site) (readCenter : Bool) (observe : Site → Bool) : Prop :=
  ∀ left right : Bool, ∀ a b : Site → Bool,
    (readCenter = true → left = right) → (∀ site, observe site = true → a site = b site) →
      pinnedStencilRead rule base center neighbors left a = pinnedStencilRead rule base center neighbors right b

private theorem pinnedStencil_center_ignore (rule : Rule) (base : Nat) (center : Option Bool)
    (unknowns n : Nat) (bounded : n ≤ unknowns) (irrelevant : pinnedCenterNeeded rule base center unknowns = false)
    (left right : Bool) : rule (center.getD left) (base+n) = rule (center.getD right) (base+n) := by
  have same : rule (center.getD false) (base+n) = rule (center.getD true) (base+n) := by
    apply Classical.byContradiction
    intro differs
    have marked := (pinnedCenterNeeded_iff rule base center unknowns).mpr ⟨n,bounded,differs⟩
    simp [irrelevant] at marked
  cases left <;> cases right <;> first | rfl | exact same | exact same.symm

private theorem pinnedStencil_neighbors_ignore (rule : Rule) (base : Nat) (center : Option Bool)
    (unknowns : Nat) (irrelevant : pinnedNeighborsNeeded rule base center unknowns = false) (input : Bool)
    (n : Nat) (bounded : n ≤ unknowns) :
    rule (center.getD input) (base+n) = rule (center.getD input) base := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : rule (center.getD input) (base+n) = rule (center.getD input) (base+n+1) := by
      apply Classical.byContradiction
      intro differs
      have marked := (pinnedNeighborsNeeded_iff rule base center unknowns).mpr ⟨n,by omega,input,differs⟩
      simp [irrelevant] at marked
    exact step.symm.trans (ih (by omega))

/-- Exact minimal interface for one totalistic gate under fixed pins. The
    adjacent changes of the count determine whether every free neighbor is
    essential. The center has its own sensitivity test. -/
theorem pinnedStencil_interface_iff {Site : Type u} [DecidableEq Site]
    (rule : Rule) (base : Nat) (center : Option Bool) (neighbors : List Site)
    (distinct : neighbors.Nodup) (readCenter : Bool) (observe : Site → Bool) :
    PinnedStencilDetermined rule base center neighbors readCenter observe ↔
      (pinnedCenterNeeded rule base center neighbors.length = true → readCenter = true) ∧
      (pinnedNeighborsNeeded rule base center neighbors.length = true → ∀ site ∈ neighbors, observe site = true) := by
  constructor
  · intro sufficient
    constructor
    · intro needed
      obtain ⟨n,bounded,distinguishes⟩ := (pinnedCenterNeeded_iff rule base center _).mp needed
      let probe (site : Site) := decide (site ∈ neighbors.take n)
      apply Classical.byContradiction
      intro notTrue
      have absent := Bool.eq_false_iff.mpr notTrue
      have same := sufficient false true probe probe (by simp [absent]) (fun _ _ => rfl)
      exact distinguishes (by simpa only [pinnedStencilRead,probe,countPicked_take _ distinct _ bounded] using same)
    · intro needed site member
      obtain ⟨n,bounded,c,distinguishes⟩ := (pinnedNeighborsNeeded_iff rule base center _).mp needed
      let available := neighbors.erase site
      let picked := available.take n
      have short : n ≤ available.length := by
        simp only [available,List.length_erase_of_mem member]
        omega
      have fresh : site ∉ picked := by
        intro present
        exact (distinct.not_mem_erase) (List.take_sublist _ _ |>.subset present)
      have fewer : available.Sublist neighbors := List.erase_sublist
      have pickedDistinct : picked.Nodup :=
        (List.take_sublist _ _).nodup (fewer.nodup distinct)
      have included : ∀ q ∈ picked, q ∈ neighbors :=
        fun _ listed => fewer.subset ((List.take_sublist _ _).subset listed)
      have moreDistinct : (site :: picked).Nodup := List.nodup_cons.mpr ⟨fresh,pickedDistinct⟩
      have moreIncluded : ∀ q ∈ site :: picked, q ∈ neighbors := by
        intro q listed
        rcases List.mem_cons.mp listed with rfl | old
        · exact member
        · exact included q old
      let left (q : Site) := decide (q ∈ picked)
      let right (q : Site) := decide (q ∈ site :: picked)
      apply Classical.byContradiction
      intro notTrue
      have absent := Bool.eq_false_iff.mpr notTrue
      have same := sufficient c c left right (fun _ => rfl) (by
        intro q marked
        have different : q ≠ site := by rintro rfl; simp [absent] at marked
        simp [left,right,different])
      have counts := countPicked neighbors picked distinct pickedDistinct included
      have moreCounts := countPicked neighbors (site :: picked) distinct moreDistinct moreIncluded
      have size : picked.length = n := List.length_take_of_le short
      apply distinguishes
      simpa only [pinnedStencilRead,left,right,counts,moreCounts,List.length_cons,size,Nat.add_assoc] using same
  · rintro ⟨centerCovered,neighborsCovered⟩ left right a b agreesCenter agreesNeighbors
    unfold pinnedStencilRead
    have first : rule (center.getD left) (base+(neighbors.filter a).length) =
        rule (center.getD right) (base+(neighbors.filter a).length) := by
      cases needed : pinnedCenterNeeded rule base center neighbors.length
      · exact pinnedStencil_center_ignore rule base center _ _ (List.length_filter_le _ _) needed left right
      · rw [agreesCenter (centerCovered needed)]
    refine first.trans ?_
    cases needed : pinnedNeighborsNeeded rule base center neighbors.length
    · have same count (bounded : count ≤ neighbors.length) :=
        pinnedStencil_neighbors_ignore rule base center _ needed right count bounded
      exact (same _ (List.length_filter_le _ _)).trans (same _ (List.length_filter_le _ _)).symm
    · have filters : neighbors.filter a = neighbors.filter b := by
        apply List.filter_congr
        intro site listed
        exact agreesNeighbors site (neighborsCovered needed site listed)
      rw [filters]

def completePinnedConfig (pins : Point → Option Bool) (read : Config) : Config :=
  fun site => (pins site).getD (read site)

private def neighborSites (p : Point) : List Point := moore.map (add p)

def pinnedLiveNeighbors (pins : Point → Option Bool) (p : Point) : Nat :=
  ((neighborSites p).filter fun site => pins site == some true).length

def pinnedFreeNeighbors (pins : Point → Option Bool) (p : Point) : List Point :=
  (neighborSites p).filter fun site => (pins site).isNone

private theorem pinnedNeighborCounts (sites : List Point) (pins : Point → Option Bool) (read : Config) :
    (sites.filter (completePinnedConfig pins read)).length =
      (sites.filter fun site => pins site == some true).length +
      ((sites.filter fun site => (pins site).isNone).filter read).length := by
  induction sites with
  | nil => rfl
  | cons site tail ih =>
    simp only [List.filter_cons]
    cases known : pins site with
    | none => cases live : read site <;> simp [completePinnedConfig,known,live,ih,Nat.add_assoc]
    | some b => cases b <;> simp [completePinnedConfig,known,ih,Nat.add_assoc,Nat.add_comm] <;> omega

theorem pinnedStencil_exact (rule : Rule) (pins : Point → Option Bool) (read : Config) (p : Point) :
    step rule (completePinnedConfig pins read) p =
      pinnedStencilRead rule (pinnedLiveNeighbors pins p) (pins p) (pinnedFreeNeighbors pins p) (read p) read := by
  unfold step neighborCount pinnedStencilRead pinnedLiveNeighbors pinnedFreeNeighbors neighborSites completePinnedConfig
  have count := pinnedNeighborCounts (moore.map (add p)) pins read
  rw [List.filter_map,List.length_map] at count
  exact congrArg (rule ((pins p).getD (read p))) count

private theorem pinnedFreeNeighbors_distinct (pins : Point → Option Bool) (p : Point) :
    (pinnedFreeNeighbors pins p).Nodup := by
  apply List.filter_sublist.nodup
  apply List.pairwise_map.mpr
  apply (show moore.Nodup by decide).imp
  intro a b different equal
  apply different
  apply Prod.ext
  · have first := congrArg Prod.fst equal
    dsimp [add] at first
    omega
  · have second := congrArg Prod.snd equal
    dsimp [add] at second
    omega

private theorem center_not_mem_free_neighbors (pins : Point → Option Bool) (p : Point) :
    p ∉ pinnedFreeNeighbors pins p := by
  intro listed
  obtain ⟨offset,available,equal⟩ := List.mem_map.mp (List.mem_filter.mp listed).1
  have zero : offset = (0,0) := by
    apply Prod.ext
    · have first := congrArg Prod.fst equal
      dsimp [add] at first
      omega
    · have second := congrArg Prod.snd equal
      dsimp [add] at second
      omega
  exact (by decide : (0,0) ∉ moore) (zero ▸ available)

/-- For an arbitrary pinned planar stencil, these tests characterize exactly
    which individual free cells must be exposed by the local interface. -/
theorem pinnedPlaneInterface_iff (rule : Rule) (pins : Point → Option Bool) (p : Point) (observe : Point → Bool) :
    (∀ a b : Config, (∀ site, observe site = true → a site = b site) →
      step rule (completePinnedConfig pins a) p = step rule (completePinnedConfig pins b) p) ↔
    (pinnedCenterNeeded rule (pinnedLiveNeighbors pins p) (pins p) (pinnedFreeNeighbors pins p).length = true →
      observe p = true) ∧
    (pinnedNeighborsNeeded rule (pinnedLiveNeighbors pins p) (pins p) (pinnedFreeNeighbors pins p).length = true →
      ∀ site ∈ pinnedFreeNeighbors pins p, observe site = true) := by
  rw [← pinnedStencil_interface_iff _ _ _ _ (pinnedFreeNeighbors_distinct pins p) (observe p) observe]
  constructor
  · intro exactRead left right a b sameCenter sameNeighbors
    have same (site : Point) (observed : observe site = true) :
        setSlot (State := fun _ => Bool) p left a site = setSlot (State := fun _ => Bool) p right b site := by
      by_cases center : site = p
      · subst site
        simpa only [setSlot_self] using sameCenter observed
      · rw [setSlot_other _ _ _ _ center,setSlot_other _ _ _ _ center]
        exact sameNeighbors site observed
    have unaltered (center : Bool) (input : Config) :
        (pinnedFreeNeighbors pins p).filter (setSlot (State := fun _ => Bool) p center input) =
          (pinnedFreeNeighbors pins p).filter input := by
      apply List.filter_congr
      intro site listed
      exact setSlot_other p center input site (fun eq => center_not_mem_free_neighbors pins p (eq ▸ listed))
    have observed := exactRead _ _ same
    simp only [pinnedStencil_exact,pinnedStencilRead,setSlot_self,unaltered] at observed
    exact observed
  · intro sufficient a b agree
    simpa only [pinnedStencil_exact] using sufficient (a p) (b p) a b (agree p) agree

def pinnedPlaneReadSites (rule : Rule) (pins : Point → Option Bool) (p : Point) : List Point :=
  let base := pinnedLiveNeighbors pins p
  let free := pinnedFreeNeighbors pins p
  (if pinnedCenterNeeded rule base (pins p) free.length then [p] else []) ++
    (if pinnedNeighborsNeeded rule base (pins p) free.length then free else [])

theorem pinnedPlaneReadSites_minimal (rule : Rule) (pins : Point → Option Bool) (p : Point)
    (observe : Point → Bool) :
    (∀ a b : Config, (∀ site, observe site = true → a site = b site) →
      step rule (completePinnedConfig pins a) p = step rule (completePinnedConfig pins b) p) ↔
    (∀ site ∈ pinnedPlaneReadSites rule pins p, observe site = true) := by
  rw [pinnedPlaneInterface_iff]
  unfold pinnedPlaneReadSites
  dsimp only
  generalize (pinnedFreeNeighbors pins p) = free
  generalize (pinnedCenterNeeded rule (pinnedLiveNeighbors pins p) (pins p) free.length) = centerNeeded
  generalize (pinnedNeighborsNeeded rule (pinnedLiveNeighbors pins p) (pins p) free.length) = neighborsNeeded
  change (_ ∧ _) ↔ ∀ site ∈ ((if centerNeeded then [p] else []) ++
    (if neighborsNeeded then free else [])), observe site = true
  cases centerNeeded <;> cases neighborsNeeded <;> simp

def pinnedPlaneValue (rule : Rule) (pins : Point → Option Bool) (site : Point) : Option Bool :=
  if (pinnedPlaneReadSites rule pins site).isEmpty
  then some (step rule (completePinnedConfig pins (fun _ => false)) site)
  else none

/-- The local procedure finds exactly the outputs forced by independent pins. -/
theorem pinnedPlaneValue_iff (rule : Rule) (pins : Point → Option Bool) (site : Point) (value : Bool) :
    pinnedPlaneValue rule pins site = some value ↔
      ∀ read : Config, step rule (completePinnedConfig pins read) site = value := by
  let representative : Config := fun _ => false
  let reads := pinnedPlaneReadSites rule pins site
  change (if reads.isEmpty then some (step rule (completePinnedConfig pins representative) site) else none) =
    some value ↔ _
  by_cases empty : reads.isEmpty
  · rw [if_pos empty,Option.some.injEq]
    constructor
    · intro found read
      have sufficient := (pinnedPlaneReadSites_minimal rule pins site (fun p => reads.contains p)).mpr
        (fun _ listed => List.contains_iff_mem.mpr listed)
      have same := sufficient read representative (by simp [List.isEmpty_iff.mp empty])
      exact same.trans found
    · intro constant
      exact constant representative
  · rw [if_neg empty]
    constructor
    · intro impossible
      contradiction
    · intro constant
      have invisible := (pinnedPlaneReadSites_minimal rule pins site (fun _ => false)).mp
        (fun a b _ => (constant a).trans (constant b).symm)
      obtain ⟨head,tail,measured⟩ := List.exists_cons_of_ne_nil (fun nil => empty (List.isEmpty_iff.mpr nil))
      have impossible := invisible head (show head ∈ reads by simp [measured])
      contradiction

theorem pinnedPlanes_birth_six_interface :
    pinnedNeighborsNeeded life 5 (some false) 1 = false ∧
    pinnedNeighborsNeeded highLife 5 (some false) 1 = true := by
  decide +kernel

end CVLab

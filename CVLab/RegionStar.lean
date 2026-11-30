import CVLab.RegionAffineReadout

namespace CVLab

/-- One certified attachment to a common host. Each accepted assignment
    on either side has a compatible extension on that side's neighbor. -/
structure RegionArm (host : List Point) (root : Config → Bool) where
  sites : List Point
  accept : Config → Bool
  distinct : sites.Nodup
  depends : regionDepends sites accept
  rigid : regionRigid sites accept
  fromHost : ∀ a, root a = true → ∃ b, accept b = true ∧ compatibleRegions host sites a b
  toHost : ∀ b, accept b = true → ∃ a, root a = true ∧ compatibleRegions host sites a b

namespace RegionArm

variable {host : List Point} {root : Config → Bool}

def starSites : List (RegionArm host root) → List Point
  | [] => host
  | arm::rest => regionUnion (starSites rest) arm.sites

def starAccept : List (RegionArm host root) → Config → Bool
  | [], seed => root seed
  | arm::rest, seed => starAccept rest seed && arm.accept seed

def overlapsOnlyOnHost (a b : RegionArm host root) : Prop :=
  ∀ p, p ∈ a.sites → p ∈ b.sites → p ∈ host

theorem mem_starSites (arms : List (RegionArm host root)) (p : Point) :
    p ∈ starSites arms ↔ p ∈ host ∨ ∃ arm ∈ arms, p ∈ arm.sites := by
  induction arms with
  | nil => simp [starSites]
  | cons arm rest ih =>
    rw [starSites,mem_regionUnion,ih]
    constructor
    · rintro ((main | ⟨other,member,site⟩) | added)
      · exact Or.inl main
      · exact Or.inr ⟨other,List.mem_cons_of_mem _ member,site⟩
      · exact Or.inr ⟨arm,List.mem_cons_self,added⟩
    · rintro (main | ⟨other,member,site⟩)
      · exact Or.inl (Or.inl main)
      · rcases List.mem_cons.mp member with rfl | tail
        · exact Or.inr site
        · exact Or.inl (Or.inr ⟨other,tail,site⟩)

theorem starSites_distinct (arms : List (RegionArm host root)) (distinct : host.Nodup) :
    (starSites arms).Nodup := by
  induction arms with
  | nil => exact distinct
  | cons arm rest ih => exact regionUnion_distinct _ _ ih arm.distinct

theorem starAccept_depends (arms : List (RegionArm host root)) (localRoot : regionDepends host root) :
    regionDepends (starSites arms) (starAccept arms) := by
  induction arms with
  | nil => exact localRoot
  | cons arm rest ih => exact regionDepends_and ih arm.depends

theorem starAccept_host (arms : List (RegionArm host root)) (seed : Config)
    (good : starAccept arms seed = true) : root seed = true := by
  induction arms with
  | nil => exact good
  | cons arm rest ih => exact ih (Bool.and_eq_true_iff.mp good).1

private theorem join_only_on_host (arm : RegionArm host root) (rest : List (RegionArm host root))
    (allowed : ∀ older ∈ rest, overlapsOnlyOnHost arm older)
    (p : Point) (past : p ∈ starSites rest) (here : p ∈ arm.sites) : p ∈ host := by
  rcases (mem_starSites rest p).mp past with inHost | ⟨older,member,there⟩
  · exact inHost
  · exact allowed older member p here there

theorem starAccept_arm (arms : List (RegionArm host root)) (seed : Config)
    (good : starAccept arms seed = true) (arm : RegionArm host root) (member : arm ∈ arms) :
    arm.accept seed = true := by
  induction arms with
  | nil => simp at member
  | cons next rest ih =>
    have valid := Bool.and_eq_true_iff.mp good
    rcases List.mem_cons.mp member with rfl | later
    · exact valid.2
    · exact ih valid.1 later

/-- Local accepted assignments form a single accepted chart exactly
    when they agree wherever their regions intersect. Under the star
    hypothesis it suffices to check each arm against the host. -/
theorem star_glue (arms : List (RegionArm host root)) (localRoot : regionDepends host root)
    (allowed : arms.Pairwise overlapsOnlyOnHost) (seed : Config) (fill : RegionArm host root → Config) :
    (∃ result, starAccept arms result = true ∧ (∀ p ∈ host, result p = seed p) ∧
      ∀ arm ∈ arms, ∀ p ∈ arm.sites, result p = fill arm p) ↔
    root seed = true ∧ ∀ arm ∈ arms, arm.accept (fill arm) = true ∧ compatibleRegions host arm.sites seed (fill arm) := by
  constructor
  · rintro ⟨result,good,rootReads,armReads⟩
    refine ⟨(localRoot result seed rootReads).symm.trans (starAccept_host arms result good),?_⟩
    intro arm member
    exact ⟨(arm.depends result (fill arm) (armReads arm member)).symm.trans (starAccept_arm arms result good arm member),
      fun p onHost onArm => (rootReads p onHost).symm.trans (armReads arm member p onArm)⟩
  · rintro ⟨accepted,witnesses⟩
    induction arms with
    | nil => exact ⟨seed,accepted,fun _ _ => rfl,by simp⟩
    | cons arm rest ih =>
      obtain ⟨contacts,children⟩ := List.pairwise_cons.mp allowed
      obtain ⟨prior,good,reads,oldArms⟩ := ih children (fun older member => witnesses older (List.mem_cons_of_mem _ member))
      obtain ⟨newGood,agrees⟩ := witnesses arm List.mem_cons_self
      have oldNew : compatibleRegions (starSites rest) arm.sites prior (fill arm) := by
        intro p past here
        have bridge := join_only_on_host arm rest contacts p past here
        exact (reads p bridge).trans (agrees p bridge here)
      refine ⟨pasteRegion (starSites rest) prior (fill arm),
        pasteRegion_accepts (starAccept_depends rest localRoot) arm.depends good newGood oldNew,?_,?_⟩
      · intro p here
        exact (pasteRegion_left _ _ _ _ ((mem_starSites rest p).mpr (Or.inl here))).trans (reads p here)
      · intro other member p here
        rcases List.mem_cons.mp member with rfl | older
        · exact pasteRegion_right oldNew p here
        · have past := (mem_starSites rest p).mpr (Or.inr ⟨other,older,here⟩)
          exact (pasteRegion_left _ _ _ _ past).trans (oldArms other older p here)

theorem star_extend_host (arms : List (RegionArm host root)) (localRoot : regionDepends host root)
    (allowed : arms.Pairwise overlapsOnlyOnHost) (seed : Config) (accepted : root seed = true) :
    ∃ complete, starAccept arms complete = true ∧ ∀ p ∈ host, complete p = seed p := by
  induction arms with
  | nil => exact ⟨seed,accepted,fun _ _ => rfl⟩
  | cons arm rest ih =>
    obtain ⟨contacts,children⟩ := List.pairwise_cons.mp allowed
    obtain ⟨prior,goodPrior,reads⟩ := ih children
    obtain ⟨child,goodChild,agrees⟩ := arm.fromHost seed accepted
    have pastFits : compatibleRegions (starSites rest) arm.sites prior child := by
      intro p past here
      have middle := join_only_on_host arm rest contacts p past here
      exact (reads p middle).trans (agrees p middle here)
    refine ⟨pasteRegion (starSites rest) prior child,?_,?_⟩
    · exact pasteRegion_accepts (starAccept_depends rest localRoot) arm.depends goodPrior goodChild pastFits
    · intro p here
      exact (pasteRegion_left _ _ _ _ ((mem_starSites rest p).mpr (Or.inl here))).trans (reads p here)

/-- A host can support arbitrarily many arms whose shared cells all lie
    on the host. The proof extends one accepted chart at a time. -/
theorem starRigid (arms : List (RegionArm host root)) (localRoot : regionDepends host root)
    (rootRigid : regionRigid host root) (allowed : arms.Pairwise overlapsOnlyOnHost) :
    regionRigid (starSites arms) (starAccept arms) := by
  induction arms with
  | nil => exact rootRigid
  | cons arm rest ih =>
    obtain ⟨contacts,children⟩ := List.pairwise_cons.mp allowed
    apply regionRigid_join (starAccept_depends rest localRoot) arm.depends (ih children) arm.rigid
    · intro prior accepted
      obtain ⟨child,good,reads⟩ := arm.fromHost prior (starAccept_host rest prior accepted)
      exact ⟨child,good,fun p past here => reads p (join_only_on_host arm rest contacts p past here) here⟩
    · intro child accepted
      obtain ⟨seed,good,reads⟩ := arm.toHost child accepted
      obtain ⟨prior,valid,agrees⟩ := star_extend_host rest localRoot children seed good
      refine ⟨prior,valid,?_⟩
      intro p past here
      have shared := join_only_on_host arm rest contacts p past here
      exact (agrees p shared).trans (reads p shared here)

end RegionArm
end CVLab

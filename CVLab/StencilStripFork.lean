import CVLab.StencilFoldedStrip
import CVLab.RegionStar

namespace CVLab.StencilCompletion
namespace FoldedStrip

abbrev BandArm := Int × MixedStack

/-- The arms start at the same height. Distances at least five keep their
    five-column regions disjoint, even while both may touch the host. -/
def armSeparated (a b : BandArm) : Prop := a.1+5 ≤ b.1 ∨ b.1+5 ≤ a.1

def bandArm (high : Bool) (host : FoldedStrip) (origin : Point) (arm : BandArm) :
    RegionArm (host.sites origin) (host.accepts high origin) where
  sites := (band arm.2).sites (host.nextOrigin origin arm.1)
  accept := (band arm.2).accepts high (host.nextOrigin origin arm.1)
  distinct := (band arm.2).sites_distinct _
  depends := (band arm.2).depends high _
  rigid := (band arm.2).rigid high _
  fromHost a _ := extend_upper high host (band arm.2) origin arm.1 a
  toHost b _ := extend_lower high host (band arm.2) origin arm.1 b

theorem arms_disjoint (host : FoldedStrip) (origin : Point) {a b : BandArm}
    (separation : armSeparated a b) :
    ∀ p ∈ (band a.2).sites (host.nextOrigin origin a.1), p ∉ (band b.2).sites (host.nextOrigin origin b.1) := by
  intro p ha hb
  have aNear := (mem_band_sites a.2 (host.nextOrigin origin a.1) p).mp ha
  have bNear := (mem_band_sites b.2 (host.nextOrigin origin b.1) p).mp hb
  change StairStack.bandRegion a.2 (host.nextOrigin origin a.1) p at aNear
  change StairStack.bandRegion b.2 (host.nextOrigin origin b.1) p at bNear
  simp only [StairStack.bandRegion,nextOrigin,Prod.fst] at aNear bNear
  unfold armSeparated at separation
  omega

private theorem arms_overlapOnlyOnHost (high : Bool) (host : FoldedStrip) (origin : Point)
    {a b : BandArm} (separation : armSeparated a b) :
    RegionArm.overlapsOnlyOnHost (bandArm high host origin a) (bandArm high host origin b) := by
  intro p onA onB
  exact (arms_disjoint host origin separation p onA onB).elim

def forkSites (host : FoldedStrip) (origin : Point) : List BandArm → List Point
  | [] => host.sites origin
  | arm::rest => regionUnion (forkSites host origin rest) ((band arm.2).sites (host.nextOrigin origin arm.1))

def forkWindows (host : FoldedStrip) (origin : Point) : List BandArm → List Point
  | [] => host.windows origin
  | arm::rest => forkWindows host origin rest ++ (band arm.2).windows (host.nextOrigin origin arm.1)

theorem fork_certificateSites (high : Bool) (host : FoldedStrip) (origin : Point) (arms : List BandArm) :
    RegionArm.starSites (arms.map (bandArm high host origin)) = host.forkSites origin arms := by
  induction arms with
  | nil => rfl
  | cons arm rest ih => simp only [List.map_cons,RegionArm.starSites,forkSites,ih,bandArm]

theorem fork_certificateAccept (high : Bool) (host : FoldedStrip) (origin : Point) (arms : List BandArm)
    (seed : Config) :
    RegionArm.starAccept (arms.map (bandArm high host origin)) seed =
      (host.forkWindows origin arms).all (fun p => timedCode high 1 p seed == 258) := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
    simp only [List.map_cons,RegionArm.starAccept,ih,bandArm,accepts,forkWindows,List.all_append]

theorem mem_forkSites (host : FoldedStrip) (origin : Point) (arms : List BandArm) (p : Point) :
    p ∈ host.forkSites origin arms ↔ p ∈ host.sites origin ∨
      ∃ arm ∈ arms, p ∈ (band arm.2).sites (host.nextOrigin origin arm.1) := by
  rw [← fork_certificateSites false]
  simp only [RegionArm.mem_starSites,List.mem_map]
  constructor
  · rintro (root | ⟨_,⟨arm,inside,rfl⟩,found⟩)
    · exact Or.inl root
    · exact Or.inr ⟨arm,inside,found⟩
  · rintro (root | ⟨arm,inside,found⟩)
    · exact Or.inl root
    · exact Or.inr ⟨bandArm false host origin arm,⟨arm,inside,rfl⟩,found⟩

theorem forkSites_windows (host : FoldedStrip) (origin : Point) (arms : List BandArm) (p : Point) :
    p ∈ host.forkSites origin arms ↔ ∃ window ∈ host.forkWindows origin arms, within 2 window p := by
  induction arms with
  | nil => exact host.sites_windows origin p
  | cons arm rest ih =>
    simp only [forkSites,forkWindows,mem_regionUnion,ih,sites_windows,List.mem_append]
    constructor
    · rintro (⟨q,member,near⟩ | ⟨q,member,near⟩)
      · exact ⟨q,Or.inl member,near⟩
      · exact ⟨q,Or.inr member,near⟩
    · rintro ⟨q,member,near⟩
      exact member.elim (fun h => Or.inl ⟨q,h,near⟩) (fun h => Or.inr ⟨q,h,near⟩)

/-- Branches attach through their actual common boundary cells. A
    pairwise separated fork keeps every distinct causal input bit in its
    sharp affine readout bound. -/
theorem affineWidth_fork (high : Bool) (host : FoldedStrip) (origin : Point) (arms : List BandArm)
    (separated : arms.Pairwise armSeparated) (summary : Nat) :
    (∃ encode : BitVec (host.forkSites origin arms).length → BitVec summary, ∃ decode : BitVec summary → Bool,
      (∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0) ∧
      (∀ input, decode (encode input) =
        packedRegionReadout (host.forkSites origin arms)
          (fun seed => (host.forkWindows origin arms).all (fun p => timedCode high 1 p seed == 258)) input)) ↔
      (host.forkSites origin arms).length ≤ summary := by
  let diagrams := arms.map (bandArm high host origin)
  have allowed : diagrams.Pairwise RegionArm.overlapsOnlyOnHost :=
    List.pairwise_map.mpr (separated.imp (arms_overlapOnlyOnHost high host origin))
  have sites := fork_certificateSites high host origin arms
  have accepts := funext (fork_certificateAccept high host origin arms)
  have verified := packedRegion_noPeriod (RegionArm.starSites diagrams)
    (RegionArm.starSites_distinct diagrams (host.sites_distinct origin)) (RegionArm.starAccept diagrams)
    (RegionArm.starAccept_depends diagrams (host.depends high origin))
    (RegionArm.starRigid diagrams (host.depends high origin) (host.rigid high origin) allowed)
  change NoXorPeriod (packedRegionReadout _ _) at verified
  dsimp only [diagrams] at verified
  rw [sites,accepts] at verified
  exact affineReadoutWidth_iff _ verified summary

private def oneBand : MixedStack := .run 0

theorem fork_twoContacts_example :
    (((band oneBand).forkSites (0,0) [(-3,oneBand),(3,oneBand)])).length = 71 := by
  decide +kernel

end FoldedStrip
end CVLab.StencilCompletion

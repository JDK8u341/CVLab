import CVLab.RepeatedGliderRelay
import CVLab.GuardedGliderSlots

namespace CVLab.RepeatedGliderRelay

structure Placed where
  start : Seam
  slots : List Slot
  payload : Bool

def Placed.lower (chain : Placed) : Int := lowerBand chain.start chain.slots

def Placed.upper (chain : Placed) : Int := upperBand chain.start

def Placed.seed (chain : Placed) : Config := initial chain.start chain.slots chain.payload

def Spaced (chains : List Placed) : Prop := chains.Pairwise (fun a b => a.upper+4 ≤ b.lower)

def parallelSeed (chains : List Placed) : Config := overlay (chains.map Placed.seed)

private def tracks (high : Bool) (tick : Nat) (chain : Placed) : Config :=
  evolve (PlanarRaster.rasterRule high) tick chain.seed

private theorem works (high : Bool) : PlanarRaster.rasterRule high = life ∨ PlanarRaster.rasterRule high = highLife := by
  cases high
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem support (high : Bool) (tick : Nat) (chain : Placed) (site : Point)
    (live : tracks high tick chain site = true) : chain.lower ≤ transverse site ∧ transverse site ≤ chain.upper :=
  evolution_band high chain.start chain.slots chain.payload tick site live

private theorem stepTracks (high : Bool) (tick : Nat) (chains : List Placed) (space : Spaced chains) :
    step (PlanarRaster.rasterRule high) (overlay (chains.map (tracks high tick))) =
      overlay (chains.map (tracks high (tick+1))) := by
  induction chains with
  | nil =>
    exact step_empty _ (by cases high <;> decide)
  | cons chain others ih =>
    obtain ⟨left,rest⟩ := List.pairwise_cons.mp space
    let trail := overlay (others.map (tracks high tick))
    have low (p : Point) (active : trail p = true) : chain.upper+4 ≤ transverse p := by
      obtain ⟨cfg,found,live⟩ := overlay_live.mp active
      obtain ⟨other,present,rfl⟩ := List.mem_map.mp found
      have bounds := support high tick other p live
      exact Int.le_trans (left other present) bounds.1
    change step _ (configOr (tracks high tick chain) trail) =
      configOr (tracks high (tick+1) chain) (overlay (others.map (tracks high (tick+1))))
    rw [GuardedGliderOutput.step_transverse (PlanarRaster.rasterRule high) (works high) (tracks high tick chain) trail
      chain.upper (chain.upper+4) (by omega) (fun p live => (support high tick chain p live).2) low]
    rw [show step (PlanarRaster.rasterRule high) trail = _ from ih rest]
    rfl

/-- The actual infinite-plane evolution is the union of the independent chains. -/
theorem parallelEvolution (high : Bool) (chains : List Placed) (space : Spaced chains) (tick : Nat) :
    evolve (PlanarRaster.rasterRule high) tick (parallelSeed chains) =
      overlay (chains.map (tracks high tick)) := by
  induction tick with
  | zero => rfl
  | succ t ih => rw [evolve,ih,stepTracks high t chains space]

/-- Every chain can be read at its own terminal time, even when other
    chains have different depths, delays or starting phases. -/
theorem parallelOutput (high : Bool) (chains : List Placed) (space : Spaced chains) (index : Fin chains.length) (later : Nat) :
    let c := chains[index.val]
    agreeWithin 1 (probe (finish c.start c.slots) later)
      (evolve (PlanarRaster.rasterRule high) (duration c.slots+later) (parallelSeed chains))
      (fun p => (c.payload && c.slots.all Slot.present) && orbit false (finish c.start c.slots).anchor later p) := by
  let c := chains[index.val]
  let t := duration c.slots+later
  change agreeWithin _ _ (evolve (PlanarRaster.rasterRule high) t (parallelSeed chains)) _
  rw [parallelEvolution high chains space t]
  intro site near
  have own := probe_band c.start c.slots later site near
  have pick : overlay (chains.map (tracks high t)) site = tracks high t c site := by
    apply Bool.eq_iff_iff.mpr
    rw [overlay_live]
    constructor
    · rintro ⟨cfg,found,live⟩
      obtain ⟨chain,mem,rfl⟩ := List.mem_map.mp found
      obtain ⟨j,jlt,rfl⟩ := List.mem_iff_getElem.mp mem
      by_cases same : j = index.val
      · subst j
        exact live
      · have bounds := support high t chains[j] site live
        have rel := List.pairwise_iff_getElem.mp space
        change c.lower-1 ≤ transverse site ∧ transverse site ≤ c.upper+1 at own
        by_cases earlier : j < index.val
        · have apart : (chains[j]).upper+4 ≤ c.lower := rel j index.val jlt index.isLt earlier
          omega
        · have apart : c.upper+4 ≤ (chains[j]).lower := rel index.val j index.isLt jlt (by omega)
          omega
    · intro active
      exact ⟨tracks high t c,List.mem_map.mpr ⟨c,List.getElem_mem index.isLt,rfl⟩,active⟩
  rw [pick]
  exact output high c.start c.slots c.payload later site near

/-- A gap of three fails already for empty receiver lists and two
    simultaneously present carrier gliders. -/
theorem gap_three_fails (high : Bool) :
    let left : Placed := ⟨⟨0,(0,0)⟩,[],true⟩
    let right : Placed := ⟨⟨0,(3,-3)⟩,[],true⟩
    left.upper+3 = right.lower ∧
      step (PlanarRaster.rasterRule high) (parallelSeed [left,right]) (-8,-8) = true ∧
      step (PlanarRaster.rasterRule high) left.seed (-8,-8) = false ∧
      step (PlanarRaster.rasterRule high) right.seed (-8,-8) = false := by
  cases high <;> decide +kernel

end CVLab.RepeatedGliderRelay

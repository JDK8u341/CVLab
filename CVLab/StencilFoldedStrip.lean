import CVLab.RegionAffineReadout
import CVLab.StencilStairFootprint

namespace CVLab.StencilCompletion

/-- Every join aligns the two facing boundary rows. The horizontal
    displacement is signed and independent at each join. -/
inductive FoldedStrip where
  | band (block : MixedStack)
  | join (horizontal : Int) (lower upper : FoldedStrip)

namespace FoldedStrip

def height : FoldedStrip → Nat
  | .band block => block.height
  | .join _ low high => low.height+(high.height-1)

def drift : FoldedStrip → Int
  | .band _ => 0
  | .join dx low high => low.drift+dx+high.drift

theorem height_ge (strip : FoldedStrip) : 5 ≤ strip.height := by
  induction strip with
  | band block => exact block.height_ge
  | join _ low high lo _ => exact Nat.le_trans lo (Nat.le_add_right ..)

def topEdge (origin : Point) (strip : FoldedStrip) : Point :=
  (origin.1+strip.drift,origin.2+(strip.height : Int)-1)

def nextOrigin (origin : Point) (strip : FoldedStrip) (dx : Int) : Point :=
  ((strip.topEdge origin).1+dx,(strip.topEdge origin).2)

def portCell (center : Point) (column : Fin 5) : Point :=
  (center.1+(column.val : Int)-2,center.2)

def sites : FoldedStrip → Point → List Point
  | .band block, origin => (StairStack.band block).footprint origin
  | .join dx low high, origin => regionUnion (sites low origin) (sites high (low.nextOrigin origin dx))

def windows : FoldedStrip → Point → List Point
  | .band block, origin => (StairStack.band block).windows origin
  | .join dx low high, origin => windows low origin ++ windows high (low.nextOrigin origin dx)

theorem sites_distinct (strip : FoldedStrip) (origin : Point) : (strip.sites origin).Nodup := by
  induction strip generalizing origin with
  | band block => exact (StairStack.band block).footprint_distinct origin
  | join dx low high lo hi => exact regionUnion_distinct _ _ (lo origin) (hi (low.nextOrigin origin dx))

theorem sites_windows (strip : FoldedStrip) (origin p : Point) :
    p ∈ strip.sites origin ↔ ∃ window ∈ strip.windows origin, within 2 window p := by
  induction strip generalizing origin with
  | band block => exact (StairStack.band block).footprint_exact origin p
  | join dx low high lo hi =>
    simp only [sites,windows,mem_regionUnion,lo,hi,List.mem_append]
    constructor
    · rintro (⟨q,member,close⟩ | ⟨q,member,close⟩)
      · exact ⟨q,Or.inl member,close⟩
      · exact ⟨q,Or.inr member,close⟩
    · rintro ⟨q,member,close⟩
      exact member.elim (fun good => Or.inl ⟨q,good,close⟩) (fun good => Or.inr ⟨q,good,close⟩)

theorem mem_band_sites (block : MixedStack) (origin p : Point) :
    p ∈ (band block).sites origin ↔ (StairStack.band block).region origin p := by
  change p ∈ (StairStack.band block).footprint origin ↔ _
  rw [StairStack.footprint_exact,StairStack.region_windows]

theorem sites_y (strip : FoldedStrip) (origin p : Point) (inside : p ∈ strip.sites origin) :
    origin.2 ≤ p.2 ∧ p.2 < origin.2+(strip.height : Int) := by
  induction strip generalizing origin with
  | band block =>
    exact (StairStack.band block).region_y origin p ((mem_band_sites block origin p).mp inside)
  | join dx low high lo hi =>
    have h := low.height_ge
    have k := high.height_ge
    rcases (mem_regionUnion ..).mp inside with near | far
    · have found := lo origin near
      simp only [height]
      omega
    · have found := hi (low.nextOrigin origin dx) far
      simp only [nextOrigin,topEdge,Prod.snd,height] at found ⊢
      omega

theorem sites_bottom (strip : FoldedStrip) (origin p : Point) (atBottom : p.2 = origin.2) :
    p ∈ strip.sites origin ↔ origin.1-2 ≤ p.1 ∧ p.1 ≤ origin.1+2 := by
  induction strip generalizing origin with
  | band block =>
    exact (mem_band_sites block origin p).trans ((StairStack.band block).region_bottom origin p atBottom)
  | join dx low high lo hi =>
    have height := low.height_ge
    rw [sites,mem_regionUnion,lo origin atBottom]
    have impossible : p ∉ high.sites (low.nextOrigin origin dx) := by
      intro inside
      have tooHigh := (high.sites_y (low.nextOrigin origin dx) p inside).1
      simp only [nextOrigin,topEdge,Prod.snd] at tooHigh
      omega
    simp only [impossible,or_false]

theorem topEdge_join (low high : FoldedStrip) (dx : Int) (origin : Point) :
    (join dx low high).topEdge origin = high.topEdge (low.nextOrigin origin dx) := by
  have tall := high.height_ge
  apply Prod.ext <;> simp only [topEdge,nextOrigin,Prod.fst,Prod.snd,height,drift,Int.natCast_add] <;> omega

theorem nextOrigin_join (a b : FoldedStrip) (dx dy : Int) (origin : Point) :
    (join dx a b).nextOrigin origin dy = b.nextOrigin (a.nextOrigin origin dx) dy := by
  simp only [nextOrigin,topEdge_join]

theorem windows_assoc (a b c : FoldedStrip) (dx dy : Int) (origin : Point) :
    (join dy (join dx a b) c).windows origin = (join dx a (join dy b c)).windows origin := by
  simp only [windows,nextOrigin_join,List.append_assoc]

theorem sites_assoc (a b c : FoldedStrip) (dx dy : Int) (origin : Point) :
    (join dy (join dx a b) c).sites origin = (join dx a (join dy b c)).sites origin := by
  simp only [sites,nextOrigin_join,regionUnion_assoc]

theorem sites_top (strip : FoldedStrip) (origin p : Point) (atTop : p.2 = (strip.topEdge origin).2) :
    p ∈ strip.sites origin ↔ (strip.topEdge origin).1-2 ≤ p.1 ∧
      p.1 ≤ (strip.topEdge origin).1+2 := by
  induction strip generalizing origin with
  | band block =>
    exact (mem_band_sites block origin p).trans ((StairStack.band block).region_top origin p atTop)
  | join dx low high lo hi =>
    rw [topEdge_join] at atTop ⊢
    rw [sites,mem_regionUnion,hi (low.nextOrigin origin dx) atTop]
    have tall := high.height_ge
    have impossible : p ∉ low.sites origin := by
      intro inside
      have tooLow := (low.sites_y origin p inside).2
      simp only [nextOrigin,topEdge,Prod.snd] at atTop
      omega
    simp only [impossible,false_or]

theorem bottom_cell (strip : FoldedStrip) (origin : Point) (i : Fin 5) :
    portCell origin i ∈ strip.sites origin := by
  apply (strip.sites_bottom origin (portCell origin i) rfl).mpr
  have small := i.isLt
  simp only [portCell,Prod.fst]
  omega

theorem top_cell (strip : FoldedStrip) (origin : Point) (i : Fin 5) :
    portCell (strip.topEdge origin) i ∈ strip.sites origin := by
  apply (strip.sites_top origin (portCell (strip.topEdge origin) i) rfl).mpr
  have small := i.isLt
  simp only [portCell,Prod.fst]
  omega

private theorem member_portRow (p center : Point) (aligned : p.2 = center.2)
    (bounds : center.1-2 ≤ p.1 ∧ p.1 ≤ center.1+2) : ∃ i : Fin 5, p = portCell center i := by
  let j := (p.1-(center.1-2)).toNat
  have val : p.1 = center.1+(j : Int)-2 := by dsimp [j]; omega
  have inside : j < 5 := by omega
  exact ⟨⟨j,inside⟩,Prod.ext val aligned⟩

theorem shared_ports (low high : FoldedStrip) (origin p : Point) (dx : Int)
    (a : p ∈ low.sites origin) (b : p ∈ high.sites (low.nextOrigin origin dx)) :
    (∃ i, p = portCell (low.topEdge origin) i) ∧
      (∃ i, p = portCell (low.nextOrigin origin dx) i) := by
  have below := (low.sites_y origin p a).2
  have above := (high.sites_y (low.nextOrigin origin dx) p b).1
  have aligned : p.2 = (low.topEdge origin).2 := by
    simp only [nextOrigin,topEdge,Prod.snd] at above ⊢
    omega
  exact ⟨member_portRow p _ aligned ((low.sites_top origin p aligned).mp a),
    member_portRow p _ aligned ((high.sites_bottom (low.nextOrigin origin dx) p aligned).mp b)⟩

def accepts (high : Bool) (strip : FoldedStrip) (origin : Point) (seed : Config) : Bool :=
  (strip.windows origin).all (fun p => timedCode high 1 p seed == 258)

theorem accepts_join (high : Bool) (dx : Int) (low upper : FoldedStrip) (origin : Point) (seed : Config) :
    (join dx low upper).accepts high origin seed =
      (low.accepts high origin seed && upper.accepts high (low.nextOrigin origin dx) seed) := by
  simp only [accepts,windows,List.all_append]

theorem depends (high : Bool) (strip : FoldedStrip) (origin : Point) :
    regionDepends (strip.sites origin) (strip.accepts high origin) := by
  intro a b agree
  apply Bool.eq_iff_iff.mpr
  simp only [accepts,List.all_eq_true]
  apply forall_congr'
  intro site
  apply forall_congr'
  intro listed
  have same : timedCode high 1 site a = timedCode high 1 site b := by
    unfold timedCode
    apply congrArg (representative high)
    apply timed_mask_congr
    intro p close
    exact agree p ((strip.sites_windows origin p).mpr ⟨site,listed,close⟩)
  rw [same]

def rowPortTotal (accept : Config → Bool) (port : Point) : Prop :=
  ∀ donor : Config, ∃ seed, accept seed = true ∧
    ∀ i : Fin 5, seed (portCell port i) = donor (portCell port i)

theorem band_accepts (high : Bool) (block : MixedStack) (origin : Point) (seed : Config) :
    (band block).accepts high origin seed = (StairStack.band block).planeReadout high seed origin := by
  rw [StairStack.planeReadout_windows]
  rfl

private theorem band_ports (high : Bool) (block : MixedStack) (origin : Point) :
    rowPortTotal ((band block).accepts high origin) origin ∧
      rowPortTotal ((band block).accepts high origin) ((band block).topEdge origin) := by
  let chart := StairStack.band block
  have complete := block.completeEnds high
  have acceptsPlace (bits : BitVec block.width) (good : block.readout high bits = true) :
      (band block).accepts high origin (chart.place origin bits) = true := by
    rw [band_accepts,← chart.readout_place]
    exact good
  constructor
  · intro donor
    let wanted := OddSupport.writeBits fun i : Fin 5 => donor (portCell origin i)
    obtain ⟨bits,good,reads⟩ := complete.low wanted
    refine ⟨chart.place origin bits,acceptsPlace bits good,?_⟩
    intro i
    have bit := congrArg (fun data : BitVec 5 => data.getLsbD i.val) reads
    simp only [BitVec.getLsbD_extractLsb',i.isLt,decide_true,Bool.true_and,Nat.zero_add] at bit
    exact (chart.place_bottom origin bits i).trans (bit.trans (OddSupport.readBits_writeBits _ i))
  · intro donor
    let edge := (band block).topEdge origin
    let wanted := OddSupport.writeBits fun i : Fin 5 => donor (portCell edge i)
    obtain ⟨bits,good,reads⟩ := complete.high wanted
    refine ⟨chart.place origin bits,acceptsPlace bits good,?_⟩
    intro i
    have bit := congrArg (fun data : BitVec 5 => data.getLsbD i.val) reads
    simp only [BitVec.getLsbD_extractLsb',i.isLt,decide_true,Bool.true_and] at bit
    have onTop := chart.place_top origin bits i
    have actual : portCell edge i = (origin.1+(chart.drift : Int)+(i.val : Int)-2,origin.2+(chart.height : Int)-1) := by
      simp only [portCell,edge,topEdge,drift,chart,StairStack.drift,StairStack.height,height,
        Prod.fst,Prod.snd,Int.natCast_zero]
    rw [← actual] at onTop
    exact onTop.trans (bit.trans (OddSupport.readBits_writeBits _ i))

private theorem agree_from_bottom (low upper : FoldedStrip) (origin : Point) (dx : Int) (a b : Config)
    (same : ∀ i, b (portCell (low.nextOrigin origin dx) i) = a (portCell (low.nextOrigin origin dx) i)) :
    compatibleRegions (low.sites origin) (upper.sites (low.nextOrigin origin dx)) a b := by
  intro p inLow inHigh
  obtain ⟨i,loc⟩ := (shared_ports low upper origin p dx inLow inHigh).2
  rw [loc]
  exact (same i).symm

private theorem agree_from_top (low upper : FoldedStrip) (origin : Point) (dx : Int) (a b : Config)
    (same : ∀ i, a (portCell (low.topEdge origin) i) = b (portCell (low.topEdge origin) i)) :
    compatibleRegions (low.sites origin) (upper.sites (low.nextOrigin origin dx)) a b := by
  intro p inLow inHigh
  obtain ⟨i,loc⟩ := (shared_ports low upper origin p dx inLow inHigh).1
  rw [loc]
  exact same i

theorem ports_complete (high : Bool) (strip : FoldedStrip) (origin : Point) :
    rowPortTotal (strip.accepts high origin) origin ∧
      rowPortTotal (strip.accepts high origin) (strip.topEdge origin) := by
  induction strip generalizing origin with
  | band block => exact band_ports high block origin
  | join dx low upper lo hi =>
    let next := low.nextOrigin origin dx
    constructor
    · intro donor
      obtain ⟨a,goodA,bottom⟩ := (lo origin).1 donor
      obtain ⟨b,goodB,reads⟩ := (hi next).1 a
      let together := pasteRegion (low.sites origin) a b
      have compatible := agree_from_bottom low upper origin dx a b reads
      refine ⟨together,?_,?_⟩
      · rw [accepts_join]
        exact pasteRegion_accepts (low.depends high origin) (upper.depends high next) goodA goodB compatible
      · intro i
        exact (pasteRegion_left _ a b _ (low.bottom_cell origin i)).trans (bottom i)
    · intro donor
      obtain ⟨b,goodB,top⟩ := (hi next).2 donor
      obtain ⟨a,goodA,reads⟩ := (lo origin).2 b
      let together := pasteRegion (low.sites origin) a b
      have compatible := agree_from_top low upper origin dx a b reads
      refine ⟨together,?_,?_⟩
      · rw [accepts_join]
        exact pasteRegion_accepts (low.depends high origin) (upper.depends high next) goodA goodB compatible
      · intro i
        rw [topEdge_join]
        exact (pasteRegion_right compatible _ (upper.top_cell next i)).trans (top i)

private theorem capture_at_cell (chart : StairStack) (origin : Point) (seed : Config) (i : Fin chart.width) :
    (chart.capture origin seed).getLsbD i.val = seed (chart.address origin i) := by
  have localFact := chart.address_local origin i
  exact (localFact.2 _).symm.trans (chart.place_capture origin seed _ localFact.1)

private theorem capture_xor (chart : StairStack) (origin : Point) (a b : Config) :
    chart.capture origin (xorPlane a b) = chart.capture origin a ^^^ chart.capture origin b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  let index : Fin chart.width := ⟨i,bound⟩
  change (chart.capture origin (xorPlane a b)).getLsbD index.val =
    (chart.capture origin a ^^^ chart.capture origin b).getLsbD index.val
  rw [BitVec.getLsbD_xor,capture_at_cell,capture_at_cell,capture_at_cell]
  rfl

private theorem band_rigid (high : Bool) (block : MixedStack) (origin : Point) :
    regionRigid ((band block).sites origin) ((band block).accepts high origin) := by
  intro delta unchanged p inside
  let chart := StairStack.band block
  have localPeriod (bits : BitVec chart.width) :
      chart.readout high (bits ^^^ chart.capture origin delta) = chart.readout high bits := by
    let seed := chart.place origin bits
    have withShift : chart.capture origin (xorPlane seed delta) = bits ^^^ chart.capture origin delta := by
      rw [capture_xor,chart.capture_place origin bits]
    rw [← withShift,chart.readout_capture,← band_accepts,unchanged seed,band_accepts,← chart.readout_place]
  have zero := chart.rigid high (chart.capture origin delta) localPeriod
  obtain ⟨i,placeAt⟩ := chart.address_covers origin p ((mem_band_sites block origin p).mp inside)
  have value := capture_at_cell chart origin delta i
  rw [zero,placeAt] at value
  exact value.symm.trans (show (0#chart.width).getLsbD i.val = false from BitVec.getLsbD_zero)

theorem extend_upper (high : Bool) (low upper : FoldedStrip) (origin : Point) (dx : Int) (a : Config) :
    ∃ b, upper.accepts high (low.nextOrigin origin dx) b = true ∧
      compatibleRegions (low.sites origin) (upper.sites (low.nextOrigin origin dx)) a b := by
  obtain ⟨b,good,reads⟩ := (upper.ports_complete high (low.nextOrigin origin dx)).1 a
  exact ⟨b,good,agree_from_bottom low upper origin dx a b reads⟩

theorem extend_lower (high : Bool) (low upper : FoldedStrip) (origin : Point) (dx : Int) (b : Config) :
    ∃ a, low.accepts high origin a = true ∧
      compatibleRegions (low.sites origin) (upper.sites (low.nextOrigin origin dx)) a b := by
  obtain ⟨a,good,reads⟩ := (low.ports_complete high origin).2 b
  exact ⟨a,good,agree_from_top low upper origin dx a b reads⟩

theorem rigid (high : Bool) (strip : FoldedStrip) (origin : Point) :
    regionRigid (strip.sites origin) (strip.accepts high origin) := by
  induction strip generalizing origin with
  | band block => exact band_rigid high block origin
  | join dx low upper lo hi =>
    let next := low.nextOrigin origin dx
    rw [show (join dx low upper).accepts high origin =
      (fun seed => low.accepts high origin seed && upper.accepts high next seed) from
        funext (accepts_join high dx low upper origin)]
    exact regionRigid_join (low.depends high origin) (upper.depends high next) (lo origin) (hi next)
      (fun a _ => extend_upper high low upper origin dx a) (fun b _ => extend_lower high low upper origin dx b)

private def commonRow (center : Point) (dx : Int) : List Point :=
  (List.range (5-dx.natAbs)).map fun (i : Nat) =>
    (max center.1 (center.1+dx)-2+(i : Int),center.2)

private theorem commonRow_distinct (center : Point) (dx : Int) : (commonRow center dx).Nodup := by
  apply List.pairwise_map.mpr
  exact (List.nodup_range).imp fun neq eq => neq (by
    have same := congrArg Prod.fst eq
    dsimp only [Prod.fst] at same
    omega)

private theorem commonRow_mem (center p : Point) (dx : Int) :
    p ∈ commonRow center dx ↔ p.2 = center.2 ∧ center.1-2 ≤ p.1 ∧ p.1 ≤ center.1+2 ∧
      center.1+dx-2 ≤ p.1 ∧ p.1 ≤ center.1+dx+2 := by
  let start := max center.1 (center.1+dx)-2
  have col (x : Int) :
      (center.1-2 ≤ x ∧ x ≤ center.1+2 ∧ center.1+dx-2 ≤ x ∧ x ≤ center.1+dx+2) ↔
      start ≤ x ∧ x < start+((5-dx.natAbs : Nat) : Int) := by
    by_cases sign : 0 ≤ dx
    · have abs := Int.natAbs_of_nonneg sign
      dsimp only [start]
      rw [Int.max_eq_right (by omega : center.1 ≤ center.1+dx)]
      omega
    · have abs := Int.ofNat_natAbs_of_nonpos (by omega : dx ≤ 0)
      dsimp only [start]
      rw [Int.max_eq_left (by omega : center.1+dx ≤ center.1)]
      omega
  simp only [commonRow,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,inside,rfl⟩
    exact ⟨rfl,(col (start+(i : Int))).mpr (by omega)⟩
  · rintro ⟨eqY,inside⟩
    obtain ⟨lower,upper⟩ := (col p.1).mp inside
    let i := (p.1-start).toNat
    have loc : start+(i : Int) = p.1 := by dsimp [i]; omega
    have bound : i < 5-dx.natAbs := by omega
    exact ⟨i,bound,Prod.ext loc eqY.symm⟩

private theorem commonRow_exact (dx : Int) (low upper : FoldedStrip) (origin p : Point) :
    p ∈ commonRow (low.topEdge origin) dx ↔
      p ∈ low.sites origin ∧ p ∈ upper.sites (low.nextOrigin origin dx) := by
  rw [commonRow_mem]
  constructor
  · rintro ⟨aligned,al,ar,bl,br⟩
    exact ⟨(low.sites_top origin p aligned).mpr ⟨al,ar⟩,
      (upper.sites_bottom (low.nextOrigin origin dx) p aligned).mpr ⟨bl,br⟩⟩
  · rintro ⟨a,b⟩
    have below := (low.sites_y origin p a).2
    have above := (upper.sites_y (low.nextOrigin origin dx) p b).1
    have aligned : p.2 = (low.topEdge origin).2 := by
      simp only [nextOrigin,topEdge,Prod.snd] at above ⊢
      omega
    exact ⟨aligned,((low.sites_top origin p aligned).mp a).1,((low.sites_top origin p aligned).mp a).2,
      (upper.sites_bottom (low.nextOrigin origin dx) p aligned).mp b⟩

theorem sites_length_join (dx : Int) (low upper : FoldedStrip) (origin : Point) :
    ((join dx low upper).sites origin).length =
      (low.sites origin).length+(upper.sites (low.nextOrigin origin dx)).length-(5-dx.natAbs) := by
  have length := regionUnion_length (low.sites origin) (upper.sites (low.nextOrigin origin dx))
    (commonRow (low.topEdge origin) dx) (upper.sites_distinct _) (commonRow_distinct _ _)
    (commonRow_exact dx low upper origin)
  change ((join dx low upper).sites origin).length+(commonRow (low.topEdge origin) dx).length = _ at length
  simp only [commonRow,List.length_map,List.length_range] at length
  omega

def readout (high : Bool) (strip : FoldedStrip) (origin : Point) : BitVec (strip.sites origin).length → Bool :=
  packedRegionReadout (strip.sites origin) (strip.accepts high origin)

theorem readout_assoc (high : Bool) (a b c : FoldedStrip) (dx dy : Int) (origin : Point)
    (bits : BitVec ((join dy (join dx a b) c).sites origin).length) :
    (join dy (join dx a b) c).readout high origin bits =
      (join dx a (join dy b c)).readout high origin
        (bits.cast (congrArg List.length (sites_assoc a b c dx dy origin))) := by
  have accepts : (join dy (join dx a b) c).accepts high origin = (join dx a (join dy b c)).accepts high origin := by
    funext seed
    simp only [FoldedStrip.accepts,windows_assoc]
  have aligned (left right : List Point) (same : left = right) (f : Config → Bool) (v : BitVec left.length) :
      packedRegionReadout left f v = packedRegionReadout right f (v.cast (congrArg List.length same)) := by
    cases same
    rfl
  unfold readout
  rw [accepts]
  exact aligned _ _ (sites_assoc a b c dx dy origin) _ bits

theorem readout_capture (high : Bool) (strip : FoldedStrip) (origin : Point) (seed : Config) :
    strip.readout high origin (BitVec.ofFin (encodeSites (strip.sites origin) seed)) =
      strip.accepts high origin seed :=
  packedRegion_encode _ _ (strip.depends high origin) seed

/-- The sharp affine summary width of a signed strip is its full distinct
    radius-two input footprint, including when horizontal shifts reverse. -/
theorem affineWidth (high : Bool) (strip : FoldedStrip) (origin : Point) (summary : Nat) :
    (∃ encode : BitVec (strip.sites origin).length → BitVec summary, ∃ decode : BitVec summary → Bool,
      (∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0) ∧
      (∀ input, decode (encode input) = strip.readout high origin input)) ↔
      (strip.sites origin).length ≤ summary :=
  affineReadoutWidth_iff _
    (packedRegion_noPeriod _ (strip.sites_distinct origin) _ (strip.depends high origin) (strip.rigid high origin)) summary

end FoldedStrip
end CVLab.StencilCompletion

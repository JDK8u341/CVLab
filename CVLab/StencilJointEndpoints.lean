import CVLab.StencilEndpointMinimality
import CVLab.StencilStripFork
import CVLab.Certificates.StencilRepeatedEndsLife
import CVLab.Certificates.StencilRepeatedEndsHighLife

namespace CVLab.StencilCompletion

theorem repeatedEndpoints_complete (high : Bool) (extra : Nat) (bottom top : Row5) :
    ∃ lower upper, Nonempty (RowFragment high (bottom,lower) (upper,top) (overlapWord (extra+2))) := by
  cases high
  · exact RepeatedEndsLife.complete extra bottom top
  · exact RepeatedEndsHighLife.complete extra bottom top

namespace MixedStack

def fitsEnds (high : Bool) (band : MixedStack) (low top : BitVec 5) : Prop :=
  ∃ bits : BitVec band.width, band.readout high bits = true ∧
    bits.extractLsb' 0 5 = low ∧ bits.extractLsb' (band.width-5) 5 = top

private theorem fitsRun_of_fragment {high : Bool} {extra : Nat} {low top : BitVec 5}
    (proof : ∃ innerLow innerTop, Nonempty
      (RowFragment high (low.toFin,innerLow) (innerTop,top.toFin) (overlapWord (extra+1)))) :
    (run extra).fitsEnds high low top := by
  obtain ⟨below,above,⟨certificate⟩⟩ := proof
  obtain ⟨bits,good,l,r⟩ := certificate.packEndpoints
  simp only [rowWord,BitVec.ofFin_toFin] at l r
  exact ⟨bits,by rw [readout,stripReadout_transfer]; exact good,l,r⟩

theorem fitsEnds_join (high : Bool) (shared : Bool) (lo hi : MixedStack) (low top middle : BitVec 5)
    (a : lo.fitsEnds high low middle) (b : hi.fitsEnds high middle top) :
    (join shared lo hi).fitsEnds high low top := by
  obtain ⟨left,leftGood,leftBottom,leftTop⟩ := a
  obtain ⟨right,rightGood,rightBottom,rightTop⟩ := b
  let k := 5*seamRows shared
  have kBound : k ≤ 5 := by have := seamRows_le shared; simp only [k]; omega
  have aWide := lo.width_ge
  have bWide := hi.width_ge
  have agreement : left.extractLsb' (lo.width-k) k = right.extractLsb' 0 k := by
    have l := congrArg (fun bits : BitVec 5 => bits.extractLsb' (5-k) k) leftTop
    have r := congrArg (fun bits : BitVec 5 => bits.extractLsb' 0 k) rightBottom
    dsimp only at l r
    rw [extract_nested left (lo.width-5) 5 (5-k) k (by omega),show lo.width-5+(5-k) = lo.width-k by omega] at l
    rw [extract_nested right 0 5 0 k (by omega),Nat.zero_add] at r
    cases shared
    · simp [k,seamRows]
    · exact l.trans r.symm
  obtain ⟨bits,p,q⟩ := overlapping_extracts_surj (by omega : k ≤ lo.width) (by omega : k ≤ hi.width) left right agreement
  refine ⟨bits,?_,?_,?_⟩
  · change overlapReadouts k (lo.readout high) (hi.readout high) bits = true
    simp only [overlapReadouts,p,q,leftGood,rightGood,Bool.and_self]
  · rw [← leftBottom,← p,extract_nested bits 0 lo.width 0 5 (by omega),Nat.zero_add]
  · change bits.extractLsb' (lo.width+(hi.width-k)-5) 5 = top
    have last := congrArg (fun v : BitVec hi.width => v.extractLsb' (hi.width-5) 5) q
    dsimp only at last
    rw [extract_nested bits (lo.width-k) hi.width (hi.width-5) 5 (by omega),rightTop,
      show lo.width-k+(hi.width-5) = lo.width+(hi.width-k)-5 by omega] at last
    exact last

theorem fitsEnds_run (high : Bool) (extra : Nat) (low top : BitVec 5)
    (possible : high = true ∨ extra > 0 ∨ low = 0 ∨ top = 0) : (run extra).fitsEnds high low top := by
  cases extra with
  | zero =>
    apply fitsRun_of_fragment
    apply (singleWindowEnds_exact high low.toFin top.toFin).mp
    rw [singleWindowEnds_formula]
    rcases possible with hr | impossible | hb | ht
    · simp [endsFormula,hr]
    · omega
    · simp [endsFormula,hb]
    · simp [endsFormula,ht,exactlyOneOf]
  | succ count => exact fitsRun_of_fragment (repeatedEndpoints_complete high count low.toFin top.toFin)

theorem fitsEnds_zero (high : Bool) (band : MixedStack) (low top : BitVec 5) (zero : low = 0 ∨ top = 0) :
    band.fitsEnds high low top := by
  induction band generalizing low top with
  | run extra => exact fitsEnds_run high extra low top (Or.inr (Or.inr zero))
  | join shared lo hi hlo hhi =>
    exact fitsEnds_join high shared lo hi low top 0 (hlo low 0 (Or.inr rfl)) (hhi 0 top (Or.inl rfl))

/-- From the second window onward, both exterior rows of any vertical
    band with gaps three, four or five can be prescribed together. -/
theorem fitsEnds_complete (high : Bool) (band : MixedStack) (low top : BitVec 5)
    (enough : high = true ∨ 2 ≤ band.windows) : band.fitsEnds high low top := by
  cases band with
  | run extra =>
    apply fitsEnds_run
    rcases enough with h | w
    · exact Or.inl h
    · exact Or.inr (Or.inl (by simpa only [windows,Nat.succ_le_succ_iff] using w))
  | join shared lo hi =>
    exact fitsEnds_join high shared lo hi low top 0 (lo.fitsEnds_zero high low 0 (Or.inr rfl))
      (hi.fitsEnds_zero high 0 top (Or.inl rfl))

end MixedStack

namespace FoldedStrip

def matchesPort (seed : Config) (port : Point) (row : BitVec 5) : Prop :=
  ∀ i : Fin 5, seed (portCell port i) = row.getLsbD i.val

def fitsEnds (high : Bool) (strip : FoldedStrip) (origin : Point) (bottom top : BitVec 5) : Prop :=
  ∃ seed, strip.accepts high origin seed = true ∧ matchesPort seed origin bottom ∧
    matchesPort seed (strip.topEdge origin) top

theorem band_fitsEnds (high : Bool) (block : MixedStack) (origin : Point) (bottom top : BitVec 5)
    (found : block.fitsEnds high bottom top) : (band block).fitsEnds high origin bottom top := by
  obtain ⟨bits,good,lower,upper⟩ := found
  let chart := StairStack.band block
  refine ⟨chart.place origin bits,?_,?_,?_⟩
  · rw [band_accepts,← chart.readout_place]
    exact good
  · intro i
    have bit := congrArg (fun x : BitVec 5 => x.getLsbD i.val) lower
    simp only [BitVec.getLsbD_extractLsb',i.isLt,decide_true,Bool.true_and,Nat.zero_add] at bit
    exact (chart.place_bottom origin bits i).trans bit
  · intro i
    have bit := congrArg (fun x : BitVec 5 => x.getLsbD i.val) upper
    simp only [BitVec.getLsbD_extractLsb',i.isLt,decide_true,Bool.true_and] at bit
    simpa only [portCell,topEdge,drift,height,chart,StairStack.drift,StairStack.width,StairStack.height,
      Prod.fst,Prod.snd,Int.natCast_zero,Int.add_zero] using (chart.place_top origin bits i).trans bit

theorem fitsEnds_join (high : Bool) (low upper : FoldedStrip) (origin : Point) (dx : Int) (bottom top : BitVec 5)
    (lo : low.fitsEnds high origin bottom 0) (hi : upper.fitsEnds high (low.nextOrigin origin dx) 0 top) :
    (join dx low upper).fitsEnds high origin bottom top := by
  let next := low.nextOrigin origin dx
  obtain ⟨a,goodA,atBottom,leftContact⟩ := lo
  obtain ⟨b,goodB,rightContact,atTop⟩ := hi
  have agreement : compatibleRegions (low.sites origin) (upper.sites next) a b := by
    intro p below above
    obtain ⟨⟨i,first⟩,⟨j,second⟩⟩ := low.shared_ports upper origin p dx below above
    have l : a p = false := by
      rw [first,leftContact i]
      exact BitVec.getLsbD_zero
    have r : b p = false := by
      rw [second,rightContact j]
      exact BitVec.getLsbD_zero
    exact l.trans r.symm
  refine ⟨pasteRegion (low.sites origin) a b,?_,?_,?_⟩
  · rw [accepts_join]
    exact pasteRegion_accepts (low.depends high origin) (upper.depends high next) goodA goodB agreement
  · intro i
    exact (pasteRegion_left _ _ _ _ (low.bottom_cell origin i)).trans (atBottom i)
  · rw [topEdge_join]
    intro i
    exact (pasteRegion_right agreement _ (upper.top_cell next i)).trans (atTop i)

theorem fitsEnds_zero (high : Bool) (strip : FoldedStrip) (origin : Point) (bottom top : BitVec 5)
    (zero : bottom = 0 ∨ top = 0) : strip.fitsEnds high origin bottom top := by
  induction strip generalizing origin bottom top with
  | band block => exact band_fitsEnds high block origin bottom top (block.fitsEnds_zero high bottom top zero)
  | join dx low upper lo hi =>
    exact fitsEnds_join high low upper origin dx bottom top (lo origin bottom 0 (Or.inr rfl))
      (hi (low.nextOrigin origin dx) 0 top (Or.inl rfl))

def windowCount : FoldedStrip → Nat
  | .band block => block.windows
  | .join _ low upper => low.windowCount+upper.windowCount

theorem fitsEnds_complete (high : Bool) (strip : FoldedStrip) (origin : Point) (bottom top : BitVec 5)
    (enough : high = true ∨ 2 ≤ strip.windowCount) : strip.fitsEnds high origin bottom top := by
  cases strip with
  | band block => exact band_fitsEnds high block origin bottom top (block.fitsEnds_complete high bottom top enough)
  | join dx low upper =>
    exact fitsEnds_join high low upper origin dx bottom top (low.fitsEnds_zero high origin bottom 0 (Or.inr rfl))
      (upper.fitsEnds_zero high (low.nextOrigin origin dx) 0 top (Or.inl rfl))

theorem fork_endpoints_complete (high : Bool) (host : FoldedStrip) (origin : Point) (arms : List BandArm)
    (separated : arms.Pairwise armSeparated) (bottom : BitVec 5) (top : BandArm → BitVec 5) :
    ∃ seed, (host.forkWindows origin arms).all (fun p => timedCode high 1 p seed == 258) = true ∧
      matchesPort seed origin bottom ∧ ∀ arm ∈ arms,
        matchesPort seed ((band arm.2).topEdge (host.nextOrigin origin arm.1)) (top arm) := by
  let diagrams (children : List BandArm) := children.map (bandArm high host origin)
  obtain ⟨base,accepted,low,hostTop⟩ := host.fitsEnds_zero high origin bottom 0 (Or.inr rfl)
  have together (children : List BandArm) (allowed : children.Pairwise armSeparated) :
      ∃ seed, RegionArm.starAccept (diagrams children) seed = true ∧ (∀ p ∈ host.sites origin, seed p = base p) ∧
        ∀ arm ∈ children, matchesPort seed ((band arm.2).topEdge (host.nextOrigin origin arm.1)) (top arm) := by
    induction children with
    | nil => exact ⟨base,accepted,fun _ _ => rfl,by simp⟩
    | cons arm rest ih =>
      obtain ⟨contacts,previous⟩ := List.pairwise_cons.mp allowed
      obtain ⟨prior,good,reads,previousTops⟩ := ih previous
      let next := host.nextOrigin origin arm.1
      let child := band arm.2
      obtain ⟨piece,goodPiece,inner,outer⟩ := band_fitsEnds high arm.2 next 0 (top arm)
        (arm.2.fitsEnds_zero high 0 (top arm) (Or.inl rfl))
      have agree : compatibleRegions (RegionArm.starSites (diagrams rest)) (child.sites next) prior piece := by
        intro p seen onArm
        rw [show RegionArm.starSites (diagrams rest) = host.forkSites origin rest from
          fork_certificateSites high host origin rest] at seen
        rcases (mem_forkSites host origin rest p).mp seen with onHost | ⟨older,member,onOlder⟩
        · obtain ⟨⟨i,atHost⟩,⟨j,atChild⟩⟩ := host.shared_ports child origin p arm.1 onHost onArm
          have l : base p = false := (congrArg base atHost).trans ((hostTop i).trans BitVec.getLsbD_zero)
          have r : piece p = false := (congrArg piece atChild).trans ((inner j).trans BitVec.getLsbD_zero)
          exact (reads p onHost).trans (l.trans r.symm)
        · exact (arms_disjoint host origin (contacts older member) p onArm onOlder).elim
      let occupied := RegionArm.starSites (diagrams rest)
      refine ⟨pasteRegion occupied prior piece,?_,?_,?_⟩
      · exact pasteRegion_accepts (RegionArm.starAccept_depends (diagrams rest) (host.depends high origin))
          (child.depends high next) good goodPiece agree
      · intro p onHost
        have found := (RegionArm.mem_starSites (diagrams rest) p).mpr (Or.inl onHost)
        exact (pasteRegion_left _ _ _ _ found).trans (reads p onHost)
      · intro other member i
        rcases List.mem_cons.mp member with rfl | older
        · exact (pasteRegion_right agree _ (child.top_cell next i)).trans (outer i)
        · have onOlder := (band other.2).top_cell (host.nextOrigin origin other.1) i
          have found := (RegionArm.mem_starSites (diagrams rest) _).mpr
            (Or.inr ⟨bandArm high host origin other,List.mem_map.mpr ⟨other,older,rfl⟩,onOlder⟩)
          exact (pasteRegion_left _ _ _ _ found).trans (previousTops other older i)
  obtain ⟨seed,good,reads,tops⟩ := together arms separated
  rw [fork_certificateAccept high host origin arms seed] at good
  exact ⟨seed,good,fun i => (reads _ (host.bottom_cell origin i)).trans (low i),tops⟩

end FoldedStrip
end CVLab.StencilCompletion

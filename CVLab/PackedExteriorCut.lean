import CVLab.ExteriorCutBanks
import CVLab.PackedStencilCone

namespace CVLab.CausalColumnSeam.ExteriorCut

/-- The rectangle needed to certify all cuts up to `depth` along the
    same seam segment. The initial exterior has `width` columns. -/
def cutRaster (depth width span : Nat) (origin : Int) : PlanarRaster :=
  ⟨(0,origin-(depth : Int)),width+1+2*depth,span+2*depth⟩

private def seedPoints (depth span : Nat) (origin : Int) (line : Int → Bool) (rows : Int → Row width) : List Point :=
  (List.finRange (span+2*depth)).flatMap fun i =>
    (List.finRange (width+1)).filterMap fun j =>
      let site : Point := ((j.val : Int),origin-(depth : Int)+(i.val : Int))
      if seed line rows site then some site else none

private theorem mem_seedPoints (depth span : Nat) (origin : Int) (line : Int → Bool) (rows : Int → Row width) (p : Point) :
    p ∈ seedPoints depth span origin line rows ↔
      (cutRaster depth width span origin).contains p ∧ seed line rows p = true := by
  constructor
  · intro mem
    obtain ⟨i,_,fromRow⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,_,value⟩ := List.mem_filterMap.mp fromRow
    have height := i.isLt
    have x := j.isLt
    revert value
    let site : Point := ((j.val : Int),origin-(depth : Int)+(i.val : Int))
    change (if seed line rows site then (some site : Option Point) else none) = some p → _
    split
    · rename_i on
      intro aligned
      rw [← Option.some.inj aligned]
      refine ⟨?_,on⟩
      simp only [site,cutRaster,PlanarRaster.contains,inRect,Prod.fst,Prod.snd,Int.natCast_add,Int.natCast_mul,Int.natCast_one]
      omega
    · simp
  · rintro ⟨inside,on⟩
    have near : p.1 ≤ (width : Int) := by
      by_cases excess : (width : Int) < p.1
      · rw [seed_far line rows excess] at on
        contradiction
      · omega
    simp only [cutRaster,PlanarRaster.contains,inRect,Prod.fst,Prod.snd,Int.natCast_add,Int.natCast_mul,Int.natCast_one] at inside
    let i : Fin (span+2*depth) := ⟨(p.2-origin+(depth : Int)).toNat,by omega⟩
    let j : Fin (width+1) := ⟨p.1.toNat,by omega⟩
    have aligned : ((j.val : Int),origin-(depth : Int)+(i.val : Int)) = p := by
      apply Prod.ext <;> dsimp [i,j] <;> omega
    apply List.mem_flatMap.mpr
    refine ⟨i,mem_finRange _,List.mem_filterMap.mpr ⟨j,mem_finRange _,?_⟩⟩
    change (if seed line rows ((j.val : Int),origin-(depth : Int)+(i.val : Int))
      then some ((j.val : Int),origin-(depth : Int)+(i.val : Int)) else none) = some p
    simp only [aligned,on,if_true]

/-- Pack just the seam and the original exterior columns. The remainder
    of the locality rectangle begins blank. -/
def packSeed (depth span : Nat) (origin : Int) (line : Int → Bool) (rows : Int → Row width) :
    BitVec (cutRaster depth width span origin).capacity :=
  (cutRaster depth width span origin).encode (seedPoints depth span origin line rows)

theorem packSeed_exact (depth span : Nat) (origin : Int) (line : Int → Bool) (rows : Int → Row width) (p : Point)
    (inside : (cutRaster depth width span origin).contains p) :
    (cutRaster depth width span origin).read (packSeed depth span origin line rows) p = seed line rows p := by
  unfold packSeed
  rw [PlanarRaster.encode_exact _ _ (fun q mem => ((mem_seedPoints depth span origin line rows q).mp mem).1)]
  apply Bool.eq_iff_iff.mpr
  simp only [finitePattern,List.contains_iff_mem,mem_seedPoints,inside,true_and]

def cutCells (box : PlanarRaster) (word : BitVec box.capacity) (phase width : Nat) (center : Int) :
    Vector Bool (width+1) :=
  .ofFn fun off => box.read word ((phase : Int)+(off.val : Int),center)

theorem cutCells_exact (high : Bool) (line : Int → Bool) (rows : Int → Row width)
    (origin : Int) (depth span phase : Nat) (withinDepth : phase ≤ depth) {center : Int}
    (inside : origin ≤ center ∧ center < origin+(span : Int)) :
    let box := cutRaster depth width span origin
    cutCells box (StencilCompletion.runWords box high phase (packSeed depth span origin line rows)) phase width center =
      evaluate (probeRule high) phase (window phase line center) (window phase rows center) := by
  intro box
  apply Vector.ext
  intro k fits
  let offset : Fin (width+1) := ⟨k,fits⟩
  let target : Point := ((phase : Int)+(offset.val : Int),center)
  have inset : box.inset phase target := by
    simp only [box,cutRaster,PlanarRaster.inset,target,Prod.fst,Prod.snd,Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    omega
  simp only [cutCells,Vector.getElem_ofFn]
  change box.read (StencilCompletion.runWords box high phase (packSeed depth span origin line rows)) target = _
  rw [StencilCompletion.runWords_inset _ _ _ _ _ inset]
  have same : StencilCompletion.rule high = probeRule high := by cases high <;> rfl
  rw [same,show (evaluate (probeRule high) phase (window phase line center) (window phase rows center))[k] =
    evolve (probeRule high) phase (seed line rows) target from evaluate_exact _ _ _ _ _ offset]
  apply evolve_local
  intro p near
  apply packSeed_exact
  simp only [box,cutRaster,PlanarRaster.contains,inRect,target,Prod.fst,Prod.snd,
    Int.natCast_add,Int.natCast_mul,Int.natCast_one] at near ⊢
  omega

def packedCut (high : Bool) (phase : Nat) (line : Int → Bool) (rows : Int → Row width) (center : Int) :
    Vector Bool (width+1) :=
  let box := cutRaster phase width 1 center
  cutCells box (StencilCompletion.runWords box high phase (packSeed phase 1 center line rows)) phase width center

theorem packedCut_exact (high : Bool) (phase : Nat) (line : Int → Bool) (rows : Int → Row width) (center : Int) :
    packedCut high phase line rows center =
      evaluate (probeRule high) phase (window phase line center) (window phase rows center) :=
  cutCells_exact high line rows center phase 1 phase (Nat.le_refl _) ⟨Int.le_refl _,by omega⟩

def pointCheck (high : Bool) (phase : Nat) (line : Int → Bool) (rows : Int → Row width) (center : Int)
    (live : Bool) : Bool :=
  let values := packedCut high phase line rows center
  cleared values && (values.get 0 == live)

theorem pointCheck_exact (q : QuietProbe.Observation span) (zero : q.delay = 0) (high : Bool)
    (phase : Nat) (origin : Int) (line : Int → Bool) (rows : Int → Row width) :
    pointCheck high phase line rows (origin+(q.center : Int)) q.live = true ↔ physical q high phase origin line rows := by
  have cone (j : Int) : q.inCone origin j ↔ j = origin+(q.center : Int) := by
    simp only [QuietProbe.Observation.inCone,zero,Int.natCast_zero,Int.sub_zero,Int.add_zero]
    omega
  simp only [physical,cone,forall_eq,zero,Nat.add_zero,Int.natCast_zero,Int.add_zero,clearAt,
    pointCheck,packedCut_exact,Bool.and_eq_true_iff,beq_iff_eq]
  rw [evaluate_exact]
  rfl

theorem pointCheck_congr (high : Bool) (phase : Nat) (line : Int → Bool) (rows other : Int → Row width)
    (center : Int) (live : Bool)
    (same : ∀ j, center-(phase : Int) ≤ j → j ≤ center+(phase : Int) → rows j = other j) :
    pointCheck high phase line rows center live = pointCheck high phase line other center live := by
  have windows : window phase rows center = window phase other center := by
    funext j
    have fits := j.isLt
    apply same <;> omega
  simp only [pointCheck,packedCut_exact,windows]

end CVLab.CausalColumnSeam.ExteriorCut

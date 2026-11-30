import CVLab.StencilStairStack

namespace CVLab.StencilCompletion
namespace StairStack

private def bandCapture (block : MixedStack) (origin : Point) (seed : Config) :
    BitVec (5*block.height) :=
  let rows := gatherRows (shift (-origin.1,0) seed) origin.2 block.height
  (packRowList rows).cast (congrArg (5 * ·) (gatherRows_length _ _ _))

/-- Read a chart from an arbitrary plane. The common portion of a seam
    occurs once in the result, in the suffix of the lower chart. -/
def capture : (stack : StairStack) → Point → Config → BitVec stack.width
  | .band block, origin, seed => (bandCapture block origin seed).cast block.width_eq.symm
  | .join east low upper, origin, seed =>
    spliceBits (5-east) (capture low origin seed) (capture upper (upperOrigin origin low east) seed)

private theorem bandCapture_unpacked (block : MixedStack) (origin : Point) (seed : Config) :
    unpackRows block.height (bandCapture block origin seed) =
      gatherRows (shift (-origin.1,0) seed) origin.2 block.height :=
  unpackRows_surj _ _ (gatherRows_length _ _ _)

private theorem bandCapture_agrees (block : MixedStack) (origin p : Point) (seed : Config)
    (inside : (band block).region origin p) :
    (band block).place origin ((band block).capture origin seed) p = seed p := by
  have near : bandRegion block origin p := inside
  rcases near with ⟨left,right,lower,upper⟩
  let row := (p.2-origin.2).toNat
  let col := (p.1-(origin.1-2)).toNat
  have y : p.2 = origin.2+(row : Int) := by dsimp [row]; omega
  have x : p.1 = origin.1+(col : Int)-2 := by dsimp [col]; omega
  have rowFit : row < block.height := by omega
  have colFit : col < 5 := by omega
  let q : Fin 5 := ⟨col,colFit⟩
  let view := shift (-origin.1,0) seed
  let raw := bandCapture block origin seed
  let rows := gatherRows view origin.2 block.height
  let chart := (band block).capture origin seed
  have eq : chart.cast block.width_eq = raw := by
    apply BitVec.eq_of_getLsbD_eq
    intro i bound
    simp only [chart,capture,raw,BitVec.getLsbD_cast]
  have unpacked : unpackRows block.height (chart.cast block.width_eq) = rows := by
    rw [eq]
    exact bandCapture_unpacked block origin seed
  have indexed : row < rows.length := by simpa only [rows,gatherRows_length] using rowFit
  have row_value : rows[row] = inputRow view (origin.2+(row : Int)) := by
    simp only [rows,gatherRows,List.getElem_map,List.getElem_range]
  have ready := layRows_fits origin.2 rows ⟨row,indexed⟩
  change inputRow (layRows origin.2 rows) (origin.2+(row : Int)) = rows[row] at ready
  have first := inputRow_reads (layRows origin.2 rows) (origin.2+(row : Int)) q
  have second := inputRow_reads view (origin.2+(row : Int)) q
  rw [ready,row_value] at first
  have cell := first.symm.trans second
  change (layRows origin.2 rows) ((col : Int)-2,origin.2+(row : Int)) =
    seed (sub ((col : Int)-2,origin.2+(row : Int)) (-origin.1,0)) at cell
  change (layRows origin.2 (unpackRows block.height (chart.cast block.width_eq))) (sub p (origin.1,0)) = _
  rw [unpacked]
  have lowAddr : sub p (origin.1,0) = ((col : Int)-2,origin.2+(row : Int)) := by
    apply Prod.ext <;> simp only [sub,Prod.fst,Prod.snd] <;> omega
  have highAddr : sub ((col : Int)-2,origin.2+(row : Int)) (-origin.1,0) = p := by
    apply Prod.ext <;> simp only [sub,Prod.fst,Prod.snd] <;> omega
  rw [lowAddr,cell,highAddr]

theorem place_capture (stack : StairStack) (origin : Point) (seed : Config) (p : Point)
    (inside : stack.region origin p) : stack.place origin (stack.capture origin seed) p = seed p := by
  induction stack generalizing origin p with
  | band block => exact bandCapture_agrees block origin p seed inside
  | join east low upper lo hi =>
    let next := upperOrigin origin low east
    let shared := 5-east
    let a := low.capture origin seed
    let b := upper.capture next seed
    have left := low.width_ge
    have right := upper.width_ge
    have compatible : a.extractLsb' (low.width-shared) shared = b.extractLsb' 0 shared := by
      apply BitVec.eq_of_getLsbD_eq
      intro i insidePort
      have hiFit : i < 5 := by dsimp [shared] at insidePort; omega
      have loFit : east+i < 5 := by dsimp [shared] at insidePort; omega
      let p : Point := (next.1+(i : Int)-2,next.2)
      have atLow : p = (origin.1+(low.drift : Int)+((east+i : Nat) : Int)-2,origin.2+(low.height : Int)-1) := by
        apply Prod.ext <;> simp only [p,next,upperOrigin,Prod.fst,Prod.snd,Int.natCast_add] <;> omega
      have lowerSide : low.region origin p := by
        apply (low.region_top origin p (congrArg Prod.snd atLow)).mpr
        simp only [atLow,Prod.fst]
        omega
      have higherSide : upper.region next p := by
        apply (upper.region_bottom next p rfl).mpr
        simp only [p,Prod.fst]
        omega
      have eq : low.place origin a p = upper.place next b p :=
        (lo origin p lowerSide).trans (hi next p higherSide).symm
      have lowerBit := low.place_top origin a ⟨east+i,loFit⟩
      have upperBit := upper.place_bottom next b ⟨i,hiFit⟩
      change low.place origin a
        (origin.1+(low.drift : Int)+((east+i : Nat) : Int)-2,origin.2+(low.height : Int)-1) = _ at lowerBit
      rw [← atLow] at lowerBit
      change upper.place next b p = _ at upperBit
      rw [lowerBit,upperBit] at eq
      have index : low.width-5+(east+i) = low.width-shared+i := by dsimp [shared]; omega
      simpa only [BitVec.getLsbD_extractLsb',insidePort,decide_true,Bool.true_and,Nat.zero_add,
        Fin.val_mk,index] using eq
    have parts := spliceBits_reads (show shared ≤ low.width by dsimp [shared]; omega)
      (show shared ≤ upper.width by dsimp [shared]; omega) a b compatible
    let merged := spliceBits shared a b
    change (join east low upper).place origin merged p = seed p
    rcases inside with inLow | inHigh
    · rw [place_on_lower _ _ _ _ _ merged inLow,parts.1]
      exact lo origin p inLow
    · rw [place_on_upper _ _ _ _ _ merged inHigh,parts.2]
      exact hi next p inHigh

/-- The packed chart has no redundant input coordinates. -/
theorem place_region_inj (stack : StairStack) (origin : Point) (a b : BitVec stack.width)
    (agree : ∀ p, stack.region origin p → stack.place origin a p = stack.place origin b p) : a = b := by
  induction stack generalizing origin with
  | band block =>
    apply BitVec.eq_of_getLsbD_eq
    intro i inside
    change i < block.width at inside
    rw [block.width_eq] at inside
    let row : Fin block.height := ⟨i/5,by omega⟩
    let col : Fin 5 := ⟨i%5,by omega⟩
    let p : Point := (origin.1+(col.val : Int)-2,origin.2+(row.val : Int))
    have near : (band block).region origin p := by
      have fitRow := row.isLt
      have fitCol := col.isLt
      simp only [p,region,bandRegion,Prod.fst,Prod.snd]
      omega
    have read := agree p near
    change (band block).place origin a
      (origin.1+(col.val : Int)-2,origin.2+(row.val : Int)) =
      (band block).place origin b (origin.1+(col.val : Int)-2,origin.2+(row.val : Int)) at read
    rw [bandCell,bandCell,show 5*row.val+col.val = i by dsimp [row,col]; omega] at read
    exact read
  | join east low upper lo hi =>
    have left := low.width_ge
    have right := upper.width_ge
    apply overlapping_extracts_inj (show 5-east ≤ low.width by omega)
      (show 5-east ≤ upper.width by omega) a b
    · apply lo origin
      intro p inside
      have eq := agree p (Or.inl inside)
      rwa [place_on_lower _ _ _ _ _ a inside,place_on_lower _ _ _ _ _ b inside] at eq
    · apply hi (upperOrigin origin low east)
      intro p inside
      have eq := agree p (Or.inr inside)
      rwa [place_on_upper _ _ _ _ _ a inside,place_on_upper _ _ _ _ _ b inside] at eq

theorem capture_place (stack : StairStack) (origin : Point) (bits : BitVec stack.width) :
    stack.capture origin (stack.place origin bits) = bits := by
  apply stack.place_region_inj origin
  intro p inside
  exact stack.place_capture origin (stack.place origin bits) p inside

theorem readout_capture (high : Bool) (stack : StairStack) (origin : Point) (seed : Config) :
    stack.readout high (stack.capture origin seed) = stack.planeReadout high seed origin :=
  readout_plane high stack origin _ seed (fun p inside => (stack.place_capture origin seed p inside).symm)

/-- Each packed coordinate is necessary for any affine sketch with exact
    decoding of the physical observations of the staircase. -/
theorem affineWidth_plane (high : Bool) (stack : StairStack) (origin : Point) (summary : Nat) :
    (∃ encode : BitVec stack.width → BitVec summary, ∃ decode : BitVec summary → Bool,
      (∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0) ∧
      (∀ input, decode (encode input) = stack.planeReadout high (stack.place origin input) origin)) ↔
      stack.width ≤ summary := by
  simpa only [stack.readout_place high origin] using affineReadoutWidth_iff _ (stack.rigid high) summary

end StairStack
end CVLab.StencilCompletion

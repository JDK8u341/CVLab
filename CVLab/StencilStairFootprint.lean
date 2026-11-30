import CVLab.StencilStairWindows

namespace CVLab.StencilCompletion
namespace StairStack

/-- Row-major within each band, with the upper copy of the common cells
    omitted at each join. -/
def address : (stack : StairStack) → Point → Fin stack.width → Point
  | .band _, origin, i => (origin.1+(↑(i.val%5) : Int)-2,origin.2+(↑(i.val/5) : Int))
  | .join east low upper, origin, i =>
    if below : i.val < low.width then
      address low origin ⟨i.val,below⟩
    else
      address upper (upperOrigin origin low east) ⟨i.val-(low.width-(5-east)),by
        have inside := i.isLt
        change i.val < low.width+(upper.width-(5-east)) at inside
        have wide := low.width_ge
        have tall := upper.width_ge
        omega⟩

private theorem address_local (stack : StairStack) (origin : Point) (i : Fin stack.width) :
    stack.region origin (stack.address origin i) ∧
      ∀ bits, stack.place origin bits (stack.address origin i) = bits.getLsbD i.val := by
  induction stack generalizing origin with
  | band block =>
    have inside := i.isLt
    change i.val < block.width at inside
    rw [block.width_eq] at inside
    let row : Fin block.height := ⟨i.val/5,by omega⟩
    let column : Fin 5 := ⟨i.val%5,by omega⟩
    constructor
    · have first := row.isLt
      have second := column.isLt
      simp only [address,region,bandRegion,Prod.fst,Prod.snd]
      change origin.1-2 ≤ origin.1+(column.val : Int)-2 ∧ origin.1+(column.val : Int)-2 ≤ origin.1+2 ∧
        origin.2 ≤ origin.2+(row.val : Int) ∧ origin.2+(row.val : Int) < origin.2+(block.height : Int)
      omega
    · intro bits
      exact (bandCell block origin bits row column).trans (by
        rw [show 5*row.val+column.val = i.val by dsimp [row,column]; omega])
  | join east low upper lo hi =>
    by_cases before : i.val < low.width
    · rw [address,dif_pos before]
      obtain ⟨mem,read⟩ := lo origin ⟨i.val,before⟩
      refine ⟨Or.inl mem,?_⟩
      intro bits
      rw [place_on_lower _ _ _ _ _ bits mem,read]
      simp only [BitVec.getLsbD_extractLsb',Fin.val_mk,before,decide_true,Bool.true_and,Nat.zero_add]
    · rw [address,dif_neg before]
      let j := i.val-(low.width-(5-east))
      have wide := low.width_ge
      have tall := upper.width_ge
      have inside := i.isLt
      change i.val < low.width+(upper.width-(5-east)) at inside
      have bound : j < upper.width := by dsimp [j]; omega
      have site := hi (upperOrigin origin low east) ⟨j,bound⟩
      refine ⟨Or.inr site.1,?_⟩
      intro bits
      have val : low.width-(5-east)+j = i.val := by dsimp [j]; omega
      rw [place_on_upper _ _ _ _ _ bits site.1,site.2]
      simp only [BitVec.getLsbD_extractLsb',Fin.val_mk,bound,decide_true,Bool.true_and,val]

private theorem region_has_bit (stack : StairStack) (origin p : Point) (inside : stack.region origin p) :
    ∃ i : Fin stack.width, ∀ bits, stack.place origin bits p = bits.getLsbD i.val := by
  induction stack generalizing origin with
  | band block =>
    have inBand : bandRegion block origin p := inside
    rcases inBand with ⟨west,east,bottom,top⟩
    let row := (p.2-origin.2).toNat
    let col := (p.1-(origin.1-2)).toNat
    have y : p.2 = origin.2+(row : Int) := by dsimp [row]; omega
    have x : p.1 = origin.1+(col : Int)-2 := by dsimp [col]; omega
    have hrow : row < block.height := by omega
    have hcol : col < 5 := by omega
    refine ⟨⟨5*row+col,by change _ < block.width; rw [block.width_eq]; omega⟩,?_⟩
    intro bits
    exact (congrArg ((band block).place origin bits) (Prod.ext x y)).trans
      (bandCell block origin bits ⟨row,hrow⟩ ⟨col,hcol⟩)
  | join east low upper lo hi =>
    have wide := low.width_ge
    have tall := upper.width_ge
    rcases inside with first | second
    · obtain ⟨i,read⟩ := lo origin first
      refine ⟨⟨i.val,by
        change i.val < low.width+(upper.width-(5-east))
        exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right ..)⟩,?_⟩
      intro bits
      rw [place_on_lower _ _ _ _ _ bits first,read]
      simp only [BitVec.getLsbD_extractLsb',i.isLt,decide_true,Bool.true_and,Nat.zero_add,Fin.val_mk]
    · obtain ⟨i,read⟩ := hi (upperOrigin origin low east) second
      refine ⟨⟨low.width-(5-east)+i.val,by
        change _ < low.width+(upper.width-(5-east))
        have := i.isLt
        omega⟩,?_⟩
      intro bits
      rw [place_on_upper _ _ _ _ _ bits second,read]
      simp only [BitVec.getLsbD_extractLsb',i.isLt,decide_true,Bool.true_and,Fin.val_mk]

theorem address_injective (stack : StairStack) (origin : Point) (i j : Fin stack.width)
    (same : stack.address origin i = stack.address origin j) : i = j := by
  apply Fin.ext
  apply Classical.byContradiction
  intro different
  let mask := BitVec.ofNat stack.width (2^i.val)
  have readI : mask.getLsbD i.val = true := by
    simp only [mask,BitVec.getLsbD_ofNat,i.isLt,Nat.testBit_two_pow,decide_true,Bool.true_and]
  have readJ : mask.getLsbD j.val = false := by
    simp only [mask,BitVec.getLsbD_ofNat,j.isLt,Nat.testBit_two_pow,different,
      decide_true,decide_false,Bool.true_and]
  have disagree := ((address_local stack origin i).2 mask).symm.trans
    ((congrArg (stack.place origin mask) same).trans ((address_local stack origin j).2 mask))
  rw [readI,readJ] at disagree
  exact Bool.noConfusion disagree

theorem address_covers (stack : StairStack) (origin p : Point) (inside : stack.region origin p) :
    ∃ i : Fin stack.width, stack.address origin i = p := by
  obtain ⟨i,read⟩ := region_has_bit stack origin p inside
  refine ⟨i,?_⟩
  apply Classical.byContradiction
  intro distinct
  let seed : Config := fun q => decide (q = p)
  let bits := stack.capture origin seed
  have atP := stack.place_capture origin seed p inside
  have atAddr := stack.place_capture origin seed (stack.address origin i) (address_local stack origin i).1
  have same := atAddr.symm.trans (((address_local stack origin i).2 bits).trans ((read bits).symm.trans atP))
  simp only [seed,distinct,decide_false,decide_true,Bool.false_eq_true] at same

def footprint (stack : StairStack) (origin : Point) : List Point :=
  (List.finRange stack.width).map (stack.address origin)

theorem footprint_exact (stack : StairStack) (origin p : Point) :
    p ∈ stack.footprint origin ↔ ∃ site ∈ stack.windows origin, within 2 site p := by
  rw [← region_windows]
  constructor
  · intro member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    exact (address_local stack origin i).1
  · intro inside
    obtain ⟨i,eq⟩ := address_covers stack origin p inside
    exact List.mem_map.mpr ⟨i,mem_finRange _,eq⟩

theorem footprint_distinct (stack : StairStack) (origin : Point) : (stack.footprint origin).Nodup :=
  List.pairwise_map.mpr ((finRange_distinct _).imp
    (fun bad equal => bad (address_injective stack origin _ _ equal)))

theorem footprint_width (stack : StairStack) (origin : Point) : (stack.footprint origin).length = stack.width := by
  simp only [footprint,List.length_map,List.length_finRange]

theorem affineWidth_footprint (high : Bool) (stack : StairStack) (origin : Point) (summary : Nat) :
    (∃ encode : BitVec stack.width → BitVec summary, ∃ decode : BitVec summary → Bool,
      (∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0) ∧
      (∀ input, decode (encode input) =
        (stack.windows origin).all (fun site => timedCode high 1 site (stack.place origin input) == 258))) ↔
      (stack.footprint origin).length ≤ summary := by
  rw [footprint_width]
  exact affineWidth_windows high stack origin summary

end StairStack
end CVLab.StencilCompletion

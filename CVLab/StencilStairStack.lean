import CVLab.StencilMixedGaps

namespace CVLab.StencilCompletion

/-- At a join, the adjacent runs share a height level. The upper run may
    shift east by any distance, leaving a suffix of the lower port
    identified with a prefix of the upper port. -/
inductive StairStack where
  | band (block : MixedStack)
  | join (east : Nat) (lower upper : StairStack)

namespace StairStack

def height : StairStack → Nat
  | .band block => block.height
  | .join _ low upper => low.height+(upper.height-1)

def drift : StairStack → Nat
  | .band _ => 0
  | .join east low upper => low.drift+east+upper.drift

def width : StairStack → Nat
  | .band block => block.width
  | .join east low upper => low.width+(upper.width-(5-east))

theorem height_ge (stack : StairStack) : 5 ≤ stack.height := by
  cases stack with
  | band block => exact block.height_ge
  | join _ low upper =>
    change 5 ≤ low.height+(upper.height-1)
    exact Nat.le_trans (height_ge low) (Nat.le_add_right ..)

theorem width_ge (stack : StairStack) : 5 ≤ stack.width := by
  cases stack with
  | band block => exact block.width_ge
  | join east low upper =>
    change 5 ≤ low.width+(upper.width-(5-east))
    exact Nat.le_trans (width_ge low) (Nat.le_add_right ..)

def readout (high : Bool) : (stack : StairStack) → BitVec stack.width → Bool
  | .band block, bits => block.readout high bits
  | .join east low upper, bits =>
    overlapReadouts (5-east) (readout high low) (readout high upper) bits

theorem ends (high : Bool) (stack : StairStack) : CompleteEnds 5 (stack.readout high) := by
  induction stack with
  | band block => exact block.completeEnds high
  | join east low upper lo hi =>
    exact overlappingReadouts_completeEnds low.width_ge upper.width_ge (by omega : 5-east ≤ 5) _ _ lo hi

theorem rigid (high : Bool) (stack : StairStack) : NoXorPeriod (stack.readout high) := by
  induction stack with
  | band block => exact block.noPeriod high
  | join east low upper lo hi =>
    have shared : 5-east ≤ 5 := by omega
    exact no_period_overlappingReadouts (Nat.le_trans shared low.width_ge)
      (Nat.le_trans shared upper.width_ge) _ _ lo hi
      ((low.ends high).highPort shared low.width_ge) ((upper.ends high).lowPort shared)

def upperOrigin (origin : Point) (low : StairStack) (east : Nat) : Point :=
  (origin.1+(low.drift : Int)+(east : Int), origin.2+(low.height : Int)-1)

def bandRegion (block : MixedStack) (origin p : Point) : Prop :=
  origin.1-2 ≤ p.1 ∧ p.1 ≤ origin.1+2 ∧ origin.2 ≤ p.2 ∧ p.2 < origin.2+(block.height : Int)

def region : StairStack → Point → Point → Prop
  | .band block, origin, p => bandRegion block origin p
  | .join east low upper, origin, p =>
    low.region origin p ∨ upper.region (upperOrigin origin low east) p

theorem region_y (stack : StairStack) (origin p : Point) (inside : stack.region origin p) :
    origin.2 ≤ p.2 ∧ p.2 < origin.2+(stack.height : Int) := by
  induction stack generalizing origin with
  | band block => exact inside.2.2
  | join east low upper lo hi =>
    have lowTall := low.height_ge
    have upperTall := upper.height_ge
    rcases inside with inLow | inHigh
    · have edge := lo origin inLow
      simp only [height]
      omega
    · have edge := hi (upperOrigin origin low east) inHigh
      simp only [height,upperOrigin,Prod.snd] at edge ⊢
      omega

theorem region_bottom (stack : StairStack) (origin p : Point) (atBottom : p.2 = origin.2) :
    stack.region origin p ↔ origin.1-2 ≤ p.1 ∧ p.1 ≤ origin.1+2 := by
  induction stack generalizing origin with
  | band block =>
    simp only [region,bandRegion,atBottom,Int.le_refl,true_and,and_true]
    have tall := block.height_ge
    have upper : origin.2 < origin.2+(block.height : Int) := by omega
    simp only [upper,and_true]
  | join east low upper lo hi =>
    have tall := low.height_ge
    constructor
    · rintro (inside | inside)
      · exact (lo origin atBottom).mp inside
      · have bad := (upper.region_y (upperOrigin origin low east) p inside).1
        simp only [upperOrigin,Prod.snd] at bad
        omega
    · intro band
      exact Or.inl ((lo origin atBottom).mpr band)

theorem region_top (stack : StairStack) (origin p : Point)
    (atTop : p.2 = origin.2+(stack.height : Int)-1) :
    stack.region origin p ↔ origin.1+(stack.drift : Int)-2 ≤ p.1 ∧
      p.1 ≤ origin.1+(stack.drift : Int)+2 := by
  induction stack generalizing origin with
  | band block =>
    have tall := block.height_ge
    have y : origin.2 ≤ p.2 ∧ p.2 < origin.2+(block.height : Int) := by
      simp only [height] at atTop
      omega
    simp only [region,bandRegion,drift,Int.natCast_zero,Int.add_zero,y,and_true]
  | join east low upper lo hi =>
    have tall := upper.height_ge
    let next := upperOrigin origin low east
    have upperTop : p.2 = next.2+(upper.height : Int)-1 := by
      simp only [next,upperOrigin,Prod.snd,height] at atTop ⊢
      omega
    have center : next.1+(upper.drift : Int) = origin.1+((join east low upper).drift : Int) := by
      simp only [next,upperOrigin,Prod.fst,drift,Int.natCast_add]
      omega
    constructor
    · rintro (inside | inside)
      · have tooLow := (low.region_y origin p inside).2
        simp only [height] at atTop
        omega
      · have view := (hi next upperTop).mp inside
        rwa [center] at view
    · intro row
      apply Or.inr
      apply (hi next upperTop).mpr
      rwa [center]

/-- The common interface is exactly the suffix of the lower top row
    which also occupies the prefix of the upper bottom row. -/
theorem region_join_shared (east : Nat) (low upper : StairStack) (origin p : Point) :
    low.region origin p ∧ upper.region (upperOrigin origin low east) p ↔
      ∃ i : Fin (5-east), p =
        ((upperOrigin origin low east).1+(i.val : Int)-2,(upperOrigin origin low east).2) := by
  let next := upperOrigin origin low east
  have x : next.1 = origin.1+(low.drift : Int)+(east : Int) := rfl
  have y : next.2 = origin.2+(low.height : Int)-1 := rfl
  constructor
  · rintro ⟨below,above⟩
    have lowY := (low.region_y origin p below).2
    have highY := (upper.region_y next p above).1
    have edge : p.2 = next.2 := by omega
    have lowX := (low.region_top origin p (edge.trans y)).mp below
    have highX := (upper.region_bottom next p edge).mp above
    let k := (p.1-(next.1-2)).toNat
    have atX : p.1 = next.1+(k : Int)-2 := by dsimp [k]; omega
    have bound : k < 5-east := by omega
    exact ⟨⟨k,bound⟩,Prod.ext atX edge⟩
  · rintro ⟨i,rfl⟩
    have inside := i.isLt
    let q : Point := (next.1+(i.val : Int)-2,next.2)
    change low.region origin q ∧ upper.region next q
    refine ⟨(low.region_top origin q y).mpr ?_,(upper.region_bottom next q rfl).mpr ?_⟩ <;>
      simp only [q,Prod.fst] <;> omega

private def lowerCell (origin : Point) (low : StairStack) (p : Point) : Bool :=
  decide (p.2 < origin.2+(low.height : Int)-1 ∨
    (p.2 = origin.2+(low.height : Int)-1 ∧
      origin.1+(low.drift : Int)-2 ≤ p.1 ∧ p.1 ≤ origin.1+(low.drift : Int)+2))

def place : (stack : StairStack) → Point → BitVec stack.width → Config
  | .band block, origin, bits => shift (origin.1,0) (block.place origin.2 bits)
  | .join east low upper, origin, bits => fun p =>
    if lowerCell origin low p then
      low.place origin (bits.extractLsb' 0 low.width) p
    else
      upper.place (upperOrigin origin low east)
        (bits.extractLsb' (low.width-(5-east)) upper.width) p

def planeReadout (high : Bool) (seed : Config) : StairStack → Point → Bool
  | .band block, origin => block.planeReadout high (shift (-origin.1,0) seed) origin.2
  | .join east low upper, origin =>
    planeReadout high seed low origin && planeReadout high seed upper (upperOrigin origin low east)

theorem bandCell (block : MixedStack) (origin : Point) (bits : BitVec block.width)
    (row : Fin block.height) (column : Fin 5) :
    (band block).place origin bits (origin.1+(column.val : Int)-2,origin.2+(row.val : Int)) =
      bits.getLsbD (5*row.val+column.val) := by
  let packed := bits.cast block.width_eq
  let rows := unpackRows block.height packed
  have inside : row.val < rows.length := by simpa only [rows,unpackRows_length] using row.isLt
  let field := layRows origin.2 rows
  have atRow := layRows_fits origin.2 rows ⟨row.val,inside⟩
  have observed := inputRow_reads field (origin.2+(row.val : Int)) column
  change inputRow field (origin.2+(row.val : Int)) = rows[row.val] at atRow
  rw [atRow] at observed
  have rowBits := unpackRows_at packed row.val row.isLt
  have cell := congrArg (fun x : BitVec 5 => x.getLsbD column.val) rowBits
  change rows[row.val].val.testBit column.val = (packed.extractLsb' (5*row.val) 5).getLsbD column.val at cell
  simp only [packed,BitVec.getLsbD_extractLsb',BitVec.getLsbD_cast,column.isLt,decide_true,Bool.true_and] at cell
  change field (sub (origin.1+(column.val : Int)-2,origin.2+(row.val : Int)) (origin.1,0)) = _
  rw [show sub (origin.1+(column.val : Int)-2,origin.2+(row.val : Int)) (origin.1,0) =
    ((column.val : Int)-2,origin.2+(row.val : Int)) by apply Prod.ext <;> simp only [sub,Prod.fst,Prod.snd] <;> omega]
  exact observed.symm.trans cell

theorem place_bottom (stack : StairStack) (origin : Point) (bits : BitVec stack.width) (column : Fin 5) :
    stack.place origin bits (origin.1+(column.val : Int)-2,origin.2) = bits.getLsbD column.val := by
  induction stack with
  | band block =>
    have enough := block.height_ge
    simpa only [Fin.val_zero,Int.natCast_zero,Int.add_zero,Nat.mul_zero,Nat.zero_add] using
      bandCell block origin bits ⟨0,by omega⟩ column
  | join east low upper lo hi =>
    let p : Point := (origin.1+(column.val : Int)-2,origin.2)
    have below : p.2 < origin.2+(low.height : Int)-1 := by
      have tall := low.height_ge
      change origin.2 < _
      omega
    have select : lowerCell origin low p = true := by simp [lowerCell,below]
    change (join east low upper).place origin bits p = _
    simp only [place,select,if_true]
    have value := lo (bits.extractLsb' 0 low.width)
    change low.place origin (bits.extractLsb' 0 low.width) p = _ at value
    have enough := low.width_ge
    have col := column.isLt
    simpa only [BitVec.getLsbD_extractLsb',show column.val < low.width by omega,
      decide_true,Bool.true_and,Nat.zero_add] using value

theorem place_top (stack : StairStack) (origin : Point) (bits : BitVec stack.width) (column : Fin 5) :
    stack.place origin bits (origin.1+(stack.drift : Int)+(column.val : Int)-2,origin.2+(stack.height : Int)-1) =
      bits.getLsbD (stack.width-5+column.val) := by
  induction stack generalizing origin with
  | band block =>
    have tall := block.height_ge
    have eq := bandCell block origin bits ⟨block.height-1,by omega⟩ column
    have horizontal : origin.1+(0 : Nat)+↑column.val-2 = origin.1+↑column.val-2 := by omega
    have vertical : origin.2+↑block.height-1 = origin.2+↑(block.height-1) := by omega
    have addr : block.width-5+column.val = 5*(block.height-1)+column.val := by rw [block.width_eq]; omega
    simp only [height,drift,width,vertical,addr,Int.natCast_zero,Int.add_zero]
    exact eq
  | join east low upper lo hi =>
    let next := upperOrigin origin low east
    let whole := join east low upper
    let p : Point := (origin.1+(whole.drift : Int)+(column.val : Int)-2,origin.2+(whole.height : Int)-1)
    have tall := upper.height_ge
    have above : origin.2+(low.height : Int)-1 < p.2 := by
      simp only [p,whole,Prod.snd,height]
      omega
    have select : lowerCell origin low p = false := by
      have notBelow : ¬ p.2 < origin.2+(low.height : Int)-1 := by omega
      have notSame : ¬ p.2 = origin.2+(low.height : Int)-1 := by omega
      simp [lowerCell,notBelow,notSame]
    have nextP : p =
        (next.1+(upper.drift : Int)+(column.val : Int)-2,next.2+(upper.height : Int)-1) := by
      apply Prod.ext <;> simp only [next,p,whole,upperOrigin,Prod.fst,Prod.snd,height,drift,Int.natCast_add] <;> omega
    have result := hi next (bits.extractLsb' (low.width-(5-east)) upper.width)
    rw [← nextP] at result
    change (join east low upper).place origin bits p = _
    simp only [place,select,Bool.false_eq_true,if_false]
    have left := low.width_ge
    have right := upper.width_ge
    have col := column.isLt
    have inside : upper.width-5+column.val < upper.width := by omega
    simp only [BitVec.getLsbD_extractLsb',inside,decide_true,Bool.true_and,width] at result ⊢
    rw [show low.width-(5-east)+(upper.width-5+column.val) =
      low.width+(upper.width-(5-east))-5+column.val by omega] at result
    exact result

theorem place_on_lower (east : Nat) (low upper : StairStack) (origin p : Point)
    (bits : BitVec (join east low upper).width) (inside : low.region origin p) :
    (join east low upper).place origin bits p = low.place origin (bits.extractLsb' 0 low.width) p := by
  have y := (low.region_y origin p inside).2
  have picked : lowerCell origin low p = true := by
    apply decide_eq_true
    by_cases below : p.2 < origin.2+(low.height : Int)-1
    · exact Or.inl below
    · have top : p.2 = origin.2+(low.height : Int)-1 := by omega
      exact Or.inr ⟨top,(low.region_top origin p top).mp inside⟩
  simp only [place,picked,if_true]

theorem place_on_upper (east : Nat) (low upper : StairStack) (origin p : Point)
    (bits : BitVec (join east low upper).width) (inside : upper.region (upperOrigin origin low east) p) :
    (join east low upper).place origin bits p =
      upper.place (upperOrigin origin low east) (bits.extractLsb' (low.width-(5-east)) upper.width) p := by
  let next := upperOrigin origin low east
  by_cases picked : lowerCell origin low p = true
  · have side := of_decide_eq_true picked
    have atLeast := (upper.region_y next p inside).1
    change origin.2+(low.height : Int)-1 ≤ p.2 at atLeast
    have shares : p.2 = next.2 ∧ origin.1+(low.drift : Int)-2 ≤ p.1 ∧
        p.1 ≤ origin.1+(low.drift : Int)+2 := by
      rcases side with below | on
      · omega
      · exact on
    have highCols := (upper.region_bottom next p shares.1).mp inside
    let j := (p.1-(origin.1+(low.drift : Int)-2)).toNat
    let k := (p.1-(next.1-2)).toNat
    have jcoord : p.1 = origin.1+(low.drift : Int)+(j : Int)-2 := by dsimp [j]; omega
    have kcoord : p.1 = next.1+(k : Int)-2 := by dsimp [k]; omega
    have jFit : j < 5 := by omega
    have kFit : k < 5 := by omega
    have indices : j = k+east := by
      change p.1 = origin.1+(low.drift : Int)+(east : Int)+(k : Int)-2 at kcoord
      omega
    have lowSite : p = (origin.1+(low.drift : Int)+(j : Int)-2,origin.2+(low.height : Int)-1) :=
      Prod.ext jcoord shares.1
    have highSite : p = (next.1+(k : Int)-2,next.2) := Prod.ext kcoord shares.1
    have onLow := low.place_top origin (bits.extractLsb' 0 low.width) ⟨j,jFit⟩
    have onHigh := upper.place_bottom next
      (bits.extractLsb' (low.width-(5-east)) upper.width) ⟨k,kFit⟩
    change low.place origin (bits.extractLsb' 0 low.width)
      (origin.1+(low.drift : Int)+(j : Int)-2,origin.2+(low.height : Int)-1) = _ at onLow
    change upper.place next (bits.extractLsb' (low.width-(5-east)) upper.width)
      (next.1+(k : Int)-2,next.2) = _ at onHigh
    rw [← lowSite] at onLow
    rw [← highSite] at onHigh
    have lowWidth := low.width_ge
    have highWidth := upper.width_ge
    have same : low.width-5+j = low.width-(5-east)+k := by omega
    simp only [BitVec.getLsbD_extractLsb',show low.width-5+j < low.width by omega,
      show k < upper.width by omega,Fin.val_mk,decide_true,Bool.true_and,Nat.zero_add] at onLow onHigh
    rw [same] at onLow
    simp only [place,picked,if_true]
    exact onLow.trans onHigh.symm
  · simp only [place,if_neg picked]

private theorem inputRow_agrees (left right : Config) (y : Int)
    (same : ∀ c : Fin 5, left ((c.val : Int)-2,y) = right ((c.val : Int)-2,y)) :
    inputRow left y = inputRow right y := by
  unfold inputRow
  rw [funext same]

/-- Local agreement on the recursively assembled region is enough for the
    packed predicate to read the specified windows on the actual plane. -/
theorem readout_plane (high : Bool) (stack : StairStack) (origin : Point) (bits : BitVec stack.width)
    (seed : Config) (agrees : ∀ p, stack.region origin p → seed p = stack.place origin bits p) :
    stack.readout high bits = stack.planeReadout high seed origin := by
  induction stack generalizing origin seed with
  | band block =>
    let rows := unpackRows block.height (bits.cast block.width_eq)
    have fits : RowFits (shift (-origin.1,0) seed) origin.2 rows := by
      intro row
      let y := origin.2+(row.val : Int)
      have matchRows : inputRow (shift (-origin.1,0) seed) y =
          inputRow (block.place origin.2 bits) y := by
        apply inputRow_agrees
        intro c
        let p : Point := (origin.1+(c.val : Int)-2,y)
        have rowFit : row.val < block.height := by
          simpa only [rows,unpackRows_length] using row.isLt
        have colFit := c.isLt
        have near : (band block).region origin p := by
          simp only [region,bandRegion,p,y,Prod.fst,Prod.snd]
          omega
        have equal := agrees p near
        change seed (sub ((c.val : Int)-2,y) (-origin.1,0)) = _
        rw [show sub ((c.val : Int)-2,y) (-origin.1,0) = p from
          Prod.ext (by simp only [sub,p,Prod.fst]; omega) (by simp only [sub,p,Prod.snd]; omega),equal]
        change block.place origin.2 bits (sub p (origin.1,0)) = _
        rw [show sub p (origin.1,0) = ((c.val : Int)-2,y) from
          Prod.ext (by simp only [sub,p,Prod.fst]; omega) (by simp only [sub,p,Prod.snd]; omega)]
      exact matchRows.trans (layRows_fits origin.2 rows row)
    exact block.readout_plane high (shift (-origin.1,0) seed) origin.2 bits fits
  | join east low upper lo hi =>
    let next := upperOrigin origin low east
    let a := bits.extractLsb' 0 low.width
    let b := bits.extractLsb' (low.width-(5-east)) upper.width
    have left : ∀ p, low.region origin p → seed p = low.place origin a p := fun p inside =>
      (agrees p (Or.inl inside)).trans (place_on_lower east low upper origin p bits inside)
    have right : ∀ p, upper.region next p → seed p = upper.place next b p := fun p inside =>
      (agrees p (Or.inr inside)).trans (place_on_upper east low upper origin p bits inside)
    change (low.readout high a && upper.readout high b) =
      (low.planeReadout high seed origin && upper.planeReadout high seed next)
    rw [lo origin a seed left,hi next b seed right]

theorem readout_place (high : Bool) (stack : StairStack) (origin : Point) (bits : BitVec stack.width) :
    stack.readout high bits = stack.planeReadout high (stack.place origin bits) origin :=
  readout_plane high stack origin bits _ (fun _ _ => rfl)

end StairStack
end CVLab.StencilCompletion

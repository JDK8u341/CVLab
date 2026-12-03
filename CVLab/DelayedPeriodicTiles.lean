import CVLab.DelayedPeriodicEquality
import CVLab.FiniteBoard
import CVLab.NamedTreeCounts

namespace CVLab.DelayedBlocks.PeriodicTiles

open LatePeriodic (Period)
open NamedTreeCounts (rankPair unrankPair unrankPair_rankPair rankPair_unrankPair)

def width (high : Bool) : Nat := bandWidth high + 2

abbrev TileSite (high : Bool) := Fin (16 * width high)

def address (k : TileSite high) : Point :=
  let (row,col) := unrankPair k
  (col.val,(row.val : Int)-6)

def place (high : Bool) (i : Int) (p : Point) : Point := add (IndexedStrips.stride (bandWidth high)*i,0) p

private theorem width_pos (high : Bool) : 0 < width high := by cases high <;> decide

private theorem width_ge (high : Bool) : 12 ≤ (width high : Int) := by cases high <;> decide

private theorem tile_slot (high : Bool) (l : Int) (bounds : -6 ≤ l ∧ l ≤ 1) (i x : Int)
    (inside : 0 ≤ x ∧ x < (width high : Int)) :
    IndexedStrips.slot (bandWidth high) l (IndexedStrips.stride (bandWidth high)*i+x) =
      i+(if (width high : Int) ≤ x-l+1 then 1 else 0) := by
  let w : Int := width high
  have wb : 12 ≤ w := width_ge high
  have pos : 0 < w := by omega
  have near : 0 ≤ x-l+1 ∧ x-l+1 < 2*w := by
    obtain ⟨lx,hx⟩ := inside
    change x<w at hx
    omega
  unfold IndexedStrips.slot
  change (w*i+x-l+1)/w = _
  rw [show w*i+x-l+1 = (x-l+1)+i*w by rw [Int.mul_comm w i]; omega,Int.add_mul_ediv_right _ _ (by omega)]
  by_cases last : w ≤ x-l+1
  · have quot : (x-l+1)/w = 1 := (Int.ediv_eq_iff_of_pos pos).mpr (by simp; omega)
    rw [quot,if_pos last,Int.add_comm]
  · have quot : (x-l+1)/w = 0 := Int.ediv_eq_zero_of_lt near.1 (by omega)
    rw [quot,if_neg last]
    simp

private def cell (high : Bool) (frame : Frame) (left right : Glyph) (p : Point) : Bool :=
  if (width high : Int) ≤ p.1-frame.left+1 then
    frame.read right (p.1-(width high : Int),p.2)
  else frame.read left p

private def plane (high : Bool) (frame : Frame) (period : Period) : Config :=
  IndexedStrips.view (bandWidth high) frame.left fun i => frame.read (period.get i)

private theorem plane_exact (high : Bool) (atlas : Atlas high) (time : Nat) (p : Period) :
    plane high (atlas.atTime time) p = evolve (rule high) time (p.seed high) := by
  rw [Period.seed,evolve_layout]
  unfold plane
  have cut : (atlas.atTime time).left = leftAt high time := rfl
  rw [cut]
  exact congrArg (IndexedStrips.view (bandWidth high) (leftAt high time)) (funext fun i =>
    atlas.atTime_read time (p.get i))

private theorem cell_exact (high : Bool) (atlas : Atlas high) (time : Nat) (period : Period)
    (i : Int) (p : Point) (inside : 0 ≤ p.1 ∧ p.1 < (width high : Int)) :
    cell high (atlas.atTime time) (period.get i) (period.get (i+1)) p =
      plane high (atlas.atTime time) period (place high i p) := by
  have bounds : -6 ≤ (atlas.atTime time).left ∧ (atlas.atTime time).left ≤ 1 := leftAt_bounds high time
  have slot := tile_slot high (atlas.atTime time).left bounds i p.1 inside
  simp only [plane,IndexedStrips.view,place,add,slot,cell]
  by_cases moved : (width high : Int) ≤ p.1-(atlas.atTime time).left+1
  · rw [if_pos moved,if_pos moved]
    have atPoint : IndexedStrips.localPoint (bandWidth high) (i+1) (place high i p) =
        (p.1-(width high : Int),p.2) := by
      apply Prod.ext
      · simp only [IndexedStrips.localPoint,place,add,sub,Prod.fst,Int.mul_add,Int.mul_one]
        change _ = p.1-IndexedStrips.stride (bandWidth high)
        omega
      · simp [IndexedStrips.localPoint,place,add,sub]
    exact congrArg (fun q => (atlas.atTime time).read (period.get (i+1)) q) atPoint.symm
  · rw [if_neg moved,if_neg moved,Int.add_zero]
    have atPoint : IndexedStrips.localPoint (bandWidth high) i (place high i p) = p := by
      apply Prod.ext <;> simp [IndexedStrips.localPoint,place,add,sub] <;> omega
    exact congrArg (fun q => (atlas.atTime time).read (period.get i) q) atPoint.symm

def Glyph.number (g : Glyph) : Fin 4 :=
  if g.below then (if g.above then 3 else 1) else (if g.above then 2 else 0)

def Glyph.fromNumber (n : Fin 4) : Glyph :=
  if n=0 then ⟨false,false⟩ else if n=1 then ⟨true,false⟩ else if n=2 then ⟨false,true⟩ else ⟨true,true⟩

theorem Glyph.fromNumber_number (g : Glyph) : Glyph.fromNumber (Glyph.number g) = g := by
  obtain ⟨a,b⟩ := g
  cases a <;> cases b <;> rfl

private def mask (high : Bool) (frame : Frame) (k : Fin (4*4)) : Nat :=
  let (left,right) := unrankPair k
  tabulate (fun (p : TileSite high) => cell high frame (Glyph.fromNumber left) (Glyph.fromNumber right) (address p))

/-- Sixteen masks, one for each ordered pair of source glyphs. Each mask
    uses the same absolute residue coordinates even through the transient. -/
structure Palette (high : Bool) where
  masks : Vector Nat (4*4)
  bounded : ∀ k, masks.get k < 2^(16*width high)

def compile (high : Bool) (atlas : Atlas high) (time : Nat) : Palette high :=
  let frame := atlas.atTime time
  ⟨Vector.ofFn (mask high frame),fun k => by
    change (Vector.ofFn (mask high frame))[k.val] < _
    rw [Vector.getElem_ofFn]
    exact packBits_bound _ _⟩

structure View (high : Bool) where
  period : Period
  palette : Palette high

/-- Attach any nonempty period by retaining a reference to the same packed masks. -/
def Palette.attach (palette : Palette high) (period : Period) : View high := ⟨period,palette⟩

def prepare (high : Bool) (atlas : Atlas high) (time : Nat) (period : Period) : View high :=
  (compile high atlas time).attach period

def View.code (view : View high) (i : Int) : Nat :=
  view.palette.masks.get
    (rankPair (Glyph.number (view.period.get i)) (Glyph.number (view.period.get (i+1))))

theorem View.code_bound (view : View high) (i : Int) : view.code i < 2^(16*width high) :=
  view.palette.bounded _

private theorem prepare_code (high : Bool) (atlas : Atlas high) (time : Nat) (p : Period) (i : Int) :
    (prepare high atlas time p).code i =
      tabulate (fun (j : TileSite high) => cell high (atlas.atTime time)
        (p.get i) (p.get (i+1)) (address j)) := by
  let f := atlas.atTime time
  unfold View.code prepare Palette.attach compile
  rw [show (Vector.ofFn (mask high f)).get (rankPair (Glyph.number (p.get i)) (Glyph.number (p.get (i+1)))) =
      mask high f (rankPair (Glyph.number (p.get i)) (Glyph.number (p.get (i+1)))) from Vector.getElem_ofFn _]
  simp only [mask,unrankPair_rankPair,Glyph.fromNumber_number]
  rfl

theorem prepared_bit (high : Bool) (atlas : Atlas high) (time : Nat) (p : Period) (i : Int)
    (k : TileSite high) :
    ((prepare high atlas time p).code i).testBit k.val =
      evolve (rule high) time (p.seed high) (place high i (address k)) := by
  have xBound : (unrankPair k).2.val < width high := (unrankPair k).2.isLt
  rw [prepare_code]
  have same := congrFun (tabulate_observation
    (fun (j : TileSite high) => cell high (atlas.atTime time) (p.get i) (p.get (i+1)) (address j))) k
  change (tabulate _).testBit k.val = _ at same
  rw [same,cell_exact high atlas time p i (address k) (by dsimp [address]; omega),plane_exact]

private theorem prepared_rows (high : Bool) (atlas : Atlas high) (time : Nat) (p : Period) (q : Point)
    (on : evolve (rule high) time (p.seed high) q = true) : -6 ≤ q.2 ∧ q.2 < 10 := by
  rw [← plane_exact high atlas time p] at on
  let i := IndexedStrips.slot (bandWidth high) (atlas.atTime time).left q.1
  have bounds := atlas.atTime_rows time (p.get i) (IndexedStrips.localPoint (bandWidth high) i q) on
  simpa [IndexedStrips.localPoint,sub] using bounds

private def indexOf (high : Bool) (p : Point) : Int := p.1/(width high : Int)

private def residue (high : Bool) (p : Point) : Nat := (p.1%(width high : Int)).toNat

private def bandSite (high : Bool) (p : Point) (y : -6 ≤ p.2 ∧ p.2 < 10) : TileSite high :=
  rankPair ⟨(p.2+6).toNat,by omega⟩ ⟨residue high p,by
    have positive : (0 : Int) < (width high : Int) := by have := width_pos high; omega
    have small := Int.emod_lt_of_pos p.1 positive
    unfold residue
    omega⟩

private theorem at_bandSite (high : Bool) (p : Point) (y : -6 ≤ p.2 ∧ p.2 < 10) :
    place high (indexOf high p) (address (bandSite high p y)) = p := by
  have w : 0 < (width high : Int) := by have := width_pos high; omega
  have r : 0 ≤ p.1 % (width high : Int) := Int.emod_nonneg _ (by omega)
  simp only [bandSite,address,unrankPair_rankPair,residue,Int.toNat_of_nonneg r,
    Int.toNat_of_nonneg (show 0 ≤ p.2+6 by omega),place,indexOf,add]
  apply Prod.ext
  · change (width high : Int)*(p.1/(width high : Int))+p.1%(width high : Int) = p.1
    simpa only [Int.add_comm] using Int.emod_add_ediv p.1 (width high : Int)
  · simp

/-- Fixed tile lookup with one Euclidean quotient and a packed mask read. -/
def View.read (v : View high) (p : Point) : Bool :=
  if y : -6 ≤ p.2 ∧ p.2 < 10 then (v.code (indexOf high p)).testBit (bandSite high p y).val else false

theorem View.read_tile (v : View high) (i : Int) (k : TileSite high) :
    v.read (place high i (address k)) = (v.code i).testBit k.val := by
  let r := (unrankPair k).1
  let c := (unrankPair k).2
  let d : Int := width high
  have nonzero : d ≠ 0 := by have := width_ge high; omega
  have x : 0 ≤ (c.val : Int) ∧ (c.val : Int) < d := by have := c.isLt; dsimp [d]; omega
  have y : -6 ≤ (r.val : Int)-6 ∧ (r.val : Int)-6 < 10 := by have := r.isLt; omega
  have point : place high i (address k) = (d*i+c.val,(r.val : Int)-6) := by
    simp [place,add,address,r,c,d,width,IndexedStrips.stride]
  rw [point,View.read,dif_pos y]
  have index : (d*i+c.val)/d = i := by
    rw [Int.mul_comm d i,Int.add_comm,Int.add_mul_ediv_right _ _ nonzero,
      Int.ediv_eq_zero_of_lt x.1 x.2,Int.zero_add]
  have localX : (d*i+c.val)%d = c.val := by
    rw [Int.add_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt x.1 x.2]
  have localY : ((r.val : Int)-6+6).toNat = r.val := by omega
  have site : bandSite high (d*i+c.val,(r.val : Int)-6) y = k := by
    change rankPair ⟨((r.val : Int)-6+6).toNat,_⟩ ⟨((d*i+c.val)%d).toNat,_⟩ = _
    have row : (⟨((r.val : Int)-6+6).toNat,by omega⟩ : Fin 16) = r := Fin.ext localY
    have col : (⟨((d*i+c.val)%d).toNat,by rw [localX]; exact c.isLt⟩ : Fin (width high)) = c :=
      Fin.ext (by change ((d*i+c.val)%d).toNat = c.val; rw [localX]; rfl)
    rw [row,col,rankPair_unrankPair]
  change (v.code ((d*i+c.val)/d)).testBit (bandSite high (_,_) y).val = _
  rw [index,site]

theorem read_exact (high : Bool) (atlas : Atlas high) (time : Nat) (period : Period) :
    (prepare high atlas time period).read = evolve (rule high) time (period.seed high) := by
  funext q
  by_cases y : -6 ≤ q.2 ∧ q.2 < 10
  · rw [View.read,dif_pos y,prepared_bit,at_bandSite]
  · rw [View.read,dif_neg y]
    exact (Bool.eq_false_iff.mpr (fun on => y (prepared_rows high atlas time period q on))).symm

theorem View.code_period (a : View high) (i : Int) :
    a.code (i+(a.period.word.size : Int)) = a.code i := by
  have shift (j : Int) : a.period.get (j+(a.period.word.size : Int)) = a.period.get j :=
    Layout.get_periodic_shift a.period.word a.period.nonempty j
  simp only [View.code,shift,show i+(a.period.word.size : Int)+1 = i+1+(a.period.word.size : Int) by omega]

/-- The period in physical columns, for comparison with a different grid. -/
def View.horizontalPeriod (v : View high) : Nat := width high*v.period.word.size

theorem View.horizontalPeriod_pos (v : View high) : 0 < v.horizontalPeriod :=
  Nat.mul_pos (width_pos high) v.period.nonempty

theorem View.read_horizontalPeriod (v : View high) (p : Point) :
    v.read (p.1+(v.horizontalPeriod : Int),p.2) = v.read p := by
  by_cases y : -6 ≤ p.2 ∧ p.2 < 10
  · let i := indexOf high p
    let k := bandSite high p y
    have atPoint : place high i (address k) = p := at_bandSite high p y
    have moved : place high (i+(v.period.word.size : Int)) (address k) =
        (p.1+(v.horizontalPeriod : Int),p.2) := by
      apply Prod.ext
      · have same := congrArg Prod.fst atPoint
        change (width high : Int)*i+(address k).1 = p.1 at same
        change IndexedStrips.stride (bandWidth high)*(i+(v.period.word.size : Int))+(address k).1 =
          p.1+(v.horizontalPeriod : Int)
        rw [Int.mul_add]
        change (width high : Int)*i+(width high : Int)*(v.period.word.size : Int)+(address k).1 =
          p.1+((width high*v.period.word.size : Nat) : Int)
        rw [Int.natCast_mul]
        omega
      · change 0+(address k).2 = p.2
        exact congrArg Prod.snd atPoint
    rw [← moved,v.read_tile,v.code_period,← v.read_tile,atPoint]
  · simp [View.read,y]

def View.compare (a b : View high) : Bool :=
  (List.range (a.period.word.size+b.period.word.size)).all fun i =>
    a.code i == b.code i

theorem View.compare_codes (a b : View high) :
    a.compare b = true ↔ ∀ i, a.code i = b.code i := by
  simp only [View.compare,List.all_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · intro initial i
    exact PeriodicWordCompare.periodic_agree_int a.code b.code _ _
      a.period.nonempty b.period.nonempty a.code_period b.code_period initial i
  · intro same i _
    exact same i

private theorem mask_eq {n a b : Nat} (ha : a < 2^n) (hb : b < 2^n)
    (bits : ∀ j : Fin n, a.testBit j.val = b.testBit j.val) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases inside : j < n
  · exact bits ⟨j,inside⟩
  · have power : 2^n ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha power),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb power)]

theorem View.compare_read (a b : View high) : a.compare b = true ↔ a.read = b.read := by
  rw [View.compare_codes]
  constructor
  · intro codes
    funext point
    by_cases y : -6 ≤ point.2 ∧ point.2 < 10
    · rw [View.read,View.read,dif_pos y,dif_pos y,codes]
    · simp [View.read,y]
  · intro planes i
    apply mask_eq (a.code_bound i) (b.code_bound i)
    intro j
    rw [← a.read_tile i j,← b.read_tile i j,planes]

theorem compare_exact (high : Bool) (atlas : Atlas high) (s t : Nat) (p q : Period) :
    (prepare high atlas s p).compare (prepare high atlas t q) = true ↔
      evolve (rule high) s (p.seed high) = evolve (rule high) t (q.seed high) := by
  rw [View.compare_read,read_exact,read_exact]

private def differentTile (a b : View high) : Option Nat :=
  (List.range (a.period.word.size+b.period.word.size)).find?
    (fun (i : Nat) => a.code i != b.code i)

private def differentBit (n left right : Nat) : Option (Fin n) :=
  (List.finRange n).find? (fun j => left.testBit j.val != right.testBit j.val)

private theorem differentBit_some {left right : Nat} {k : Fin n}
    (found : differentBit n left right = some k) : left.testBit k.val ≠ right.testBit k.val := by
  have different := List.find?_some
    (p := fun (j : Fin n) => left.testBit j.val != right.testBit j.val) found
  exact bne_iff_ne.mp different

private theorem differentBit_none {n left right : Nat} (hl : left < 2^n) (hr : right < 2^n)
    (absent : differentBit n left right = none) : left = right := by
  apply mask_eq hl hr
  intro k
  have same : ¬ (left.testBit k.val != right.testBit k.val) = true :=
    List.find?_eq_none.mp absent k (mem_finRange k)
  exact Classical.byContradiction fun apart => same (bne_iff_ne.mpr apart)

private theorem differentTile_some {a b : View high} {i : Nat}
    (found : differentTile a b = some i) : a.code i ≠ b.code i := by
  have different := List.find?_some (p := fun (j : Nat) => a.code j != b.code j) found
  exact bne_iff_ne.mp different

/-- When the masks disagree, locate one differing bit within the first
    differing tile. The returned address is an absolute physical cell. -/
def View.difference (a b : View high) : Option Point := do
  let i ← differentTile a b
  let k ← differentBit (16*width high) (a.code i) (b.code i)
  return place high i (address k)

theorem View.difference_sound (a b : View high) (point : Point)
    (found : a.difference b = some point) : a.read point ≠ b.read point := by
  unfold View.difference at found
  cases ix : differentTile a b with
  | none => simp [ix,bind,Option.bind] at found
  | some i =>
    cases atBit : differentBit (16*width high) (a.code i) (b.code i) with
    | none => simp [ix,atBit,bind,Option.bind] at found
    | some k =>
      have addr : place high i (address k) = point := by simpa [ix,atBit,bind,Option.bind] using found
      have diff := differentBit_some atBit
      simpa only [← a.read_tile,← b.read_tile,addr] using diff

theorem View.difference_none (a b : View high) : a.difference b = none ↔ a.read = b.read := by
  constructor
  · intro absent
    apply (a.compare_read b).mp
    cases ix : differentTile a b with
    | none =>
      apply List.all_eq_true.mpr
      intro i mem
      have agrees : ¬ (a.code i != b.code i) = true := List.find?_eq_none.mp ix i mem
      exact beq_iff_eq.mpr (Classical.byContradiction fun apart => agrees (bne_iff_ne.mpr apart))
    | some i =>
      have different := differentTile_some ix
      cases atBit : differentBit (16*width high) (a.code i) (b.code i) with
      | none =>
        have same := differentBit_none (a.code_bound i) (b.code_bound i) atBit
        exact False.elim (different same)
      | some k => simp [View.difference,ix,atBit,bind,Option.bind] at absent
  · intro planes
    cases test : a.difference b with
    | none => rfl
    | some point => exact False.elim (a.difference_sound b point test (congrFun planes point))

theorem difference_sound (high : Bool) (atlas : Atlas high) (s t : Nat) (p q : Period) (point : Point)
    (found : (prepare high atlas s p).difference (prepare high atlas t q) = some point) :
    evolve (rule high) s (p.seed high) point ≠ evolve (rule high) t (q.seed high) point := by
  rw [← read_exact high atlas s p,← read_exact high atlas t q]
  exact View.difference_sound _ _ point found

theorem difference_none (high : Bool) (atlas : Atlas high) (s t : Nat) (p q : Period) :
    (prepare high atlas s p).difference (prepare high atlas t q) = none ↔
      evolve (rule high) s (p.seed high) = evolve (rule high) t (q.seed high) := by
  rw [View.difference_none,read_exact,read_exact]

end CVLab.DelayedBlocks.PeriodicTiles

import CVLab.PeriodicPackedInterval

namespace CVLab.PeriodicColumns

/-- Equality on the initial light cone suffices even for arbitrary infinite seeds. -/
theorem seventh_congr (high : Bool) (row other : Int → Bool) (t : Nat) (x : Int)
    (same : ∀ z, x-(t : Int) ≤ z → z ≤ x+t → row z = other z) :
    (seventhReplay (planarRule high) row t).column x =
      (seventhReplay (planarRule high) other t).column x := by
  rw [← seventhCone_exact,← seventhCone_exact]
  unfold seventhCone
  apply congrArg (runColumnCone (SeventhColumn.next (planarRule high)) t)
  apply Vector.ext
  intro i within
  simp only [Vector.getElem_ofFn,same (x-(t : Int)+i) (by omega) (by omega)]

namespace SeventhTerminal

open PlanarRaster (packedLifeLike packedLifeLike_bit)

/-- Tile all 51 widths in a single kernel check. Each slab is 192 columns.
    Its seed begins at lane 66. Up to age 33 every potentially nonzero
    column and its entire backward cone fit inside the same slab. -/
private def pack (f : Nat → BitVec 192) : Nat → BitVec 9792
  | 0 => 0
  | n+1 => pack f n ||| (BitVec.ofNat 9792 (f n).toNat <<< (192*n))

private theorem pack_read (f : Nat → BitVec 192) (n w i : Nat)
    (small : w ≤ 50) (within : i < 192) :
    (pack f n).getLsbD (192*w+i) = if w < n then (f w).getLsbD i else false := by
  have fit : 192*w+i < 9792 := by omega
  induction n with
  | zero => exact BitVec.getLsbD_zero
  | succ n ih =>
    simp only [pack,BitVec.getLsbD_or,ih,BitVec.getLsbD_shiftLeft,decide_eq_true fit,
      Bool.true_and,BitVec.getLsbD_ofNat,BitVec.testBit_toNat]
    rcases Nat.lt_trichotomy w n with lt|eq|gt
    · simp [lt,show w < n+1 by omega,show 192*w+i < 192*n by omega]
    · subst w
      simp [show ¬ 192*n+i < 192*n by omega,show 192*n+i-192*n = i by omega,show i < 9792 by omega]
    · have far : (f n).getLsbD (192*w+i-192*n) = false :=
        BitVec.getLsbD_ge _ _ (by omega)
      simp only [far,if_neg (by omega : ¬w<n),if_neg (by omega : ¬w<n+1),
        Bool.and_false,Bool.or_false]

private structure Band where
  low : PackedSixth 9792
  top : BitVec 9792

private def Band.read (s : Band) (i : Nat) : SeventhColumn :=
  ⟨s.low.read i,s.top.getLsbD i⟩

private def mix (high : Bool) (l m r : Band) : Band :=
  ⟨PackedSixth.next high l.low m.low r.low,
   packedLifeLike high m.low.sixth
      [l.low.fifth,m.low.fifth,r.low.fifth,l.low.sixth,r.low.sixth,l.top,m.top,r.top]⟩

private theorem sum_bits (bs : List Bool) : bs.countP id = (bs.map bit).sum := by
  induction bs with
  | nil => rfl
  | cons b rest ih => cases b <;> simp [List.countP_cons,bit,ih,Nat.add_comm]

private theorem mix_read (high : Bool) (l m r : Band) (i : Nat) (bound : i < 9792) :
    (mix high l m r).read i =
      SeventhColumn.next (planarRule high) (l.read i) (m.read i) (r.read i) := by
  simp only [mix,Band.read,SeventhColumn.next,PackedSixth.next_read high i bound]
  have read (center : BitVec 9792) (neighbors : List (BitVec 9792)) (short : neighbors.length ≤ 8) :=
    packedLifeLike_bit high center neighbors short i bound
  simp (disch := (simp only [List.length_cons,List.length_nil]; decide)) only
    [read,PackedSixth.read,planarRule,List.map_cons,List.map_nil,sum_bits,List.sum_cons,
     List.sum_nil,Nat.add_zero,Nat.add_assoc]

private def tick (high : Bool) (s : Band) : Band :=
  mix high ⟨PackedFifthStrip.shift (· <<< 1) s.low,s.top <<< 1⟩ s ⟨PackedFifthStrip.shift (· >>> 1) s.low,s.top >>> 1⟩

private theorem tick_read (high : Bool) (s : Band) (i : Nat) (pos : 0 < i) (within : i < 9792) :
    (tick high s).read i =
      SeventhColumn.next (planarRule high) (s.read (i-1)) (s.read i) (s.read (i+1)) := by
  rw [tick,mix_read _ _ _ _ _ within]
  simp [Band.read,PackedSixth.read,PackedFifthStrip.shift,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
    within,show i-1 < 9792 by omega,show ¬ i < 1 by omega,Nat.add_comm]

private def seedSlab (w : Nat) : BitVec 192 := BitVec.ofNat 192 (2^w-1) <<< 66

private def seed : Band := ⟨⟨pack seedSlab 51,0,0,0,0,0⟩,0⟩

private theorem packed_exact (high : Bool) (a : Int) (w t i : Nat)
    (small : w ≤ 50) (left : t ≤ i) (right : i+t < 192) :
    (iterate (tick high) t seed).read (192*w+i) =
      (seventhReplay (planarRule high) (liveInterval a (a+w-1)) t).column (a-66+i) := by
  induction t generalizing i with
  | zero =>
    have within : i < 192 := by omega
    have cell : (pack seedSlab 51).getLsbD (192*w+i) = liveInterval a (a+w-1) (a-66+i) := by
      rw [pack_read _ _ _ _ small within,if_pos (by omega)]
      apply Bool.eq_iff_iff.mpr
      simp only [seedSlab,liveInterval,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow_sub_one,decide_eq_true within,Bool.true_and,Bool.and_eq_true,
        Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
      omega
    have z : (0 : BitVec 9792).getLsbD (192*w+i) = false := BitVec.getLsbD_zero
    simp only [iterate,seed,Band.read,PackedSixth.read,SeventhRows.column,SixthRows.column,
      z,cell,seventhReplay,seventhSeed,sixthSeed,FifthRows.column,fifthSeed,movingSeed]
  | succ t ih =>
    rw [iterate,tick_read _ _ _ (by omega) (by omega),
      show 192*w+i-1 = 192*w+(i-1) by omega,show 192*w+i+1 = 192*w+(i+1) by omega,
      ih (i-1) (by omega) (by omega),ih i (by omega) (by omega),ih (i+1) (by omega) (by omega)]
    rw [show a-66+((i-1 : Nat) : Int) = a-66+i-1 by omega,
      show a-66+((i+1 : Nat) : Int) = a-66+i+1 by omega]
    rfl

private def margin (w t : Nat) : BitVec 192 :=
  BitVec.ofNat 192 (2^(66+w+9-t)-1) &&& ~~~(BitVec.ofNat 192 (2^(66+t-9)-1))

private theorem margin_read (w t i : Nat) (within : i < 192) :
    (margin w t).getLsbD i = decide (66+t ≤ i+9 ∧ t+i+1 ≤ 66+w+9) := by
  apply Bool.eq_iff_iff.mpr
  simp only [margin,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_ofNat,
    decide_eq_true within,Bool.true_and,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  omega

private def noLive (s : Band) : Bool :=
  (s.low.front ||| s.low.second ||| s.low.third ||| s.low.fourth ||| s.low.fifth |||
    s.low.sixth ||| s.top) == 0#9792

private def blank : SeventhColumn := ⟨⟨FifthColumn.seed false,false⟩,false⟩

private theorem noLive_read (s : Band) (h : noLive s = true) (i : Nat) : s.read i = blank := by
  obtain ⟨⟨a,b,c,d,e,f⟩,g⟩ := s
  have fields : a = 0#9792 ∧ b = 0#9792 ∧ c = 0#9792 ∧ d = 0#9792 ∧
      e = 0#9792 ∧ f = 0#9792 ∧ g = 0#9792 := by
    simpa only [noLive,beq_iff_eq,BitVec.or_eq_zero_iff,and_assoc] using h
  rcases fields with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp only [Band.read,PackedSixth.read,BitVec.getLsbD_zero]
  rfl

/-- At the rightmost allowed site, a live signal is a terminal collision.
    Only widths congruent to 7 mod 8 produce one. Used from age 13. -/
def pulse (high : Bool) (w t : Nat) : Bool :=
  decide (w % 8 = 7 ∧
    if high then w+13 ≤ 2*t ∧ 2*t ≤ w+17 else 2*t = w+9 ∨ 2*t = w+13)

private def probe (w t : Nat) : BitVec 192 := 1#192 <<< (66+w+8-t)

private def edgeOK (high : Bool) (t : Nat) (s : Band) : Bool :=
  if t < 13 then true else
    (s.top &&& pack (fun w => probe w t) 51) ==
      pack (fun w => if pulse high w t then probe w t else 0) 51

private theorem edgeOK_read (high : Bool) (w t : Nat) (s : Band)
    (small : w ≤ 50) (late : 13 ≤ t) (ok : edgeOK high t s = true) :
    s.top.getLsbD (192*w+(66+w+8-t)) = pulse high w t := by
  let i := 66+w+8-t
  have room : i < 192 := by dsimp [i]; omega
  have one : (probe w t).getLsbD i = true := by
    change ((1#192) <<< i).getLsbD i = true
    simp [BitVec.getLsbD_shiftLeft,room]
  have read : ((if pulse high w t then probe w t else 0) : BitVec 192).getLsbD i =
      pulse high w t := by
    cases pulse high w t
    · exact BitVec.getLsbD_zero
    · exact one
  rw [edgeOK,if_neg (by omega)] at ok
  have bit := congrArg (fun v : BitVec 9792 => v.getLsbD (192*w+i)) (beq_iff_eq.mp ok)
  simpa only [BitVec.getLsbD_and,pack_read _ 51 w i small room,if_pos (show w < 51 by omega),
    one,Bool.and_true,read] using bit

private def slices (high : Bool) (t : Nat) (s : Band) : Nat → Bool
  | 0 => noLive s
  | n+1 => (((s.top &&& ~~~(pack (fun w => margin w t) 51)) == 0) && edgeOK high t s) &&
      slices high (t+1) (tick high s) n

private theorem slices_spec (high : Bool) (t : Nat) (s : Band) (n : Nat)
    (ok : slices high t s n = true) :
    noLive (iterate (tick high) n s) = true ∧
    ∀ d, d < n → ∀ w, w ≤ 50 → ∀ i, i < 192 →
      (iterate (tick high) d s).top.getLsbD (192*w+i) = true →
      66+t+d ≤ i+9 ∧ t+d+i+1 ≤ 66+w+9 := by
  induction n generalizing t s with
  | zero => exact ⟨ok,fun _ h => False.elim (by omega)⟩
  | succ n ih =>
    have both := Bool.and_eq_true_iff.mp ok
    obtain ⟨dark,correct⟩ := ih (t+1) (tick high s) both.2
    have split (d : Nat) : iterate (tick high) (d+1) s = iterate (tick high) d (tick high s) := by
      simpa only [iterate,Nat.add_comm 1 d] using iterate_split (tick high) 1 d s
    refine ⟨by rwa [split],?_⟩
    intro d bound w small i within lit
    cases d with
    | zero =>
      have bit := congrArg (fun v : BitVec 9792 => v.getLsbD (192*w+i)) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp both.1).1)
      change s.top.getLsbD (192*w+i) = true at lit
      simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,decide_eq_true (by omega : 192*w+i < 9792),
        Bool.true_and,pack_read _ 51 _ _ small within,if_pos (by omega : w < 51),
        margin_read _ _ _ within,BitVec.getLsbD_zero] at bit
      simpa [lit] using bit
    | succ d =>
      rw [split] at lit
      have h := correct d (by omega) w small i within lit
      omega

private theorem slices_edge (high : Bool) (t : Nat) (s : Band) (n : Nat)
    (ok : slices high t s n = true) (d : Nat) (bound : d < n) :
    edgeOK high (t+d) (iterate (tick high) d s) = true := by
  induction n generalizing t s d with
  | zero => omega
  | succ n ih =>
    have both := Bool.and_eq_true_iff.mp ok
    cases d with
    | zero => exact (Bool.and_eq_true_iff.mp both.1).2
    | succ d =>
      have split : iterate (tick high) (d+1) s = iterate (tick high) d (tick high s) := by
        simpa only [iterate,Nat.add_comm 1 d] using iterate_split (tick high) 1 d s
      rw [split,show t+(d+1) = t+1+d by omega]
      exact ih (t+1) (tick high s) both.2 d (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem tested (high : Bool) : slices high 0 seed 33 = true := by
  cases high <;> decide +kernel

private theorem outside (high : Bool) (a : Int) (w t : Nat) (x : Int)
    (far : x+t < a ∨ a+w ≤ x-t) :
    (seventhReplay (planarRule high) (liveInterval a (a+w-1)) t).column x = blank := by
  let empty : Int → Bool := fun _ => false
  rw [seventh_congr high (liveInterval a (a+w-1)) empty t x (fun _ _ _ => decide_eq_false (by omega))]
  have fixed (n : Nat) : seventhReplay (planarRule high) empty n = seventhSeed empty := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change seventhTick _ (seventhReplay _ _ n) = _
      rw [ih]
      cases high <;> rfl
  rw [fixed]
  rfl

private theorem extinct (high : Bool) (a : Int) (w : Nat) (small : w ≤ 50) (t : Nat)
    (late : 33 ≤ t) (x : Int) :
    (seventhReplay (planarRule high) (liveInterval a (a+w-1)) t).column x = blank := by
  generalize delta : t-33 = d
  rw [show t = 33+d by omega]
  clear late delta
  induction d generalizing x with
  | zero =>
    by_cases far : x+33 < a ∨ a+w ≤ x-33
    · exact outside high a w 33 x far
    let i := (x-a+66).toNat
    have lane := packed_exact high a w 33 i small (by dsimp [i]; omega) (by dsimp [i]; omega)
    rw [show a-66+(i : Int) = x by dsimp [i]; omega] at lane
    have dark := (slices_spec high 0 seed 33 (tested high)).1
    exact lane.symm.trans (noLive_read _ dark _)
  | succ d ih =>
    change (seventhTick _ (seventhReplay _ _ (33+d))).column x = _
    rw [seventhTick_column,ih (x-1),ih x,ih (x+1)]
    cases high <;> rfl

theorem support (high : Bool) (a : Int) (w t : Nat) (x : Int)
    (small : w ≤ 50)
    (lit : (seventhReplay (planarRule high) (liveInterval a (a+w-1)) t).2 x = true) :
    a+t-9 ≤ x ∧ x ≤ a+w-1-t+9 := by
  have daylight :
      (seventhReplay (planarRule high) (liveInterval a (a+w-1)) t).column x ≠ blank :=
    fun eq => Bool.false_ne_true ((congrArg SeventhColumn.seventh eq).symm.trans lit)
  have early : t < 33 := Nat.lt_of_not_le fun h => daylight (extinct high a w small t h x)
  have close : ¬ (x+t < a ∨ a+w ≤ x-t) := fun h => daylight (outside high a w t x h)
  let i := (x-a+66).toNat
  have lane := packed_exact high a w t i small (by dsimp [i]; omega) (by dsimp [i]; omega)
  rw [show a-66+(i : Int) = x by dsimp [i]; omega] at lane
  have bit := (congrArg SeventhColumn.seventh lane).trans lit
  have bound := (slices_spec high 0 seed 33 (tested high)).2 t early w small i
    (by dsimp [i]; omega) bit
  dsimp [i] at bound
  omega

theorem edge (high : Bool) (a : Int) (w t : Nat) (small : w ≤ 50) (late : 13 ≤ t) :
    (seventhReplay (planarRule high) (liveInterval a (a+w-1)) t).2 (a+w+8-t) =
      pulse high w t := by
  by_cases early : t < 33
  · let i := 66+w+8-t
    have lane := packed_exact high a w t i small (by dsimp [i]; omega) (by dsimp [i]; omega)
    rw [show a-66+(i : Int) = a+w+8-t by dsimp [i]; omega] at lane
    have ok := slices_edge high 0 seed 33 (tested high) t early
    rw [Nat.zero_add] at ok
    exact (congrArg SeventhColumn.seventh lane).symm.trans (edgeOK_read high w t _ small late ok)
  · have dark := extinct high a w small t (by omega) (a+w+8-t)
    have off : pulse high w t = false := by
      unfold pulse
      apply decide_eq_false
      split <;> omega
    rw [off]
    exact congrArg SeventhColumn.seventh dark

end SeventhTerminal
end CVLab.PeriodicColumns

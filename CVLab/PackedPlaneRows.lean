import CVLab.Locality
import CVLab.RowBits

namespace CVLab

namespace CountLanes

/-- HighLife adds a dead-site birth when exactly lanes two and four are present. -/
def outputHighLife (xor and or : α → α → α) (center : α) (count : CountLanes α) : α :=
  let six := and count.twos count.fours
  let blocked := or center (or count.ones count.eights)
  or (output xor and or center count) (xor six (and six blocked))

theorem outputHighLife_atBit (center : Nat) (count : CountLanes Nat) (i : Nat) :
    (outputHighLife (· ^^^ ·) (· &&& ·) (· ||| ·) center count).testBit i =
      outputHighLife Bool.xor Bool.and Bool.or (center.testBit i) (count.atBit i) := by
  simp only [outputHighLife, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, output_atBit, atBit]

set_option maxRecDepth 4000 in
theorem output_matches_highLife (center a b c d e f g h : Bool) :
    outputHighLife Bool.xor Bool.and Bool.or center (tally false Bool.xor Bool.and [a,b,c,d,e,f,g,h]) =
      highLife center ([a,b,c,d,e,f,g,h].filter id).length :=
  (by decide +kernel : ∀ center a b c d e f g h : Bool,
    outputHighLife Bool.xor Bool.and Bool.or center (tally false Bool.xor Bool.and [a,b,c,d,e,f,g,h]) =
      highLife center ([a,b,c,d,e,f,g,h].filter id).length) center a b c d e f g h

end CountLanes

def updateRowBitsFor (rule : Rule) (above here below : Nat) : Nat :=
  if rule false 6 then
    CountLanes.outputHighLife (· ^^^ ·) (· &&& ·) (· ||| ·) here (CountLanes.tally 0 (· ^^^ ·) (· &&& ·)
      [above <<< 1, above, above >>> 1, here <<< 1, here >>> 1, below <<< 1, below, below >>> 1])
  else updateRowBits above here below

theorem updateRowBitsFor_at (rule : Rule) (supported : rule = life ∨ rule = highLife) (above here below i : Nat) :
    (updateRowBitsFor rule above here below).testBit i =
      rule (here.testBit i)
        ([(above <<< 1).testBit i, above.testBit i, (above >>> 1).testBit i,
          (here <<< 1).testBit i, (here >>> 1).testBit i,
          (below <<< 1).testBit i, below.testBit i, (below >>> 1).testBit i].filter id).length := by
  rcases supported with rfl | rfl
  · exact updateRowBits_at above here below i
  · change (CountLanes.outputHighLife (· ^^^ ·) (· &&& ·) (· ||| ·) here
      (CountLanes.tally 0 (· ^^^ ·) (· &&& ·)
        [above <<< 1, above, above >>> 1, here <<< 1, here >>> 1, below <<< 1, below, below >>> 1])).testBit i = _
    simp only [CountLanes.outputHighLife_atBit, CountLanes.tally_atBit, List.map_cons, List.map_nil]
    exact CountLanes.output_matches_highLife ..

private theorem readBits_updateRowBitsFor (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b c : Nat) (x : Int) (interior : 1 ≤ x) :
    readBits (updateRowBitsFor rule a b c) x = rule (readBits b x)
      ([readBits a (x - 1), readBits a x, readBits a (x + 1), readBits b (x - 1), readBits b (x + 1),
        readBits c (x - 1), readBits c x, readBits c (x + 1)].filter id).length := by
  have inside : 0 ≤ x := by omega
  have west : 0 ≤ x-1 := by omega
  have east : 0 ≤ x+1 := by omega
  have westIndex : x.toNat-1 = (x-1).toNat := by omega
  have eastIndex : x.toNat+1 = (x+1).toNat := by omega
  have positive : 1 ≤ x.toNat := by omega
  have eastIndex' : 1+x.toNat = (x+1).toNat := by omega
  simp only [readBits, if_pos inside, if_pos west, if_pos east, updateRowBitsFor_at rule supported,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, positive, decide_true, Bool.true_and, westIndex, eastIndex, eastIndex']

def planeBitsRow (rows : Array Nat) (y : Int) : Nat :=
  if 0 ≤ y then rows[y.toNat]?.getD 0 else 0

def packedPlaneConfig (rows : Array Nat) : Config := fun p => readBits (planeBitsRow rows p.2) p.1

def packedPlaneStep (rule : Rule) (rows : Array Nat) : Array Nat :=
  Array.ofFn fun y : Fin rows.size =>
    updateRowBitsFor rule (planeBitsRow rows ((y.val : Int)-1)) (planeBitsRow rows y.val)
      (planeBitsRow rows ((y.val : Int)+1))

@[simp] theorem packedPlaneStep_size (rule : Rule) (rows : Array Nat) :
    (packedPlaneStep rule rows).size = rows.size := by simp [packedPlaneStep]

private theorem filter_count_map (f : α → Bool) (xs : List α) :
    (xs.filter f).length = ((xs.map f).filter id).length := by
  induction xs with
  | nil => rfl
  | cons a rest ih => cases b : f a <;> simp [b, ih]

theorem packedPlaneStep_point (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (rows : Array Nat) (p : Point) (left : 1 ≤ p.1) (top : 0 ≤ p.2) (bottom : p.2 < rows.size) :
    packedPlaneConfig (packedPlaneStep rule rows) p = step rule (packedPlaneConfig rows) p := by
  have bound : p.2.toNat < rows.size := (Int.toNat_lt top).mpr bottom
  have atRow : planeBitsRow (packedPlaneStep rule rows) p.2 =
      updateRowBitsFor rule (planeBitsRow rows (p.2-1)) (planeBitsRow rows p.2) (planeBitsRow rows (p.2+1)) := by
    simp only [planeBitsRow, if_pos top, packedPlaneStep, Array.getElem?_ofFn, dif_pos bound,
      Option.getD_some, Int.toNat_of_nonneg top]
  unfold packedPlaneConfig
  rw [atRow, readBits_updateRowBitsFor rule supported _ _ _ _ left]
  unfold step neighborCount
  rw [filter_count_map (fun d => readBits (planeBitsRow rows (add p d).2) (add p d).1) moore]
  simp only [moore, List.map_cons, List.map_nil, add, Prod.fst, Prod.snd, Int.add_zero, Int.sub_eq_add_neg]

def packedPlaneRun (rule : Rule) (rows : Array Nat) : Nat → Array Nat
  | 0 => rows
  | time+1 => packedPlaneStep rule (packedPlaneRun rule rows time)

@[simp] theorem packedPlaneRun_size (rule : Rule) (rows : Array Nat) (time : Nat) :
    (packedPlaneRun rule rows time).size = rows.size := by
  induction time with
  | zero => rfl
  | succ time ih => simpa only [packedPlaneRun, packedPlaneStep_size] using ih

/-- A packed rectangular window agrees with an unrestricted plane wherever the backward cone fits. -/
theorem packedPlaneRun_point (rule : Rule) (supported : rule = life ∨ rule = highLife) (rows : Array Nat)
    (time : Nat) (p : Point)
    (left : (time : Int) ≤ p.1) (top : (time : Int) ≤ p.2) (bottom : p.2 + time < rows.size) :
    packedPlaneConfig (packedPlaneRun rule rows time) p = evolve rule time (packedPlaneConfig rows) p := by
  induction time generalizing p with
  | zero => rfl
  | succ time ih =>
    rw [packedPlaneRun, evolve, packedPlaneStep_point rule supported _ _ (by omega) (by omega)
      (by rw [packedPlaneRun_size]; omega)]
    apply step_local
    intro q near
    exact ih q (by omega) (by omega) (by omega)

end CVLab

import CVLab.OneColumnTwoStepScan

open CVLab CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep

#guard (List.range 13).map size == [1,22,54,114,238,490,994,2010,4050,8130,16306,32674,65410]

private def firstWest : Port 1 := bits (1 : Window)
private def secondWest : Port 1 := bits (3 : Window)
private def allLive : Port 1 := bits (31 : Window)

#guard encode firstWest == encode secondWest
#guard encode firstWest != encode allLive
#guard decode (encode allLive) (0 : Fin 1) == 21

example (high : Bool) :
    ∀ east i, measured high firstWest east i = measured high secondWest east i :=
  (profile_iff_observations high ..).mp ((encode_eq_iff ..).mp (by decide +kernel))

example (high : Bool) (height : Nat) (positive : 0 < height) :
    ¬ (∃ code : Port height → Fin (2^(height+3)),
      ExactCutCode (acceptsRequest high) (acceptsRequest high) code) := by
  intro fits
  have := (minimum_bits high height (height+3) positive).mp fits
  omega

#guard (List.range 13).map deficit == [15,10,10,14,18,22,30,38,46,62,78,94,126]

example {states : Nat} (candidate : LocalDfaCode.Machine states 22) (entry : Fin states)
    (equal : ∀ word, candidate.final (candidate.scan entry word) = acceptsSuffix start word) :
    30 ≤ states :=
  minimum_states candidate entry equal

section SharedEast
open CVLab.CausalColumnSeam.ExteriorCut

private def blankWest : Port 3 := fun _ => false

private def blankRead (east : BitVec 7) (row : Fin 3) : Bool :=
  (response 0).testBit (slice (bits east) row).toNat

private theorem blankSlice (row : Fin 3) : label (slice blankWest row) = 0 := by
  revert row
  decide +kernel

private def finiteEast (east : BitVec 7) : Int → Row 1 :=
  fun y => oneRow (ColumnProfile.stretch (bits east) (-2) y)

private theorem finiteEast_slice (east : BitVec 7) (row : Fin 3) :
    eastSlice (finiteEast east) row = slice (bits east) row := by
  apply BitVec.eq_of_getLsbD_eq
  intro j inside
  have here := congrFun (bits_pack (fun i : Fin 5 =>
    (window 2 (finiteEast east) (row.val : Int) i).val.testBit 0)) ⟨j,inside⟩
  have there := congrFun (bits_pack (fun i : Fin 5 =>
    bits east ⟨row.val+i.val,by have := row.isLt; have := i.isLt; omega⟩)) ⟨j,inside⟩
  change (eastSlice (finiteEast east) row).getLsbD j = _ at here
  change (slice (bits east) row).getLsbD j = _ at there
  rw [here,there]
  let index : Fin 7 := ⟨row.val+j,by have := row.isLt; omega⟩
  have address : (row.val : Int)-2+(j : Int) = -2+(index.val : Int) := by dsimp [index]; omega
  change (oneRow (ColumnProfile.stretch (bits east) (-2) ((row.val : Int)-2+(j : Int)))).val.testBit 0 =
    bits east index
  rw [address,ColumnProfile.stretch_at]
  cases bits east index <;> decide

private theorem finiteEast_measured (high : Bool) (east : BitVec 7) (row : Fin 3) :
    measured high blankWest (finiteEast east) row = blankRead east row := by
  rw [measured_exact,read_response,blankSlice,finiteEast_slice]
  rfl

private theorem blankRead_no_triple (east : BitVec 7) :
    (blankRead east 0 && blankRead east 1 && blankRead east 2) = false := by
  revert east
  decide +kernel

private theorem slice_arbitrary_east (east : Int → Row 1) (row : Fin 3) :
    eastSlice east row = eastSlice
      (finiteEast (pack (fun j : Fin 7 => (east (-2+(j.val : Int))).val.testBit 0))) row := by
  rw [finiteEast_slice,slice]
  unfold eastSlice
  apply congrArg pack
  funext j
  have whereRead : (row.val : Int)-2+(j.val : Int) = -2+((row.val+j.val : Nat) : Int) := by omega
  rw [bits_pack]
  change (east ((row.val : Int)-2+(j.val : Int))).val.testBit 0 =
      (east (-2+((row.val+j.val : Nat) : Int))).val.testBit 0
  rw [whereRead]

-- No single eastern column realizes three consecutive live outputs on a blank west.
theorem shared_east_no_triple (high : Bool) (east : Int → Row 1) :
    ¬ (∀ row, measured high blankWest east row = true) := by
  intro all
  let packed := pack (fun j : Fin 7 => (east (-2+(j.val : Int))).val.testBit 0)
  have reads (row : Fin 3) : blankRead packed row = true := by
    rw [← finiteEast_measured high]
    have queried := all row
    rw [measured_exact high blankWest east row,slice_arbitrary_east east row] at queried
    rw [measured_exact high blankWest (finiteEast packed) row]
    exact queried
  have impossible := blankRead_no_triple packed
  rw [reads 0,reads 1,reads 2] at impossible
  contradiction

private def pairWitness (except : Fin 3) : BitVec 7 :=
  (#v[60,62,30] : Vector (BitVec 7) 3)[except.val]

private theorem pairWitness_read (except row : Fin 3) :
    row ≠ except → blankRead (pairWitness except) row = true := by
  revert except row
  decide +kernel

-- Each proper subrequest has a finite completion.
theorem shared_east_each_pair (high : Bool) (except : Fin 3) :
    ∃ east : Int → Row 1, ∀ row, row ≠ except → measured high blankWest east row = true := by
  refine ⟨finiteEast (pairWitness except),?_⟩
  intro row other
  rw [finiteEast_measured]
  exact pairWitness_read except row other

#print axioms shared_east_no_triple
#print axioms shared_east_each_pair

end SharedEast

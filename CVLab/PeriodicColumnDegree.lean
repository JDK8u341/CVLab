import CVLab.PeriodicColumns
import CVLab.PeriodicGateDegree
import CVLab.StencilCompletion

namespace CVLab.PeriodicColumns

open BooleanInteraction
open StencilCompletion (offsets)

def encoding (high : Bool) : LocalPolynomialRule (planarRule high) :=
  match high with
  | false => lifeLocalPolynomial
  | true => highLifeLocalPolynomial

abbrev Site (p : Nat) := Int × Fin (p+1)

def readOut (high : Bool) {p : Nat} (y : Int) (i : Fin (p+1)) (cells : Site p → Bool) : Bool :=
  tick (encoding high) (fun h j => cells (h,j)) y i

def address {p : Nat} (y : Int) (i : Fin (p+1)) (d : Point) : Site p :=
  (y+d.2,translate p i d.1)

theorem translate_zero {p : Nat} (i : Fin (p+1)) : translate p i 0 = i := by
  rw [translate,Int.add_zero,residue_repr]

private theorem sameTwo (i : Fin 2) : translate 1 i (-1) = translate 1 i 1 :=
  (by decide +kernel : ∀ j : Fin 2, translate 1 j (-1) = translate 1 j 1) i

def smallOne : Vector Point 3 := #v[(0,-1),(0,0),(0,1)]
def smallTwo : Vector Point 6 := #v[(0,-1),(1,-1),(0,0),(1,0),(0,1),(1,1)]

theorem readOut_one (high : Bool) (y : Int) (i : Fin 1) (cells : Site 0 → Bool) :
    readOut high y i cells = gateOne high (fun j => cells (address y i smallOne[j])) := by
  rw [readOut,tick_counts]
  have shiftSame (x : Int) : translate 0 i x = i := by
    apply Fin.ext
    have a := (translate 0 i x).isLt
    have b := i.isLt
    omega
  simp only [← List.countP_eq_length_filter,moore,List.countP_cons,List.countP_nil,shiftSame,Int.add_neg_eq_sub,
    Int.add_zero]
  change planarRule high (cells (y,i))
    (0 + bit (cells (y+1,i)) + bit (cells (y+1,i)) + bit (cells (y+1,i)) +
      bit (cells (y,i)) + bit (cells (y,i)) + bit (cells (y-1,i)) + bit (cells (y-1,i)) + bit (cells (y-1,i))) = _
  rw [show 0 + bit (cells (y+1,i)) + bit (cells (y+1,i)) + bit (cells (y+1,i)) +
      bit (cells (y,i)) + bit (cells (y,i)) + bit (cells (y-1,i)) + bit (cells (y-1,i)) + bit (cells (y-1,i)) =
    3 * bit (cells (y-1,i)) + 2 * bit (cells (y,i)) + 3 * bit (cells (y+1,i)) by omega]
  simp only [gateOne,smallOne,address,shiftSame]
  change _ = UniformRows.law high (cells (y+(-1),i)) (cells (y+0,i)) (cells (y+1,i))
  rw [Int.add_neg_eq_sub,Int.add_zero]
  exact UniformRows.local_exact high _ _ _

theorem readOut_two (high : Bool) (y : Int) (i : Fin 2) (cells : Site 1 → Bool) :
    readOut high y i cells = gateTwo high (fun j => cells (address y i smallTwo[j])) := by
  rw [readOut,tick_counts]
  simp only [← List.countP_eq_length_filter,moore,List.countP_cons,List.countP_nil,sameTwo,translate_zero,
    Int.add_neg_eq_sub,Int.add_zero,gateTwo,smallTwo,address]
  let other := translate 1 i 1
  change planarRule high (cells (y,i)) (0 + bit (cells (y+1,other)) + bit (cells (y+1,i))
    + bit (cells (y+1,other)) + bit (cells (y,other)) + bit (cells (y,other)) +
      bit (cells (y-1,other)) + bit (cells (y-1,i)) + bit (cells (y-1,other))) =
    planarRule high (cells (y+0,translate 1 i 0)) (bit (cells (y+(-1),translate 1 i 0)) +
      2*bit (cells (y+(-1),other)) + 2*bit (cells (y+0,other)) +
      bit (cells (y+1,translate 1 i 0)) + 2*bit (cells (y+1,other)))
  simp only [translate_zero,Int.add_zero,Int.add_neg_eq_sub]
  congr 1
  omega

theorem readOut_full (high : Bool) {p : Nat} (y : Int) (i : Fin (p+1)) (cells : Site p → Bool) :
    readOut high y i cells = gateFull high (fun j => cells (address y i offsets[j])) := by
  rw [readOut,tick_counts,gateFull]
  have eightNeighbors : eight.map (fun i => offsets[i]) = moore := by decide +kernel
  rw [← eightNeighbors,List.filter_map,List.length_map]
  have atCenter : offsets[(8 : Fin 9)] = (0,0) := rfl
  simp only [atCenter,address,Prod.fst,Prod.snd,Int.add_zero,translate_zero,Function.comp_def]

private theorem pair_equal {p : Nat} (y : Int) (i : Fin (p+1)) {a b : Point}
    (same : address y i a = address y i b) :
    (a.2,translate p i a.1) = (b.2,translate p i b.1) := by
  have x := congrArg Prod.fst same
  have z := congrArg Prod.snd same
  simp only [address,Prod.fst,Prod.snd] at x z
  exact Prod.ext (by omega) z

private theorem one_separate (y : Int) (i : Fin 1) (a b : Fin 3)
    (same : address y i smallOne[a] = address y i smallOne[b]) : a = b :=
  (by decide +kernel : ∀ i : Fin 1, ∀ a b : Fin 3,
    (smallOne[a].2,translate 0 i smallOne[a].1) = (smallOne[b].2,translate 0 i smallOne[b].1) → a = b)
    i a b (pair_equal y i same)

private theorem two_separate (y : Int) (i : Fin 2) (a b : Fin 6)
    (same : address y i smallTwo[a] = address y i smallTwo[b]) : a = b :=
  (by decide +kernel : ∀ i : Fin 2, ∀ a b : Fin 6,
    (smallTwo[a].2,translate 1 i smallTwo[a].1) = (smallTwo[b].2,translate 1 i smallTwo[b].1) → a = b)
    i a b (pair_equal y i same)

private theorem equals_shift {p : Nat} (pLarge : 2 ≤ p) (i : Fin (p+1)) (a b : Int)
    (stepA : -1 ≤ a ∧ a ≤ 1) (stepB : -1 ≤ b ∧ b ≤ 1)
    (together : translate p i a = translate p i b) : a = b := by
  let m : Int := (p+1 : Nat)
  have equal := congrArg (fun j : Fin (p+1) => (j.val : Int)) together
  simp only [translate,residue_value] at equal
  change ((i.val : Int)+a) % m = ((i.val : Int)+b) % m at equal
  have rem := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp equal
  rw [show (i.val : Int)+a-((i.val : Int)+b) = a-b by omega] at rem
  have pBound : 3 ≤ m := by dsimp [m]; omega
  by_cases lower : b ≤ a
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at rem
    omega
  · have moved : (a-b+m) % m = 0 := by
      rw [Int.add_emod,rem,Int.emod_self,Int.add_zero,Int.zero_emod]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at moved
    omega

private theorem full_separate {p : Nat} (pLarge : 2 ≤ p) (y : Int) (i : Fin (p+1)) (a b : Fin 9)
    (same : address y i offsets[a] = address y i offsets[b]) : a = b := by
  have both := pair_equal y i same
  have aNear (j : Fin 9) : -1 ≤ offsets[j].1 ∧ offsets[j].1 ≤ 1 :=
    (by decide +kernel : ∀ j : Fin 9, -1 ≤ offsets[j].1 ∧ offsets[j].1 ≤ 1) j
  have x := equals_shift pLarge i offsets[a].1 offsets[b].1 (aNear a) (aNear b) (congrArg Prod.snd both)
  have z := congrArg Prod.fst both
  exact (by decide +kernel : ∀ a b : Fin 9, offsets[a] = offsets[b] → a = b) a b (Prod.ext x z)

theorem degree_one (high : Bool) (y : Int) (i : Fin 1) :
    ExactDegree (if high then 2 else 3) (readOut high y i) := by
  have same : readOut high y i = _ := funext (readOut_one high y i)
  rw [same]
  exact exact_reindex (fun j => address y i smallOne[j]) (one_separate y i) (gateOne_degree high)

theorem degree_two (high : Bool) (y : Int) (i : Fin 2) :
    ExactDegree (if high then 4 else 5) (readOut high y i) := by
  have same : readOut high y i = _ := funext (readOut_two high y i)
  rw [same]
  exact exact_reindex (fun j => address y i smallTwo[j]) (two_separate y i) (gateTwo_degree high)

theorem degree_full (high : Bool) {p : Nat} (pLarge : 2 ≤ p) (y : Int) (i : Fin (p+1)) :
    ExactDegree (if high then 6 else 8) (readOut high y i) := by
  have same : readOut high y i = _ := funext (readOut_full high y i)
  rw [same]
  exact exact_reindex (fun j => address y i offsets[j]) (full_separate pLarge y i) (gateFull_degree high)

end CVLab.PeriodicColumns

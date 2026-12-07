import CVLab.PeriodicFifthBand
import CVLab.PeriodicFrontProgram

namespace CVLab.PeriodicColumns

private def sampleWord (row : Int → Bool) (start : Int) (width : Nat) : BitVec width :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin width => row (start+i.val)))).cast List.length_ofFn

private theorem sampleWord_bit (row : Int → Bool) (start : Int) (i : Fin width) :
    (sampleWord row start width).getLsbD i.val = row (start+i.val) := by
  simp only [sampleWord,BitVec.getLsbD_cast,BitVec.getLsb_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]

private theorem erode_fill (row : Int → Bool) (z : Int)
    (left : rowErode row (z-1) = true) (right : rowErode row (z+1) = true) :
    rowErode row z = true := by
  simp only [rowErode,Bool.and_eq_true] at left right ⊢
  have equal : z-1+1 = z := by omega
  exact ⟨⟨left.1.2, equal ▸ left.2⟩,right.1.2⟩

private def noSingleGap (word : BitVec 7) : Bool :=
  (List.finRange 5).all fun i =>
    !(word.getLsbD i.val && word.getLsbD (i.val+2)) || word.getLsbD (i.val+1)

private def centerFive (word : BitVec 7) : Bool :=
  (List.finRange 5).all fun i => word.getLsbD (i.val+1)

private def wordAfterOne (rule : Rule) (time : Nat) (word : BitVec (2*time+1)) : Bool :=
  (runFifthCone rule time (Vector.ofFn fun i => FifthColumn.eroded (word.getLsbD i.val))).fifth

private theorem wordAfterOne_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (time : Nat) (x : Int) :
    wordAfterOne rule time (sampleWord (rowErode row) (x-time) (2*time+1)) =
      (fifthReplay rule row (time+1)).2 x := by
  have sample : (Vector.ofFn fun (i : Fin (2*time+1)) =>
      FifthColumn.eroded ((sampleWord (rowErode row) (x-time) (2*time+1)).getLsbD i.val)) =
        Vector.ofFn fun i => FifthColumn.eroded (rowErode row (x-time+i.val)) := by
    apply Vector.ext
    intro i within
    simp only [Vector.getElem_ofFn]
    rw [sampleWord_bit (rowErode row) (x-time) ⟨i,within⟩]
  unfold wordAfterOne
  rw [sample]
  exact congrArg FifthColumn.fifth (runFifthAfterOne_exact rule supported row time x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem fourth_clock_check : ∀ word : BitVec 7, noSingleGap word = true →
    Bool.xor (wordAfterOne life 3 word) (wordAfterOne highLife 3 word) = centerFive word ∧
    (wordAfterOne life 3 word && !wordAfterOne highLife 3 word) = false ∧
    (word.getLsbD 2 = false → word.getLsbD 3 = false → word.getLsbD 4 = false →
      wordAfterOne life 3 word = false ∧ wordAfterOne highLife 3 word = false) := by
  decide +kernel

private theorem noSingleGap_eroded (row : Int → Bool) (start : Int) :
    noSingleGap (sampleWord (rowErode row) start 7) = true := by
  apply List.all_eq_true.mpr
  intro i _
  have f := i.isLt
  let i₀ : Fin 7 := ⟨i.val,by omega⟩
  let i₁ : Fin 7 := ⟨i.val+1,by omega⟩
  let i₂ : Fin 7 := ⟨i.val+2,by omega⟩
  change (!((sampleWord (rowErode row) start 7).getLsbD i₀.val &&
    (sampleWord (rowErode row) start 7).getLsbD i₂.val) ||
      (sampleWord (rowErode row) start 7).getLsbD i₁.val) = true
  rw [sampleWord_bit _ _ i₀,sampleWord_bit _ _ i₁,sampleWord_bit _ _ i₂]
  dsimp only [i₀,i₁,i₂]
  simp only [Bool.or_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,Bool.and_eq_false_iff]
  by_cases left : rowErode row (start+(i.val : Int)) = true
  · by_cases right : rowErode row (start+((i.val+2 : Nat) : Int)) = true
    · right
      apply erode_fill row
      · simpa only [show start+((i.val+1 : Nat) : Int)-1 = start+i.val by omega] using left
      · simpa only [show start+((i.val+1 : Nat) : Int)+1 = start+(i.val+2 : Nat) by omega] using right
    · exact .inl (.inr (Bool.eq_false_iff.mpr right))
  · exact .inl (.inl (Bool.eq_false_iff.mpr left))

private theorem centerFive_iff (row : Int → Bool) (x : Int) :
    centerFive (sampleWord (rowErode row) (x-3) 7) = true ↔
      ∀ z, x-3 ≤ z → z ≤ x+3 → row z = true := by
  have atFive (i : Fin 5) :
      (sampleWord (rowErode row) (x-3) 7).getLsbD (i.val+1) = rowErode row (x-3+(i.val+1 : Nat)) :=
    sampleWord_bit (rowErode row) (x-3) ⟨i.val+1,by have := i.isLt; omega⟩
  have within : centerFive (sampleWord (rowErode row) (x-3) 7) = true ↔
      ∀ z, x-2 ≤ z → z ≤ x+2 → rowErode row z = true := by
    rw [centerFive,List.all_eq_true]
    constructor
    · intro all z lo hi
      let i : Fin 5 := ⟨(z-(x-2)).toNat,by omega⟩
      have equals : x-3+(i.val+1 : Nat) = z := by dsimp [i]; omega
      rw [← equals,← atFive]
      exact all i (mem_finRange i)
    · intro all i _
      rw [atFive]
      exact all _ (by omega) (by have := i.isLt; omega)
  rw [within]
  have triple (z : Int) (live : rowErode row z = true) :
      row (z-1) = true ∧ row z = true ∧ row (z+1) = true := by
    simp only [rowErode,Bool.and_eq_true] at live
    exact ⟨live.1.1,live.1.2,live.2⟩
  constructor
  · intro five z lo hi
    by_cases before : z < x-2
    · have atStart := five (x-2) (by omega) (by omega)
      have equals : z = x-2-1 := by omega
      rw [equals]
      exact (triple (x-2) atStart).1
    · by_cases after : x+2 < z
      · have atEnd := five (x+2) (by omega) (by omega)
        have equals : z = x+2+1 := by omega
        rw [equals]
        exact (triple (x+2) atEnd).2.2
      · exact (triple z (five z (by omega) (by omega))).2.1
  · intro seven z lo hi
    simp only [rowErode,Bool.and_eq_true]
    exact ⟨⟨seven (z-1) (by omega) (by omega),seven z (by omega) (by omega)⟩,
      seven (z+1) (by omega) (by omega)⟩

private theorem fourth_clock_bits (row : Int → Bool) (origin x : Int) :
    let a := evolve life 4 (rowSeed origin row) (x,origin)
    let b := evolve highLife 4 (rowSeed origin row) (x,origin)
    (Bool.xor a b = centerFive (sampleWord (rowErode row) (x-3) 7)) ∧ (a && !b) = false := by
  let word := sampleWord (rowErode row) (x-3) 7
  obtain ⟨diff,direction,_⟩ := fourth_clock_check word (noSingleGap_eroded row (x-3))
  have l := wordAfterOne_exact life (.inl rfl) row 3 x
  have h := wordAfterOne_exact highLife (.inr rfl) row 3 x
  have site : origin-(4 : Nat)+4 = origin := by omega
  rw [fifth_exact life (.inl rfl) _ origin,site] at l
  rw [fifth_exact highLife (.inr rfl) _ origin,site] at h
  change wordAfterOne life 3 word = _ at l
  change wordAfterOne highLife 3 word = _ at h
  rw [l,h] at diff direction
  exact ⟨diff,direction⟩

theorem fifth_fourth_clock_difference (row : Int → Bool) (origin x : Int) :
    evolve life 4 (rowSeed origin row) (x,origin) ≠ evolve highLife 4 (rowSeed origin row) (x,origin) ↔
      ∀ z, x-3 ≤ z → z ≤ x+3 → row z = true := by
  rw [← centerFive_iff row x,← (fourth_clock_bits row origin x).1]
  cases evolve life 4 (rowSeed origin row) (x,origin) <;>
    cases evolve highLife 4 (rowSeed origin row) (x,origin) <;> decide

/-- In generation four the center row distinguishes the rules exactly
above seven consecutive live seed cells, with only HighLife live. -/
theorem fifth_fourth_clock (row : Int → Bool) (origin x : Int) :
    (evolve life 4 (rowSeed origin row) (x,origin) = false ∧
      evolve highLife 4 (rowSeed origin row) (x,origin) = true) ↔
    ∀ z, x-3 ≤ z → z ≤ x+3 → row z = true := by
  rw [← fifth_fourth_clock_difference row origin x]
  have direction := (fourth_clock_bits row origin x).2
  cases hL : evolve life 4 (rowSeed origin row) (x,origin) <;>
    cases hH : evolve highLife 4 (rowSeed origin row) (x,origin) <;> simp_all

private theorem singleRow_agree_near (row : Int → Bool) (origin : Int) (t : Nat) (site : Point)
    (outer : site.2 < origin-t+4) :
    evolve life t (rowSeed origin row) site = evolve highLife t (rowSeed origin row) site := by
  rcases site with ⟨x,y⟩
  change y < origin-t+4 at outer
  by_cases outside : y < origin-t
  · have blank (q : Point) (h : q.2 < origin) : rowSeed origin row q = false := by
      simp [rowSeed,beq_eq_false_iff_ne.mpr (by omega : q.2 ≠ origin)]
    rw [beforeFront life (by rfl) origin _ blank t (x,y) outside,
      beforeFront highLife (by rfl) origin _ blank t (x,y) outside]
  · let depth : Fin 4 := ⟨(y-(origin-t)).toNat,by omega⟩
    have height : origin-t+(depth.val : Int) = y := by dsimp [depth]; omega
    simpa only [height] using singleRow_first_four_agree row origin t x depth

theorem singleRow_before_four_agree (row : Int → Bool) (origin : Int) (t : Nat) (early : t < 4)
    (site : Point) : evolve life t (rowSeed origin row) site = evolve highLife t (rowSeed origin row) site := by
  by_cases below : site.2 ≤ origin
  · exact singleRow_agree_near row origin t site (by omega)
  · rw [rowSeed_evolve_reflect life,rowSeed_evolve_reflect highLife]
    exact singleRow_agree_near row (-origin) t (site.1,-site.2) (by change -site.2 < -origin-t+4; omega)

theorem singleRow_at_four_difference (row : Int → Bool) (origin : Int) (site : Point) :
    evolve life 4 (rowSeed origin row) site ≠ evolve highLife 4 (rowSeed origin row) site ↔
      site.2 = origin ∧ ∀ z, site.1-3 ≤ z → z ≤ site.1+3 → row z = true := by
  rcases site with ⟨x,y⟩
  by_cases center : y = origin
  · subst y
    simpa using fifth_fourth_clock_difference row origin x
  · have same : evolve life 4 (rowSeed origin row) (x,y) = evolve highLife 4 (rowSeed origin row) (x,y) := by
      by_cases below : y ≤ origin
      · exact singleRow_agree_near row origin 4 (x,y) (by change y < origin-(4 : Nat)+4; omega)
      · rw [rowSeed_evolve_reflect life,rowSeed_evolve_reflect highLife]
        exact singleRow_agree_near row (-origin) 4 (x,-y) (by change -y < -origin-(4 : Nat)+4; omega)
    simp [same,center]

theorem fifth_dead_before_five (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false)
    (t : Nat) (early : t < 5) : (fifthReplay (planarRule high) row t).2 z = false := by
  let rule := planarRule high
  have supported : rule = life ∨ rule = highLife := by
    cases high
    · exact .inl rfl
    · exact .inr rfl
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · rfl
  · rw [fifth_first rule supported]
  · rw [fifth_second rule supported]
    exact (moving_dead row z hole 2).1
  · exact fifth_dead_third rule supported row z hole
  · let word := sampleWord (rowErode row) (z-3) 7
    have zero (i : Fin 7) (lo : 2 ≤ i.val) (hi : i.val ≤ 4) : word.getLsbD i.val = false := by
      rw [sampleWord_bit (rowErode row) (z-3) i]
      exact moving_front_dead row 1 (z-3+i.val) z hole (by omega) (by omega)
    have absent := (fourth_clock_check word (noSingleGap_eroded row (z-3))).2.2
      (zero ⟨2,by decide⟩ (by decide) (by decide)) (zero ⟨3,by decide⟩ (by decide) (by decide))
      (zero ⟨4,by decide⟩ (by decide) (by decide))
    rw [← wordAfterOne_exact rule supported row 3 z]
    cases high
    · exact absent.1
    · exact absent.2

private def aroundHole (l₄ l₃ l₂ r₂ r₃ r₄ : Bool) : Vector FifthColumn 9 :=
  Vector.ofFn fun i => FifthColumn.eroded (match i.val with
    | 0 => l₄
    | 1 => l₃
    | 2 => l₂
    | 6 => r₂
    | 7 => r₃
    | 8 => r₄
    | _ => false)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem fifth_hole_check (high : Bool) :
    ∀ (l₄ l₃ l₂ r₂ r₃ r₄ : Bool),
      ((l₄ && l₂) = true → l₃ = true) → ((r₂ && r₄) = true → r₃ = true) →
      (runFifthCone (planarRule high) 4 (aroundHole l₄ l₃ l₂ r₂ r₃ r₄)).fifth =
        (l₂ && r₂ && Bool.xor l₄ r₄) := by
  cases high <;> decide +kernel

/-- The near test covers the first three cells on one side of a hole.
Together with the far test it covers the first five. -/
def holeSide (row : Int → Bool) (z direction : Int) (far : Bool) : Bool :=
  rowErode row (z+(if far then 4 else 2)*direction)

/-- A seed hole is live on the fifth line at generation five exactly
when both adjacent runs have length at least three and precisely one has
length at least five. The same test applies to both rules. -/
theorem fifth_hole_birth (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false) :
    (fifthReplay (planarRule high) row 5).2 z =
      (holeSide row z (-1) false && holeSide row z 1 false &&
        Bool.xor (holeSide row z (-1) true) (holeSide row z 1 true)) := by
  let rule := planarRule high
  have supported : rule = life ∨ rule = highLife := by
    cases high
    · exact .inl rfl
    · exact .inr rfl
  let f := rowErode row
  have l : f (z-1) = false := by simp [f,rowErode,show z-1+1 = z by omega,hole]
  have m : f z = false := by simp [f,rowErode,hole]
  have r : f (z+1) = false := by simp [f,rowErode,show z+1-1 = z by omega,hole]
  have left : (f (z-4) && f (z-2)) = true → f (z-3) = true := by
    intro live
    simp only [Bool.and_eq_true] at live
    obtain ⟨a,b⟩ := live
    apply erode_fill row
    · simpa only [show z-3-1 = z-4 by omega] using a
    · simpa only [show z-3+1 = z-2 by omega] using b
  have right : (f (z+2) && f (z+4)) = true → f (z+3) = true := by
    intro live
    simp only [Bool.and_eq_true] at live
    obtain ⟨a,b⟩ := live
    apply erode_fill row
    · simpa only [show z+3-1 = z+2 by omega] using a
    · simpa only [show z+3+1 = z+4 by omega] using b
  have layout : (Vector.ofFn fun i : Fin 9 => FifthColumn.eroded (f (z-4+i.val))) =
      aroundHole (f (z-4)) (f (z-3)) (f (z-2)) (f (z+2)) (f (z+3)) (f (z+4)) := by
    apply Vector.ext
    intro i fits
    simp only [aroundHole,Vector.getElem_ofFn]
    have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    rcases indices with h | h | h | h | h | h | h | h | h <;> rw [h]
    · simp
    · rw [show z-4+(1 : Nat) = z-3 by omega]
    · rw [show z-4+(2 : Nat) = z-2 by omega]
    · rw [show z-4+(3 : Nat) = z-1 by omega,l]
    · rw [show z-4+(4 : Nat) = z by omega,m]
    · rw [show z-4+(5 : Nat) = z+1 by omega,r]
    · rw [show z-4+(6 : Nat) = z+2 by omega]
    · rw [show z-4+(7 : Nat) = z+3 by omega]
    · rw [show z-4+(8 : Nat) = z+4 by omega]
  have exactAt := congrArg FifthColumn.fifth (runFifthAfterOne_exact rule supported row 4 z)
  change (runFifthCone rule 4 (Vector.ofFn fun i : Fin 9 => FifthColumn.eroded (f (z-4+i.val)))).fifth =
    (fifthReplay rule row 5).2 z at exactAt
  rw [layout] at exactAt
  rw [← exactAt, fifth_hole_check high _ _ _ _ _ _ left right]
  simp [holeSide,Int.sub_eq_add_neg,f]

/-- Eight fixed cells around the central hole leave two independent
input slots. The fifth-line read implements their exclusive OR. -/
theorem fifth_gap_xor (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false)
    (left : ∀ x, z-4 ≤ x → x < z → row x = true)
    (right : ∀ x, z < x → x ≤ z+4 → row x = true) :
    (fifthReplay (planarRule high) row 5).2 z = Bool.xor (row (z-5)) (row (z+5)) := by
  rw [fifth_hole_birth high row z hole]
  have l₄ : z+(4 : Int)*(-1) = z-4 := by omega
  have l₂ : z+(2 : Int)*(-1) = z-2 := by omega
  simp only [holeSide,if_false,if_true,Bool.false_eq_true,l₄,l₂,Int.mul_one,rowErode,
    show z-4-1 = z-5 by omega,show z-4+1 = z-3 by omega,
    show z-2-1 = z-3 by omega,show z-2+1 = z-1 by omega,
    show z+2-1 = z+1 by omega,show z+2+1 = z+3 by omega,
    show z+4-1 = z+3 by omega,show z+4+1 = z+5 by omega,
    left (z-1) (by omega) (by omega),left (z-2) (by omega) (by omega),
    left (z-3) (by omega) (by omega),left (z-4) (by omega) (by omega),
    right (z+1) (by omega) (by omega),right (z+2) (by omega) (by omega),
    right (z+3) (by omega) (by omega),right (z+4) (by omega) (by omega),
    Bool.true_and,Bool.and_true]

def crossingSeed (x : Int) : Bool :=
  liveInterval (-3) (-1) x || liveInterval 1 5 x

set_option maxHeartbeats 900000 in
/-- A single separating hole can transmit a change to the interior of
the neighboring live run. Both seeds share the run and delimiting holes. -/
theorem fifth_single_gap_crosses (high : Bool) :
    let rule := planarRule high
    crossingSeed 0 = false ∧
    (∀ x, 1 ≤ x → x ≤ 5 → crossingSeed x = true) ∧ crossingSeed 6 = false ∧
    evolve rule 5 (rowSeed 0 crossingSeed) (0,-1) = true ∧
    evolve rule 6 (rowSeed 0 crossingSeed) (1,-2) = true ∧
    evolve rule 6 (rowSeed 0 (liveInterval 1 5)) (1,-2) = false := by
  let rule := planarRule high
  have supported : rule = life ∨ rule = highLife := by
    cases high
    · exact .inl rfl
    · exact .inr rfl
  dsimp only
  refine ⟨rfl,?_,rfl,?_,?_,?_⟩
  · intro x lo hi
    simp [crossingSeed,liveInterval,lo,hi]
  · have birth := fifth_hole_birth high crossingSeed 0 rfl
    rw [fifth_exact rule supported _ 0] at birth
    exact birth
  · have actual := congrArg FifthColumn.fifth (fifthCone_exact rule crossingSeed 6 1)
    change (fifthCone rule crossingSeed 6 1).fifth = (fifthReplay rule crossingSeed 6).2 1 at actual
    rw [fifth_exact rule supported _ 0] at actual
    change _ = evolve rule 6 (rowSeed 0 crossingSeed) (1,-2) at actual
    change evolve rule 6 (rowSeed 0 crossingSeed) (1,-2) = true
    rw [← actual]
    cases high <;> decide +kernel
  · have actual := congrArg FifthColumn.fifth (fifthCone_exact rule (liveInterval 1 5) 6 1)
    change (fifthCone rule (liveInterval 1 5) 6 1).fifth = (fifthReplay rule (liveInterval 1 5) 6).2 1 at actual
    rw [fifth_exact rule supported _ 0] at actual
    change _ = evolve rule 6 (rowSeed 0 (liveInterval 1 5)) (1,-2) at actual
    change evolve rule 6 (rowSeed 0 (liveInterval 1 5)) (1,-2) = false
    rw [← actual]
    cases high <;> decide +kernel

end CVLab.PeriodicColumns

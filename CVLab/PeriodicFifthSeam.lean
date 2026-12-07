import CVLab.PeriodicFifthFacts

namespace CVLab.PeriodicColumns

private theorem ruleChoice (high : Bool) : planarRule high = life ∨ planarRule high = highLife := by
  cases high
  · exact .inl rfl
  · exact .inr rfl

private def flipX (site : Point) : Point := (-site.1,site.2)

private theorem row_flip (rule : Rule) (row : Int → Bool) (origin : Int) (t : Nat) (site : Point) :
    evolve rule t (rowSeed origin row) site =
      evolve rule t (rowSeed origin (fun z => row (-z))) (flipX site) := by
  have reflected : rowSeed origin (fun z => row (-z)) ∘ flipX = rowSeed origin row := by
    funext ⟨x,y⟩
    simp [Function.comp_def,flipX,rowSeed]
  rw [← reflected,evolve_reindex rule flipX (by intro a b; simp [flipX,add,Int.neg_add]) (by decide +kernel)]
  rfl

private def besideHole (l₃ l₂ r₂ r₃ r₄ r₅ : Bool) : Vector FifthColumn 9 :=
  Vector.ofFn fun i => FifthColumn.eroded (match i.val with
    | 0 => l₃
    | 1 => l₂
    | 5 => r₂
    | 6 => r₃
    | 7 => r₄
    | 8 => r₅
    | _ => false)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem neighbor_check (high : Bool) : ∀ (l₃ l₂ r₂ r₃ r₄ r₅ : Bool),
    ((r₂ && r₄) = true → r₃ = true) →
    let output := runFifthCone (planarRule high) 4 (besideHole l₃ l₂ r₂ r₃ r₄ r₅)
    output.fourth = false ∧ output.fifth = (r₂ && r₄) := by
  cases high <;> decide +kernel

private theorem eroded_ring (row : Int → Bool) (z : Int) (hole : row z = false) :
    rowErode row (z-1) = false ∧ rowErode row z = false ∧ rowErode row (z+1) = false := by
  simp [rowErode,hole,show z-1+1 = z by omega,show z+1-1 = z by omega]

private theorem neighbor_right (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false) :
    (fourthReplay (planarRule high) row 5).2 (z+1) = false ∧
    (fifthReplay (planarRule high) row 5).2 (z+1) =
      (holeSide row z 1 false && holeSide row z 1 true) := by
  let rule := planarRule high
  let f := rowErode row
  obtain ⟨l,m,r⟩ := eroded_ring row z hole
  have bridge : (f (z+2) && f (z+4)) = true → f (z+3) = true := by
    intro two
    simp only [Bool.and_eq_true] at two
    exact erode_fill row (z+3)
      (by simpa only [show z+3-1 = z+2 by omega] using two.1)
      (by simpa only [show z+3+1 = z+4 by omega] using two.2)
  have layout : (Vector.ofFn fun i : Fin 9 => FifthColumn.eroded (f (z+1-4+i.val))) =
      besideHole (f (z-3)) (f (z-2)) (f (z+2)) (f (z+3)) (f (z+4)) (f (z+5)) := by
    apply Vector.ext
    intro i fits
    simp only [besideHole,Vector.getElem_ofFn]
    have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    rcases casesI with h | h | h | h | h | h | h | h | h <;> rw [h]
    · rw [show z+1-4+(0 : Nat) = z-3 by omega]
    · rw [show z+1-4+(1 : Nat) = z-2 by omega]
    · rw [show z+1-4+(2 : Nat) = z-1 by omega]; exact congrArg FifthColumn.eroded l
    · rw [show z+1-4+(3 : Nat) = z by omega]; exact congrArg FifthColumn.eroded m
    · rw [show z+1-4+(4 : Nat) = z+1 by omega]; exact congrArg FifthColumn.eroded r
    · rw [show z+1-4+(5 : Nat) = z+2 by omega]
    · rw [show z+1-4+(6 : Nat) = z+3 by omega]
    · rw [show z+1-4+(7 : Nat) = z+4 by omega]
    · rw [show z+1-4+(8 : Nat) = z+5 by omega]
  have exactAt := runFifthAfterOne_exact rule (ruleChoice high) row 4 (z+1)
  change runFifthCone rule 4 (Vector.ofFn fun i : Fin 9 => FifthColumn.eroded (f (z+1-4+i.val))) =
    _ at exactAt
  rw [layout] at exactAt
  have checked := neighbor_check high (f (z-3)) (f (z-2)) (f (z+2)) (f (z+3)) (f (z+4)) (f (z+5)) bridge
  dsimp only at checked
  rw [exactAt] at checked
  simp only [FifthRows.column,fifth_prefix,holeSide,if_false,if_true,Bool.false_eq_true,Int.mul_one] at checked ⊢
  exact checked

private theorem erode_flip (row : Int → Bool) (z : Int) :
    rowErode (fun x => row (-x)) z = rowErode row (-z) := by
  have l : -(z-1) = -z+1 := by omega
  have r : -(z+1) = -z-1 := by omega
  simp only [rowErode,l,r]
  simp only [Bool.and_left_comm,Bool.and_comm,Bool.and_assoc]

private theorem neighbor_left (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false) :
    (fourthReplay (planarRule high) row 5).2 (z-1) = false ∧
    (fifthReplay (planarRule high) row 5).2 (z-1) =
      (holeSide row z (-1) false && holeSide row z (-1) true) := by
  let rule := planarRule high
  let reflected := fun x => row (-x)
  have empty : reflected (-z) = false := by simpa [reflected] using hole
  obtain ⟨fourth,fifth⟩ := neighbor_right high reflected (-z) empty
  have flip₄ : (fourthReplay rule row 5).2 (z-1) =
      (fourthReplay rule reflected 5).2 (-z+1) := by
    rw [fourth_exact rule (ruleChoice high) row 0,fourth_exact rule (ruleChoice high) reflected 0,
      row_flip rule row 0]
    change evolve rule (5 : Nat) (rowSeed 0 reflected) (-(z-1),0-(5 : Nat)+3) = _
    rw [show -(z-1) = -z+1 by omega]
  have flip₅ : (fifthReplay rule row 5).2 (z-1) =
      (fifthReplay rule reflected 5).2 (-z+1) := by
    rw [fifth_exact rule (ruleChoice high) row 0,fifth_exact rule (ruleChoice high) reflected 0,
      row_flip rule row 0]
    change evolve rule (5 : Nat) (rowSeed 0 reflected) (-(z-1),0-(5 : Nat)+4) = _
    rw [show -(z-1) = -z+1 by omega]
  have l₂ : -(-z+2) = z+2*(-1) := by omega
  have l₄ : -(-z+4) = z+4*(-1) := by omega
  refine ⟨flip₄.trans fourth,flip₅.trans ?_⟩
  simpa only [holeSide,if_false,if_true,Bool.false_eq_true,Int.mul_one,reflected,erode_flip,l₂,l₄] using fifth

/-- The fourth moving line has a three-cell empty interval around every
seed hole from generation five onward. -/
theorem fourth_near_after_five (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false)
    (t : Nat) (x : Int) (lo : z-1 ≤ x) (hi : x ≤ z+1) :
    (fourthReplay (planarRule high) row (t+5)).2 x = false := by
  let rule := planarRule high
  have supported := ruleChoice high
  by_cases atHole : x = z
  · subst x
    exact fourth_dead rule supported row z hole _
  induction t with
  | zero =>
    rcases (show x = z-1 ∨ x = z+1 by omega) with rfl | rfl
    · exact (neighbor_left high row z hole).1
    · exact (neighbor_right high row z hole).1
  | succ t ih =>
    let d := (fourthReplay rule row (t+5)).2
    let c := (innerReplay rule row (t+5)).2
    let b := (movingReplay row (t+5)).2
    change innerStep rule (fourthReplay rule row (t+5)).1.1.2 (fourthReplay rule row (t+5)).1.2 d x = false
    rw [fourth_prefix,innerReplay_pair]
    change innerStep rule b c d x = false
    have atAge : t+5 = (t+2)+3 := by omega
    have bEmpty (y : Int) (l : z-2 ≤ y) (r : y ≤ z+2) : b y = false := by
      simpa only [b,atAge] using trail_drop_two row z hole (t+2) y l r
    have center : c x = false := by
      simpa only [c,atAge] using inner_drop_one rule supported row z hole (t+2) x lo hi
    have c0 : c z = false := inner_dead rule supported row z hole _
    have d0 : d z = false := fourth_dead rule supported row z hole _
    unfold innerStep innerCount
    rw [bEmpty (x-1) (by omega) (by omega), bEmpty x (by omega) (by omega),
      bEmpty (x+1) (by omega) (by omega),center,show d x = false from ih]
    rcases (show x-1 = z ∨ x+1 = z by omega) with same | same
    · rw [same,c0,d0]
      rcases supported with form | form <;> rw [show rule = _ from form] <;>
        cases c (x+1) <;> cases d (x+1) <;> decide
    · rw [same,c0,d0]
      rcases supported with form | form <;> rw [show rule = _ from form] <;>
        cases c (x-1) <;> cases d (x-1) <;> decide

/-- The only possible nonzero fifth-line read at an original hole is
the one-time pulse at generation five. -/
theorem fifth_dead_after_five (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false)
    (t : Nat) : (fifthReplay (planarRule high) row (t+6)).2 z = false := by
  let rule := planarRule high
  have supported := ruleChoice high
  have advance (k : Nat) :
      (fifthReplay rule (fun x => row x) (k+6)).2 z =
        rowErode (fifthReplay rule row (k+5)).2 z := by
    let time := k+5
    let e := (fifthReplay rule row time).2
    let d := (fourthReplay rule row time).2
    let c := (innerReplay rule row time).2
    change innerStep rule (fifthReplay rule row time).1.1.2 (fifthReplay rule row time).1.2 e z = _
    rw [fifth_prefix,fourth_prefix]
    change innerStep rule c d e z = rowErode e z
    have atAge : k+5 = (k+2)+3 := by omega
    have emptyC (x : Int) (l : z-1 ≤ x) (r : x ≤ z+1) : c x = false := by
      simpa only [c,time,atAge] using inner_drop_one rule supported row z hole (k+2) x l r
    have emptyD (x : Int) (l : z-1 ≤ x) (r : x ≤ z+1) : d x = false :=
      fourth_near_after_five high row z hole k x l r
    simp only [innerStep,innerCount,rowErode,emptyC (z-1) (by omega) (by omega),
      emptyC z (by omega) (by omega),emptyC (z+1) (by omega) (by omega),
      emptyD (z-1) (by omega) (by omega),emptyD z (by omega) (by omega),
      emptyD (z+1) (by omega) (by omega)]
    rcases supported with form | form <;> rw [show rule = _ from form] <;>
      cases e (z-1) <;> cases e z <;> cases e (z+1) <;> decide
  rw [advance t]
  induction t with
  | zero =>
    change rowErode (fifthReplay rule row 5).2 z = false
    rw [rowErode,(neighbor_left high row z hole).2,(neighbor_right high row z hole).2,
      fifth_hole_birth high row z hole]
    generalize holeSide row z (-1) false = l₁, holeSide row z 1 false = r₁
    generalize holeSide row z (-1) true = l₂, holeSide row z 1 true = r₂
    cases l₁ <;> cases l₂ <;> cases r₁ <;> cases r₂ <;> decide
  | succ t ih =>
    have middle : (fifthReplay rule row (t+6)).2 z = false := (advance t).trans ih
    have timeEq : t+1+5 = t+6 := by omega
    change rowErode (fifthReplay rule row (t+1+5)).2 z = false
    simp [rowErode,timeEq,middle]

/-- The bit shared by the two runs at a seed hole in generation five.
The two rules use the same input function. -/
def fifthPulse (row : Int → Bool) (z : Int) : Bool :=
  holeSide row z (-1) false && holeSide row z 1 false &&
    Bool.xor (holeSide row z (-1) true) (holeSide row z 1 true)

theorem fifth_hole_trace (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false) (t : Nat) :
    (fifthReplay (planarRule high) row t).2 z = if t = 5 then fifthPulse row z else false := by
  by_cases pulse : t = 5
  · subst t
    exact fifth_hole_birth high row z hole
  · rw [if_neg pulse]
    by_cases early : t < 5
    · exact fifth_dead_before_five high row z hole t early
    · obtain ⟨delta,rfl⟩ : ∃ d : Nat, t = d+6 := ⟨t-6,by omega⟩
      exact fifth_dead_after_five high row z hole delta

def FifthColumn.pulse (value : Bool) : FifthColumn := ⟨false,false,false,false,value⟩

theorem fifth_column_hole (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false) (t : Nat) :
    FifthRows.column (fifthReplay (planarRule high) row t) z =
      FifthColumn.pulse (if t = 5 then fifthPulse row z else false) := by
  obtain ⟨front,trail⟩ := moving_dead row z hole t
  simp only [FifthRows.column,FifthColumn.pulse,fifth_prefix,fourth_prefix,innerReplay_pair,front,trail,
    fourth_dead (planarRule high) (ruleChoice high) row z hole t,
    inner_dead (planarRule high) (ruleChoice high) row z hole t,
    fifth_hole_trace high row z hole t]

/-- The bounded prefix in the interior of a live run precedes any
influence from a pulse. The proof relates all five components at once. -/
theorem fifth_before_exchange (high : Bool) (row : Int → Bool) (a b : Int)
    (live : ∀ x, a ≤ x → x ≤ b → row x = true)
    (left : row (a-1) = false) (right : row (b+1) = false)
    (t : Nat) (early : t ≤ 5) (x : Int) (lo : a ≤ x) (hi : x ≤ b) :
    FifthRows.column (fifthReplay (planarRule high) row t) x =
      FifthRows.column (fifthReplay (planarRule high) (liveInterval a b) t) x := by
  induction t generalizing x with
  | zero =>
    change FifthColumn.seed (row x) = FifthColumn.seed (liveInterval a b x)
    rw [live x lo hi]
    simp [liveInterval,lo,hi]
  | succ t ih =>
    let rule := planarRule high
    let run := liveInterval a b
    have agrees (y : Int) (l : a-1 ≤ y) (r : y ≤ b+1) :
        FifthRows.column (fifthReplay rule row t) y = FifthRows.column (fifthReplay rule run t) y := by
      by_cases inside : a ≤ y ∧ y ≤ b
      · exact ih (by omega) y inside.1 inside.2
      · have edge : y = a-1 ∨ y = b+1 := by omega
        have dead : row y = false := by rcases edge with rfl | rfl <;> assumption
        have isolated : run y = false := by simp [run,liveInterval,inside]
        have original := fifth_column_hole high row y dead t
        have separate := fifth_column_hole high run y isolated t
        rw [if_neg (by omega : t ≠ 5)] at original separate
        exact original.trans separate.symm
    change FifthRows.column (fifthTick rule (fifthReplay rule row t)) x =
      FifthRows.column (fifthTick rule (fifthReplay rule run t)) x
    rw [fifthTick_column,fifthTick_column,agrees (x-1) (by omega) (by omega),agrees x (by omega) (by omega),
      agrees (x+1) (by omega) (by omega)]

end CVLab.PeriodicColumns

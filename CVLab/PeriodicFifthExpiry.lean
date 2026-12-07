import CVLab.PeriodicFifthBand

namespace CVLab.PeriodicColumns

private def atDepth (band : FifthRows) (depth : Nat) : Int → Bool :=
  match depth with
  | 0 => band.1.1.1.1
  | 1 => band.1.1.1.2
  | 2 => band.1.1.2
  | 3 => band.1.2
  | _ => band.2

private theorem inner_erodes (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) :
    innerStep rule (fun _ => false) (fun _ => false) row = rowErode row := by
  funext x
  rcases supported with rfl | rfl <;>
    simp only [innerStep,innerCount,rowErode] <;>
    cases row (x-1) <;> cases row x <;> cases row (x+1) <;> decide

private theorem atDepth_step (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : FifthRows) (depth : Nat) (within : depth < 5)
    (empty : ∀ i < depth, atDepth band i = fun _ => false) :
    atDepth (fifthTick rule band) depth = rowErode (atDepth band depth) := by
  rcases (show depth = 0 ∨ depth = 1 ∨ depth = 2 ∨ depth = 3 ∨ depth = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl
  · rfl
  · change trailStep (atDepth band 0) (atDepth band 1) = _
    rw [empty 0 (by omega),blankFront_trailStep]
  · change innerStep rule (atDepth band 0) (atDepth band 1) (atDepth band 2) = _
    rw [empty 0 (by omega),empty 1 (by omega),inner_erodes rule supported]
  · change innerStep rule (atDepth band 1) (atDepth band 2) (atDepth band 3) = _
    rw [empty 1 (by omega),empty 2 (by omega),inner_erodes rule supported]
  · change innerStep rule (atDepth band 2) (atDepth band 3) (atDepth band 4) = _
    rw [empty 2 (by omega),empty 3 (by omega),inner_erodes rule supported]

private theorem clipped_depth_empty (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (a : Int) (width depth : Nat) (within : depth < 5) :
    ∀ t, (depth+1)*((width+1)/2) ≤ t →
      atDepth (fifthReplay rule (clipSeed row a (a+(width : Int)-1)) t) depth = fun _ => false := by
  let b := a+(width : Int)-1
  let radius := (width+1)/2
  let band := fifthReplay rule (clipSeed row a b)
  change ∀ t, (depth+1)*radius ≤ t → atDepth (band t) depth = _
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro t late
    let base := depth*radius
    have elapsed : radius ≤ t-base := by rw [Nat.add_mul,Nat.one_mul] at late; dsimp [base]; omega
    have timeEq : base+(t-base) = t := by dsimp [base]; rw [Nat.add_mul,Nat.one_mul] at late; omega
    have after (n : Nat) :
        atDepth (band (base+n)) depth = iterate rowErode n (atDepth (band base) depth) := by
      induction n with
      | zero => rfl
      | succ n step =>
        change atDepth (fifthTick rule (band (base+n))) depth =
          rowErode (iterate rowErode n (atDepth (band base) depth))
        rw [atDepth_step rule supported (band (base+n)) depth within,step]
        intro j shallower
        have order : (j+1)*radius ≤ base :=
          Nat.mul_le_mul_right _ (by omega)
        exact ih j shallower (by omega) (base+n) (by omega)
    rw [← timeEq,after]
    funext x
    apply Bool.eq_false_iff.mpr
    intro live
    rw [iterate_rowErode] at live
    have distinct : x-radius < a ∨ b < x+radius := by dsimp [b,radius]; omega
    have emptyAt (y : Int) (outside : y < a ∨ b < y) : atDepth (band base) depth y = false := by
      have column := clipped_outside rule supported row a b base y outside
      rcases (show depth = 0 ∨ depth = 1 ∨ depth = 2 ∨ depth = 3 ∨ depth = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl
      · exact congrArg FifthColumn.front column
      · exact congrArg FifthColumn.second column
      · exact congrArg FifthColumn.third column
      · exact congrArg FifthColumn.fourth column
      · exact congrArg FifthColumn.fifth column
    rcases distinct with left | right
    · have hit := live (x-radius) (by omega) (by omega)
      rw [emptyAt _ (.inl left)] at hit
      contradiction
    · have hit := live (x+radius) (by omega) (by omega)
      rw [emptyAt _ (.inr right)] at hit
      contradiction

theorem liveInterval_inner_empty (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a : Int) (width t : Nat) (late : 4*((width+1)/2) ≤ t) :
    let seed := liveInterval a (a+(width : Int)-1)
    (innerReplay rule seed t).2 = (fun _ => false) ∧
      (fourthReplay rule seed t).2 = (fun _ => false) := by
  have equal : clipSeed (fun _ => true) a (a+(width : Int)-1) = liveInterval a (a+(width : Int)-1) := by
    funext x
    by_cases within : a ≤ x ∧ x ≤ a+(width : Int)-1
    · simp [clipSeed,liveInterval,within]
    · simp [clipSeed,liveInterval,within]
  have enough : (2+1)*((width+1)/2) ≤ t := by omega
  have third := clipped_depth_empty rule supported (fun _ => true) a width 2 (by omega) t enough
  have fourth := clipped_depth_empty rule supported (fun _ => true) a width 3 (by omega) t late
  rw [equal] at third fourth
  dsimp only [atDepth] at third fourth
  rw [fifth_prefix,fourth_prefix] at third
  rw [fifth_prefix] at fourth
  exact ⟨third,fourth⟩

/-- A finite piece expires within five successive erosions of its
width. A late single-cell query needs neither replay nor a blank vector. -/
def readFifthPiece (rule : Rule) (cells : Vector Bool width) (t : Nat) (i : Fin width) : Bool :=
  if 5*((width+1)/2) ≤ t then false else ((runFifthPiece rule cells t)[i.val]).fifth

theorem readFifthPiece_planar (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (a origin : Int) (width t : Nat) (i : Fin width)
    (left₂ : row (a-2) = false) (left₁ : row (a-1) = false)
    (right₁ : row (a+width) = false) (right₂ : row (a+width+1) = false) :
    readFifthPiece rule (Vector.ofFn fun j : Fin width => row (a+j.val)) t i =
      evolve rule t (rowSeed origin row) (a+i.val,origin-t+4) := by
  rw [← runFifthPiece_planar rule supported row a origin width t i left₂ left₁ right₁ right₂]
  unfold readFifthPiece
  split
  · next late =>
    rw [runFifthPiece_exact rule supported row a width t i]
    exact (congrFun (clipped_depth_empty rule supported row a width 4 (by omega) t late) (a+i.val)).symm
  · rfl

end CVLab.PeriodicColumns

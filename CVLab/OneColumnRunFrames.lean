import CVLab.OneColumnIntervalEvolution

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns

structure Piece where
  lo : Int
  hi : Int
  nonempty : lo ≤ hi

def Piece.Before (left right : Piece) : Prop := left.hi+1 < right.lo

def Piece.seed (piece : Piece) : Line := interval piece.lo piece.hi

def Piece.output (piece : Piece) (time : Nat) (row : Int) (offset : Fin 2) : Bool :=
  let predicted := predict time piece.lo piece.hi
  paired predicted.1 predicted.2 row offset

def listSeed (pieces : List Piece) : Line := fun row => pieces.any (fun piece => piece.seed row)

def listOutput (pieces : List Piece) (time : Nat) (row : Int) (offset : Fin 2) : Bool :=
  pieces.any (fun piece => piece.output time row offset)

private theorem piece_seed_read (piece : Piece) (y : Int) :
    piece.seed y = true ↔ piece.lo ≤ y ∧ y ≤ piece.hi :=
  by simp only [Piece.seed,interval,decide_eq_true_eq]

theorem listSeed_read (pieces : List Piece) (y : Int) :
    listSeed pieces y = true ↔ ∃ piece ∈ pieces, piece.lo ≤ y ∧ y ≤ piece.hi := by
  simp only [listSeed,List.any_eq_true,piece_seed_read]

private theorem pair_separated {pieces : List Piece} (spaced : pieces.Pairwise Piece.Before)
    {a b : Piece} (presentA : a ∈ pieces) (presentB : b ∈ pieces) (different : a ≠ b) :
    a.Before b ∨ b.Before a := by
  induction pieces with
  | nil => simp at presentA
  | cons head tail prior =>
    obtain ⟨cross,spaceTail⟩ := List.pairwise_cons.mp spaced
    rcases List.mem_cons.mp presentA with rfl|restA
    · rcases List.mem_cons.mp presentB with rfl|restB
      · exact (different rfl).elim
      · exact Or.inl (cross _ restB)
    · rcases List.mem_cons.mp presentB with rfl|restB
      · exact Or.inr (cross _ restA)
      · exact prior spaceTail restA restB

private theorem missing_piece_dark (piece : Piece) (time : Nat) (y : Int) (offset : Fin 2)
    (outside : ¬ (piece.lo ≤ y ∧ y ≤ piece.hi)) :
    piece.output time y offset = false := by
  unfold Piece.output
  rw [predict_exact]
  have dark := dead_row piece.seed y (decide_eq_false outside) time
  cases offset using Fin.cases
  · exact dark.1
  · exact dark.2

private theorem neighbor_dark (pieces : List Piece) (spaced : pieces.Pairwise Piece.Before)
    (a : Piece) (present : a ∈ pieces) (y : Int) (boundary : y = a.lo-1 ∨ y = a.hi+1) :
    listSeed pieces y = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  obtain ⟨b,listed,lo,hi⟩ := (listSeed_read pieces y).mp live
  by_cases same : a = b
  · subst b
    rcases boundary with below|above <;> omega
  · have separate := pair_separated spaced present listed same
    unfold Piece.Before at separate
    have inside := a.nonempty
    rcases boundary with below|above <;> rcases separate with after|before <;> omega

/-- Every row can read its own terminal fragment, with an all-dark value in
    the gaps. A piece can be reused inside any larger list with legal gaps. -/
theorem listOutput_exact (pieces : List Piece) (spaced : pieces.Pairwise Piece.Before)
    (time : Nat) (y : Int) (offset : Fin 2) :
    listOutput pieces time y offset =
      paired (run time empty (listSeed pieces)).1 (run time empty (listSeed pieces)).2 y offset := by
  by_cases lit : listSeed pieces y = true
  · obtain ⟨piece,present,whereLow,whereHigh⟩ := (listSeed_read pieces y).mp lit
    have only (other : Piece) (listed : other ∈ pieces) (different : piece ≠ other) :
        other.output time y offset = false := by
      have separate := pair_separated spaced present listed different
      unfold Piece.Before at separate
      apply missing_piece_dark
      rcases separate with before|after <;> omega
    have readList : listOutput pieces time y offset = piece.output time y offset := by
      apply Bool.eq_iff_iff.mpr
      simp only [listOutput,List.any_eq_true]
      constructor
      · rintro ⟨other,listed,on⟩
        by_cases same : piece = other
        · simpa only [same] using on
        · rw [only _ listed same] at on
          cases on
      · exact fun on => ⟨piece,present,on⟩
    have localRead := isolateRun_exact (listSeed pieces) piece.lo piece.hi
      (fun row lo hi => (listSeed_read pieces row).mpr ⟨piece,present,lo,hi⟩)
      (neighbor_dark pieces spaced piece present _ (.inl rfl))
      (neighbor_dark pieces spaced piece present _ (.inr rfl))
      time y whereLow whereHigh
    rw [readList]
    unfold Piece.output
    rw [predict_exact]
    cases offset using Fin.cases
    · exact localRead.1.symm
    · exact localRead.2.symm
  · have zeroList : listOutput pieces time y offset = false := by
      apply Bool.eq_false_iff.mpr
      rintro yes
      obtain ⟨piece,present,here⟩ := List.any_eq_true.mp yes
      have gone := missing_piece_dark piece time y offset
        (fun inside => lit ((listSeed_read pieces y).mpr ⟨piece,present,inside.1,inside.2⟩))
      rw [gone] at here
      cases here
    rw [zeroList]
    have dark := dead_row (listSeed pieces) y (Bool.eq_false_iff.mpr lit) time
    cases offset using Fin.cases
    · exact dark.1.symm
    · exact dark.2.symm

/-- A slot is typed by the interval that contains its live runs. -/
structure Frame (lower upper : Int) where
  pieces : List Piece
  valid : lower ≤ upper
  contained : ∀ piece ∈ pieces, lower ≤ piece.lo ∧ piece.hi ≤ upper
  separated : pieces.Pairwise Piece.Before

def Frame.terminal (piece : Piece) : Frame piece.lo piece.hi :=
  ⟨[piece],piece.nonempty,by simp,by simp⟩

def Frame.join (left : Frame a b) (right : Frame c d) (gap : b+1 < c) : Frame a d where
  pieces := left.pieces ++ right.pieces
  valid := by have := left.valid; have := right.valid; omega
  contained := by
    intro piece member
    have leftRange := left.valid
    have rightRange := right.valid
    rcases List.mem_append.mp member with inLeft|inRight
    · obtain ⟨lo,hi⟩ := left.contained piece inLeft
      exact ⟨lo,by omega⟩
    · obtain ⟨lo,hi⟩ := right.contained piece inRight
      exact ⟨by omega,hi⟩
  separated := by
    apply List.pairwise_append.mpr
    refine ⟨left.separated,right.separated,?_⟩
    intro x lx y ry
    have hi := (left.contained x lx).2
    have lo := (right.contained y ry).1
    unfold Piece.Before
    omega

theorem Frame.join_assoc (first : Frame a b) (second : Frame c d) (third : Frame e f)
    (gap₁ : b+1 < c) (gap₂ : d+1 < e) :
    (first.join second gap₁).join third gap₂ = first.join (second.join third gap₂) gap₁ := by
  have ext {left right : Frame a f} (pieces : left.pieces = right.pieces) : left = right := by
    cases left
    cases right
    cases pieces
    rfl
  apply ext
  exact List.append_assoc ..

theorem Frame.physical (frame : Frame a b) (high : Bool) (grid : Config) (column : Int)
    (blankRight : ∀ p, column+1 < p.1 → grid p = false)
    (blankWest : ∀ y, grid (column,y) = false)
    (seeded : ∀ y, grid (column+1,y) = listSeed frame.pieces y)
    (time : Nat) (y : Int) (offset : Fin 2) :
    CVLab.evolve (probeRule high) time grid (column+(time : Int)+(offset.val : Int),y) =
      listOutput frame.pieces time y offset := by
  rw [physical_exact high grid column blankRight,funext blankWest,funext seeded]
  exact (listOutput_exact frame.pieces frame.separated time y offset).symm

theorem Frame.read_join (left : Frame a b) (right : Frame c d) (gap : b+1 < c)
    (time : Nat) (y : Int) (offset : Fin 2) :
    listOutput (left.join right gap).pieces time y offset =
      (listOutput left.pieces time y offset || listOutput right.pieces time y offset) :=
  List.any_append


/-- With no dead row the union can already create a live read at time one. -/
theorem touching_split_fails (lo : Int) :
    (run 1 empty (interval lo (lo+2))).1 (lo+1) = true ∧
      (run 1 empty (interval lo lo)).1 (lo+1) = false ∧
      (run 1 empty (interval (lo+1) (lo+2))).1 (lo+1) = false := by
  rw [first_interval,first_interval,first_interval]
  change interval (lo+1) (lo+2-1) (lo+1) = true ∧
    interval (lo+1) (lo-1) (lo+1) = false ∧
    interval (lo+1+1) (lo+2-1) (lo+1) = false
  exact ⟨decide_eq_true (by omega),decide_eq_false (by omega),decide_eq_false (by omega)⟩

end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns

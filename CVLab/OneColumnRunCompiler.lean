import CVLab.OneColumnRunFrames

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns

private structure Parsed (origin : Int) (length : Nat) where
  pieces : List Piece
  within : ∀ piece ∈ pieces, origin ≤ piece.lo ∧ piece.hi < origin+(length : Int)
  separated : pieces.Pairwise Piece.Before

private def singleton (origin : Int) : Piece := ⟨origin,origin,Int.le_refl _⟩

private def prefixOne (later : Parsed (origin+1) length) : Parsed origin (length+1) :=
  match shape : later.pieces with
  | [] => ⟨[singleton origin],by
      intro piece belongs
      have same : piece = singleton origin := by simpa using belongs
      subst piece
      simp only [singleton]
      omega,by simp⟩
  | first::rest =>
    if adjacent : first.lo = origin+1 then
      let extended : Piece := ⟨origin,first.hi,by have := first.nonempty; omega⟩
      ⟨extended::rest,by
        intro piece present
        rcases List.mem_cons.mp present with rfl|inside
        · have limit := (later.within first (by rw [shape]; exact List.mem_cons_self)).2
          dsimp [extended]
          omega
        · have limit := later.within piece (by rw [shape]; exact List.mem_cons_of_mem _ inside)
          omega,
        by
          have sorted := later.separated
          rw [shape] at sorted
          obtain ⟨cross,tail⟩ := List.pairwise_cons.mp sorted
          exact List.pairwise_cons.mpr ⟨fun piece listed => cross piece listed,tail⟩⟩
    else
      ⟨singleton origin :: first :: rest,by
        intro piece present
        rcases List.mem_cons.mp present with rfl|inside
        · simp only [singleton]; omega
        · have limit := later.within piece (shape.symm ▸ inside)
          omega,
        by
          have sorted := later.separated
          rw [shape] at sorted
          refine List.pairwise_cons.mpr ⟨?_,sorted⟩
          intro piece listed
          change origin+1 < piece.lo
          have earliest := (later.within first (by rw [shape]; exact List.mem_cons_self)).1
          rcases List.mem_cons.mp listed with rfl|inside
          · omega
          · have before := (List.pairwise_cons.mp sorted).1 piece inside
            have nonempty := first.nonempty
            unfold Piece.Before at before
            omega⟩

private theorem prefixOne_seed (later : Parsed (origin+1) length) (y : Int) :
    listSeed (prefixOne later).pieces y = (decide (y = origin) || listSeed later.pieces y) := by
  unfold prefixOne
  split
  · rename_i absent
    rw [absent]
    simp only [listSeed,List.any_nil,List.any_cons,Bool.or_false,Piece.seed,singleton,interval]
    have same : (origin ≤ y ∧ y ≤ origin) ↔ y = origin := by omega
    simp only [same]
  · rename_i first rest form
    rw [congrArg (fun pieces => listSeed pieces y) form]
    split
    · rename_i adjacent
      simp only [listSeed,List.any_cons,Piece.seed,interval]
      have same : (origin ≤ y ∧ y ≤ first.hi) ↔ y = origin ∨ (first.lo ≤ y ∧ y ≤ first.hi) := by
        have := first.nonempty
        omega
      rw [← Bool.or_assoc]
      apply congrArg (fun bit => bit || rest.any (fun piece => decide (piece.lo ≤ y ∧ y ≤ piece.hi)))
      apply Bool.eq_iff_iff.mpr
      simpa only [Bool.or_eq_true,decide_eq_true_eq] using same
    · simp only [listSeed,List.any_cons,Piece.seed,singleton,interval]
      have same : (origin ≤ y ∧ y ≤ origin) ↔ y = origin := by omega
      simp only [same]

def tape : Int → List Bool → Line
  | _, [] => empty
  | origin, bit::rest => fun y => if y = origin then bit else tape (origin+1) rest y

private def parse : (origin : Int) → (word : List Bool) → Parsed origin word.length
  | _, [] => ⟨[],by simp,by simp⟩
  | origin, bit::rest =>
    let later := parse (origin+1) rest
    if bit then prefixOne later
    else ⟨later.pieces,by
      intro piece seen
      have fits := later.within piece seen
      simp only [List.length_cons,Int.natCast_add,Int.natCast_one]
      omega,later.separated⟩

private theorem parse_seed (origin : Int) (word : List Bool) :
    listSeed (parse origin word).pieces = tape origin word := by
  induction word generalizing origin with
  | nil => rfl
  | cons bit rest prior =>
    funext y
    have vacant : tape (origin+1) rest origin = false := by
      rw [← prior (origin+1)]
      apply Bool.eq_false_iff.mpr
      intro lit
      obtain ⟨piece,present,pieceLow,_⟩ := (listSeed_read _ _).mp lit
      have fits := ((parse (origin+1) rest).within piece present).1
      omega
    cases bit
    · change listSeed (parse (origin+1) rest).pieces y = (if y = origin then false else tape (origin+1) rest y)
      rw [prior]
      split
      · rename_i same
        rwa [same]
      · rfl
    · change listSeed (prefixOne (parse (origin+1) rest)).pieces y =
        (if y = origin then true else tape (origin+1) rest y)
      rw [prefixOne_seed,prior]
      split
      · rename_i same
        simp only [same,decide_true,Bool.true_or]
      · rename_i outside
        simp only [decide_eq_false outside,Bool.false_or]

/-- Compile a finite column into sorted maximal live runs in one pass. -/
def compile (origin : Int) (word : List Bool) : Frame origin (origin+((word.length-1 : Nat) : Int)) :=
  let parsed := parse origin word
  ⟨parsed.pieces,by omega,fun piece present => by
    have fits := parsed.within piece present
    omega,parsed.separated⟩

theorem compile_seed (origin : Int) (word : List Bool) :
    listSeed (compile origin word).pieces = tape origin word :=
  parse_seed origin word

private theorem tape_window (east : Line) (origin : Int) (height : Nat) (y : Int) :
    tape origin (List.ofFn fun i : Fin height => east (origin+(i.val : Int))) y =
      if origin ≤ y ∧ y < origin+(height : Int) then east y else false := by
  induction height generalizing origin with
  | zero =>
    change false = (if origin ≤ y ∧ y < origin+0 then east y else false)
    rw [if_neg (by omega)]
  | succ height prior =>
    rw [List.ofFn_succ,tape]
    have next : (fun i : Fin height => east (origin+(i.succ.val : Int))) =
        (fun i : Fin height => east (origin+1+(i.val : Int))) := by
      funext i
      congr 1
      simp only [Fin.val_succ,Int.natCast_add,Int.natCast_one]
      omega
    simp only [next,prior,Fin.val_zero,Int.natCast_zero,Int.add_zero]
    by_cases here : y = origin
    · subst y
      rw [if_pos rfl,if_pos (by omega)]
    · rw [if_neg here]
      have same : (origin+1 ≤ y ∧ y < origin+1+(height : Int)) ↔
          (origin ≤ y ∧ y < origin+((height+1 : Nat) : Int)) := by omega
      simp only [same]

/-- Every eastern column confined to a finite row window has a terminal
    decomposition, including the empty column. -/
theorem compile_complete (east : Line) (origin : Int) (height : Nat)
    (confined : ∀ y, y < origin ∨ origin+(height : Int) ≤ y → east y = false) :
    listSeed (compile origin (List.ofFn fun i : Fin height => east (origin+(i.val : Int)))).pieces = east := by
  rw [compile_seed]
  funext y
  rw [tape_window]
  split
  · rfl
  · rename_i out
    exact (confined y (by omega)).symm


/-- Compile and predict every requested row of the physical ray for an arbitrary
    finite eastern input with an initially blank west. -/
theorem physical_compile (high : Bool) (grid : Config) (column origin : Int) (height : Nat)
    (blankRight : ∀ p, column+1 < p.1 → grid p = false)
    (blankWest : ∀ y, grid (column,y) = false)
    (confined : ∀ y, y < origin ∨ origin+(height : Int) ≤ y → grid (column+1,y) = false)
    (time : Nat) (y : Int) (offset : Fin 2) :
    let input := List.ofFn fun i : Fin height => grid (column+1,origin+(i.val : Int))
    CVLab.evolve (probeRule high) time grid (column+(time : Int)+(offset.val : Int),y) =
      listOutput (compile origin input).pieces time y offset :=
  (compile origin _).physical high grid column blankRight blankWest
    (fun y => (congrFun (compile_complete _ origin height confined) y).symm) time y offset

end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns

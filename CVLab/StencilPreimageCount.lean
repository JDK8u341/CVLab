import CVLab.PackedStencilCone

namespace CVLab.StencilCompletion

abbrev Row5 := Fin 32
abbrev Row3 := Fin 8

private def triple (row : Row5) (x : Fin 3) : Nat :=
  bit (row.val.testBit x.val) + bit (row.val.testBit (x.val+1)) + bit (row.val.testBit (x.val+2))

private def rowCell (high : Bool) (a b c : Row5) (x : Fin 3) : Bool :=
  let middle := b.val.testBit (x.val+1)
  rule high middle (triple a x + triple b x + triple c x - bit middle)

private def makeRow (left middle right : Bool) : Row3 :=
  let word := bit left + 2*bit middle + 4*bit right
  ⟨word,by
    dsimp only [word]
    cases left <;> cases middle <;> cases right <;> decide⟩

private def middleRow (high : Bool) (a b c : Row5) : Row3 :=
  makeRow (rowCell high a b c 0) (rowCell high a b c 1) (rowCell high a b c 2)

def sumRows (f : Row5 → Nat) : Nat := ((List.finRange 32).map f).sum

private theorem sumRows_const_mul (n : Nat) (f : Row5 → Nat) :
    sumRows (fun a => n*f a) = n*sumRows f := by
  unfold sumRows
  generalize List.finRange 32 = rows
  induction rows with
  | nil => simp
  | cons head tail ih => simp [ih,Nat.mul_add]

private theorem sumOver_add (rows : List Row5) (f g : Row5 → Nat) :
    (rows.map (fun a => f a+g a)).sum = (rows.map f).sum + (rows.map g).sum := by
  induction rows with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem sumRows_comm (f : Row5 → Row5 → Nat) :
    sumRows (fun a => sumRows (f a)) = sumRows (fun b => sumRows (fun a => f a b)) := by
  unfold sumRows at *
  generalize List.finRange 32 = rows
  have evenly (x y : List Row5) :
      ((x.map fun a => (y.map (f a)).sum)).sum =
        ((y.map fun b => (x.map (fun a => f a b)).sum)).sum := by
    induction x with
    | nil => simp [List.map_const',List.sum_replicate_nat]
    | cons head tail ih =>
      simp only [List.map_cons,List.sum_cons,ih,sumOver_add]
  exact evenly rows rows

private def rowFilter (high : Bool) (wanted : Row3) (a b c : Row5) : Nat :=
  bit (middleRow high a b c == wanted)

def scanCount (high : Bool) (wanted : Row3) (old : Row5 → Row5 → Nat) (b c : Row5) : Nat :=
  sumRows fun a => old a b * rowFilter high wanted a b c

private theorem scan_outer (high : Bool) (wanted : Row3) (old : Row5 → Row5 → Nat)
    (suffix : Row5 → Row5 → Nat) :
    sumRows (fun b => sumRows (fun c => scanCount high wanted old b c * suffix b c)) =
      sumRows (fun a => sumRows (fun b => old a b *
        sumRows (fun c => rowFilter high wanted a b c * suffix b c))) := by
  have one (b c : Row5) :
      scanCount high wanted old b c * suffix b c =
        sumRows (fun a => old a b * (rowFilter high wanted a b c * suffix b c)) := by
    unfold scanCount
    rw [Nat.mul_comm _ (suffix b c),← sumRows_const_mul]
    apply congrArg sumRows
    funext a
    simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  simp only [one]
  have two (b : Row5) :
      sumRows (fun c => sumRows (fun a => old a b * (rowFilter high wanted a b c * suffix b c))) =
        sumRows (fun a => old a b * sumRows (fun c => rowFilter high wanted a b c * suffix b c)) := by
    rw [sumRows_comm]
    apply congrArg sumRows
    funext a
    exact sumRows_const_mul ..
  simp only [two]
  exact sumRows_comm _

def rowConstraints (high : Bool) (a b c d e : Row5) : Bool :=
  (middleRow high a b c == 2) && (middleRow high b c d == 2) && (middleRow high c d e == 0)

/-- Acceptance count expressed through three matrices with 1024 entries
    each. A matrix entry stores only the last two five-bit rows. -/
def countLayout (high : Bool) : Nat :=
  let start (_ _ : Row5) := 1
  let bottom := scanCount high 2 start
  let middle := scanCount high 2 bottom
  let top := scanCount high 0 middle
  sumRows fun d => sumRows fun e => top d e

theorem countLayout_expanded (high : Bool) :
    countLayout high = sumRows (fun a => sumRows (fun b => sumRows (fun c => sumRows (fun d =>
      sumRows (fun e => bit (rowConstraints high a b c d e)))))) := by
  unfold countLayout
  dsimp only
  conv => lhs; arg 1; intro d; arg 1; intro e; rw [← Nat.mul_one (scanCount high 0 _ d e)]
  rw [scan_outer,scan_outer,scan_outer]
  apply congrArg sumRows
  funext a
  apply congrArg sumRows
  funext b
  simp only [Nat.one_mul]
  apply congrArg sumRows
  funext c
  rw [← sumRows_const_mul]
  apply congrArg sumRows
  funext d
  rw [← sumRows_const_mul,← sumRows_const_mul]
  apply congrArg sumRows
  funext e
  unfold rowFilter rowConstraints
  cases middleRow high a b c == 2 <;> cases middleRow high b c d == 2 <;> cases middleRow high c d e == 0 <;> decide

abbrev CountTable := Vector (Vector Nat 32) 32

def fromTable (table : CountTable) (a b : Row5) : Nat := (table.get a).get b

def checkTableRow (high : Bool) (want : Row3) (previous next : Row5 → Row5 → Nat) (row : Row5) : Bool :=
  (List.finRange 32).all fun column => scanCount high want previous row column == next row column

theorem checkTableRow_sound (high : Bool) (want : Row3) (previous next : Row5 → Row5 → Nat) (row : Row5)
    (ok : checkTableRow high want previous next row = true) (column : Row5) :
    scanCount high want previous row column = next row column :=
  beq_iff_eq.mp (List.all_eq_true.mp ok column (mem_finRange _))

def checkTableRows (high : Bool) (want : Row3) (previous next : Row5 → Row5 → Nat)
    (start count : Nat) : Bool :=
  (List.range' start count).all fun entry =>
    if valid : entry < 32 then checkTableRow high want previous next ⟨entry,valid⟩ else false

theorem checkTableRows_sound {high : Bool} {want : Row3} {previous next : Row5 → Row5 → Nat}
    {start count : Nat} (pass : checkTableRows high want previous next start count = true) (row : Row5)
    (lower : start ≤ row.val) (upper : row.val < start+count) :
    checkTableRow high want previous next row = true := by
  have covered := List.all_eq_true.mp pass row.val (List.mem_range'_1.mpr ⟨lower,upper⟩)
  simpa only [dif_pos row.isLt] using covered

theorem countLayout_transfer (high : Bool) (first second final : Row5 → Row5 → Nat)
    (bottom : ∀ row, checkTableRow high 2 (fun _ _ => 1) first row = true)
    (middle : ∀ row, checkTableRow high 2 first second row = true)
    (top : ∀ row, checkTableRow high 0 second final row = true) :
    countLayout high = sumRows (fun row => sumRows (final row)) := by
  have transfer (want : Row3) (previous next : Row5 → Row5 → Nat)
      (ok : ∀ row, checkTableRow high want previous next row = true) :
      scanCount high want previous = next := by
    funext row column
    exact checkTableRow_sound high want previous next row (ok row) column
  simp only [countLayout]
  rw [transfer 2 _ _ bottom,transfer 2 _ _ middle,transfer 0 _ _ top]

private theorem rowCell_exact (high : Bool) (s : Config) (y : Int) (a b c : Row5) (x : Fin 3)
    (bottom : ∀ k : Fin 5, s ((k.val : Int)-2,y-1) = a.val.testBit k.val)
    (middle : ∀ k : Fin 5, s ((k.val : Int)-2,y) = b.val.testBit k.val)
    (top : ∀ k : Fin 5, s ((k.val : Int)-2,y+1) = c.val.testBit k.val) :
    step (rule high) s ((x.val : Int)-1,y) = rowCell high a b c x := by
  have limit := x.isLt
  let first : Fin 5 := ⟨x.val,by omega⟩
  let second : Fin 5 := ⟨x.val+1,by omega⟩
  let third : Fin 5 := ⟨x.val+2,by omega⟩
  let coord : Int := (x.val : Int)-1
  have x0 : coord + -1 = (first.val : Int)-2 := by simp [coord,first]; omega
  have x1 : coord = (second.val : Int)-2 := by simp [coord,second]; omega
  have x2 : coord + 1 = (third.val : Int)-2 := by simp [coord,third]
  have b0 : s (coord-1,y-1) = a.val.testBit x.val := by
    simpa only [← x0,Int.add_neg_eq_sub] using bottom first
  have b1 : s (coord,y-1) = a.val.testBit (x.val+1) := by
    simpa only [← x1] using bottom second
  have b2 : s (coord+1,y-1) = a.val.testBit (x.val+2) := by
    simpa only [← x2] using bottom third
  have m0 : s (coord-1,y) = b.val.testBit x.val := by
    simpa only [← x0,Int.add_neg_eq_sub] using middle first
  have m1 : s (coord,y) = b.val.testBit (x.val+1) := by
    simpa only [← x1] using middle second
  have m2 : s (coord+1,y) = b.val.testBit (x.val+2) := by
    simpa only [← x2] using middle third
  have t0 : s (coord-1,y+1) = c.val.testBit x.val := by
    simpa only [← x0,Int.add_neg_eq_sub] using top first
  have t1 : s (coord,y+1) = c.val.testBit (x.val+1) := by
    simpa only [← x1] using top second
  have t2 : s (coord+1,y+1) = c.val.testBit (x.val+2) := by
    simpa only [← x2] using top third
  change step (rule high) s (coord,y) = _
  unfold step neighborCount
  simp only [← List.countP_eq_length_filter,moore,List.countP_cons,List.countP_nil,add,Prod.fst,Prod.snd,
    Int.add_zero,Int.add_neg_eq_sub,b0,b1,b2,m0,m1,m2,t0,t1,t2]
  unfold rowCell triple bit
  change rule high (b.val.testBit (x.val+1)) _ = _
  congr 1
  omega

private def outputIndex (row column : Fin 3) : Fin 9 :=
  (#v[(#v[0,1,2] : Vector (Fin 9) 3),#v[3,8,4],#v[5,6,7]] :
    Vector (Vector (Fin 9) 3) 3)[row][column]

private theorem outputOffset (row column : Fin 3) :
    add (0,0) offsets[outputIndex row column] = ((column.val : Int)-1,(row.val : Int)-1) :=
  (by decide : ∀ (row column : Fin 3),
    add (0,0) offsets[outputIndex row column] = ((column.val : Int)-1,(row.val : Int)-1)) row column

private def outputRow (raw : Mask) (r : Fin 3) : Row3 :=
  makeRow (raw.val.testBit (outputIndex r 0).val) (raw.val.testBit (outputIndex r 1).val)
    (raw.val.testBit (outputIndex r 2).val)

set_option maxRecDepth 16000 in
private theorem code258_rows (high : Bool) (raw : Mask) :
    (representative high raw == 258) = (outputRow raw 0 == 2 && outputRow raw 1 == 2 && outputRow raw 2 == 0) :=
  (by decide +kernel : ∀ (high : Bool) (raw : Mask),
    (representative high raw == 258) = (outputRow raw 0 == 2 && outputRow raw 1 == 2 && outputRow raw 2 == 0)) high raw

private theorem readOutputRow (high : Bool) (s : Config) (r : Fin 3) (a b c : Row5)
    (bottom : ∀ k : Fin 5, s ((k.val : Int)-2,(r.val : Int)-1-1) = a.val.testBit k.val)
    (middle : ∀ k : Fin 5, s ((k.val : Int)-2,(r.val : Int)-1) = b.val.testBit k.val)
    (top : ∀ k : Fin 5, s ((k.val : Int)-2,(r.val : Int)-1+1) = c.val.testBit k.val) :
    outputRow (readMask (0,0) (step (rule high) s)) r = middleRow high a b c := by
  have one (k : Fin 3) :
      (readMask (0,0) (step (rule high) s)).val.testBit (outputIndex r k).val = rowCell high a b c k := by
    rw [readMask_bit,outputOffset]
    exact rowCell_exact high s _ a b c k bottom middle top
  simp only [outputRow,middleRow,one]

private def rowWord (row : Row5) : BitVec 5 := BitVec.ofFin row

def packRows (a b c d e : Row5) : BitVec 25 :=
  rowWord e ++ rowWord d ++ rowWord c ++ rowWord b ++ rowWord a

private def atRow (a b c d e : Row5) (index : Fin 5) : Row5 := (#v[a,b,c,d,e] : Vector Row5 5)[index]

private theorem packRows_read (a b c d e : Row5) (x y : Fin 5) :
    squareSeed (packRows a b c d e) ((x.val : Int)-2,(y.val : Int)-2) =
      (atRow a b c d e y).val.testBit x.val := by
  have xSmall := x.isLt
  have ySmall := y.isLt
  have inRange : within 2 (0,0) ((x.val : Int)-2,(y.val : Int)-2) := by omega
  have calcX : (↑x.val - 2 + 2 : Int).toNat = x.val := by omega
  have calcY : (↑y.val - 2 + 2 : Int).toNat = y.val := by omega
  simp only [squareSeed,if_pos inRange,Prod.fst,Prod.snd,calcX,calcY,packRows,BitVec.getLsbD_append]
  have rows : ∀ y : Fin 5, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by decide
  rcases rows y with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [atRow,Fin.val_ofNat',show (0 : Nat)%5 = 0 by decide,
      show (1 : Nat)%5 = 1 by decide,show (2 : Nat)%5 = 2 by decide,show (3 : Nat)%5 = 3 by decide,
      show (4 : Nat)%5 = 4 by decide,Nat.zero_mul,Nat.zero_add]
    repeat' (first | split <;> try omega | rfl)
    try (congr 1 <;> omega)

theorem acceptsSquare_rows (high : Bool) (a b c d e : Row5) :
    acceptsSquare high 258 (packRows a b c d e) = rowConstraints high a b c d e := by
  let state := squareSeed (packRows a b c d e)
  have line (x y : Fin 5) : state ((x.val : Int)-2,(y.val : Int)-2) =
      (atRow a b c d e y).val.testBit x.val := packRows_read a b c d e x y
  have btm := readOutputRow high state 0 a b c
    (fun x => line x 0) (fun x => line x 1) (fun x => line x 2)
  have mid := readOutputRow high state 1 b c d
    (fun x => line x 1) (fun x => line x 2) (fun x => line x 3)
  have top := readOutputRow high state 2 c d e
    (fun x => line x 2) (fun x => line x 3) (fun x => line x 4)
  change (representative high (readMask (0,0) (step (rule high) state)) == 258) = _
  rw [code258_rows,btm,mid,top]
  rfl

private def withLowRow {n : Nat} (words : List (BitVec n)) : List (BitVec (n+5)) :=
  (List.finRange 32).flatMap fun low => words.map (fun high => high ++ rowWord low)

private theorem concat_split {n : Nat} (word : BitVec (n+5)) :
    word.extractLsb' 5 n ++ word.extractLsb' 0 5 = word := by
  apply BitVec.eq_of_getLsbD_eq
  intro i fit
  rw [BitVec.getLsbD_append]
  split
  · next small => simp [BitVec.getLsbD_extractLsb',small]
  · next large =>
    rw [BitVec.getLsbD_extractLsb']
    have below : i-5 < n := by omega
    have exactAt : 5+(i-5) = i := by omega
    simp only [below,decide_true,Bool.true_and,exactAt]

private theorem concat_injective {n : Nat} {a b : BitVec n} {c d : BitVec 5}
    (equal : a ++ c = b ++ d) : a = b ∧ c = d := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i inside
    have same := congrArg (fun x : BitVec (n+5) => x.getLsbD (i+5)) equal
    simpa only [BitVec.getLsbD_append,show ¬ i+5 < 5 by omega,if_false,Nat.add_sub_cancel] using same
  · apply BitVec.eq_of_getLsbD_eq
    intro i inside
    have same := congrArg (fun x : BitVec (n+5) => x.getLsbD i) equal
    simpa only [BitVec.getLsbD_append,inside,if_true] using same

private theorem withLowRow_nodup {n : Nat} {words : List (BitVec n)} (unique : words.Nodup) :
    (withLowRow words).Nodup := by
  change List.Pairwise (· ≠ ·) _
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro low _
    apply List.pairwise_map.mpr
    exact unique.imp (fun diff eq => diff (concat_injective eq).1)
  · exact (finRange_distinct 32).imp fun diff _ left _ right eq => by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp left
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp right
      exact diff (congrArg BitVec.toFin (concat_injective eq).2)

private theorem withLowRow_full {n : Nat} {words : List (BitVec n)}
    (all : ∀ w, w ∈ words) (word : BitVec (n+5)) : word ∈ withLowRow words := by
  exact List.mem_flatMap.mpr ⟨(word.extractLsb' 0 5).toFin,mem_finRange _,
    List.mem_map.mpr ⟨word.extractLsb' 5 n,all _,concat_split word⟩⟩

private def allRows : List (BitVec 5) := (List.finRange 32).map rowWord

private theorem allRows_nodup : allRows.Nodup :=
  List.pairwise_map.mpr ((finRange_distinct 32).imp fun diff eq => diff (congrArg BitVec.toFin eq))

private theorem allRows_full (word : BitVec 5) : word ∈ allRows :=
  List.mem_map.mpr ⟨word.toFin,mem_finRange _,BitVec.ofFin_toFin word⟩

private def allWords25 : List (BitVec 25) := withLowRow (withLowRow (withLowRow (withLowRow allRows)))

private theorem allWords25_nodup : allWords25.Nodup :=
  withLowRow_nodup (withLowRow_nodup (withLowRow_nodup (withLowRow_nodup allRows_nodup)))

private theorem allWords25_full (word : BitVec 25) : word ∈ allWords25 :=
  withLowRow_full (withLowRow_full (withLowRow_full (withLowRow_full allRows_full))) word

private theorem count_table_view {n : Nat} (words : List (BitVec n)) (ok : BitVec (n+5) → Bool) :
    (withLowRow words).countP ok =
      sumRows (fun low => words.countP (fun upper => ok (upper ++ rowWord low))) := by
  simp only [withLowRow,List.countP_flatMap,List.countP_map,Function.comp_def,sumRows]

private theorem count_map_row (F : Row5 → Bool) :
    (List.finRange 32).countP F = sumRows (fun e => bit (F e)) := by
  unfold sumRows
  generalize List.finRange 32 = rows
  induction rows with
  | nil => rfl
  | cons h t ih => simp [List.countP_cons,bit,ih,Nat.add_comm]

private theorem count25_from_rows (high : Bool) :
    allWords25.countP (acceptsSquare high 258) = countLayout high := by
  unfold allWords25
  rw [countLayout_expanded]
  simp only [count_table_view,allRows,List.countP_map,Function.comp_def,count_map_row]
  have folded (a b c d e : Row5) :
      acceptsSquare high 258 (rowWord e ++ rowWord d ++ rowWord c ++ rowWord b ++ rowWord a) =
        rowConstraints high a b c d e := acceptsSquare_rows high a b c d e
  simp only [folded]

private theorem unique_permutation {α : Type} [DecidableEq α] (a b : List α)
    (one : a.Nodup) (two : b.Nodup) (same : ∀ x, x ∈ a ↔ x ∈ b) : a.Perm b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .nil
    | cons h t =>
      have bad : h ∈ ([] : List α) := (same h).mpr List.mem_cons_self
      cases bad
  | cons h t ih =>
    have present := (same h).mp List.mem_cons_self
    rw [List.cons_perm_iff_perm_erase]
    refine ⟨present,ih _ (List.nodup_cons.mp one).2 (two.sublist List.erase_sublist) ?_⟩
    intro x
    by_cases eq : x = h
    · subst x
      exact iff_of_false (List.nodup_cons.mp one).1 two.not_mem_erase
    · rw [List.mem_erase_of_ne eq,← same x,List.mem_cons]
      simp [eq]

private theorem count_complete {n : Nat} (predicate : BitVec n → Bool)
    (words : List (BitVec n)) (distinct : words.Nodup) (covers : ∀ word, word ∈ words) :
    (acceptingInputs predicate).length = words.countP predicate := by
  let regular := (List.finRange (2^n)).map (fun i => (BitVec.ofFin i : BitVec n))
  have unique : regular.Nodup := List.pairwise_map.mpr ((finRange_distinct _).imp fun diff equal =>
    diff (congrArg BitVec.toFin equal))
  have full (word : BitVec n) : word ∈ regular :=
    List.mem_map.mpr ⟨word.toFin,mem_finRange _,BitVec.ofFin_toFin word⟩
  have perm := unique_permutation regular words unique distinct
    (fun word => ⟨fun _ => covers word,fun _ => full word⟩)
  have equal := perm.countP_eq predicate
  simpa only [regular,List.countP_map,List.countP_eq_length_filter,acceptingInputs,List.filter_map,List.length_map]
    using equal

theorem count25_exact (high : Bool) :
    (acceptingInputs (acceptsSquare high 258)).length = countLayout high :=
  (count_complete _ allWords25 allWords25_nodup allWords25_full).trans (count25_from_rows high)

end CVLab.StencilCompletion

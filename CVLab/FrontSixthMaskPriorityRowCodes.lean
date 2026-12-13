import CVLab.FrontSixthMaskPriority

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority.RowCode

open ContiguousSeam.CountTransfer

/-- The row dictionary has fourteen distinct elements. The four entrance
    pairs are numbered by first + 2 * second. -/
def rows : Vector Row 14 :=
  #v[[(false,false)],
     [(true,false)],
     [(false,true)],
     [(true,true)],
     [(false,false),(false,true)],
     [(true,false),(true,true)],
     [],
     [(false,false),(false,true),(true,false),(true,true)],
     [(false,true),(true,false)],
     [(false,true),(true,false),(false,false)],
     [(true,false),(true,true),(false,false),(false,true)],
     [(true,false),(false,false)],
     [(true,false),(false,false),(false,true)],
     [(false,false),(false,true),(true,false)]]

def start : Pair → Fin 14
  | (false,false) => 0
  | (true,false) => 1
  | (false,true) => 2
  | (true,true) => 3

private def transitions : Vector (Fin 14 × Fin 14) 14 :=
  #v[(4,2),(4,0),(5,1),(5,6),(7,8),(7,0),(6,6),
     (7,9),(10,11),(10,12),(7,13),(4,4),(7,13),(7,9)]

def step (i : Fin 14) (b : Bool) : Fin 14 :=
  if b then transitions[i.val].2 else transitions[i.val].1

def rank (l : Pair) (mask : List Bool) : Fin 14 := mask.foldl step (start l)

def decode (i : Fin 14) : Row := rows[i.val]

theorem decode_injective : ∀ i j : Fin 14, decode i = decode j → i = j := by decide +kernel

theorem decode_step (i : Fin 14) (b : Bool) : decode (step i b) = advance (decode i) b := by
  revert i b
  decide +kernel

private theorem decode_fold (l : Pair) (mask : List Bool) (i : Fin 14) (s : Summary)
    (init : decode i = readPair s l) :
    decode (mask.foldl step i) = readPair (mask.foldl Priority.step s) l := by
  induction mask generalizing i s with
  | nil => exact init
  | cons b mask ih =>
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    rw [decode_step,init,Priority.step,read_tabulate_pairs]

theorem decode_rank (l : Pair) (mask : List Bool) :
    decode (rank l mask) = readPair (summary mask) l := by
  apply decode_fold
  rw [initial,read_tabulate_pairs]
  rcases l with ⟨x,y⟩
  cases x <;> cases y <;> rfl

/-- The all-true entrance alone can start in the singleton [(true,true)]
    and can lose all paths. The other entrances omit both of these rows. -/
def count (l : Pair) : Nat := if l = (true,true) then 14 else 12

private def widen (l : Pair) : Fin (count l) → Fin 14 := by
  unfold count
  split
  · exact id
  · exact fun i => (#v[0,1,2,4,5,7,8,9,10,11,12,13] : Vector (Fin 14) 12)[i.val]

private def narrow (l : Pair) : Fin 14 → Fin (count l) := by
  unfold count
  split
  · exact id
  · exact fun i => (#v[0,1,2,0,3,4,0,5,6,7,8,9,10,11] : Vector (Fin 12) 14)[i.val]

private theorem fixed_start (l : Pair) : widen l (narrow l (start l)) = start l := by
  rcases l with ⟨x,y⟩
  cases x <;> cases y <;> decide +kernel

private theorem fixed_closed (l : Pair) :
    ∀ (i : Fin (count l)) (b : Bool),
      widen l (narrow l (step (widen l i) b)) = step (widen l i) b := by
  rcases l with ⟨x,y⟩
  cases x <;> cases y <;> decide +kernel

def fixedStep (l : Pair) (i : Fin (count l)) (b : Bool) : Fin (count l) :=
  narrow l (step (widen l i) b)

def fixedRank (l : Pair) (mask : List Bool) : Fin (count l) :=
  mask.foldl (fixedStep l) (narrow l (start l))

def fixedDecode (l : Pair) (i : Fin (count l)) : Row := decode (widen l i)

private theorem fixed_fold (l : Pair) (mask : List Bool) (i : Fin (count l)) :
    widen l (mask.foldl (fixedStep l) i) = mask.foldl step (widen l i) := by
  induction mask generalizing i with
  | nil => rfl
  | cons b mask ih =>
    rw [List.foldl_cons,List.foldl_cons,ih,fixedStep,fixed_closed]

theorem fixed_correct (l : Pair) (mask : List Bool) :
    fixedDecode l (fixedRank l mask) = readPair (summary mask) l := by
  rw [fixedDecode,fixedRank,fixed_fold,fixed_start]
  exact decode_rank l mask

private def witnesses (l : Pair) : Fin (count l) → List Bool := by
  rcases l with ⟨x,y⟩
  cases x <;> cases y
  · exact fun i => (#v[[],
                      [true,true],
                      [true],
                      [false],
                      [true,false],
                      [false,false],
                      [false,true],
                      [false,false,true],
                      [false,true,false],
                      [false,true,true],
                      [false,false,true,true],
                      [false,true,false,true]] : Vector (List Bool) 12)[i.val]
  · exact fun i => (#v[[false,true],
                      [true],
                      [],
                      [true,false],
                      [false],
                      [false,false],
                      [true,false,true],
                      [false,false,true],
                      [false,false,true,false],
                      [true,false,true,true],
                      [false,false,true,true],
                      [false,false,true,false,true]] : Vector (List Bool) 12)[i.val]
  · exact fun i => (#v[[true],
                      [],
                      [true,true],
                      [false],
                      [true,true,false],
                      [false,false],
                      [false,true],
                      [false,false,true],
                      [false,true,false],
                      [false,true,true],
                      [false,false,true,true],
                      [false,true,false,true]] : Vector (List Bool) 12)[i.val]
  · exact fun i => (#v[[false,true],
                      [false,true,true,true],
                      [false,true,true],
                      [],
                      [false,true,false],
                      [false],
                      [true],
                      [false,false],
                      [false,true,false,true],
                      [false,false,true],
                      [false,false,true,false],
                      [false,true,false,true,true],
                      [false,false,true,true],
                      [false,false,true,false,true]] : Vector (List Bool) 14)[i.val]

private theorem sample (l : Pair) :
    ∀ i : Fin (count l), rank l (witnesses l i) = widen l i := by
  rcases l with ⟨x,y⟩
  cases x <;> cases y <;> decide +kernel

private theorem left_inverse (l : Pair) :
    ∀ i : Fin (count l), narrow l (widen l i) = i := by
  rcases l with ⟨x,y⟩
  cases x <;> cases y <;> decide +kernel

/-- An entrance is fixed in advance. The label must preserve the entire
    priority row at that entrance, with no separate length input. -/
theorem fixed_capacity (l : Pair) (labels : Nat) :
    (∃ (encode : List Bool → Fin labels) (answer : Fin labels → Row),
      ∀ xs, answer (encode xs) = readPair (summary xs) l) ↔ count l ≤ labels := by
  constructor
  · rintro ⟨encode,answer,correct⟩
    apply finCode_card_le (fun i => encode (witnesses l i))
    intro i j same
    have eq := congrArg answer same
    simp only [correct,← decode_rank,sample] at eq
    have h := congrArg (narrow l) (decode_injective _ _ eq)
    simpa only [left_inverse] using h
  · intro h
    refine ⟨fun xs => Fin.castLE h (fixedRank l xs), fun i =>
      if hi : i.val < count l then fixedDecode l ⟨i.val,hi⟩ else [], ?_⟩
    intro xs
    dsimp only
    rw [dif_pos (show (Fin.castLE h (fixedRank l xs)).val < count l from (fixedRank l xs).isLt)]
    exact fixed_correct l xs

/-- One dictionary for every entrance, with the entrance chosen before
    encoding. The all-true entrance already needs all fourteen labels. -/
theorem capacity (labels : Nat) :
    (∃ (encode : Pair → List Bool → Fin labels) (answer : Fin labels → Row),
      ∀ l xs, answer (encode l xs) = readPair (summary xs) l) ↔ 14 ≤ labels := by
  constructor
  · rintro ⟨encode,answer,correct⟩
    exact (fixed_capacity (true,true) labels).mp ⟨_,answer,correct _⟩
  · intro h
    refine ⟨fun l xs => Fin.castLE h (rank l xs), fun i =>
      if hi : i.val < 14 then decode ⟨i.val,hi⟩ else [], ?_⟩
    intro l xs
    dsimp only
    rw [dif_pos (show (Fin.castLE h (rank l xs)).val < 14 from (rank l xs).isLt)]
    exact decode_rank l xs

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority.RowCode

import CVLab.QuietSeamRankFunction

namespace CVLab.CausalColumnSeam.QuietProbe.RankFunction

/-- Positive row indices are translated. Zero remains the sentinel for
    lack of a cutoff or floor. -/
def shiftIndex (offset index : Nat) : Nat := if index = 0 then 0 else index+offset

@[simp] theorem shiftIndex_zero (offset : Nat) : shiftIndex offset 0 = 0 := rfl

theorem shiftIndex_lt (offset a b : Nat) : shiftIndex offset a < shiftIndex offset b ↔ a < b := by
  by_cases az : a = 0 <;> by_cases bz : b = 0 <;> simp only [shiftIndex,az,bz,if_true,if_false] <;> omega

theorem shiftIndex_le (offset a b : Nat) : shiftIndex offset a ≤ shiftIndex offset b ↔ a ≤ b := by
  simpa only [Nat.not_lt] using not_congr (shiftIndex_lt offset b a)

theorem shiftIndex_eq (offset a b : Nat) : shiftIndex offset a = shiftIndex offset b ↔ a = b := by
  constructor
  · intro eq
    exact Nat.le_antisymm ((shiftIndex_le offset a b).mp (Nat.le_of_eq eq)) ((shiftIndex_le offset b a).mp (Nat.le_of_eq eq.symm))
  · intro eq
    rw [eq]

theorem shiftIndex_max (offset a b : Nat) : shiftIndex offset (max a b) = max (shiftIndex offset a) (shiftIndex offset b) := by
  cases Nat.le_total a b with
  | inl h => rw [Nat.max_eq_right h,Nat.max_eq_right ((shiftIndex_le ..).mpr h)]
  | inr h => rw [Nat.max_eq_left h,Nat.max_eq_left ((shiftIndex_le ..).mpr h)]

theorem shiftIndex_min (offset a b : Nat) : shiftIndex offset (min a b) = min (shiftIndex offset a) (shiftIndex offset b) := by
  cases Nat.le_total a b with
  | inl h => rw [Nat.min_eq_left h,Nat.min_eq_left ((shiftIndex_le ..).mpr h)]
  | inr h => rw [Nat.min_eq_right h,Nat.min_eq_right ((shiftIndex_le ..).mpr h)]

theorem shiftIndex_add (a b i : Nat) : shiftIndex b (shiftIndex a i) = shiftIndex (a+b) i := by
  by_cases zero : i = 0
  · simp [zero]
  · simp only [shiftIndex,if_neg zero,if_neg (show i+a ≠ 0 by omega),Nat.add_assoc]

def shiftClause (offset : Nat) (clause : RankClause) : RankClause :=
  ⟨shiftIndex offset clause.key,shiftIndex offset clause.floor⟩

def shift (offset : Nat) (f : RankFunction) : RankFunction := f.map (shiftClause offset)

private theorem eval_shiftClause (offset : Nat) (clause : RankClause) (rank : Nat) :
    (shiftClause offset clause).eval (shiftIndex offset rank) = shiftIndex offset (clause.eval rank) := by
  by_cases active : clause.key < rank
  · have shifted := (shiftIndex_lt offset clause.key rank).mpr active
    simp only [RankClause.eval,shiftClause,if_pos active,if_pos shifted,shiftIndex_max]
  · have shifted := fun h => active ((shiftIndex_lt offset clause.key rank).mp h)
    simp only [RankClause.eval,shiftClause,if_neg active,if_neg shifted,shiftIndex_zero]

theorem eval_shift (offset : Nat) (f : RankFunction) (rank : Nat) :
    eval (shift offset f) (shiftIndex offset rank) = shiftIndex offset (eval f rank) := by
  induction f with
  | nil => rfl
  | cons c rest ih =>
    change eval (shiftClause offset c :: shift offset rest) (shiftIndex offset rank) = _
    simp only [eval_cons,eval_shiftClause,ih,shiftIndex_max]

private theorem shift_insert (offset : Nat) (clause : RankClause) (f : RankFunction) :
    shift offset (insert clause f) = insert (shiftClause offset clause) (shift offset f) := by
  induction f with
  | nil => rfl
  | cons c rest ih =>
    by_cases equal : c.key = clause.key
    · have shifted : (shiftClause offset c).key = (shiftClause offset clause).key :=
        (shiftIndex_eq offset c.key clause.key).mpr equal
      rw [insert,if_pos equal]
      change shiftClause offset ⟨c.key,max c.floor clause.floor⟩ :: shift offset rest =
        insert (shiftClause offset clause) (shiftClause offset c :: shift offset rest)
      rw [insert,if_pos shifted]
      simp only [shiftClause,shiftIndex_max]
    · have shifted : ¬ (shiftClause offset c).key = (shiftClause offset clause).key :=
        fun h => equal ((shiftIndex_eq offset c.key clause.key).mp h)
      rw [insert,if_neg equal]
      change shiftClause offset c :: shift offset (insert clause rest) =
        insert (shiftClause offset clause) (shiftClause offset c :: shift offset rest)
      rw [insert,if_neg shifted,ih]

theorem shift_normalize (offset : Nat) (f : RankFunction) :
    shift offset (normalize f) = normalize (shift offset f) := by
  induction f with
  | nil => rfl
  | cons c rest ih =>
    change shift offset (insert c (normalize rest)) = insert (shiftClause offset c) (normalize (shift offset rest))
    rw [shift_insert,ih]

theorem shift_keys (offset : Nat) (f : RankFunction) : keys (shift offset f) = (keys f).map (shiftIndex offset) := by
  rw [keys,shift,List.map_map]
  change f.map (fun c => shiftIndex offset c.key) = _
  rw [keys,List.map_map]
  rfl

theorem shift_append (offset : Nat) (f g : RankFunction) :
    shift offset (f++g) = shift offset f ++ shift offset g := by
  simp only [shift,List.map_append]

end CVLab.CausalColumnSeam.QuietProbe.RankFunction

namespace CVLab.CausalColumnSeam.QuietProbe

def MonitorRow.translate (offset : Nat) (check : MonitorRow) : MonitorRow where
  test := check.test
  stamp := RankFunction.shiftIndex offset check.stamp
  deadline := if check.deadline ≤ 1 then check.deadline else check.deadline+offset

theorem MonitorRow.translate_deadline (offset : Nat) (check : MonitorRow) :
    (check.translate offset).deadline-1 = RankFunction.shiftIndex offset (check.deadline-1) := by
  by_cases tiny : check.deadline ≤ 1
  · have zero : check.deadline-1 = 0 := by omega
    simp only [translate,if_pos tiny,zero,RankFunction.shiftIndex_zero]
  · simp only [translate,if_neg tiny,RankFunction.shiftIndex,if_neg (show check.deadline-1 ≠ 0 by omega)]
    omega

private theorem MonitorRow.translate_gate (offset : Nat) (check : MonitorRow) :
    (check.translate offset).deadline ≤ (check.translate offset).stamp ↔ check.deadline ≤ check.stamp := by
  by_cases cutoff : check.deadline ≤ 1 <;> by_cases stamp : check.stamp = 0 <;>
    simp only [translate,RankFunction.shiftIndex,cutoff,stamp,if_true,if_false] <;> omega

theorem RankFunction.shift_fromRow (offset : Nat) (check : MonitorRow) (a b c : Row) :
    RankFunction.shift offset (RankFunction.fromRow check a b c) = RankFunction.fromRow (check.translate offset) a b c := by
  have tests : (check.translate offset).test a b c = check.test a b c := rfl
  unfold RankFunction.fromRow
  rw [tests]
  cases hit : check.test a b c with
  | none => rfl
  | some live =>
    cases live
    · by_cases time : check.deadline ≤ check.stamp
      · rw [if_pos time,if_pos ((check.translate_gate offset).mpr time)]
        rfl
      · simp only [if_neg time,if_neg (fun h => time ((check.translate_gate offset).mp h)),RankFunction.shift,List.map_cons,List.map_nil,
          RankFunction.shiftClause,MonitorRow.translate_deadline]
        rfl
    · simp only [RankFunction.shift,List.map_cons,List.map_nil,RankFunction.shiftClause,RankFunction.shiftIndex_zero,
        MonitorRow.translate_deadline]

end CVLab.CausalColumnSeam.QuietProbe

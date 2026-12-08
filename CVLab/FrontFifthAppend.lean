import CVLab.FrontFifthHistory

namespace CVLab.FrontFifth.History

/-- Recenter the cut after appending the first `length` bits of a segment. -/
def afterSegment (past : Int → Bool) (segment : Nat → Bool) (length : Nat) (x : Int) : Bool :=
  let old := (length : Int)+x
  if old < 0 then past old else segment old.toNat

/-- Interpret the appended segment as the beginning of the old future. -/
def prependSegment (segment : Nat → Bool) (length : Nat) (future : Int → Bool) (x : Int) : Bool :=
  if x < (length : Int) then segment x.toNat else future (x-length)

private theorem join_afterSegment (past future : Int → Bool) (segment : Nat → Bool) (length : Nat) :
    FrontPair.join (afterSegment past segment length) future =
      fun x => FrontPair.join past (prependSegment segment length future) ((length : Int)+x) := by
  funext x
  by_cases pastCut : x < 0
  · by_cases oldCut : (length : Int)+x < 0
    · simp only [FrontPair.join,afterSegment,if_pos pastCut,if_pos oldCut]
    · simp only [FrontPair.join,afterSegment,prependSegment,if_pos pastCut,if_neg oldCut,
        if_pos (by omega : (length : Int)+x < length)]
  · simp only [FrontPair.join,prependSegment,if_neg pastCut,
      if_neg (by omega : ¬ (length : Int)+x < 0),if_neg (by omega : ¬ (length : Int)+x < length),
      show (length : Int)+x-length = x by omega]

private theorem translateAt (high : Bool) (t : Nat) (x shift : Int) (row : Int → Bool) :
    Obs high t x (fun z => row (shift+z)) = Obs high t (x+shift) row := by
  have left := FrontFifth.translate high t (fun z => row (shift+z)) (x+t)
  have right := FrontFifth.translate high t row (shift+x+t)
  have rows : (fun z => row (shift+(x+t+z))) = fun z => row (shift+x+t+z) := by
    funext z
    congr 1
    omega
  rw [rows] at left
  rw [right] at left
  simpa only [show x+(t : Int)-t = x by omega,show shift+x+(t : Int)-t = x+shift by omega] using left.symm

theorem afterSegment_exact (high : Bool) (t : Nat) (past future : Int → Bool)
    (segment : Nat → Bool) (length offset : Nat) :
    Obs high t ((offset : Int)-t) (FrontPair.join (afterSegment past segment length) future) =
      Obs high t (((offset+length : Nat) : Int)-t) (FrontPair.join past (prependSegment segment length future)) := by
  rw [join_afterSegment,translateAt]
  congr 1
  omega

/-- Common continuation equivalence survives every finite append. -/
theorem equivalent_afterSegment {high : Bool} {t : Nat} {a b : Int → Bool}
    (same : Equivalent high t a b) (segment : Nat → Bool) (length : Nat) :
    Equivalent high t (afterSegment a segment length) (afterSegment b segment length) := by
  intro future offset
  rw [afterSegment_exact,afterSegment_exact]
  exact same (prependSegment segment length future) (offset+length)

def concatSegment (a : Nat → Bool) (length : Nat) (b : Nat → Bool) (i : Nat) : Bool :=
  if i < length then a i else b (i-length)

theorem afterSegment_append (past : Int → Bool) (a b : Nat → Bool) (m n : Nat) :
    afterSegment (afterSegment past a m) b n = afterSegment past (concatSegment a m b) (m+n) := by
  funext x
  unfold afterSegment
  rw [Int.natCast_add,Int.add_assoc]
  by_cases earlier : (n : Int)+x < 0
  · rw [if_pos earlier]
    by_cases before : (m : Int)+(n+x) < 0
    · simp only [if_pos before]
    · have within : ((m : Int)+(n+x)).toNat < m := by omega
      simp only [if_neg before,concatSegment,if_pos within]
  · have before : ¬ (m : Int)+(n+x) < 0 := by omega
    have within : ¬ ((m : Int)+(n+x)).toNat < m := by omega
    have index : ((m : Int)+(n+x)).toNat-m = ((n : Int)+x).toNat := by omega
    simp only [if_neg earlier,if_neg before,concatSegment,if_neg within,index]

end CVLab.FrontFifth.History

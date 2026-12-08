import CVLab.FrontSixthGuard
import CVLab.FrontFifthHistory

namespace CVLab.FrontSixth.History

open PeriodicColumns

abbrev Response := FrontFifth.Response × Bool
abbrev Code := FrontFifth.History.Code

open FrontFifth.History (EarlyRun EndpointReader fitted_hole fitted_live right_matches canonical blankFuture olderView)

def Obs (high : Bool) (t : Nat) (x : Int) (row : Int → Bool) : Response :=
  (FrontFifth.Obs high t x row,FrontSixth.read high t row x)

def early (high : Bool) (t : Nat) (past : Int → Bool) (offset : Nat) : Response :=
  Obs high t ((offset : Int)-t) (FrontPair.join past blankFuture)

abbrev Equivalent (high : Bool) (t : Nat) (a b : Int → Bool) : Prop :=
  ∀ (future : Int → Bool) (offset : Nat),
    Obs high t ((offset : Int)-t) (FrontPair.join a future) =
      Obs high t ((offset : Int)-t) (FrontPair.join b future)

private def reader (high : Bool) (t : Nat) (late : 60 ≤ t) : EndpointReader t Bool :=
  ⟨fun x row => FrontSixth.read high t row x,false,fun lo hi x => readSixthIsolated high lo hi t x,
    fun x a b agree => read_agrees high t a b x agree,
    fun x z row lo hi dead => dark_if_hole high t late row x z lo hi dead,
    fun x run inside => inRun_isolated high run t late x inside⟩

private theorem earlySixth (high : Bool) {t : Nat} (late : 60 ≤ t)
    {past : Int → Bool} {s : FrontContinuation.State (2*t)} (fits : FrontContinuation.Fits past 0 s)
    (future : Int → Bool) (offset : Nat) (soon : offset < 7-s.val) :
    FrontSixth.read high t (FrontPair.join past future) ((offset : Int)-t) = (early high t past offset).2 := by
  let hole : Int := -(s.val : Int)-1
  have dead : FrontPair.join past future hole = false :=
    (if_pos (by dsimp [hole]; omega)).trans (fitted_hole fits (by omega))
  exact side_agrees high false t late _ _ hole _ (by dsimp [side,hole]; omega) dead (fun z onSide => by
    change z ≤ hole at onSide
    simp only [FrontPair.join,if_pos (show z < 0 by dsimp [hole] at onSide; omega)])

private theorem laterSixth (high : Bool) {t : Nat} (late : 60 ≤ t)
    {past : Int → Bool} {s : FrontContinuation.State (2*t)} (fits : FrontContinuation.Fits past 0 s)
    (future : Int → Bool) (offset : Nat) (later : 7-s.val ≤ offset) :
    FrontSixth.read high t (FrontPair.join past future) ((offset : Int)-t) =
      FrontSixth.read high t (FrontPair.join (canonical s.val) future) ((offset : Int)-t) := by
  let x : Int := (offset : Int)-t
  let hole : Int := -(s.val : Int)-1
  let old := FrontPair.join past future
  let simple := FrontPair.join (canonical s.val) future
  by_cases below : s.val < 2*t
  · have dead : old hole = false := (if_pos (by dsimp [hole]; omega)).trans (fitted_hole fits below)
    have same := right_matches fits below future
    by_cases right : hole ≤ x
    · exact side_agrees high true t late old simple hole x right dead same
    · have eq : simple hole = false := (same hole (by omega)).symm.trans dead
      have lo : x-(t : Int)+8 ≤ hole := by omega
      have hi : hole ≤ x+t-8 := by dsimp [hole,x]; omega
      exact (dark_if_hole high t late old x hole lo hi dead).trans
        (dark_if_hole high t late simple x hole lo hi eq).symm
  · have cap := s.isLt
    apply read_agrees
    intro z lo hi
    by_cases before : z < 0
    · simp only [FrontPair.join,if_pos before]
      exact (fitted_live fits z (by omega) before).trans (decide_eq_true ⟨by omega,by omega⟩).symm
    · simp only [FrontPair.join,if_neg before]

theorem early_offset (high : Bool) {t : Nat} (late : 60 ≤ t)
    {past : Int → Bool} {s : FrontContinuation.State (2*t)} (fits : FrontContinuation.Fits past 0 s)
    (future : Int → Bool) (offset : Nat) (soon : offset < 7-s.val) :
    Obs high t ((offset : Int)-t) (FrontPair.join past future) = early high t past offset :=
  Prod.ext (FrontFifth.History.early_offset high (by omega) fits future offset soon)
    (earlySixth high late fits future offset soon)

theorem late_offset (high : Bool) {t : Nat} (late : 60 ≤ t)
    {past : Int → Bool} {s : FrontContinuation.State (2*t)} (fits : FrontContinuation.Fits past 0 s)
    (future : Int → Bool) (offset : Nat) (later : 7-s.val ≤ offset) :
    Obs high t ((offset : Int)-t) (FrontPair.join past future) =
      Obs high t ((offset : Int)-t) (FrontPair.join (canonical s.val) future) :=
  Prod.ext (FrontFifth.History.late_offset high (by omega) fits future offset later)
    (laterSixth high late fits future offset later)

/-- No additional history can enter beyond the original seven-read prefix. -/
theorem equivalent_iff (high : Bool) {t : Nat} (late : 60 ≤ t)
    {a b : Int → Bool} {s r : FrontContinuation.State (2*t)}
    (aFits : FrontContinuation.Fits a 0 s) (bFits : FrontContinuation.Fits b 0 r) :
    Equivalent high t a b ↔ s = r ∧ ∀ i < 7-s.val, early high t a i = early high t b i := by
  constructor
  · intro same
    have five : FrontFifth.History.Equivalent high t a b :=
      fun future i => congrArg Prod.fst (same future i)
    exact ⟨((FrontFifth.History.equivalent_iff high (by omega) aFits bFits).mp five).1,
      fun i _ => same blankFuture i⟩
  · rintro ⟨rfl,prefixReads⟩ future i
    by_cases soon : i < 7-s.val
    · rw [early_offset high late aFits future i soon,early_offset high late bFits future i soon,prefixReads i soon]
    · rw [late_offset high late aFits future i (by omega),late_offset high late bFits future i (by omega)]

theorem equivalent_at_guard (high : Bool) {t : Nat} (late : 60 ≤ t)
    {a b : Int → Bool} {guard : Int} (behind : guard ≤ -8) (dead : a guard = false)
    (agree : ∀ z, guard ≤ z → z < 0 → a z = b z) : Equivalent high t a b := by
  intro future offset
  apply Prod.ext (FrontFifth.History.equivalent_at_guard high (by omega) behind dead agree future offset)
  let x : Int := (offset : Int)-t
  let left := FrontPair.join a future
  let right := FrontPair.join b future
  have same (z : Int) (atRight : guard ≤ z) : left z = right z := by
    by_cases before : z < 0
    · simpa [left,right,FrontPair.join,before] using agree z atRight before
    · simp [left,right,FrontPair.join,before]
  have off : left guard = false := by simpa [left,FrontPair.join,show guard < 0 by omega] using dead
  by_cases atRight : guard ≤ x
  · exact side_agrees high true t late left right guard x atRight off same
  · have lo : x-(t : Int)+8 ≤ guard := by omega
    have hi : guard ≤ x+t-8 := by dsimp [x]; omega
    exact (dark_if_hole high t late left x guard lo hi off).trans
      (dark_if_hole high t late right x guard lo hi ((same guard (Int.le_refl _)).symm.trans off)).symm

/-- Evaluate a single sixth-line query from its containing clipped run. -/
def query (high : Bool) (t : Nat) (row : Int → Bool) (x : Int) : Bool :=
  match FrontStream.locate row t x 0 (by omega) (fun _ lo hi => False.elim (by omega)) with
  | .dead _ => false
  | .live run _ => readSixthIsolated high run.lo run.hi t x

theorem query_exact (high : Bool) (t : Nat) (late : 60 ≤ t) (row : Int → Bool) (x : Int) :
    query high t row x = FrontSixth.read high t row x := by
  let clipped := FrontStream.clipped row t x
  have agreement := read_agrees high t clipped row x (fun _ lo hi => if_pos ⟨lo,hi⟩)
  unfold query
  split
  · rename_i dead _
    exact (sixth_hole_after_nine high clipped x dead t (by omega)).symm.trans agreement
  · rename_i run inside _
    exact (inRun_isolated high run t late x inside).symm.trans agreement

def earlyBit (high : Bool) (t offset : Nat) (run : EarlyRun count) : Bool :=
  match run with
  | none => false
  | some (left,right) =>
    let lo := (left.val : Int)-2*(t : Int)
    let hi := (right.val : Int)-8
    let x := (offset : Int)-t
    if lo ≤ x ∧ x ≤ hi then readSixthIsolated high lo hi t x else false

private theorem translated (high : Bool) (t : Nat) (row : Int → Bool) (x shift : Int) :
    FrontSixth.read high t (fun z => row (shift+z)) x = FrontSixth.read high t row (shift+x) := by
  change ((sixthReplay (planarRule high) (fun z => row (shift+z)) t).column x).sixth =
    ((sixthReplay (planarRule high) row t).column (shift+x)).sixth
  rw [← sixthCone_exact,← sixthCone_exact]
  apply congrArg SixthColumn.sixth
  unfold sixthCone
  apply congrArg (runColumnCone (SixthColumn.next (planarRule high)) t)
  apply Vector.ext
  intro i _
  simp only [Vector.getElem_ofFn]
  rw [show shift+(x-(t : Int)+i) = shift+x-t+i by omega]

theorem earlyBit_cycle (high : Bool) {t : Nat} (late : 28 ≤ t) (offset : Fin 7) (run : EarlyRun count) :
    earlyBit high (t+4) offset.val run = earlyBit high t offset.val run := by
  cases run with
  | none => rfl
  | some p =>
    obtain ⟨left,right⟩ := p
    let lo := (left.val : Int)-2*(t : Int)
    let hi := (right.val : Int)-8
    let x := (offset.val : Int)-t
    have := left.isLt
    have := right.isLt
    have := offset.isLt
    have inside : lo ≤ x ∧ x ≤ hi := by dsimp [lo,hi,x]; omega
    have extended : lo-8 ≤ x-4 ∧ x-4 ≤ hi := by dsimp [lo,hi,x]; omega
    have shiftLo : (left.val : Int)-2*((t+4 : Nat) : Int) = lo-8 := by dsimp [lo]; omega
    have shiftX : (offset.val : Int)-((t+4 : Nat) : Int) = x-4 := by dsimp [x]; omega
    simp only [earlyBit,shiftLo,shiftX]
    change (if lo-8 ≤ x-4 ∧ x-4 ≤ hi then _ else false) =
      (if lo ≤ x ∧ x ≤ hi then _ else false)
    rw [if_pos extended,if_pos inside,readSixthIsolated_exact _ _ _ _ _ (by omega),
      readSixthIsolated_exact _ _ _ _ _ (by omega)]
    have trim := sixthReplay_trim high (lo-8) hi 3 (t+4) (by dsimp [lo,hi]; omega) (by omega)
    change sixthReplay (planarRule high) (liveInterval (lo-8) hi) (t+4) =
      sixthReplay (planarRule high) (liveInterval (lo-8+(4 : Int)) (hi-4)) (t+4-4) at trim
    rw [trim,show lo-8+(4 : Int) = lo-4 by omega,show t+4-4 = t by omega]
    have shifted : liveInterval (lo-4) (hi-4) = fun z => liveInterval lo hi (4+z) := by
      funext z
      simp only [liveInterval,decide_eq_decide]
      omega
    rw [shifted]
    change FrontSixth.read high t (fun z => liveInterval lo hi (4+z)) (x-4) =
      FrontSixth.read high t (liveInterval lo hi) x
    rw [translated,show 4+(x-4) = x by omega]

def signature (high : Bool) (t : Nat) (run : EarlyRun count) : Vector Response (7-count.val) :=
  Vector.ofFn fun i => (FrontFifth.History.readRun high t i.val run,earlyBit high t i.val run)

theorem signature_reduce (high : Bool) {t : Nat} (late : 28 ≤ t) (run : EarlyRun count) :
    signature high t run = signature high (28+(t-28)%4) run := by
  let base := 28+(t-28)%4
  have round (k : Nat) : signature high (base+4*k) run = signature high base run := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show base+4*(k+1) = base+4*k+4 by omega,← ih]
      apply Vector.ext
      intro i inside
      simp only [signature,Vector.getElem_ofFn]
      exact Prod.ext (FrontFifth.History.readRun_cycle high (by dsimp [base]; omega) ⟨i,by omega⟩ run)
        (earlyBit_cycle high (by dsimp [base]; omega) ⟨i,by omega⟩ run)
  have full : base+4*((t-28)/4) = t := by dsimp [base]; omega
  exact (congrArg (fun age => signature high age run) full.symm).trans (round ((t-28)/4))

abbrev encode := FrontFifth.History.encode

/-- Read a code at an age covered by the six-line history theorem. -/
def decode (high : Bool) (t : Nat) (_late : 60 ≤ t) (code : Code t)
    (future : Int → Bool) (offset : Nat) : Response :=
  let x : Int := (offset : Int)-t
  let suffix := fun count => query high t (FrontPair.join (canonical count) future) x
  (FrontFifth.History.decode high t code future offset,
    match code with
    | .inl long => suffix (long.val+7)
    | .inr ⟨count,run⟩ =>
      if offset < 7-count.val then earlyBit high t offset run else suffix count.val)

theorem prepared_exact (high : Bool) {t : Nat} (late : 60 ≤ t) {past : Int → Bool}
    {s : FrontContinuation.State (2*t)} (fits : FrontContinuation.Fits past 0 s)
    (locateEarlier : Unit → FrontStream.Located (olderView t past) (-8))
    (future : Int → Bool) (offset : Nat) :
    decode high t late (FrontFifth.History.encodePrepared t s locateEarlier) future offset =
      Obs high t ((offset : Int)-t) (FrontPair.join past future) := by
  apply Prod.ext (FrontFifth.History.prepared_exact high (by omega) fits locateEarlier future offset)
  dsimp only [decode,Obs]
  unfold FrontFifth.History.encodePrepared
  by_cases short : s.val < 7
  · rw [dif_pos short]
    change (if offset < 7-s.val then _ else query high t (FrontPair.join (canonical s.val) future)
      ((offset : Int)-t)) = _
    by_cases soon : offset < 7-s.val
    · rw [if_pos soon]
      exact ((reader high t late).earlier_exact (by omega) past ⟨s.val,short⟩ s rfl fits (locateEarlier ())
        offset soon).trans (earlySixth high late fits future offset soon).symm
    · rw [if_neg soon]
      exact (query_exact high t late _ _).trans (laterSixth high late fits future offset (by omega)).symm
  · rw [dif_neg short]
    change query high t (FrontPair.join (canonical (s.val-7+7)) future) ((offset : Int)-t) = _
    have count : s.val-7+7 = s.val := by omega
    rw [count]
    exact
      (query_exact high t late (FrontPair.join (canonical s.val) future) ((offset : Int)-t)).trans
        (laterSixth high late fits future offset (by omega)).symm

theorem exact_decode (high : Bool) {t : Nat} (late : 60 ≤ t) (past future : Int → Bool) (offset : Nat) :
    decode high t late (encode t past) future offset =
      Obs high t ((offset : Int)-t) (FrontPair.join past future) :=
  prepared_exact high late (FrontStream.suffixLength_fits past (2*t) 0) _ future offset

theorem representative_exact (high : Bool) {t : Nat} (late : 60 ≤ t) (code : Code t)
    (future : Int → Bool) (offset : Nat) :
    decode high t late code future offset =
      Obs high t ((offset : Int)-t) (FrontPair.join (code.representative t) future) := by
  obtain ⟨place,eq⟩ := code.representative_location (by omega)
  have answer := prepared_exact high late (code.representative_fits (by omega)) (fun _ => place) future offset
  rwa [eq] at answer

/-- The endpoint scheme fits in the same linear-size alphabet as for five lines. -/
theorem capacity (t : Nat) (late : 60 ≤ t) :
    ∃ rank : Code t → Fin (2*t+421), ∀ a b, rank a = rank b → a = b :=
  ⟨FrontFifth.History.rank t (by omega),fun _ _ => FrontFifth.History.rank_injective (by omega)⟩

end CVLab.FrontSixth.History

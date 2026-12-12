import CVLab.FrontFifth

namespace CVLab.FrontFifth.History

open PeriodicColumns

private def side (right : Bool) (hole z : Int) : Prop :=
  if right then hole ≤ z else z ≤ hole

private theorem side_agrees (high right : Bool) (t : Nat) (late : 12 ≤ t)
    (x h : Int) (a b : Int → Bool) (here : side right h x) (hole : a h = false)
    (same : ∀ z, side right h z → a z = b z) : Obs high t x a = Obs high t x b := by
  let u := FrontStream.clipped a t x
  let v := FrontStream.clipped b t x
  have clippedHole : u h = false := by simp [u,FrontStream.clipped,hole]
  have agree z (inSide : side right h z) : u z = v z := by
    simp [u,v,FrontStream.clipped,same z inSide]
  rw [← agrees high t x u a (fun z lo hi => if_pos ⟨lo,hi⟩),
    ← agrees high t x v b (fun z lo hi => if_pos ⟨lo,hi⟩)]
  cases FrontStream.locate a t x 0 (by omega) (fun _ lo hi => False.elim (by omega)) with
  | dead empty =>
    rw [atDead high t x u empty (by omega),atDead high t x v ((agree x here).symm.trans empty) (by omega)]
  | live run inside =>
    have outside : ¬ (run.lo ≤ h ∧ h ≤ run.hi) := by
      intro hit
      exact Bool.false_ne_true (clippedHole.symm.trans (run.live h hit.1 hit.2))
    have region (z : Int) (lo : run.lo-1 ≤ z) (hi : z ≤ run.hi+1) : side right h z := by
      cases right <;> simp only [side,if_true,if_false,Bool.false_eq_true] at here ⊢ <;> omega
    let other : FrontPair.Run v :=
      ⟨run.lo,run.hi,fun z lo hi => (agree z (region z (by omega) (by omega))).symm.trans (run.live z lo hi),
        (agree _ (region _ (by omega) (by omega))).symm.trans run.before,
        (agree _ (region _ (by omega) (by omega))).symm.trans run.after⟩
    exact (inRunLate high t x run inside late).trans (inRunLate high t x other inside late).symm

def blankFuture : Int → Bool := fun _ => false

def early (high : Bool) (t : Nat) (past : Int → Bool) (offset : Nat) : Response :=
  Obs high t ((offset : Int)-t) (FrontPair.join past blankFuture)

def canonical (count : Nat) : Int → Bool := liveInterval (-(count : Int)) (-1)

theorem fitted_live {row : Int → Bool} {s : FrontContinuation.State cap}
    (fits : FrontContinuation.Fits row 0 s) (z : Int) (lo : -(s.val : Int) ≤ z) (hi : z < 0) :
    row z = true :=
  (fits s.val (by have := s.isLt; omega)).mp (Nat.le_refl _) z (by omega) hi

theorem fitted_hole {row : Int → Bool} {s : FrontContinuation.State cap}
    (fits : FrontContinuation.Fits row 0 s) (below : s.val < cap) : row (-(s.val : Int)-1) = false := by
  apply Bool.eq_false_iff.mpr
  intro lit
  have extra := (fits (s.val+1) (by omega)).mpr (fun z lo hi => by
    by_cases first : z = -(s.val : Int)-1
    · exact first ▸ lit
    · exact fitted_live fits z (by omega) hi)
  omega

theorem right_matches {t : Nat} {past : Int → Bool} {s : FrontContinuation.State (2*t)}
    (fits : FrontContinuation.Fits past 0 s) (below : s.val < 2*t) (future : Int → Bool)
    (z : Int) (right : -(s.val : Int)-1 ≤ z) :
    FrontPair.join past future z = FrontPair.join (canonical s.val) future z := by
  by_cases last : z < 0
  · simp only [FrontPair.join,if_pos last]
    by_cases gap : z = -(s.val : Int)-1
    · subst z
      exact (fitted_hole fits below).trans (decide_eq_false (by omega)).symm
    · exact (fitted_live fits z (by omega) last).trans (decide_eq_true ⟨by omega,by omega⟩).symm
  · simp only [FrontPair.join,if_neg last]

/-- After these first positions, a left run either lies too far from the
    query or is separated from it by the last initial hole. -/
theorem late_offset (high : Bool) {t : Nat} (late : 12 ≤ t)
    {past : Int → Bool} {s : FrontContinuation.State (2*t)} (fits : FrontContinuation.Fits past 0 s)
    (future : Int → Bool) (offset : Nat) (later : 7-s.val ≤ offset) :
    Obs high t ((offset : Int)-t) (FrontPair.join past future) =
      Obs high t ((offset : Int)-t) (FrontPair.join (canonical s.val) future) := by
  let x : Int := (offset : Int)-t
  let hole : Int := -(s.val : Int)-1
  let old := FrontPair.join past future
  let simple := FrontPair.join (canonical s.val) future
  by_cases below : s.val < 2*t
  · have dead : old hole = false := (if_pos (by dsimp [hole]; omega)).trans (fitted_hole fits below)
    have same := right_matches fits below future
    by_cases right : hole ≤ x
    · exact side_agrees high true t late x hole old simple right dead same
    · have eq : simple hole = false := (same hole (by omega)).symm.trans dead
      have lo : x-(t : Int)+8 ≤ hole := by omega
      have hi : hole ≤ x+t-8 := by dsimp [hole,x]; omega
      exact (dark_if_hole high t x hole old lo hi dead).trans
        (dark_if_hole high t x hole simple lo hi eq).symm
  · have cap := s.isLt
    apply agrees
    intro z lo hi
    by_cases before : z < 0
    · simp only [FrontPair.join,if_pos before]
      exact (fitted_live fits z (by omega) before).trans (decide_eq_true ⟨by omega,by omega⟩).symm
    · simp only [FrontPair.join,if_neg before]

/-- Earlier observations are entirely on the historical side of the
    barrier, so any future can be used when constructing their answers. -/
theorem early_offset (high : Bool) {t : Nat} (late : 12 ≤ t)
    {past : Int → Bool} {s : FrontContinuation.State (2*t)} (fits : FrontContinuation.Fits past 0 s)
    (future : Int → Bool) (offset : Nat) (soon : offset < 7-s.val) :
    Obs high t ((offset : Int)-t) (FrontPair.join past future) = early high t past offset := by
  let hole : Int := -(s.val : Int)-1
  have left : (offset : Int)-t ≤ hole := by dsimp [hole]; omega
  have dead : FrontPair.join past future hole = false :=
    (if_pos (by dsimp [hole]; omega)).trans (fitted_hole fits (by omega))
  exact side_agrees high false t late _ hole _ _ left dead (fun z small => by
    change z ≤ hole at small
    simp only [FrontPair.join,if_pos (by dsimp [hole] at small; omega : z < 0)])

private theorem suffix_eq (high : Bool) {t : Nat}
    {encode : (Int → Bool) → Code} {decode : Code → (Int → Bool) → Nat → Response}
    (valid : Correct high t encode decode) {a b : Int → Bool} {s r : FrontContinuation.State (2*t)}
    (aFits : FrontContinuation.Fits a 0 s) (bFits : FrontContinuation.Fits b 0 r)
    (same : encode a = encode b) : s = r := by
  apply FrontPair.equal_past_states (planarRule high) (ruleChoice high) (encode := encode)
    (decode := fun code future n => (decode code future n).1.1.1) ?_ aFits bFits same
  intro past future offset
  exact congrArg (fun out : Response => out.1.1.1) (valid past future offset)

abbrev Equivalent (high : Bool) (t : Nat) (a b : Int → Bool) : Prop :=
  ∀ (future : Int → Bool) (offset : Nat),
    Obs high t ((offset : Int)-t) (FrontPair.join a future) =
      Obs high t ((offset : Int)-t) (FrontPair.join b future)

/-- A dead guard at least eight columns behind the cut hides all earlier seed bits. -/
theorem equivalent_at_guard (high : Bool) {t : Nat} (late : 12 ≤ t)
    {a b : Int → Bool} {guard : Int} (behind : guard ≤ -8) (dead : a guard = false)
    (agree : ∀ z, guard ≤ z → z < 0 → a z = b z) : Equivalent high t a b := by
  intro future offset
  let x : Int := (offset : Int)-t
  let left := FrontPair.join a future
  let right := FrontPair.join b future
  have same (z : Int) (atRight : guard ≤ z) : left z = right z := by
    by_cases before : z < 0
    · simpa [left,right,FrontPair.join,before] using agree z atRight before
    · simp [left,right,FrontPair.join,before]
  have isDead : left guard = false := by simpa [left,FrontPair.join,show guard < 0 by omega] using dead
  by_cases atRight : guard ≤ x
  · exact side_agrees high true t late x guard left right atRight isDead same
  · have lo : x-(t : Int)+8 ≤ guard := by omega
    have hi : guard ≤ x+t-8 := by dsimp [x]; omega
    exact (dark_if_hole high t x guard left lo hi isDead).trans
      (dark_if_hole high t x guard right lo hi ((same guard (Int.le_refl _)).symm.trans isDead)).symm

/-- The complete history invariant consists of a capped suffix and a
    fixed number of outputs in the short-suffix cases. -/
theorem equivalent_iff (high : Bool) {t : Nat} (late : 12 ≤ t)
    {a b : Int → Bool} {s r : FrontContinuation.State (2*t)}
    (aFits : FrontContinuation.Fits a 0 s) (bFits : FrontContinuation.Fits b 0 r) :
    Equivalent high t a b ↔ s = r ∧ ∀ i < 7-s.val, early high t a i = early high t b i := by
  constructor
  · intro same
    refine ⟨FrontPair.equal_suffix_of_live_future (planarRule high) (ruleChoice high) aFits bFits
      (fun n => congrArg (fun out : Response => out.1.1.1.1) (same (fun _ => true) n)),?_⟩
    intro i _
    exact same blankFuture i
  · rintro ⟨rfl,same⟩ future offset
    change Obs high t ((offset : Int)-t) (FrontPair.join a future) =
      Obs high t ((offset : Int)-t) (FrontPair.join b future)
    by_cases soon : offset < 7-s.val
    · rw [early_offset high late aFits future offset soon,early_offset high late bFits future offset soon,same offset soon]
    · rw [late_offset high late aFits future offset (by omega),late_offset high late bFits future offset (by omega)]

/-- A pair of offsets for the single earlier run that can matter. -/
abbrev EarlyRun (count : Fin 7) := Option (Fin 15 × Fin (7-count.val))

/-- Long suffixes have a single code each. A short suffix also stores the
    endpoints of a relevant earlier run, when one can reach the query. -/
abbrev Code (t : Nat) := Sum (Fin (2*t-6)) (Σ count : Fin 7, EarlyRun count)

private def shortBase (count : Fin 7) : Nat :=
  (#v[0,106,197,273,334,380,411] : Vector Nat 7)[count.val]

private def shortRank : (Σ count : Fin 7, EarlyRun count) → Nat
  | ⟨count,none⟩ => shortBase count
  | ⟨count,some (left,right)⟩ => shortBase count+1+15*right.val+left.val

private theorem shortRank_bounds (c : Σ count : Fin 7, EarlyRun count) :
    shortBase c.1 ≤ shortRank c ∧ shortRank c < shortBase c.1+1+15*(7-c.1.val) := by
  rcases c with ⟨count, (_ | ⟨lo,hi⟩)⟩
  · simp only [shortRank]
    omega
  · have := lo.isLt
    have := hi.isLt
    simp only [shortRank]
    omega

private theorem blocks_disjoint : ∀ a b : Fin 7, a.val < b.val →
    shortBase a+1+15*(7-a.val) ≤ shortBase b := by decide +kernel

private theorem shortRank_lt (c : Σ count : Fin 7, EarlyRun count) : shortRank c < 427 := by
  have range : ∀ a : Fin 7, shortBase a+1+15*(7-a.val) ≤ 427 := by decide +kernel
  exact Nat.lt_of_lt_of_le (shortRank_bounds c).2 (range c.1)

private theorem shortRank_injective {a b : Σ count : Fin 7, EarlyRun count}
    (equal : shortRank a = shortRank b) : a = b := by
  have one := shortRank_bounds a
  have two := shortRank_bounds b
  have count : a.1 = b.1 := by
    apply Fin.ext
    by_cases before : a.1.val < b.1.val
    · have := blocks_disjoint a.1 b.1 before
      omega
    · by_cases after : b.1.val < a.1.val
      · have := blocks_disjoint b.1 a.1 after
        omega
      · omega
  obtain ⟨a,ru⟩ := a
  obtain ⟨b,rv⟩ := b
  simp only at count
  subst b
  rcases ru with _ | ⟨lo,hi⟩ <;> rcases rv with _ | ⟨lo',hi'⟩
  · rfl
  · simp only [shortRank] at equal
    omega
  · simp only [shortRank] at equal
    omega
  · have := lo.isLt
    have := lo'.isLt
    simp only [shortRank] at equal
    have loEq : lo = lo' := Fin.ext (by omega)
    have hiEq : hi = hi' := Fin.ext (by omega)
    rw [loEq,hiEq]

/-- The endpoint code fits in an alphabet of size `2*t+421`. -/
def rank (t : Nat) (late : 12 ≤ t) : Code t → Fin (2*t+421)
  | .inl long => ⟨long.val,by have := long.isLt; omega⟩
  | .inr short => ⟨2*t-6+shortRank short,by have := shortRank_lt short; omega⟩

theorem rank_injective {t : Nat} (late : 12 ≤ t) {a b : Code t}
    (same : rank t late a = rank t late b) : a = b := by
  have value := congrArg Fin.val same
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (Fin.ext value)
    | inr b =>
      change a.val = 2*t-6+shortRank b at value
      have := a.isLt
      omega
  | inr a =>
    cases b with
    | inl b =>
      change 2*t-6+shortRank a = b.val at value
      have := b.isLt
      omega
    | inr b =>
      change 2*t-6+shortRank a = 2*t-6+shortRank b at value
      exact congrArg Sum.inr (shortRank_injective (by omega))

private def encodeRun (t : Nat) (count : Fin 7) (lo hi : Int) : EarlyRun count :=
  if bounds : 0 ≤ lo+2*(t : Int) ∧ lo+2*(t : Int) < 15 ∧ -8 ≤ hi ∧ hi ≤ -(count.val : Int)-2 then
    some (⟨(lo+2*(t : Int)).toNat,by omega⟩,⟨(hi+8).toNat,by omega⟩)
  else none

def olderView (t : Nat) (past : Int → Bool) : Int → Bool :=
  FrontStream.clipped (FrontPair.join past blankFuture) (2*t-8) (-8)

private def earlyRun (t : Nat) (count : Fin 7) {past : Int → Bool}
    (neighbor : FrontStream.Located (olderView t past) (-8)) : EarlyRun count :=
  match neighbor with
  | .dead _ => none
  | .live run _ => encodeRun t count run.lo run.hi

def readRun (high : Bool) (t offset : Nat) (run : EarlyRun count) : Response :=
  match run with
  | none => blank
  | some (left,right) =>
    let lo := (left.val : Int)-2*(t : Int)
    let hi := (right.val : Int)-8
    let x : Int := (offset : Int)-t
    if lo ≤ x ∧ x ≤ hi then
      (FrontQuad.readRun lo hi t x,readFifthIsolated high lo hi t x)
    else blank

theorem isolated_read (high : Bool) (t : Nat) (lo hi x : Int)
    (inside : lo ≤ x ∧ x ≤ hi) (late : 12 ≤ t) :
    Obs high t x (liveInterval lo hi) = (FrontQuad.readRun lo hi t x,readFifthIsolated high lo hi t x) := by
  let run : FrontPair.Run (liveInterval lo hi) :=
    ⟨lo,hi,fun _ a b => decide_eq_true ⟨a,b⟩,
      decide_eq_false (by omega),decide_eq_false (by omega)⟩
  exact inRunLate high t x run inside late

/-- The finite early-run table repeats after four generations once all
    allowable endpoint pairs admit one more wide cycle. -/
theorem readRun_cycle (high : Bool) {t : Nat} (late : 28 ≤ t) (offset : Fin 7) (run : EarlyRun count) :
    readRun high (t+4) offset.val run = readRun high t offset.val run := by
  cases run with
  | none => rfl
  | some pair =>
    obtain ⟨left,right⟩ := pair
    let lo := (left.val : Int)-2*(t : Int)
    let hi := (right.val : Int)-8
    let x : Int := (offset.val : Int)-t
    have leftBound := left.isLt
    have rightBound := right.isLt
    have offsetBound := offset.isLt
    have inside : lo ≤ x ∧ x ≤ hi := by dsimp [lo,hi,x]; omega
    have extended : lo-8 ≤ x-4 ∧ x-4 ≤ hi := by dsimp [lo,hi,x]; omega
    have shiftLo : (left.val : Int)-2*((t+4 : Nat) : Int) = lo-8 := by dsimp [lo]; omega
    have shiftX : (offset.val : Int)-((t+4 : Nat) : Int) = x-4 := by dsimp [x]; omega
    simp only [readRun,shiftLo,shiftX]
    change (if lo-8 ≤ x-4 ∧ x-4 ≤ hi then _ else blank) = (if lo ≤ x ∧ x ≤ hi then _ else blank)
    rw [if_pos extended,if_pos inside]
    rw [← isolated_read high (t+4) (lo-8) hi (x-4) extended (by omega),
      ← isolated_read high t lo hi x inside (by omega)]
    have trim := fifthReplay_trim high (lo-8) hi 3 (t+4) (by dsimp [lo,hi]; omega) (by omega)
    change fifthReplay (planarRule high) (liveInterval (lo-8) hi) (t+4) =
      fifthReplay (planarRule high) (liveInterval (lo-8+(4 : Int)) (hi-4)) (t+4-4) at trim
    rw [show lo-8+(4 : Int) = lo-4 by omega,show t+4-4 = t by omega] at trim
    have obs (row : Int → Bool) (n : Nat) (z : Int) :
        Obs high n z row = readColumn ((fifthReplay (planarRule high) row n).column z) := by
      rw [← fifthCone_exact,readColumn_exact]
    have first : Obs high (t+4) (x-4) (liveInterval (lo-8) hi) =
        Obs high t (x-4) (liveInterval (lo-4) (hi-4)) := by
      rw [obs,obs,trim]
    have moved := FrontFifth.translate high t (liveInterval (lo-4) (hi-4)) ((offset.val : Int)-4)
    have fixed := FrontFifth.translate high t (liveInterval lo hi) (offset.val : Int)
    have rows : (fun z => liveInterval (lo-4) (hi-4) ((offset.val : Int)-4+z)) =
        (fun z => liveInterval lo hi ((offset.val : Int)+z)) := by
      funext z
      simp only [liveInterval,decide_eq_decide]
      omega
    rw [rows,fixed,show (offset.val : Int)-4-t = x-4 by dsimp [x]; omega] at moved
    exact first.trans moved.symm

def EarlyRun.signature (run : EarlyRun count) (high : Bool) (t : Nat) : Vector Response (7-count.val) :=
  Vector.ofFn fun i => readRun high t i.val run

/-- All early outputs of any endpoint code reduce to the four ages
    28 through 31. -/
theorem EarlyRun.signature_reduce (run : EarlyRun count) (high : Bool) {t : Nat} (late : 28 ≤ t) :
    run.signature high t = run.signature high (28+(t-28)%4) := by
  let base := 28+(t-28)%4
  have same (k : Nat) : run.signature high (base+4*k) = run.signature high base := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show base+4*(k+1) = (base+4*k)+4 by omega,← ih]
      apply Vector.ext
      intro i inside
      simp only [EarlyRun.signature,Vector.getElem_ofFn]
      exact readRun_cycle high (t := base+4*k) (by dsimp [base]; omega) ⟨i,by omega⟩ run
  have full : base+4*((t-28)/4) = t := by dsimp [base]; omega
  exact (congrArg (run.signature high) full.symm).trans (same ((t-28)/4))

/-- The geometric proof of a short-history read uses only locality, an
    isolated-run reader and the common eight-column central support. -/
structure EndpointReader (t : Nat) (α : Type) where
  observe : Int → (Int → Bool) → α
  blank : α
  isolated : Int → Int → Int → α
  locality : ∀ x a b, (∀ z, x-(t : Int) ≤ z → z ≤ x+t → a z = b z) → observe x a = observe x b
  dark : ∀ x z row, x-(t : Int)+8 ≤ z → z ≤ x+t-8 → row z = false → observe x row = blank
  inRun : ∀ {row} x (run : FrontPair.Run row), run.lo ≤ x ∧ x ≤ run.hi →
    observe x row = isolated run.lo run.hi x

def EndpointReader.readRun (reader : EndpointReader t α) (offset : Nat) (run : EarlyRun count) : α :=
  match run with
  | none => reader.blank
  | some (left,right) =>
    let lo := (left.val : Int)-2*(t : Int)
    let hi := (right.val : Int)-8
    let x := (offset : Int)-t
    if lo ≤ x ∧ x ≤ hi then reader.isolated lo hi x else reader.blank

theorem EndpointReader.earlier_exact (reader : EndpointReader t α) (late : 12 ≤ t)
    (past : Int → Bool) (count : Fin 7) (s : FrontContinuation.State (2*t))
    (sameCount : s.val = count.val) (fits : FrontContinuation.Fits past 0 s)
    (neighbor : FrontStream.Located (olderView t past) (-8))
    (offset : Nat) (earlyEnough : offset < 7-count.val) :
    reader.readRun offset (earlyRun t count neighbor) =
      reader.observe ((offset : Int)-t) (FrontPair.join past blankFuture) := by
  let radius := 2*t-8
  let x : Int := (offset : Int)-t
  let seed := FrontPair.join past blankFuture
  let clipped := FrontStream.clipped seed radius (-8)
  have same : reader.observe x clipped = reader.observe x seed := by
    apply reader.locality
    intro z low top
    exact if_pos (by dsimp [radius,x] at *; omega)
  have anchor : x-(t : Int)+8 ≤ -8 ∧ (-8 : Int) ≤ x+t-8 := by dsimp [x]; omega
  have stop := fitted_hole fits (by have := count.isLt; omega)
  have lastDead : clipped (-(count.val : Int)-1) = false := by
    have seedDead : seed (-(count.val : Int)-1) = false := by
      unfold seed FrontPair.join
      rw [if_pos (by omega : -(count.val : Int)-1 < 0),← sameCount]
      exact stop
    simp [clipped,FrontStream.clipped,seedDead]
  rw [← same]
  cases neighbor with
  | dead dead =>
    exact (reader.dark x (-8) clipped anchor.1 anchor.2 dead).symm
  | live run covers =>
    have leftBound : -(2*(t : Int)) ≤ run.lo := by
      apply Int.not_lt.mp
      intro outside
      have present := run.live run.lo (by omega) (by omega)
      change clipped run.lo = true at present
      simp [clipped,FrontStream.clipped,show ¬ (-8 : Int)-(radius : Int) ≤ run.lo by dsimp [radius]; omega] at present
    have rightBound : run.hi ≤ -(count.val : Int)-2 := by
      apply Int.not_lt.mp
      intro beyond
      exact Bool.false_ne_true (lastDead.symm.trans (run.live _ (by omega) (by omega)))
    have dark (h : Int) (lo : x-(t : Int)+8 ≤ h) (hi : h ≤ x+t-8) (off : clipped h = false) :
        reader.blank = reader.observe x clipped :=
      (reader.dark x h clipped lo hi off).symm
    dsimp only [earlyRun]
    unfold encodeRun
    split
    · rename_i bounds
      have lo : (((run.lo+2*(t : Int)).toNat : Nat) : Int)-2*(t : Int) = run.lo := by omega
      have hi : (((run.hi+8).toNat : Nat) : Int)-8 = run.hi := by omega
      change (if _ then _ else _) = _
      rw [lo,hi]
      by_cases inside : run.lo ≤ x ∧ x ≤ run.hi
      · rw [if_pos inside]
        exact (reader.inRun x run inside).symm
      · rw [if_neg inside]
        rcases (show x < run.lo ∨ run.hi < x by omega) with before | after
        · exact dark (run.lo-1) (by omega) (by omega) run.before
        · exact dark (run.hi+1) (by omega) (by omega) run.after
    · rename_i bounds
      have tooFar : 15 ≤ run.lo+2*(t : Int) := by omega
      exact dark (run.lo-1) (by dsimp [x]; omega) (by omega) run.before

private theorem readRun_exact (high : Bool) {t : Nat} (late : 12 ≤ t) (past : Int → Bool) (count : Fin 7)
    (s : FrontContinuation.State (2*t)) (sameCount : s.val = count.val) (fits : FrontContinuation.Fits past 0 s)
    (neighbor : FrontStream.Located (olderView t past) (-8))
    (offset : Nat) (earlyEnough : offset < 7-count.val) :
    readRun high t offset (earlyRun t count neighbor) = early high t past offset := by
  let reader : EndpointReader t Response :=
    ⟨Obs high t,blank,fun lo hi x => (FrontQuad.readRun lo hi t x,readFifthIsolated high lo hi t x),
      agrees high t,dark_if_hole high t,fun x run inside => inRunLate high t x run inside late⟩
  exact reader.earlier_exact late past count s sameCount fits neighbor offset earlyEnough

private def readStream (high : Bool) (state : Stream t) (future : Int → Bool) (offset : Nat) : Response :=
  Stream.observe (state.advanceStream future (offset+1)) high

private theorem readStream_exact (high : Bool) {state : Stream t} {past : Int → Bool} (fits : state.Fits past 0)
    (future : Int → Bool) (offset : Nat) :
    readStream high state future offset = Obs high t ((offset : Int)-t) (FrontPair.join past future) := by
  apply Stream.observe_exact
  simpa only [Int.natCast_succ] using
    FrontStream.CompactState.advanceStream_from_fits past future fits (offset+1)

private def simpleState (t count : Nat) : Stream t :=
  let width := fringeWidth t
  let run := FrontContinuation.jumpLive (0 : FrontContinuation.State (2*t+1)) (count-width)
  FrontStream.CompactState.withRun (canonical count) t width 0 run (Nat.min_le_right ..)

private theorem simpleState_fits (t count : Nat) : (simpleState t count).Fits (canonical count) 0 := by
  let width := fringeWidth t
  let len := count-width
  apply FrontStream.CompactState.withRun_fits
  exact FrontContinuation.fits_at_dead (canonical count) (0-width) len
    (decide_eq_false (by change ¬ (-(count : Int) ≤ (0 : Int)-width-len-1 ∧ _); dsimp [len]; omega))
    (fun z lo hi => decide_eq_true ⟨by dsimp [len] at lo; omega,by omega⟩)

/-- Encode already certified endpoints. The earlier-run location is
    evaluated only when the suffix is short. -/
def encodePrepared (t : Nat) {past : Int → Bool} (s : FrontContinuation.State (2*t))
    (locateEarlier : Unit → FrontStream.Located (olderView t past) (-8)) : Code t :=
  if short : s.val < 7 then
    .inr ⟨⟨s.val,short⟩,earlyRun t ⟨s.val,short⟩ (locateEarlier ())⟩
  else .inl ⟨s.val-7,by have := s.isLt; omega⟩

theorem encodePrepared_dark (t : Nat) {past : Int → Bool} (count : Fin 7)
    (short : count.val ≤ 2*t) (dark : olderView t past (-8) = false) :
    encodePrepared t ⟨count.val,by omega⟩ (fun _ => .dead dark) = .inr ⟨count,none⟩ := by
  simp only [encodePrepared,dif_pos count.isLt,earlyRun]

theorem encodePrepared_known_run (t : Nat) {past : Int → Bool} (count : Fin 7)
    (short : count.val ≤ 2*t) (left : Fin 15) (right : Fin (7-count.val))
    (run : FrontPair.Run (olderView t past)) (inside : run.lo ≤ -8 ∧ -8 ≤ run.hi)
    (lo : run.lo = (left.val : Int)-2*(t : Int)) (hi : run.hi = (right.val : Int)-8) :
    encodePrepared t ⟨count.val,by omega⟩ (fun _ => .live run inside) = .inr ⟨count,some (left,right)⟩ := by
  simp only [encodePrepared,dif_pos count.isLt,earlyRun,encodeRun,lo,hi]
  have leftFit := left.isLt
  have rightFit := right.isLt
  have bounds : 0 ≤ (left.val : Int)-2*(t : Int)+2*(t : Int) ∧
      (left.val : Int)-2*(t : Int)+2*(t : Int) < 15 ∧
      -8 ≤ (right.val : Int)-8 ∧ (right.val : Int)-8 ≤ -(count.val : Int)-2 := by omega
  rw [dif_pos bounds]
  have leftEq : ((left.val : Int)-2*(t : Int)+2*(t : Int)).toNat = left.val := by omega
  have rightEq : ((right.val : Int)-8+8).toNat = right.val := by omega
  simp only [leftEq,rightEq]

/-- A run starting beyond the left boundary window does not contribute
    an early interval, even when it contains the anchor. -/
theorem encodePrepared_far_run (t : Nat) {past : Int → Bool} (count : Fin 7)
    (short : count.val ≤ 2*t) (run : FrontPair.Run (olderView t past))
    (inside : run.lo ≤ -8 ∧ -8 ≤ run.hi) (far : 15 ≤ run.lo+2*(t : Int)) :
    encodePrepared t ⟨count.val,by omega⟩ (fun _ => .live run inside) = .inr ⟨count,none⟩ := by
  simp only [encodePrepared,dif_pos count.isLt,earlyRun,encodeRun]
  split
  · omega
  · rfl

/-- After the first dead input following a long suffix, only the clipped
    left endpoint of the earlier run can vary. -/
def firstDeadCode (t offset : Nat) : Code t :=
  .inr ⟨0,if kept : offset < 15 then some (⟨offset,kept⟩,⟨6,by decide⟩) else none⟩

theorem encodePrepared_firstDead (t : Nat) {past : Int → Bool}
    (run : FrontPair.Run (olderView t past)) (inside : run.lo ≤ -8 ∧ -8 ≤ run.hi)
    (lower : -2*(t : Int) ≤ run.lo) (last : run.hi = -2) :
    encodePrepared t 0 (fun _ => .live run inside) = firstDeadCode t (run.lo+2*(t : Int)).toNat := by
  change (Sum.inr ⟨(0 : Fin 7),encodeRun t 0 run.lo run.hi⟩ : Code t) = _
  have natOffset : ((run.lo+2*(t : Int)).toNat : Int) = run.lo+2*(t : Int) := by omega
  have fit : 0 ≤ run.lo+2*(t : Int) ∧ run.lo+2*(t : Int) < 15 ∧ -8 ≤ run.hi ∧
      run.hi ≤ -((0 : Fin 7).val : Int)-2 ↔ (run.lo+2*(t : Int)).toNat < 15 := by
    change 0 ≤ run.lo+2*(t : Int) ∧ run.lo+2*(t : Int) < 15 ∧ -8 ≤ run.hi ∧ run.hi ≤ -2 ↔ _
    omega
  unfold firstDeadCode encodeRun
  by_cases kept : (run.lo+2*(t : Int)).toNat < 15
  · rw [dif_pos (fit.mpr kept),dif_pos kept]
    simp only [last]
    rfl
  · rw [dif_neg (fun f => kept (fit.mp f)),dif_neg kept]

def encode (t : Nat) (past : Int → Bool) : Code t :=
  encodePrepared t (FrontStream.suffixLength past (2*t) 0) (fun _ =>
    FrontStream.locate (FrontPair.join past blankFuture) (2*t-8) (-8) 0 (by omega)
      (fun _ lo hi => False.elim (by omega)))

def decode (high : Bool) (t : Nat) (code : Code t) (future : Int → Bool) (offset : Nat) : Response :=
  match code with
  | .inl long => readStream high (simpleState t (long.val+7)) future offset
  | .inr ⟨short,run⟩ =>
    if offset < 7-short.val then readRun high t offset run
    else readStream high (simpleState t short.val) future offset

theorem prepared_exact (high : Bool) {t : Nat} (late : 12 ≤ t) {past : Int → Bool}
    {s : FrontContinuation.State (2*t)} (fits : FrontContinuation.Fits past 0 s)
    (locateEarlier : Unit → FrontStream.Located (olderView t past) (-8))
    (future : Int → Bool) (offset : Nat) :
    decode high t (encodePrepared t s locateEarlier) future offset =
      Obs high t ((offset : Int)-t) (FrontPair.join past future) := by
  unfold encodePrepared
  split
  · rename_i short
    dsimp only [decode]
    split
    · rename_i soon
      exact (readRun_exact high late past ⟨s.val,short⟩ s rfl fits (locateEarlier ()) offset soon).trans
        (early_offset high late fits future offset soon).symm
    · rename_i later
      rw [readStream_exact high (simpleState_fits t s.val)]
      exact (late_offset high late fits future offset (by omega)).symm
  · rename_i long
    change readStream high (simpleState t (s.val-7+7)) future offset = _
    rw [show s.val-7+7 = s.val by omega,readStream_exact high (simpleState_fits t s.val)]
    exact (late_offset high late fits future offset (by omega)).symm

theorem scheme_exact (high : Bool) {t : Nat} (late : 12 ≤ t) :
    Correct high t (encode t) (decode high t) := by
  intro past future offset
  exact prepared_exact high late (FrontStream.suffixLength_fits past (2*t) 0) _ future offset

def Code.suffix (c : Code t) (late : 12 ≤ t) : FrontContinuation.State (2*t) :=
  match c with
  | .inl long => ⟨long.val+7,by have := long.isLt; omega⟩
  | .inr ⟨count,_⟩ => ⟨count.val,by have := count.isLt; omega⟩

/-- Each endpoint code has a physical representative consisting of at
    most two live intervals. -/
def Code.representative (t : Nat) : Code t → Int → Bool
  | .inl long => canonical (long.val+7)
  | .inr ⟨count,none⟩ => canonical count.val
  | .inr ⟨count,some (left,right)⟩ => fun z =>
    liveInterval ((left.val : Int)-2*(t : Int)) ((right.val : Int)-8) z || canonical count.val z

theorem Code.representative_fits (c : Code t) (late : 12 ≤ t) :
    FrontContinuation.Fits (c.representative t) 0 (c.suffix late) := by
  cases c with
  | inl long => exact FrontPair.basicPast (Code.suffix (.inl long : Code t) late)
  | inr data =>
    obtain ⟨count,run⟩ := data
    cases run with
    | none => exact FrontPair.basicPast (Code.suffix (.inr ⟨count,none⟩ : Code t) late)
    | some pair =>
      obtain ⟨left,right⟩ := pair
      let c : Code t := .inr ⟨count,some (left,right)⟩
      let s := c.suffix late
      let row := c.representative t
      have countEq : s.val = count.val := rfl
      have endBound := right.isLt
      have countBound := count.isLt
      have gap : row (0-(s.val : Int)-1) = false := by
        simp only [row,c,representative,countEq]
        rw [show liveInterval ((left.val : Int)-2*(t : Int)) ((right.val : Int)-8)
            (0-(count.val : Int)-1) = false from decide_eq_false (by omega),
          show canonical count.val (0-(count.val : Int)-1) = false from decide_eq_false (by omega)]
        rfl
      have active (z : Int) (lo : 0-(s.val : Int) ≤ z) (hi : z < 0) : row z = true := by
        simp only [row,c,representative,show canonical count.val z = true from
          decide_eq_true ⟨by rw [countEq] at lo; omega,by omega⟩,Bool.or_true]
      have known := FrontContinuation.fits_at_dead (cap := 2*t) row 0 s.val gap active
      have restored : FrontContinuation.jumpLive (0 : FrontContinuation.State (2*t)) s.val = s := by
        apply Fin.ext
        have := s.isLt
        simp [FrontContinuation.jumpLive,Nat.min_eq_right (by omega : s.val ≤ 2*t)]
      rwa [restored] at known

theorem Code.representative_location (c : Code t) (late : 12 ≤ t) :
    ∃ place : FrontStream.Located (olderView t (c.representative t)) (-8),
      encodePrepared t (c.suffix late) (fun _ => place) = c := by
  cases c with
  | inl long =>
    let c : Code t := .inl long
    refine ⟨FrontStream.locate (FrontPair.join (c.representative t) blankFuture) (2*t-8) (-8)
      0 (by omega) (fun _ lo hi => False.elim (by omega)),?_⟩
    simp only [encodePrepared,Code.suffix,dif_neg (show ¬ long.val+7 < 7 by omega)]
    apply congrArg Sum.inl
    apply Fin.ext
    change long.val+7-7 = long.val
    omega
  | inr data =>
    obtain ⟨count,run⟩ := data
    let c : Code t := .inr ⟨count,run⟩
    let past := c.representative t
    let s := c.suffix late
    have countEq : s.val = count.val := rfl
    have countBound := count.isLt
    cases run with
    | none =>
      have dead : olderView t past (-8) = false := by
        have empty : canonical count.val (-8) = false := decide_eq_false (by omega)
        simp [past,c,representative,olderView,FrontStream.clipped,FrontPair.join,empty]
      refine ⟨.dead dead,?_⟩
      unfold encodePrepared
      rw [dif_pos (show s.val < 7 by rw [countEq]; exact countBound)]
      rfl
    | some pair =>
      obtain ⟨left,right⟩ := pair
      have leftBound := left.isLt
      have rightBound := right.isLt
      let lo : Int := (left.val : Int)-2*(t : Int)
      let hi : Int := (right.val : Int)-8
      have view (z : Int) (before : z < -(count.val : Int)) :
          olderView t past z = FrontStream.clipped (liveInterval lo hi) (2*t-8) (-8) z := by
        have empty : canonical count.val z = false := decide_eq_false (by omega)
        simp [olderView,FrontStream.clipped,FrontPair.join,show z < 0 by omega,past,c,representative,
          lo,hi,empty]
      have live (z : Int) (lower : lo ≤ z) (upper : z ≤ hi) : olderView t past z = true := by
        rw [view z (by dsimp [hi] at upper; omega),FrontStream.clipped,
          if_pos (by dsimp [lo,hi] at *; omega)]
        exact decide_eq_true ⟨lower,upper⟩
      have dead (z : Int) (early : z < -(count.val : Int)) (outside : ¬ (lo ≤ z ∧ z ≤ hi)) :
          olderView t past z = false := by
        rw [view z early]
        simp only [FrontStream.clipped,liveInterval,decide_eq_false outside,ite_self]
      let before := dead (lo-1) (by dsimp [lo]; omega) (by omega)
      let after := dead (hi+1) (by dsimp [hi]; omega) (by omega)
      refine ⟨.live ⟨lo,hi,live,before,after⟩ ⟨by dsimp [lo]; omega,by dsimp [hi]; omega⟩,?_⟩
      unfold encodePrepared
      rw [dif_pos (show s.val < 7 by rw [countEq]; exact countBound)]
      change (Sum.inr ⟨⟨count.val,countBound⟩,encodeRun t ⟨count.val,countBound⟩ lo hi⟩ : Code t) =
        .inr ⟨count,some (left,right)⟩
      have bounds : 0 ≤ lo+2*(t : Int) ∧ lo+2*(t : Int) < 15 ∧ -8 ≤ hi ∧ hi ≤ -(count.val : Int)-2 := by
        dsimp [lo,hi]
        omega
      unfold encodeRun
      rw [dif_pos bounds]
      have leftMatch : (lo+2*(t : Int)).toNat = left.val := by dsimp [lo]; omega
      have rightMatch : (hi+8).toNat = right.val := by dsimp [hi]; omega
      have leftEq : (⟨(lo+2*(t : Int)).toNat,by omega⟩ : Fin 15) = left := Fin.ext leftMatch
      have rightEq : (⟨(hi+8).toNat,by omega⟩ : Fin (7-count.val)) = right := Fin.ext rightMatch
      rw [leftEq,rightEq]

theorem Code.representative_exact (c : Code t) (late : 12 ≤ t) (high : Bool) (future : Int → Bool)
    (offset : Nat) :
    decode high t c future offset =
      Obs high t ((offset : Int)-t) (FrontPair.join (c.representative t) future) := by
  obtain ⟨place,eq⟩ := c.representative_location late
  have answer := prepared_exact high late (c.representative_fits late) (fun _ => place) future offset
  rwa [eq] at answer

private def spike (k offset : Nat) : Int → Bool :=
  let center : Int := (offset : Int)-(4*k+27 : Nat)
  let half : Int := 4*(k : Int)+19
  liveInterval (center-half) (center+half)

private def spikeHistory (k count offset : Nat) (z : Int) : Bool :=
  spike k offset z || canonical count z

private theorem spikeFits (k : Nat) (s : FrontContinuation.State (2*(4*k+27))) (j : Nat)
    (room : j+s.val < 7) : FrontContinuation.Fits (spikeHistory k s.val j) 0 s := by
  have dark : spikeHistory k s.val j (-(s.val : Int)-1) = false := by
    have old : spike k j (-(s.val : Int)-1) = false := by
      apply decide_eq_false
      change ¬ ((j : Int)-(4*k+27 : Nat)-(4*(k : Int)+19) ≤ -(s.val : Int)-1 ∧ _)
      change ¬ (_ ∧ -(s.val : Int)-1 ≤ (j : Int)-(4*k+27 : Nat)+(4*(k : Int)+19))
      omega
    unfold spikeHistory
    rw [old,Bool.false_or]
    exact decide_eq_false (by change ¬ (-(s.val : Int) ≤ -(s.val : Int)-1 ∧ _); omega)
  have fit := FrontContinuation.fits_at_dead (cap := 2*(4*k+27)) (spikeHistory k s.val j) 0 s.val
    (by simpa only [Int.zero_sub] using dark) (fun z lo hi => by
      unfold spikeHistory
      rw [show canonical s.val z = true from decide_eq_true ⟨by omega,by omega⟩,Bool.or_true])
  have restored : FrontContinuation.jumpLive (0 : FrontContinuation.State (2*(4*k+27))) s.val = s := by
    apply Fin.ext
    have := s.isLt
    simp [FrontContinuation.jumpLive,Nat.min_eq_right (by omega : s.val ≤ 2*(4*k+27))]
  rwa [restored] at fit

private theorem spike_read (k s j i : Nat) (room : j+s < 7) (ask : i+s < 7) :
    (early false (4*k+27) (spikeHistory k s j) i).2 = decide (i = j) := by
  let t : Nat := 4*k+27
  let half : Int := 4*(k : Int)+19
  let center := (j : Int)-t
  let lo := center-half
  let hi := center+half
  let x := (i : Int)-t
  let seed := FrontPair.join (spikeHistory k s j) blankFuture
  have hiBound : hi+1 < -(s : Int) := by dsimp [hi,center,half,t]; omega
  have atGuard (z : Int) (h : z < -(s : Int)) : seed z = spike k j z := by
    unfold seed FrontPair.join spikeHistory
    rw [if_pos (by omega : z < 0),show canonical s z = false from decide_eq_false (by omega),Bool.or_false]
  have guard₁ : spike k j (lo-1) = false :=
    decide_eq_false (by change ¬ (lo ≤ lo-1 ∧ lo-1 ≤ hi); omega)
  have guard₂ : spike k j (hi+1) = false :=
    decide_eq_false (by change ¬ (lo ≤ hi+1 ∧ hi+1 ≤ hi); omega)
  let run : FrontPair.Run seed :=
    ⟨lo,hi,fun z a b => (atGuard z (by omega)).trans (decide_eq_true ⟨a,b⟩),
      (atGuard _ (by dsimp [lo,hi,half] at *; omega)).trans guard₁,(atGuard _ hiBound).trans guard₂⟩
  let isolated : FrontPair.Run (spike k j) := ⟨lo,hi,fun _ a b => decide_eq_true ⟨a,b⟩,guard₁,guard₂⟩
  have inside : lo ≤ x ∧ x ≤ hi := by dsimp [lo,hi,x,center,half,t]; omega
  have read := inRunLate false t x run inside (by dsimp [t]; omega)
  have readBit : (early false (4*k+27) (spikeHistory k s j) i).2 = readFifthIsolated false lo hi t x :=
    congrArg (fun out : Response => out.2) read
  refine readBit.trans ?_
  by_cases equal : i = j
  · have equalsCenter : x = center := by dsimp [x,center]; omega
    have same : (Obs false t x (spike k j)).2 = readFifthIsolated false lo hi t x :=
      congrArg (fun out : Response => out.2) (inRunLate false t x isolated inside (by dsimp [t]; omega))
    rw [decide_eq_true equal]
    let origin := liveInterval (-half) half
    have a := FrontFifth.translate false t (spike k j) (center+t)
    have b := FrontFifth.translate false t origin t
    have rows : (fun z => spike k j (center+t+z)) = fun z => origin (t+z) := by
      funext z
      apply Bool.eq_iff_iff.mpr
      change decide (lo ≤ center+t+z ∧ center+t+z ≤ hi) = true ↔
        decide (-half ≤ (t : Int)+z ∧ (t : Int)+z ≤ half) = true
      simp only [decide_eq_true_eq]
      dsimp [lo,hi]
      omega
    rw [rows,b,show center+(t : Int)-t = center by omega,Int.sub_self] at a
    have base := (margin_seven_fails_long k).2.1
    change (Obs false t 0 origin).2 = true at base
    have moved : (Obs false t 0 origin).2 = (Obs false t center (spike k j)).2 :=
      congrArg (fun value : Response => value.2) a
    exact same.symm.trans ((congrArg (fun z => (Obs false t z (spike k j)).2) equalsCenter).trans
      (moved.symm.trans base))
  · rw [decide_eq_false equal]
    apply Bool.eq_false_iff.mpr
    intro lit
    have support := readFifthIsolated_support false lo hi t x (by dsimp [lo,hi,half]; omega) lit
    dsimp [lo,hi,x,center,half,t] at support
    omega

private theorem canonical_early_dark (k s i : Nat) (ask : i+s < 7) :
    (early false (4*k+27) (canonical s) i).2 = false := by
  have off : FrontPair.join (canonical s) blankFuture ((i : Int)-(4*k+27 : Nat)) = false := by
    rw [FrontPair.join,if_pos (by omega : (i : Int)-(4*k+27 : Nat) < 0)]
    exact decide_eq_false (by omega)
  exact congrArg Prod.snd (atDead false (4*k+27) _ _ off (by omega))

/-- Moving the left endpoint one column past the cutoff loses a visible
    fifth-line pulse even when the final suffix is empty. -/
theorem firstDeadCode_cutoff_distinct (k : Nat) :
    (decode false (4*k+27) (firstDeadCode (4*k+27) 14) blankFuture 6).2 ≠
      (decode false (4*k+27) (firstDeadCode (4*k+27) 15) blankFuture 6).2 := by
  let t := 4*k+27
  have seed : Code.representative t (firstDeadCode t 14) = spikeHistory k 0 6 := by
    funext z
    change (liveInterval (14-2*(t : Int)) (-2) z || canonical 0 z) = spikeHistory k 0 6 z
    unfold spikeHistory spike
    rw [show ((6 : Nat) : Int)-(4*k+27 : Nat)-(4*(k : Int)+19) = 14-2*(t : Int) by dsimp [t]; omega,
      show ((6 : Nat) : Int)-(4*k+27 : Nat)+(4*(k : Int)+19) = -2 by omega]
  rw [Code.representative_exact _ (by omega : 12 ≤ 4*k+27) false blankFuture 6,seed]
  change (early false (4*k+27) (spikeHistory k 0 6) 6).2 ≠ false
  rw [spike_read k 0 6 6 (by decide) (by decide)]
  decide

/-- The uniform guard distance of eight cannot be replaced with seven in Life. -/
theorem seven_guard_insufficient (k : Nat) :
    ∃ a b : Int → Bool, a (-7) = false ∧
      (∀ z, -7 ≤ z → z < 0 → a z = b z) ∧ ¬ Equivalent false (4*k+27) a b := by
  have dark (z : Int) (near : -7 ≤ z) : spike k 0 z = false := by
    apply decide_eq_false
    change ¬ (_ ∧ z ≤ (0 : Int)-(4*k+27 : Nat)+(4*(k : Int)+19))
    omega
  refine ⟨spikeHistory k 0 0,canonical 0,?_,fun z near _ => ?_,?_⟩
  · simp only [spikeHistory,dark (-7) (by omega),Bool.false_or]
    decide
  · simp only [spikeHistory,dark z near,Bool.false_or]
  · intro same
    have bit := congrArg Prod.snd (same blankFuture 0)
    change (early false (4*k+27) (spikeHistory k 0 0) 0).2 =
      (early false (4*k+27) (canonical 0) 0).2 at bit
    rw [spike_read k 0 0 0 (by decide) (by decide),canonical_early_dark k 0 0 (by decide)] at bit
    contradiction

private def spikePairs : Vector (Fin 7 × Fin 7) 28 :=
  #v[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),
     (1,0),(1,1),(1,2),(1,3),(1,4),(1,5),
     (2,0),(2,1),(2,2),(2,3),(2,4),
     (3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(5,0),(5,1),(6,0)]

private theorem pairs_fit : ∀ i : Fin 28, spikePairs[i.val].1.val+spikePairs[i.val].2.val < 7 := by
  decide +kernel

private theorem pairs_distinct : ∀ a b : Fin 28, spikePairs[a.val] = spikePairs[b.val] → a = b := by
  decide +kernel

/-- Twenty-eight histories beyond the outer-line lower bound at each
    Life age `4*k+27`. The same suffix has isolated extra spikes at
    each early offset still visible to the observer. -/
theorem additive_lower (k : Nat) (encode : (Int → Bool) → α)
    (decode : α → (Int → Bool) → Nat → Response) (valid : Correct false (4*k+27) encode decode) :
    ∃ embed : Sum (Fin (2*(4*k+27)+1)) (Fin 28) → α, ∀ a b, embed a = embed b → a = b := by
  let t : Nat := 4*k+27
  let short (i : Fin 28) : FrontContinuation.State (2*t) :=
    ⟨spikePairs[i.val].1.val,by have := spikePairs[i.val].1.isLt; dsimp [t]; omega⟩
  let atIndex (i : Fin 28) : Nat := spikePairs[i.val].2.val
  let extra (i : Fin 28) := spikeHistory k (short i).val (atIndex i)
  have room (i : Fin 28) : (short i).val+atIndex i < 7 := pairs_fit i
  have extraFits (i : Fin 28) : FrontContinuation.Fits (extra i) 0 (short i) :=
    spikeFits k (short i) (atIndex i) (by have := room i; omega)
  have bit {a b : Int → Bool} (same : encode a = encode b) (i : Nat) :
      (early false t a i).2 = (early false t b i).2 := by
    have eq := (valid a blankFuture i).symm.trans (by rw [same,valid b blankFuture i])
    exact congrArg Prod.snd eq
  have across (a : FrontContinuation.State (2*t)) (b : Fin 28)
      (same : encode (canonical a.val) = encode (extra b)) : False := by
    have equal := suffix_eq false valid (FrontPair.basicPast a) (extraFits b) same
    subst a
    have bound := room b
    have eq := bit same (atIndex b)
    rw [canonical_early_dark k _ _ (by omega),spike_read k _ _ _ (by omega) (by omega)] at eq
    simp at eq
  refine ⟨fun i => encode (i.elim (fun s => canonical s.val) extra),?_⟩
  intro a b same
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (suffix_eq false valid (FrontPair.basicPast a) (FrontPair.basicPast b) same)
    | inr b => exact False.elim (across a b same)
  | inr a =>
    cases b with
    | inl b => exact False.elim (across b a same.symm)
    | inr b =>
      change encode (extra a) = encode (extra b) at same
      have eqCount := congrArg Fin.val (suffix_eq false valid (extraFits a) (extraFits b) same)
      have distinct := bit same (atIndex a)
      change (early false (4*k+27) (spikeHistory k (short a).val (atIndex a)) (atIndex a)).2 =
        (early false (4*k+27) (spikeHistory k (short b).val (atIndex b)) (atIndex a)).2 at distinct
      have after : atIndex a = atIndex b := by
        rw [spike_read k _ _ _ (by have := room a; omega) (by have := room a; omega),
          spike_read k _ _ _ (by have := room b; omega) (by have := room a; omega),decide_eq_true rfl] at distinct
        exact of_decide_eq_true distinct.symm
      exact congrArg Sum.inr (pairs_distinct a b (Prod.ext (Fin.ext eqCount) (Fin.ext after)))

end CVLab.FrontFifth.History

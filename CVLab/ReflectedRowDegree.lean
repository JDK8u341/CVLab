import CVLab.PolynomialInteractionDegree
import CVLab.UniformRows

namespace CVLab

/-- In a finite invariant list, an involution contributes mod two only
    at its fixed points. The list can contain any invariant predicate's support. -/
theorem parity_fixed_points {α : Type} [DecidableEq α] (mirror : α → α) (involutive : ∀ p, mirror (mirror p) = p)
    (points : List α) (unique : points.Nodup) (closed : ∀ p ∈ points, mirror p ∈ points) :
    points.length % 2 = (points.filter fun p => decide (mirror p = p)).length % 2 := by
  induction size : points.length using Nat.strongRecOn generalizing points with
  | ind length ih =>
    cases points with
    | nil => simp [← size]
    | cons p tail =>
      let fixed (x : α) := decide (mirror x = x)
      have noHead := (List.nodup_cons.mp unique).1
      have uniqueTail := (List.nodup_cons.mp unique).2
      simp only [List.length_cons] at size
      by_cases same : mirror p = p
      · have stable (x : α) (seen : x ∈ tail) : mirror x ∈ tail := by
          have no : mirror x ≠ p := by
            intro hits
            have prior := (involutive x).symm.trans (congrArg mirror hits)
            rw [same] at prior
            exact noHead (prior ▸ seen)
          exact (List.mem_cons.mp (closed x (List.mem_cons_of_mem _ seen))).resolve_left no
        have parity := ih tail.length (by omega) tail uniqueTail stable rfl
        simp only [List.filter_cons,decide_eq_true same,if_true,List.length_cons]
        omega
      · have mate := (List.mem_cons.mp (closed p List.mem_cons_self)).resolve_left same
        let rest := tail.erase (mirror p)
        have stable (x : α) (seen : x ∈ rest) : mirror x ∈ rest := by
          have old := List.mem_of_mem_erase seen
          have notMate : x ≠ mirror p := fun eq => uniqueTail.not_mem_erase (eq ▸ seen)
          have notHead : x ≠ p := fun eq => noHead (eq ▸ old)
          have away1 : mirror x ≠ p := fun eq => notMate ((involutive x).symm.trans (congrArg mirror eq))
          have away2 : mirror x ≠ mirror p := fun eq => notHead
            ((involutive x).symm.trans ((congrArg mirror eq).trans (involutive p)))
          have stays := (List.mem_cons.mp (closed x (List.mem_cons_of_mem _ old))).resolve_left away1
          exact (List.mem_erase_of_ne away2).mpr stays
        have noPair : mirror p ∉ tail.filter fixed := by
          intro seen
          have eq : mirror (mirror p) = mirror p := of_decide_eq_true (List.mem_filter.mp seen).2
          exact same (eq.symm.trans (involutive p))
        have filtered : rest.filter fixed = tail.filter fixed := by
          dsimp only [rest]
          rw [← List.erase_filter,List.erase_of_not_mem noPair]
        have restSize : rest.length = tail.length-1 := List.length_erase_of_mem mate
        have hasTail := List.length_pos_of_mem mate
        have parity := ih rest.length (by omega) rest (uniqueTail.sublist List.erase_sublist) stable rfl
        change rest.length % 2 = (rest.filter fixed).length % 2 at parity
        rw [filtered] at parity
        simp only [List.filter_cons,decide_eq_false same,Bool.false_eq_true,if_false,List.length_cons]
        rw [← size]
        change (tail.length+1) % 2 = (tail.filter fixed).length % 2
        omega

namespace UniformRows

def reflect (row : Signal) : Signal := fun y => row (-y)

theorem law_reflect (high a b c : Bool) : law high a b c = law high c b a := by
  cases high <;> cases a <;> cases b <;> cases c <;> decide +kernel

theorem tick_reflect (high : Bool) (row : Signal) : tick high (reflect row) = reflect (tick high row) := by
  funext y
  simp only [tick,reflect]
  rw [show -(y-1) = -y+1 by omega,show -(y+1) = -y-1 by omega]
  exact law_reflect _ _ _ _

theorem replay_reflect (high : Bool) (row : Signal) (time : Nat) :
    replay high time (reflect row) = reflect (replay high time row) := by
  induction time with
  | zero => rfl
  | succ t ih => simp only [replay,ih,tick_reflect]

def alternating (y : Int) : Bool := decide (y % 2 = 0)

theorem alternating_reflect : reflect alternating = alternating := by
  funext y
  simp only [reflect,alternating,decide_eq_decide]
  omega

theorem alternating_next (y : Int) : alternating (y+1) = !alternating y := by
  by_cases even : y % 2 = 0
  · simp [alternating,even,show (y+1) % 2 ≠ 0 by omega]
  · simp [alternating,even,show (y+1) % 2 = 0 by omega]

private theorem law_alternating (a : Bool) : law false (!a) a (!a) = a := by cases a <;> decide +kernel

theorem alternating_fixed : tick false alternating = alternating := by
  funext y
  simp only [tick,alternating_next]
  have previous := alternating_next (y-1)
  rw [show y-1+1 = y by omega] at previous
  rw [show alternating (y-1) = !alternating y by simp [previous]]
  exact law_alternating _

theorem replay_alternating (time : Nat) : replay false time alternating = alternating := by
  induction time with
  | zero => rfl
  | succ t ih => rw [replay,ih,alternating_fixed]

private theorem even_center (row : Signal) (symmetric : reflect row = row) (live : tick false row 0 = true) :
    row 0 = true ∧ row 1 = false := by
  have reflects := congrFun symmetric 1
  change row (-1) = row 1 at reflects
  change law false (row (-1)) (row 0) (row 1) = true at live
  rw [reflects] at live
  cases a : row 1 <;> cases b : row 0 <;> simp [law,lifeLaw,a,b] at live ⊢

private theorem persist (row : Signal) (symmetric : reflect row = row) (time : Nat)
    (live : replay false time row 0 = true) : ∀ s ≤ time, replay false s row 0 = true := by
  induction time with
  | zero => intro s le; rwa [show s = 0 by omega]
  | succ t ih =>
    intro s le
    by_cases now : s = t+1
    · exact now ▸ live
    · have mirrored := (replay_reflect false row t).symm
      rw [symmetric] at mirrored
      exact ih (even_center _ mirrored live).1 s (by omega)

private theorem law_forces (a b c : Bool) (different : a = !b) (keeps : law false a b c = b) :
    c = a := by
  cases a <;> cases b <;> cases c <;> simp [law,lifeLaw] at *

theorem symmetric_window (row : Signal) (symmetric : reflect row = row) (time : Nat)
    (live : replay false time row 0 = true) (distance : Nat) :
    ∀ age : Nat, distance+age ≤ time → replay false age row (distance : Int) = alternating (distance : Int) := by
  have stays := persist row symmetric time live
  induction distance using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => intro s le; exact stays s (by omega)
    | 1 =>
      intro s le
      have mirrored := (replay_reflect false row s).symm
      rw [symmetric] at mirrored
      exact (even_center _ mirrored (stays (s+1) (by omega))).2
    | d+2 =>
      intro s le
      have left := ih d (by omega) s (by omega)
      have center := ih (d+1) (by omega) s (by omega)
      have next := ih (d+1) (by omega) (s+1) (by omega)
      simp only [replay,tick,Int.natCast_add,Int.natCast_one] at next
      rw [show (d : Int)+1-1 = d by omega,left,
        show (d : Int)+1 = ((d+1 : Nat) : Int) by omega,center] at next
      have opposites : alternating (d : Int) = !alternating (d+1 : Nat) := by
        rw [show ((d+1 : Nat) : Int) = (d : Int)+1 by omega,alternating_next,Bool.not_not]
      have forced := law_forces _ _ _ opposites next
      have stride : alternating ((d+2 : Nat) : Int) = alternating (d : Int) := by
        rw [show ((d+2 : Nat) : Int) = ((d : Int)+1)+1 by omega,alternating_next,alternating_next,Bool.not_not]
      rw [stride]
      simpa only [Int.natCast_add,Int.natCast_one,Int.add_assoc] using forced

private theorem symmetric_initial (row : Signal) (symmetric : reflect row = row) (time : Nat)
    (live : replay false time row 0 = true) (y : Int) (lo : -(time : Int) ≤ y) (hi : y ≤ (time : Int)) :
    row y = alternating y := by
  have nonneg (x : Int) (low : 0 ≤ x) (high : x ≤ (time : Int)) : row x = alternating x := by
    have cast : (x.toNat : Int) = x := Int.toNat_of_nonneg low
    have known := symmetric_window row symmetric time live x.toNat 0 (by omega)
    rw [cast] at known
    exact known
  by_cases positive : 0 ≤ y
  · exact nonneg y positive hi
  · have h := nonneg (-y) (by omega) (by omega)
    have a := congrFun symmetric y
    have b := congrFun alternating_reflect y
    exact a.symm.trans (h.trans b)

def windowAddress (time : Nat) (i : Fin (2*time+1)) : Int := (i.val : Int)-(time : Int)

def fromWindow (time : Nat) (input : Fin (2*time+1) → Bool) : Signal := fun y =>
  if fit : 0 ≤ y+(time : Int) ∧ y+(time : Int) < ((2*time+1 : Nat) : Int) then
    input ⟨(y+(time : Int)).toNat,(Int.toNat_lt fit.1).mpr fit.2⟩
  else false

theorem fromWindow_read (time : Nat) (input : Fin (2*time+1) → Bool) (i : Fin (2*time+1)) :
    fromWindow time input (windowAddress time i) = input i := by
  have cast : windowAddress time i+(time : Int) = (i.val : Int) := by
    simp [windowAddress]
  have fit : 0 ≤ windowAddress time i+(time : Int) ∧
      windowAddress time i+(time : Int) < ((2*time+1 : Nat) : Int) := by
    have bounds := i.isLt
    omega
  rw [fromWindow,dif_pos fit]
  apply congrArg input
  apply Fin.ext
  simp [cast]

theorem windowAddress_onto (time : Nat) (y : Int) (lo : -(time : Int) ≤ y) (hi : y ≤ (time : Int)) :
    ∃ i : Fin (2*time+1), windowAddress time i = y := by
  have fit : 0 ≤ y+(time : Int) := by omega
  refine ⟨⟨(y+(time : Int)).toNat,?_⟩,?_⟩
  · have cast := Int.toNat_of_nonneg fit
    omega
  · simp [windowAddress,Int.toNat_of_nonneg fit]

theorem replay_local (high : Bool) (time : Nat) (a b : Signal) (y : Int)
    (agree : ∀ z, y-(time : Int) ≤ z → z ≤ y+(time : Int) → a z = b z) :
    replay high time a y = replay high time b y := by
  induction time generalizing y with
  | zero => exact agree y (by omega) (by omega)
  | succ s ih =>
    simp only [replay,tick]
    rw [ih (y-1) (fun z lo hi => agree z (by omega) (by omega)),
      ih y (fun z lo hi => agree z (by omega) (by omega)),
      ih (y+1) (fun z lo hi => agree z (by omega) (by omega))]

def windowReadout (high : Bool) (time : Nat) (input : Fin (2*time+1) → Bool) : Bool :=
  replay high time (fromWindow time input) 0

private theorem fromWindow_reflect (time : Nat) (input : Fin (2*time+1) → Bool) :
    fromWindow time (fun i => input i.rev) = reflect (fromWindow time input) := by
  funext y
  have both : (0 ≤ y+(time : Int) ∧ y+(time : Int) < ((2*time+1 : Nat) : Int)) ↔
      0 ≤ -y+(time : Int) ∧ -y+(time : Int) < ((2*time+1 : Nat) : Int) := by omega
  unfold reflect fromWindow
  by_cases fits : 0 ≤ y+(time : Int) ∧ y+(time : Int) < ((2*time+1 : Nat) : Int)
  · have flip := both.mp fits
    rw [dif_pos fits,dif_pos flip]
    apply congrArg input
    apply Fin.ext
    rw [Fin.val_rev]
    have atY := Int.toNat_of_nonneg fits.1
    have atOpp := Int.toNat_of_nonneg flip.1
    change 2*time+1-((y+(time : Int)).toNat+1) = (-y+(time : Int)).toNat
    omega
  · rw [dif_neg fits,dif_neg (fun h => fits (both.mpr h))]

def windowWord (high : Bool) (time : Nat) (word : BitVec (2*time+1)) : Bool :=
  windowReadout high time (OddSupport.readBits word)

/-- The only accepted input fixed by reflection is the restriction of
    the alternating configuration. All other accepted inputs pair off. -/
theorem life_window_odd (time : Nat) : (acceptingInputs (windowWord false time)).length % 2 = 1 := by
  let n := 2*time+1
  let accepts := acceptingInputs (windowWord false time)
  let mirror (a : Fin (2^n)) : Fin (2^n) :=
    (OddSupport.writeBits (fun i => OddSupport.readBits (BitVec.ofFin a) i.rev)).toFin
  have reflectedBits (a : Fin (2^n)) (i : Fin n) :
      OddSupport.readBits (BitVec.ofFin (mirror a)) i = OddSupport.readBits (BitVec.ofFin a) i.rev := by
    simp [mirror,BitVec.ofFin_toFin,OddSupport.readBits_writeBits]
  have injective (a b : Fin (2^n))
      (eq : ∀ i : Fin n, OddSupport.readBits (BitVec.ofFin a) i = OddSupport.readBits (BitVec.ofFin b) i) :
      a = b := by
    have same := congrArg OddSupport.writeBits (funext eq)
    simp only [OddSupport.writeBits_readBits] at same
    exact congrArg BitVec.toFin same
  have twice (a : Fin (2^n)) : mirror (mirror a) = a :=
    injective _ _ (fun i => by rw [reflectedBits,reflectedBits,Fin.rev_rev])
  have reflecting (a : Fin (2^n)) :
      fromWindow time (OddSupport.readBits (BitVec.ofFin (mirror a))) =
        reflect (fromWindow time (OddSupport.readBits (BitVec.ofFin a))) := by
    rw [show OddSupport.readBits (BitVec.ofFin (mirror a)) = _ from funext (reflectedBits a)]
    exact fromWindow_reflect ..
  have invariant (a : Fin (2^n)) : windowWord false time (BitVec.ofFin (mirror a)) =
      windowWord false time (BitVec.ofFin a) := by
    unfold windowWord windowReadout
    rw [reflecting,replay_reflect]
    rfl
  have closed (a : Fin (2^n)) (seen : a ∈ accepts) : mirror a ∈ accepts := by
    have kept := (List.mem_filter.mp seen).2
    exact List.mem_filter.mpr ⟨mem_finRange _,(invariant a).trans kept⟩
  have distinct : accepts.Nodup := (finRange_distinct _).filter _
  have parity := parity_fixed_points mirror twice accepts distinct closed
  let fixed := accepts.filter fun a => decide (mirror a = a)
  let bits (i : Fin n) := alternating (windowAddress time i)
  let canonical := (OddSupport.writeBits bits).toFin
  have canonicalRead (i : Fin n) : OddSupport.readBits (BitVec.ofFin canonical) i = bits i :=
    OddSupport.readBits_writeBits ..
  have member : canonical ∈ fixed := by
    have acceptsCanonical : windowWord false time (BitVec.ofFin canonical) = true := by
      unfold windowWord windowReadout
      rw [replay_local false time (fromWindow time (OddSupport.readBits (BitVec.ofFin canonical))) alternating 0
        (fun y low high => by
          obtain ⟨i,rfl⟩ := windowAddress_onto time y (by omega) (by omega)
          rw [fromWindow_read,canonicalRead]),replay_alternating]
      rfl
    have canonFixed : mirror canonical = canonical := by
      apply injective
      intro i
      rw [reflectedBits,canonicalRead,canonicalRead]
      have mirrorAddr : windowAddress time i.rev = -windowAddress time i := by
        unfold windowAddress
        rw [Fin.val_rev]
        have bound := i.isLt
        dsimp [n] at *
        omega
      change alternating (windowAddress time i.rev) = alternating (windowAddress time i)
      rw [mirrorAddr]
      exact congrFun alternating_reflect _
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_finRange _,acceptsCanonical⟩,decide_eq_true canonFixed⟩
  have only (a : Fin (2^n)) (seen : a ∈ fixed) : a = canonical := by
    obtain ⟨accepted,isFixed⟩ := List.mem_filter.mp seen
    have eq : mirror a = a := of_decide_eq_true isFixed
    have symmetric := (reflecting a).symm
    rw [eq] at symmetric
    have live : windowWord false time (BitVec.ofFin a) = true := (List.mem_filter.mp accepted).2
    apply injective
    intro i
    rw [canonicalRead,← fromWindow_read time (OddSupport.readBits (BitVec.ofFin a)) i]
    apply symmetric_initial _ symmetric time live
    all_goals
      unfold windowAddress
      have bound := i.isLt
      dsimp [n] at *
      omega
  have low := List.length_pos_of_mem member
  have high := nodup_length_of_subset fixed [canonical] (distinct.filter _)
    (fun a h => List.mem_singleton.mpr (only a h))
  have length : fixed.length = 1 := Nat.le_antisymm (show fixed.length ≤ 1 from high) low
  change accepts.length % 2 = fixed.length % 2 at parity
  rw [length] at parity
  exact parity

/-- At every generation the Life row readout has the largest possible
    interaction degree on its finite light cone. -/
theorem life_window_degree (time : Nat) : BooleanInteraction.ExactDegree (2*time+1) (windowReadout false time) := by
  constructor
  · refine .generator ⟨List.finRange _,by simp,?_⟩
    intro a b equal
    exact congrArg (windowReadout false time) (funext fun i => equal i (mem_finRange _))
  · intro d less
    have lower := OddSupport.odd_support_degree_lower (windowWord false time) (life_window_odd time) less
    have reads (inputs : Fin (2*time+1) → Bool) : OddSupport.readBits (OddSupport.writeBits inputs) = inputs :=
      funext (OddSupport.readBits_writeBits inputs)
    simpa only [windowWord,reads] using lower

theorem life_window_affine_bits (time m : Nat) (encode : BitVec (2*time+1) → BitVec m)
    (affine : ∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0)
    (decode : BitVec m → Bool) (reads : ∀ w, decode (encode w) = windowWord false time w) :
    2*time+1 ≤ m :=
  odd_support_affine_readout_lower _ (life_window_odd time) encode affine decode reads

private theorem replay_translate (high : Bool) (time : Nat) (row : Signal) (shift : Int) :
    replay high time (fun y => row (shift+y)) = fun y => replay high time row (shift+y) := by
  induction time with
  | zero => rfl
  | succ t ih =>
    funext y
    simp only [replay,ih,tick]
    rw [show shift+(y-1) = shift+y-1 by omega,show shift+(y+1) = shift+y+1 by omega]

theorem replay_window (high : Bool) (time : Nat) (row : Signal) (center : Int) :
    replay high time row center =
      windowReadout high time (fun i => row (center+windowAddress time i)) := by
  unfold windowReadout
  have same := congrFun (replay_translate high time row center) 0
  rw [Int.add_zero] at same
  rw [← same]
  apply replay_local high time _ _ 0
  intro y lo hi
  obtain ⟨i,rfl⟩ := windowAddress_onto time y (by omega) (by omega)
  rw [fromWindow_read]

theorem life_planar_row_degree (time : Nat) (p : Point) :
    BooleanInteraction.ExactDegree (2*time+1) (fun row : Signal => evolve life time (place row) p) := by
  have equal : (fun row : Signal => evolve life time (place row) p) =
      (fun row => windowReadout false time (fun i => row (p.2+windowAddress time i))) := by
    funext row
    rw [show evolve life time (place row) = place (replay false time row) from replay_exact false row time]
    exact replay_window false time row p.2
  rw [equal]
  apply BooleanInteraction.exact_reindex _ _ (life_window_degree time)
  intro a b eq
  apply Fin.ext
  simp only [windowAddress] at eq
  omega

end UniformRows
end CVLab

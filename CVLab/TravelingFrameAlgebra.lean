import CVLab.TravelingReturnClock

namespace CVLab.TravelingFrameAlgebra

open TravelingReturnClock (run phase displacement)

/-- A spatial translation and a signed clock, both in absolute coordinates. -/
structure Frame where
  offset : Point
  clock : Int
  deriving DecidableEq, Repr

def compose (f g : Frame) : Frame := ⟨add f.offset g.offset, f.clock+g.clock⟩

def normal (P : Nat) (v : Point) (f : Frame) : Frame :=
  ⟨add f.offset (displacement v (f.clock / (P : Int))), f.clock % (P : Int)⟩

def act (rule : Rule) (P : Nat) (v : Point) (f : Frame) (c : Config) : Config :=
  shift f.offset (run rule P v f.clock c)

theorem normal_bounds (P : Nat) (positive : 0 < P) (v : Point) (f : Frame) :
    0 ≤ (normal P v f).clock ∧ (normal P v f).clock < (P : Int) :=
  ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

theorem normal_idempotent (P : Nat) (positive : 0 < P) (v : Point) (f : Frame) :
    normal P v (normal P v f) = normal P v f := by
  let g := normal P v f
  change normal P v g = g
  have ⟨lo,hi⟩ := normal_bounds P positive v f
  change 0 ≤ g.clock at lo
  change g.clock < (P : Int) at hi
  simp [normal,Int.ediv_eq_zero_of_lt lo hi,Int.emod_eq_of_lt lo hi,displacement,add]

/-- Arithmetic normalization commutes with repeated binary composition,
    independently of the underlying configuration. -/
theorem normal_compose (P : Nat) (positive : 0 < P) (v : Point) (f g : Frame) :
    normal P v (compose (normal P v f) (normal P v g)) = normal P v (compose f g) := by
  let p : Int := ↑P
  have pos : 0 < p := by dsimp [p]; omega
  have expand : f.clock+g.clock =
      (f.clock/p+g.clock/p)*p + (f.clock%p+g.clock%p) := by
    rw [Int.add_mul]
    have hf := Int.ediv_add_emod' f.clock p
    have hg := Int.ediv_add_emod' g.clock p
    omega
  have q : (f.clock+g.clock)/p = f.clock/p+g.clock/p+(f.clock%p+g.clock%p)/p := by
    conv => lhs; rw [expand]
    exact Int.mul_add_ediv_right _ _ (by omega)
  change Frame.mk (add (add (add f.offset (displacement v (f.clock/p))) (add g.offset (displacement v (g.clock/p))))
      (displacement v ((f.clock%p + g.clock%p)/p))) ((f.clock%p + g.clock%p)%p) =
    Frame.mk (add (add f.offset g.offset) (displacement v ((f.clock+g.clock)/p))) ((f.clock+g.clock)%p)
  rw [q,Int.add_emod f.clock g.clock p]
  congr 1
  apply Prod.ext <;> simp only [add,displacement,Int.add_mul,Prod.fst,Prod.snd] <;> omega

private theorem add_comm (a b : Point) : add a b = add b a := by
  apply Prod.ext <;> simp [add,Int.add_comm]

private theorem run_shift (rule : Rule) (P : Nat) (v : Point) (z : Int) (p : Point) (c : Config) :
    run rule P v z (shift p c) = shift p (run rule P v z c) := by
  unfold run
  rw [evolve_shift,← shift_add,← shift_add]
  rw [add_comm]

theorem act_compose (rule : Rule) {P : Nat} {v : Point} {c : Config}
    (positive : 0 < P) (cert : returns rule P v c) (f g : Frame) :
    act rule P v (compose f g) c = act rule P v g (act rule P v f c) := by
  unfold act compose
  simp only
  rw [run_shift,TravelingReturnClock.run_add rule positive cert,← shift_add]
  rw [add_comm]

theorem act_returns (rule : Rule) {P : Nat} {v : Point} {c : Config}
    (positive : 0 < P) (cert : returns rule P v c) (f : Frame) :
    returns rule P v (act rule P v f c) := by
  unfold act returns
  rw [evolve_shift,TravelingReturnClock.run_returns rule positive cert,← shift_add,← shift_add]
  rw [add_comm]

/-- Compile a frame to one offset and a bounded physical evolution. This
    equality is valid for any input oracle because both sides use the same
    quotient and remainder. -/
theorem act_formula (rule : Rule) (P : Nat) (v : Point) (f : Frame) (c : Config) :
    act rule P v f c = shift (normal P v f).offset (evolve rule (normal P v f).clock.toNat c) := by
  unfold act run
  rw [← shift_add]
  rfl

theorem same_normal (rule : Rule) (P : Nat) (v : Point) (f g : Frame) (c : Config)
    (eq : normal P v f = normal P v g) : act rule P v f c = act rule P v g c := by
  rw [act_formula,act_formula,eq]

def identity : Frame := ⟨(0,0),0⟩

/-- Accumulate offsets and signed clocks first. Only the final sum requires
    division or translation by the drift. -/
def fuse (P : Nat) (v : Point) (frames : List Frame) : Frame :=
  normal P v (frames.foldl compose identity)

private theorem fold_act (rule : Rule) {P : Nat} {v : Point} {c : Config}
    (positive : 0 < P) (cert : returns rule P v c) (frames : List Frame) (start : Frame) :
    act rule P v (frames.foldl compose start) c =
      frames.foldl (fun x f => act rule P v f x) (act rule P v start c) := by
  induction frames generalizing start with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.foldl_cons,ih,act_compose rule positive cert]

theorem fuse_act (rule : Rule) {P : Nat} {v : Point} {c : Config}
    (positive : 0 < P) (cert : returns rule P v c) (frames : List Frame) :
    shift (fuse P v frames).offset (evolve rule (fuse P v frames).clock.toNat c) =
      frames.foldl (fun x f => act rule P v f x) c := by
  rw [fuse,← act_formula,fold_act rule positive cert]
  have init : act rule P v identity c = c := by
    funext z
    simp [act,identity,TravelingReturnClock.run_zero,shift,sub]
  rw [init]

private theorem return_from_overlap (a b : Point) (x y : Config)
    (same : shift a x = shift b y) : y = shift (sub a b) x := by
  funext p
  have atSite := congrFun same (add p b)
  have left : sub (add p b) a = sub p (sub a b) := by apply Prod.ext <;> simp [add,sub] <;> omega
  have right : sub (add p b) b = p := by apply Prod.ext <;> simp [add,sub]
  simpa only [shift,left,right] using atSite.symm

private theorem cancel_lower (rule : Rule) {P : Nat} {v : Point} {c : Config}
    (positive : 0 < P) (cert : returns rule P v c) (a b : Point) (k j : Nat)
    (order : k ≤ j) (same : shift a (evolve rule k c) = shift b (evolve rule j c)) :
    shift a c = shift b (evolve rule (j-k) c) := by
  have undo := congrArg (run rule P v (-(k : Int))) same
  rw [run_shift,run_shift,← TravelingReturnClock.run_nat rule positive cert k,
    ← TravelingReturnClock.run_nat rule positive cert j,TravelingReturnClock.run_reverse rule positive cert,
    ← TravelingReturnClock.run_add rule positive cert] at undo
  have dt : (j : Int) + -(k : Int) = ↑(j-k : Nat) := by omega
  rwa [dt,TravelingReturnClock.run_nat rule positive cert] at undo

/-- Spatial rigidity and absence of shorter translated returns make the
    normalized parameters observable from the entire plane. -/
theorem act_eq_iff_normal_eq (rule : Rule) {period : Nat} {drift : Point} {c : Config}
    (positive : 0 < period) (cert : returns rule period drift c)
    (rigid : ∀ a b : Point, shift a c = shift b c → a = b)
    (minimal : ∀ k, 0 < k → k < period → ¬ ∃ d, returns rule k d c) (f g : Frame) :
    act rule period drift f c = act rule period drift g c ↔ normal period drift f = normal period drift g := by
  constructor
  · intro same
    let x := normal period drift f
    let y := normal period drift g
    let k := x.clock.toNat
    let j := y.clock.toNat
    have hx := normal_bounds period positive drift f
    have hy := normal_bounds period positive drift g
    change 0 ≤ x.clock ∧ x.clock < period at hx
    change 0 ≤ y.clock ∧ y.clock < period at hy
    rw [act_formula,act_formula] at same
    change shift x.offset (evolve rule k c) = shift y.offset (evolve rule j c) at same
    have exclude (a b : Point) (u v : Nat) (lt : u < v) (small : v < period)
        (hit : shift a (evolve rule u c) = shift b (evolve rule v c)) : False :=
      minimal (v-u) (by omega) (by omega)
        ⟨sub a b,return_from_overlap a b c _ (cancel_lower rule positive cert a b u v (by omega) hit)⟩
    have kb : k < period := by dsimp [k]; omega
    have jb : j < period := by dsimp [j]; omega
    have sameTime : k = j := by
      apply Nat.le_antisymm
      · exact Nat.le_of_not_gt (fun bad => exclude _ _ _ _ bad kb same.symm)
      · exact Nat.le_of_not_gt (fun bad => exclude _ _ _ _ bad jb same)
    have sameOrigin := cancel_lower rule positive cert _ _ _ _ (Nat.le_of_eq sameTime) same
    rw [← sameTime,Nat.sub_self] at sameOrigin
    have offsets := rigid _ _ sameOrigin
    have clocks : x.clock = y.clock := by dsimp [k,j] at sameTime; omega
    change x = y
    rcases x with ⟨_,_⟩; rcases y with ⟨_,_⟩
    simp_all
  · exact same_normal rule period drift f g c

end CVLab.TravelingFrameAlgebra

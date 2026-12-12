import CVLab.FrontSixthNaturalGraph
import CVLab.FrontSixthDisplacement

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Multiplicity

open SharedProgram
open FrontFifth.History.OrdinalActionProgram (Kind)
open Graph (Value)
open NaturalGraph (runWidth runPlaced runRelative)
open Dense
open Universal (distance)

variable {Γ : List Kind}

private def mapValue (f : α → β) : (k : Kind) → Value α k → Value β k
  | .action,x => f x
  | .history,_ | .response,_ => ()

def mapEnv (f : α → β) : {Γ : List Kind} → Env (Value α) Γ → Env (Value β) Γ
  | _,.nil => .nil
  | k::_,.cons x xs => .cons (mapValue f k x) (mapEnv f xs)

theorem lookup_map (f : α → β) (env : Env (Value α) Γ) (r : Ref Γ .action) :
    (mapEnv f env).lookup r = f (env.lookup r) := by
  induction env with
  | nil => nomatch r
  | cons _ _ ih => cases r with
    | here => rfl
    | there r => exact ih r

/-- A single traversal stores the constant part and the number of
    occurrences of the distinguished action in each expanded value. -/
structure Affine where
  constant : Nat
  uses : Nat
  deriving Repr, DecidableEq

def fixed (n : Nat) : Affine := ⟨n,0⟩
def add (x y : Affine) : Affine := ⟨x.constant+y.constant,x.uses+y.uses⟩
def Affine.atWidth (a : Affine) (w : Nat) := a.constant + a.uses*w

/-- The head slot is the only variable. Other action slots retain their
    identities even when their given widths agree. -/
def measure (graph : Program (ActionProgram.Op high t) (.action :: Γ) .action)
    (widths : Env (Value Nat) Γ) : Affine :=
  graph.eval (Value := Value Affine) (s := .action) (Graph.project (fun _ n => fixed n) add)
    (.cons (s := .action) (Affine.mk 0 1) (mapEnv fixed widths))

theorem width_eq (graph : Program (ActionProgram.Op high t) (.action :: Γ) .action)
    (widths : Env (Value Nat) Γ) (w : Nat) :
    runWidth graph (.cons w widths) = (measure graph widths).atWidth w := by
  refine Graph.simulate (fun n a => n = a.atWidth w) (fun _ n => n) Nat.add
    (fun _ n => fixed n) add ?_ ?_ graph (.cons w widths) (.cons (s := .action) (Affine.mk 0 1) (mapEnv fixed widths)) ?_
  · intro _ n
    simp [Affine.atWidth,fixed]
  · intro x y a b left right
    change x+y = (add a b).atWidth w
    rw [left,right]
    simp only [Affine.atWidth,add,Nat.add_mul]
    omega
  · intro k r
    cases k with
    | action =>
      cases r with
      | here => simp [Graph.related,Env.lookup,Affine.atWidth]
      | there r =>
        change widths.lookup r = ((mapEnv fixed widths).lookup r).atWidth w
        rw [lookup_map]
        simp [Affine.atWidth,fixed]
    | history | response => trivial

theorem span_eq (graph : Program (ActionProgram.Op high t) (.action :: Γ) .action)
    (inputs : Env (Value Input) Γ) (a : Input) :
    FrontStream.span (Graph.expand graph (.cons a inputs)) =
      (measure graph (mapEnv FrontStream.span inputs)).atWidth (FrontStream.span a) := by
  rw [← width_eq]
  apply Eq.symm
  exact NaturalGraph.runWidth_exact graph _ _ (lookup_map FrontStream.span (.cons (s := .action) a inputs))

theorem placed_width (graph : Program (ActionProgram.Op high t) Γ .action)
    (codes : Env (Value Nat) Γ) :
    distance (runPlaced graph codes) = runWidth graph (mapEnv distance codes) := by
  refine Graph.simulate (fun x n => distance x = n) (fun bit n => Layout.compile [⟨bit,n⟩])
    Layout.append (fun _ n => n) Nat.add ?_ ?_ graph codes (mapEnv distance codes) ?_
  · intro bit n
    exact Layout.compile_span [⟨bit,n⟩]
  · intro x y u v a b
    rw [Universal.distance_append,a,b]
    rfl
  · intro k r
    cases k with
    | action => exact (lookup_map distance codes r).symm
    | history | response => trivial

/-- The fixed environment now consists of placed codes, not lengths. -/
def plan (graph : Program (ActionProgram.Op high t) (.action :: Γ) .action)
    (codes : Env (Value Nat) Γ) := measure graph (mapEnv distance codes)

theorem plan_eq (graph : Program (ActionProgram.Op high t) (.action :: Γ) .action)
    (codes : Env (Value Nat) Γ) (x : Nat) :
    distance (runPlaced graph (.cons x codes)) = (plan graph codes).atWidth (distance x) := by
  rw [placed_width]
  exact width_eq graph _ _

/-- Direct inversion, including the unused-slot case. The exact equality
    check excludes both a negative difference and any nonzero remainder. -/
def Affine.solve? (a : Affine) (z target : Nat) : Option Nat :=
  if a.uses = 0 then
    if a.constant = target then some (Universal.minimalLayout z) else none
  else
    let w := (target-a.constant)/a.uses
    if a.atWidth w = target then Universal.lift? z w else none

theorem Affine.unique (a : Affine) (used : 0 < a.uses) {x y : Nat}
    (same : Universal.forget x = Universal.forget y)
    (eq : a.atWidth (distance x) = a.atWidth (distance y)) : x = y :=
  Universal.joint_injective same (Nat.mul_left_cancel used (Nat.add_left_cancel eq))

theorem Affine.sound (a : Affine) (hit : a.solve? z target = some x) :
    Universal.forget x = z ∧ a.atWidth (distance x) = target := by
  unfold solve? at hit
  split at hit
  · rename_i zero
    split at hit
    · rename_i eq
      obtain rfl := Option.some.inj hit
      exact ⟨Universal.forget_minimal z,by simp [atWidth,zero,eq]⟩
    · contradiction
  · dsimp only at hit
    split at hit
    · rename_i good
      obtain ⟨act,len⟩ := (Universal.lift_some _ _ _).mp hit
      exact ⟨act,len.symm ▸ good⟩
    · contradiction

theorem Affine.complete (a : Affine) (used : 0 < a.uses)
    (act : Universal.forget x = z) (len : a.atWidth (distance x) = target) :
    a.solve? z target = some x := by
  have width : (target-a.constant)/a.uses = distance x := by
    rw [← len,atWidth,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ used]
  simp only [solve?,if_neg (Nat.ne_of_gt used),width,if_pos len]
  exact (Universal.lift_some _ _ _).mpr ⟨act,rfl⟩

theorem Affine.exact (a : Affine) (z target : Nat) :
    (a.solve? z target).isSome ↔
      ∃ x, Universal.forget x = z ∧ a.atWidth (distance x) = target := by
  rw [Option.isSome_iff_exists]
  refine ⟨fun ⟨_,hit⟩ => ⟨_,a.sound hit⟩,?_⟩
  rintro ⟨x,act,len⟩
  by_cases zero : a.uses = 0
  · simp only [atWidth,zero,Nat.zero_mul,Nat.add_zero] at len
    exact ⟨Universal.minimalLayout z,by simp [solve?,zero,len]⟩
  · exact ⟨x,a.complete (by omega) act len⟩

def solve? (graph : Program (ActionProgram.Op high t) (.action :: Γ) .action)
    (codes : Env (Value Nat) Γ) (z target : Nat) := (plan graph codes).solve? z target

theorem solve_exact (graph : Program (ActionProgram.Op high t) (.action :: Γ) .action)
    (codes : Env (Value Nat) Γ) (z target : Nat) :
    (solve? graph codes z target).isSome ↔
      ∃ x, Universal.forget x = z ∧ distance (runPlaced graph (.cons x codes)) = target := by
  simp only [solve?,Affine.exact,plan_eq]

theorem solve_sound (graph : Program (ActionProgram.Op high t) (.action :: Γ) .action)
    (codes : Env (Value Nat) Γ) (hit : solve? graph codes z target = some x) :
    Universal.forget x = z ∧ distance (runPlaced graph (.cons x codes)) = target := by
  rw [plan_eq]
  exact (plan graph codes).sound hit

/-- Applying a witness gives exactly the requested placement of the
    unchanged relative output, even for an unused variable. -/
theorem solve_output (graph : Program (ActionProgram.Op high t) (.action :: Γ) .action)
    (codes : Env (Value Nat) Γ) (hit : solve? graph codes z target = some x) :
    Universal.lift? (runRelative graph (.cons z (mapEnv Universal.forget codes))) target =
      some (runPlaced graph (.cons x codes)) := by
  obtain ⟨act,len⟩ := solve_sound graph codes hit
  apply (Universal.lift_some _ _ _).mpr
  refine ⟨?_,len⟩
  subst z
  exact (NaturalGraph.run_forget graph (.cons x codes) _
    (lookup_map Universal.forget (.cons (s := .action) x codes))).symm

/-- The image is an arithmetic progression starting at the shortest
    legal realization. It collapses to one point for a fixed-width action
    or a zero multiplicity. -/
theorem Affine.image (a : Affine) (z target : Nat) :
    (a.solve? z target).isSome ↔ ∃ d : Nat,
      target = a.atWidth (Universal.locate z) + a.uses*d ∧
      (Open.IsOpen (Universal.restore z).width (Universal.restore z).form → d = 0) := by
  have lo : (shortest (Universal.restore z)).width = Universal.locate z := by
    rw [shortest_width,Universal.restore_min,Universal.restore_width]
  rw [a.exact]
  constructor
  · rintro ⟨x,act,rfl⟩
    have fits := (Universal.lift_some_iff z (distance x)).mp
      (Option.isSome_iff_exists.mpr ⟨x,(Universal.lift_some _ _ _).mpr ⟨act,rfl⟩⟩)
    rw [name_fits_iff,lo,Universal.restore_width] at fits
    refine ⟨distance x - Universal.locate z,?_,fun openTip => Nat.sub_eq_zero_of_le
      (Nat.le_of_eq (fits.2 openTip))⟩
    rw [atWidth,atWidth,Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le fits.1]
  · rintro ⟨d,goal,locked⟩
    have fits : (name (Universal.restore z)).Fits (Universal.locate z+d) := by
      rw [name_fits_iff,lo]
      exact ⟨Nat.le_add_right _ _,fun opened => by rw [locked opened,Nat.add_zero,Universal.restore_width]⟩
    obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp ((Universal.lift_some_iff _ _).mpr fits)
    obtain ⟨act,len⟩ := (Universal.lift_some _ _ _).mp hit
    refine ⟨x,act,?_⟩
    rw [len,goal,atWidth,atWidth,Nat.mul_add,Nat.add_assoc]

theorem graph_image (graph : Program (ActionProgram.Op high t) (.action :: Γ) .action)
    (codes : Env (Value Nat) Γ) (z target : Nat) :
    (∃ x, Universal.forget x = z ∧ distance (runPlaced graph (.cons x codes)) = target) ↔
      ∃ d : Nat, target = (plan graph codes).atWidth (Universal.locate z) +
        (plan graph codes).uses*d ∧
        (Open.IsOpen (Universal.restore z).width (Universal.restore z).form → d = 0) := by
  rw [← solve_exact,solve?,Affine.image]

theorem width_double (high : Bool) (t e w : Nat) (widths : Env (Value Nat) Γ) :
    runWidth (ActionProgram.double high t e) (.cons w widths) = 2^e*w := by
  induction e generalizing Γ w with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; rfl
  | succ e ih =>
    change runWidth (ActionProgram.double high t e) (.cons (w+w) (.cons (s := .action) w widths)) = _
    rw [ih,Nat.pow_succ,Nat.mul_assoc,Nat.two_mul]

/-- A shared doubling chain has e instructions and two references at
    each instruction, but doubles the displacement stride at each step. -/
theorem measure_double (high : Bool) (t e : Nat) (widths : Env (Value Nat) Γ) :
    measure (ActionProgram.double high t e) widths = ⟨0,2^e⟩ := by
  have zero := width_double high t e 0 widths
  have one := width_double high t e 1 widths
  rw [width_eq] at zero one
  cases val : measure (ActionProgram.double high t e) widths with
  | mk b k =>
    simp only [val,Affine.atWidth,Nat.mul_zero,Nat.add_zero,Nat.mul_one] at zero one
    simp only [Affine.mk.injEq]
    omega

theorem double_image (high : Bool) (t e z target : Nat)
    (stretch : ¬ Open.IsOpen (Universal.restore z).width (Universal.restore z).form) :
    (∃ x, Universal.forget x = z ∧
      distance (runPlaced (ActionProgram.double high t e) (.cons x .nil)) = target) ↔
      ∃ d : Nat, target = 2^e * (Universal.locate z+d) := by
  rw [graph_image]
  simp only [plan,measure_double,Affine.atWidth,Nat.zero_add,stretch,false_implies,and_true,Nat.mul_add]

/-- The same concatenation primitive, now reading two distinct slots. -/
def independent (high : Bool) (t : Nat) :
    Program (ActionProgram.Op high t) [.action,.action] .action :=
  .node .concat (.cons .here (.cons (.there .here) .nil)) (.ret .here)

theorem relative_equal (high : Bool) (t z : Nat) :
    runRelative (independent high t) (.cons z (.cons z .nil)) =
      runRelative (ActionProgram.double high t 1) (.cons z .nil) := rfl

theorem independent_image (high : Bool) (t z target : Nat)
    (stretch : ¬ Open.IsOpen (Universal.restore z).width (Universal.restore z).form) :
    (∃ x y, Universal.forget x = z ∧ Universal.forget y = z ∧
      distance (runPlaced (independent high t) (.cons x (.cons y .nil))) = target) ↔
      2*Universal.locate z ≤ target := by
  have width (x y : Nat) :
      distance (runPlaced (independent high t) (.cons x (.cons y .nil))) = distance x + distance y :=
    Universal.distance_append x y
  constructor
  · rintro ⟨x,y,xa,ya,len⟩
    have left := Universal.locate_le x
    have right := Universal.locate_le y
    rw [xa] at left
    rw [ya] at right
    rw [width] at len
    omega
  · intro large
    have fits : (name (Universal.restore z)).Fits (target-Universal.locate z) := by
      rw [name_fits_iff,shortest_width,Universal.restore_min]
      exact ⟨by rw [Universal.restore_width]; omega,fun opened => (stretch opened).elim⟩
    obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp ((Universal.lift_some_iff _ _).mpr fits)
    obtain ⟨act,len⟩ := (Universal.lift_some _ _ _).mp hit
    refine ⟨x,Universal.minimalLayout z,act,Universal.forget_minimal z,?_⟩
    rw [width,len,Universal.distance_minimal]
    omega

/-- Although the relative output codes agree, merging the two independent
    inputs into one shared slot removes the first odd extension. -/
theorem sharing_gap (high : Bool) (t z : Nat)
    (stretch : ¬ Open.IsOpen (Universal.restore z).width (Universal.restore z).form) :
    let target := 2*Universal.locate z + 1
    (∃ x y, Universal.forget x = z ∧ Universal.forget y = z ∧
      distance (runPlaced (independent high t) (.cons x (.cons y .nil))) = target) ∧
    ¬ ∃ x, Universal.forget x = z ∧
      distance (runPlaced (ActionProgram.double high t 1) (.cons x .nil)) = target := by
  dsimp only
  rw [independent_image _ _ _ _ stretch,double_image _ _ _ _ _ stretch]
  exact ⟨by omega,fun ⟨d,eq⟩ => by rw [Nat.pow_one] at eq; omega⟩

private def bound (limit : Nat) : (k : Kind) → Value Affine k → Prop
  | .action,x => x.uses ≤ limit
  | .history,_ | .response,_ => True

private theorem eval_bound (graph : Program (ActionProgram.Op high t) Γ k)
    (env : Env (Value Affine) Γ) (limit : Nat)
    (ok : ∀ r : Ref Γ .action, (env.lookup r).uses ≤ limit) :
    bound (2^graph.nodes*limit) k
      (graph.eval (Value := Value Affine) (Graph.project (fun _ n => fixed n) add) env) := by
  induction graph generalizing limit with
  | @ret _ s r =>
    cases s with
    | action =>
      change (env.lookup r).uses ≤ 2^0*limit
      simpa using ok r
    | history | response => trivial
  | node op args body ih =>
    have size : (Program.node op args body).nodes = body.nodes+1 := rfl
    rw [size,Nat.pow_succ,Nat.mul_assoc,Program.eval]
    apply ih
    intro r
    cases r with
    | there old => exact Nat.le_trans (ok old) (by omega)
    | here =>
      cases op with
      | block =>
        cases args
        exact Nat.zero_le _
      | concat =>
        obtain _ | ⟨a,_ | ⟨b,tail⟩⟩ := args
        cases tail
        change (env.lookup a).uses + (env.lookup b).uses ≤ 2*limit
        rw [Nat.two_mul]
        exact Nat.add_le_add (ok a) (ok b)

/-- Multiplicity needs at most one more bit than the instruction count.
    The doubling chain attains the exponential bound. -/
theorem uses_le (graph : Program (ActionProgram.Op high t) (.action :: Γ) .action)
    (widths : Env (Value Nat) Γ) : (measure graph widths).uses ≤ 2^graph.nodes := by
  rw [← Nat.mul_one (2^graph.nodes)]
  apply eval_bound graph (.cons (s := .action) (Affine.mk 0 1) (mapEnv fixed widths))
  intro r
  cases r with
  | here => exact Nat.le_refl _
  | there old =>
    change ((mapEnv fixed widths).lookup old).uses ≤ 1
    rw [lookup_map]
    exact Nat.zero_le _

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Multiplicity

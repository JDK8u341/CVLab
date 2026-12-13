import CVLab.FrontSixthMaskBalanced
import CVLab.FrontSixthMaskProbeUpper

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

open ContiguousSeam.CountTransfer (Pair edgeBits)
open Universal (RightZero locate)

namespace Engine

open Priority.Code (route)

/-- Balanced compilation from an explicit mask. For long regular
    descriptions, use run, sparse or direct without expanding it. -/
def literal (m : List Bool) : Engine :=
  balanced (m.map fun b => run b 1)

theorem literal_models (m : List Bool) : (literal m).Models m := by
  have h := balanced_map (items := m) (pack := fun b => run b 1)
    (spec := fun b => [b]) (fun b _ => run_models b 1)
  simpa only [literal,← List.flatMap_def,List.flatMap_singleton'] using h

variable {u v : List Bool} {a b : Engine} {l r : Pair} {z : Nat}

theorem Models.no_route (x : a.Models u) (y : b.Models v) (l r : Pair) :
    route a.data.code b.data.code l r = none ↔
      ¬ (a.append b).data.accept l r = true := by
  rw [x.code,y.code,route,Priority.Code.lookup_rank,List.find?_eq_none,(x.append y).hit,
    table_append,ContiguousSeam.CountTransfer.read_join]
  simp only [Priority.mem_summary,Priority.Code.hit_rank,not_exists,not_and]

/-- The selected cut is read at the two shared indices in the actual
    canonical word for the entire chain. -/
theorem Models.route_answer (x : a.Models u) (y : b.Models v)
    (s : (a.append b).Answer l r) :
    route a.data.code b.data.code l r = some (edgeBits (fun i => (s.point i).1) a.data.len) := by
  cases h : route a.data.code b.data.code l r with
  | none => exact False.elim (((x.no_route y l r).mp h) s.accepted)
  | some c =>
    have hit : b.data.accept c r = true :=
      List.find?_some (p := fun d => Priority.Code.hit b.data.code d r) (a := c) h
    have picked : Priority.Code.pick a.data.code b.data.code l r = c := by
      change (route a.data.code b.data.code l r).getD _ = _
      rw [h]; rfl
    have left := (y.sound hit).1
    simp only [edgeBits,bits,Nat.zero_add] at left
    simp only [s.eq,edgeBits,Engine.append,Reader.append,picked,if_neg (Nat.lt_irrefl _),
      if_neg (show ¬ a.data.len+1 < a.data.len by omega),Nat.sub_self,Nat.add_sub_cancel_left,left]

theorem Models.route_physical (x : a.Models u) (y : b.Models v)
    (zero : RightZero z) (len : locate z = 8) (s : (a.append b).Answer l r) :
    (route a.data.code b.data.code l r).map (fun p => (8+p.1.toNat,8+p.2.toNat)) =
      some (FrontStream.span (s.input z a.data.len),FrontStream.span (s.input z (a.data.len+1))) := by
  rw [x.route_answer y s]
  simp only [Option.map,edgeBits,Answer.input,replay_width zero len]

theorem Models.route_none (x : a.Models u) (y : b.Models v)
    (zero : RightZero z) (len : locate z = 8) (l r : Pair) :
    route a.data.code b.data.code l r = none ↔ ¬ Physical z (u++v) l r := by
  rw [x.no_route y,(x.append y).exact zero len]

/-- The external observer can see failure or one pair, and never
    inspects the list of alternatives. -/
def observe (u v : List Bool) (l r : Pair) : Option Pair :=
  let a := literal u
  let b := literal v
  ((a.append b).solve l r).map fun s => edgeBits (fun i => (s.point i).1) a.data.len

theorem observe_eq (u v : List Bool) (l r : Pair) :
    observe u v l r = route (Priority.Code.rank u) (Priority.Code.rank v) l r := by
  have x := literal_models u
  have y := literal_models v
  rw [← x.code,← y.code]
  simp only [observe]
  cases h : ((literal u).append (literal v)).solve l r with
  | none =>
    symm
    apply (x.no_route y l r).mpr
    intro yes
    have good := (((literal u).append (literal v)).solve_iff l r).mpr yes
    rw [h] at good
    contradiction
  | some s => exact (x.route_answer y s).symm

/-- Compute actual raw inputs for the two shared slots, then measure
    their spans. For the compiled implementation use route instead. -/
def physicalRead (z : Nat) (u v : List Bool) (l r : Pair) : Option (Nat × Nat) :=
  let a := literal u
  let b := literal v
  ((a.append b).solve l r).map fun s =>
    (FrontStream.span (s.input z a.data.len),FrontStream.span (s.input z (a.data.len+1)))

def widths (p : Pair) : Nat × Nat := (8+p.1.toNat,8+p.2.toNat)

def asBits (w : Nat × Nat) : Pair := (decide (w.1 = 9),decide (w.2 = 9))

theorem widths_inverse (p : Option Pair) : (p.map widths).map asBits = p := by
  rcases p with _|⟨x,y⟩
  · rfl
  · cases x <;> cases y <;> rfl

theorem physicalRead_eq (zero : RightZero z) (len : locate z = 8)
    (u v : List Bool) (l r : Pair) :
    physicalRead z u v l r =
      (route (Priority.Code.rank u) (Priority.Code.rank v) l r).map widths := by
  rw [← observe_eq]
  simp only [physicalRead,observe]
  cases ((literal u).append (literal v)).solve l r with
  | none => rfl
  | some s => simp only [Option.map,Answer.input,replay_width zero len,widths,edgeBits]

theorem physicalRead_none (zero : RightZero z) (len : locate z = 8)
    (u v : List Bool) (l r : Pair) :
    physicalRead z u v l r = none ↔ ¬ Physical z (u++v) l r := by
  have x := literal_models u
  have y := literal_models v
  rw [physicalRead_eq zero len,← x.code,← y.code,
    ← x.route_none y zero len]
  simp

/-- Only the left segment is compressed. The observer is given the
    suffix and the requested outer endpoints but not the left length. -/
def StoresCut (z d k : Nat) :=
  ∃ (save : List Bool → Fin k) (read : Fin k → List Bool → Pair → Pair → Option (Nat × Nat)),
    ∀ u v l r, v.length ≤ d → read (save u) v l r = physicalRead z u v l r

theorem stores_cut (zero : RightZero z) (len : locate z = 8) (d k : Nat) :
    StoresCut z d k ↔ (if d = 0 then 40 else if d = 1 then 72 else 94) ≤ k := by
  rw [← Priority.Code.lookahead d k]
  constructor
  · rintro ⟨save,read,ok⟩
    refine ⟨fun i => save (Priority.Code.reprMask i),
      fun j v l r => (read j v l r).map asBits,?_⟩
    intro i v l r hv
    dsimp only
    rw [ok _ _ _ _ hv,physicalRead_eq zero len,Priority.Code.rank_reprMask,widths_inverse]
  · rintro ⟨save,read,ok⟩
    refine ⟨fun u => save (Priority.Code.rank u),
      fun j v l r => (read j v l r).map widths,?_⟩
    intro u v l r hv
    dsimp only
    rw [ok _ _ _ _ hv,physicalRead_eq zero len]

/-- No one-window continuation separates this equal-length pair, but
    two skipped windows expose different widths at the shared cut. -/
theorem two_needed (zero : RightZero z) (len : locate z = 8) :
    (∀ (v : List Bool) (l r : Pair), v.length ≤ 1 →
      physicalRead z [false,false,false,true] v l r =
      physicalRead z [false,false,true,true] v l r) ∧
    physicalRead z [false,false,false,true] [false,false] (false,false) (false,false) =
      some (8,9) ∧
    physicalRead z [false,false,true,true] [false,false] (false,false) (false,false) =
      some (9,8) := by
  simp only [physicalRead_eq zero len]
  constructor
  · have check : ∀ (b : Option Bool) (l r : Pair),
        route 7 (Priority.Code.rank b.toList) l r = route 15 (Priority.Code.rank b.toList) l r := by
      intro b l r
      rcases l with ⟨x,y⟩
      rcases r with ⟨p,q⟩
      cases b with
      | none => revert x y p q; decide +kernel
      | some b => revert b x y p q; decide +kernel
    intro v l r small
    have single : ∃ b : Option Bool, v = b.toList := by
      match v with
      | [] => exact ⟨none,rfl⟩
      | [b] => exact ⟨some b,rfl⟩
      | _::_::_ => simp at small
    obtain ⟨b,rfl⟩ := single
    exact congrArg (Option.map widths) (check b l r)
  · decide +kernel

namespace Probe

def distinguish? (i j : Fin 94) : Option Test :=
  fifteen.find? fun t => read i t != read j t

theorem none_iff (i j : Fin 94) : distinguish? i j = none ↔ i = j := by
  rw [distinguish?,List.find?_eq_none]
  constructor
  · intro same
    apply fifteen_sep
    intro t mem
    simpa using same t mem
  · intro eq t _
    simp [eq]

theorem separates (zero : RightZero z) (len : locate z = 8) {t : Test}
    (hit : distinguish? (Priority.Code.rank u) (Priority.Code.rank v) = some t) :
    t.suffix.length ≤ 2 ∧
    physicalRead z u t.suffix t.entrance t.exit ≠ physicalRead z v t.suffix t.entrance t.exit := by
  constructor
  · exact fifteen_short t (List.mem_of_find?_eq_some hit)
  · rw [physicalRead_eq zero len,physicalRead_eq zero len]
    intro same
    have eq := congrArg (Option.map asBits) same
    rw [widths_inverse,widths_inverse] at eq
    have bad := List.find?_some hit
    simp [read,eq] at bad

theorem equivalent (zero : RightZero z) (len : locate z = 8) (u v : List Bool) :
    Priority.Code.rank u = Priority.Code.rank v ↔
      ∀ w l r, physicalRead z u w l r = physicalRead z v w l r := by
  constructor
  · intro eq w l r
    rw [physicalRead_eq zero len,physicalRead_eq zero len,eq]
  · intro eq
    apply (none_iff ..).mp
    cases hit : distinguish? (Priority.Code.rank u) (Priority.Code.rank v) with
    | none => rfl
    | some t => exact False.elim ((separates zero len hit).2 (eq ..))

end Probe
end Engine
end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

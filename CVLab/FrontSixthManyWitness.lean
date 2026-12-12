import CVLab.FrontSixthManyCore
import CVLab.FrontSixthPairInputs

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many

open PairMeasure (atIndex atIndex_ok width replay replay_compile replay_relative replay_span replay_size)
open FrontStream (span)
open Dense

variable {n b : Nat}

/-- Width extensions, one fixed-size field per variable, including
    unused and rigid slots. The action codes are separate inputs. -/
abbrev Payload (n b : Nat) := Vector (BitVec b) n

def widths (z : Fin n → Nat) (p : Payload n b) : Vector Nat n :=
  Vector.ofFn (fun i => width (z i) p[i.val].toNat)

def materialize (z : Fin n → Nat) (p : Payload n b) (i : Fin n) : Input :=
  replay (atIndex (z i) p[i.val].toNat)

theorem materialize_code (z : Fin n → Nat) (p : Payload n b) (i : Fin n) :
    Universal.compile (materialize z p i) = z i :=
  (replay_relative _).trans (atIndex_ok _ _).1

theorem materialize_span (z : Fin n → Nat) (p : Payload n b) (i : Fin n) :
    span (materialize z p i) = (widths z p)[i.val] := by
  rw [materialize,replay_span,(atIndex_ok _ _).2,widths,Vector.getElem_ofFn]

/-- Only width plans are evaluated. No search or physical expansion. -/
def verify (rs : List (Request n)) (z : Fin n → Nat) (p : Payload n b) : Bool :=
  let w := widths z p
  rs.all (fun r => decide (r.plan.eval (fun i => w[i.val]) = r.target))

theorem verify_iff (rs : List (Request n)) (z : Fin n → Nat) (p : Payload n b) :
    verify rs z p ↔ Joint rs z (materialize z p) := by
  simp only [verify,List.all_eq_true,decide_eq_true_eq,Joint,Request.holds_iff,materialize_span]
  exact ⟨fun h => ⟨materialize_code z p,h⟩,fun h => h.2⟩

theorem verify_core (rs : List (Request n)) (z : Fin n → Nat) (p : Payload n b) :
    verify (core rs) z p = verify rs z p := by
  apply Bool.eq_iff_iff.mpr
  rw [verify_iff,verify_iff,core_joint]

/-- A checked payload always decodes. Rejection is confined to the builder. -/
structure Witness (rs : List (Request n)) (z : Fin n → Nat) (b : Nat) where
  payload : Payload n b
  valid : verify rs z payload

variable {rs : List (Request n)} {z : Fin n → Nat}

def build? (rs : List (Request n)) (z : Fin n → Nat) (p : Payload n b) : Option (Witness rs z b) :=
  if ok : verify rs z p then some ⟨p,ok⟩ else none

theorem build_iff (rs : List (Request n)) (z : Fin n → Nat) (p : Payload n b) :
    (build? rs z p).isSome ↔ verify rs z p := by
  unfold build?
  split <;> simp [*]

def Witness.decode (w : Witness rs z b) := materialize z w.payload

theorem Witness.joint (w : Witness rs z b) : Joint rs z w.decode :=
  (verify_iff _ _ _).mp w.valid

theorem Witness.size (w : Witness rs z b) (i : Fin n) :
    (w.decode i).length ≤ 9 := replay_size _

theorem Witness.output (w : Witness rs z b) {r : Request n} (member : r ∈ rs) :
    Universal.lift? (r.relative z) r.target = some (Layout.compile (r.expand w.decode)) :=
  r.lift_output w.joint.1 (w.joint.2 r member)

private theorem term_le {f : Fin n → Nat} {is : List (Fin n)} {i : Fin n} (mem : i ∈ is) :
    f i ≤ (is.map f).sum := by
  induction is with
  | nil => contradiction
  | cons j is ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | later
    · omega
    · exact Nat.le_trans (ih later) (Nat.le_add_left _ _)

/-- Every variable used with positive multiplicity in a satisfied
    request has width at most that request's target. -/
theorem used_le {r : Request n} {x : Fin n → Input} (hit : r.holds x)
    (used : 0 < r.plan.coeff i) : span (x i) ≤ r.target := by
  rw [← (r.holds_iff x).mp hit,Plan.eval]
  apply Nat.le_trans (Nat.le_mul_of_pos_left _ used)
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  exact term_le (f := fun j => r.plan.coeff j * span (x j)) (mem_finRange _)

/-- An unused variable may have arbitrarily large original width.
    Its extension can be truncated without affecting any request. -/
def encodeWidths (b : Nat) (z : Fin n → Nat) (x : Fin n → Input) : Payload n b :=
  Vector.ofFn (fun i => BitVec.ofNat b (span (x i) - Universal.locate (z i)))

theorem verifies {x : Fin n → Input} (ok : Joint rs z x)
    (small : ∀ r ∈ rs, r.target < 2^b) : verify rs z (encodeWidths b z x) := by
  simp only [verify,List.all_eq_true,decide_eq_true_eq]
  intro r mem
  have hit := ok.2 r mem
  rw [← (r.holds_iff x).mp hit,Plan.eval,Plan.eval]
  apply congrArg (Nat.add _)
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases zero : r.plan.coeff i = 0
  · simp [zero]
  have less := Nat.lt_of_le_of_lt (used_le hit (i := i) (by omega)) (small r mem)
  have act : Universal.forget (Layout.compile (x i)) = z i :=
    (Universal.forget_compile _).trans (ok.1 i)
  have eq := PairMeasure.inverse act
  rw [Universal.distance,Layout.compile_span] at eq
  simp only [widths,encodeWidths,Vector.getElem_ofFn,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : span (x i) - Universal.locate (z i) < 2^b),eq]

/-- The field width need only cover targets of the selected rows. -/
theorem certificate_iff (rs : List (Request n)) (z : Fin n → Nat)
    (small : ∀ r ∈ core rs, r.target < 2^b) :
    Feasible rs z ↔ ∃ p : Payload n b, (build? rs z p).isSome := by
  constructor
  · intro h
    obtain ⟨x,ok⟩ := (core_exact _ _).mpr h
    exact ⟨encodeWidths b z x,by rw [build_iff,← verify_core]; exact verifies ok small⟩
  · rintro ⟨p,hit⟩
    exact ⟨materialize z p,(verify_iff _ _ _).mp ((build_iff _ _ _).mp hit)⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many

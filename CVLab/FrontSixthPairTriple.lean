import CVLab.FrontSixthPairJoint
import CVLab.FrontSixthSide

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

open FrontStream (span)
open Universal (compile RightZero locate rightZero_eight)

namespace Triple

/-- The first two graphs project different inputs, even when the
    inputs have the same relative action. The third concatenates them. -/
def left : Request := ⟨[],false,60,.ret .here,.nil,8⟩
def right : Request := ⟨[],false,60,.ret (.there .here),.nil,8⟩
def both : Request :=
  ⟨[],false,60,.node .concat (.cons .here (.cons (.there .here) .nil)) (.ret .here),.nil,17⟩

def requests : List Request := [left,right,both]

theorem length : requests.length = 3 := rfl

theorem left_iff (u v : Input) : left.holds u v ↔ span u = 8 := Iff.rfl
theorem right_iff (u v : Input) : right.holds u v ↔ span v = 8 := Iff.rfl

theorem both_iff (u v : Input) : both.holds u v ↔ span u + span v = 17 := by
  change span (u++v) = 17 ↔ _
  rw [span_append]

private theorem inconsistent {sub : List Request} (ok : Joint sub a b u v) (all : requests ⊆ sub) : False := by
  have first := (left_iff _ _).mp (ok.2.2 _ (all (by simp [requests] : left ∈ requests)))
  have second := (right_iff _ _).mp (ok.2.2 _ (all (by simp [requests] : right ∈ requests)))
  have total := (both_iff _ _).mp (ok.2.2 _ (all (by simp [requests] : both ∈ requests)))
  omega

theorem failed (a b : Nat) : joint? requests a b = none := by
  cases hit : joint? requests a b with
  | none => rfl
  | some uv =>
    obtain ⟨u,v⟩ := uv
    exact False.elim (inconsistent (joint_sound hit).1 (fun _ h => h))

/-- The witnesses have widths (9,8), (8,9) or (8,8), according to
    which graph was omitted. Every occurrence of a graph is checked
    against the very same pair of physical words. -/
theorem feasible_iff (zero : RightZero z) (len : locate z = 8)
    (sub : List Request) (included : sub ⊆ requests) :
    (joint? sub z z).isSome ↔ ¬ requests ⊆ sub := by
  rw [joint_exact]
  constructor
  · rintro ⟨u,v,ok⟩ all
    exact inconsistent ok all
  intro missing
  have realize (w : Nat) (lo : 8 ≤ w) : ∃ a : Input, compile a = z ∧ span a = w := by
    apply Universal.Side.realize
    rw [Universal.lift_iff,if_pos zero,len]
    exact lo
  obtain ⟨a,act,width⟩ := realize 8 (Nat.le_refl _)
  obtain ⟨b,act',width'⟩ := realize 9 (by decide)
  have assemble (u v : Input) (x : compile u = z) (y : compile v = z)
      (l : left ∈ sub → span u = 8) (r : right ∈ sub → span v = 8)
      (sum : both ∈ sub → span u + span v = 17) : ∃ u v, Joint sub z z u v := by
    refine ⟨u,v,x,y,?_⟩
    intro request mem
    have h := included mem
    simp only [requests,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact (left_iff _ _).mpr (l mem)
    · exact (right_iff _ _).mpr (r mem)
    · exact (both_iff _ _).mpr (sum mem)
  by_cases l : left ∈ sub
  · by_cases r : right ∈ sub
    · apply assemble a a act act (fun _ => width) (fun _ => width)
      intro total
      exact False.elim (missing (by simp [requests,List.cons_subset,l,r,total]))
    · exact assemble a b act act' (fun _ => width) (fun h => (r h).elim) (by omega)
  · exact assemble b a act' act (fun h => (l h).elim) (fun _ => width) (by omega)

/-- Arbitrary order and repeated requests are allowed. Distinctness
    of the projected rows suffices, without decidable graph equality. -/
theorem small (zero : RightZero z) (len : locate z = 8)
    (sub : List Request) (included : sub ⊆ requests) (two : sub.length ≤ 2) :
    (joint? sub z z).isSome := by
  apply (feasible_iff zero len sub included).mpr
  intro all
  have distinct : (requests.map Request.row).Nodup := by decide +kernel
  have le := nodup_length_of_subset _ (sub.map Request.row) distinct (fun row h => by
    obtain ⟨req,mem,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨req,all mem,rfl⟩)
  rw [List.length_map,List.length_map,length] at le
  omega

end Triple

/-- No test of all subfamilies of size at most two can certify a
    joint pair of physical inputs, even with the same action in both slots. -/
theorem triple_lower : ∃ z, RightZero z ∧ locate z = 8 ∧
    joint? Triple.requests z z = none ∧
    ∀ sub : List Request, sub ⊆ Triple.requests → sub.length ≤ 2 → (joint? sub z z).isSome := by
  obtain ⟨z,zero,len⟩ := rightZero_eight
  exact ⟨z,zero,len,Triple.failed _ _,Triple.small zero len⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

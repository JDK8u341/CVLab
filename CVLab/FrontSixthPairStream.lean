import CVLab.FrontSixthPairCore
import CVLab.FrontSixthPairCanonical

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

/-- Original requests with an invariant enforced at construction time. -/
structure Certificate where
  entries : List Request
  size : entries.length ≤ 3

namespace Certificate

variable {c d : Certificate} {rs xs ys : List Request}

def reduce (rs : List Request) : Certificate :=
  ⟨core rs,(core_spec rs).2.1⟩

def empty : Certificate := ⟨[],by decide⟩

def push (c : Certificate) (r : Request) := reduce (r :: c.entries)

def merge (c d : Certificate) := reduce (c.entries ++ d.entries)

def stream (rs : List Request) : Certificate := rs.foldl push empty

/-- Subset records provenance. Logical equivalence applies to every
    pair of natural widths, before either action is selected. -/
def Represents (c : Certificate) (rs : List Request) :=
  c.entries ⊆ rs ∧ ∀ x y, FitsAll c.entries x y ↔ FitsAll rs x y

theorem reduce_spec (rs : List Request) : (reduce rs).Represents rs :=
  ⟨(core_spec rs).1,(core_spec rs).2.2⟩

theorem Represents.trans (h : c.Represents d.entries) (k : d.Represents rs) :
    c.Represents rs := ⟨fun _ mem => k.1 (h.1 mem),fun x y => (h.2 x y).trans (k.2 x y)⟩

theorem Represents.push (h : c.Represents rs) (r : Request) :
    (c.push r).Represents (rs++[r]) := by
  obtain ⟨sub,iff⟩ := reduce_spec (r :: c.entries)
  constructor
  · intro s mem
    rcases List.mem_cons.mp (sub mem) with eq | inside
    · simp [eq]
    · exact List.mem_append_left _ (h.1 inside)
  · intro x y
    apply (iff x y).trans
    have equal := h.2 x y
    simp only [FitsAll,List.forall_mem_cons,List.forall_mem_append,List.not_mem_nil,
      false_implies,implies_true,and_true] at equal ⊢
    rw [equal,and_comm]

theorem Represents.merge (left : c.Represents xs) (right : d.Represents ys) :
    (c.merge d).Represents (xs++ys) := by
  obtain ⟨sub,iff⟩ := reduce_spec (c.entries ++ d.entries)
  constructor
  · intro s mem
    rcases List.mem_append.mp (sub mem) with h | h
    · exact List.mem_append_left _ (left.1 h)
    · exact List.mem_append_right _ (right.1 h)
  · intro x y
    apply (iff x y).trans
    simpa only [FitsAll,List.forall_mem_append] using and_congr (left.2 x y) (right.2 x y)

theorem Represents.fold (h : c.Represents xs) (ys : List Request) :
    (ys.foldl Certificate.push c).Represents (xs++ys) := by
  induction ys generalizing c xs with
  | nil => simpa
  | cons r ys ih =>
    simpa only [List.foldl_cons,List.append_assoc,List.singleton_append] using ih (h.push r)

theorem stream_spec (rs : List Request) : (stream rs).Represents rs := by
  have init : empty.Represents [] := ⟨fun _ h => h,fun _ _ => Iff.rfl⟩
  simpa only [stream,List.nil_append] using init.fold rs

theorem Represents.joint (h : c.Represents rs) (a b : Nat) (u v : Input) :
    Joint c.entries a b u v ↔ Joint rs a b u v := by
  rw [Joint,Joint,← collect_iff,← collect_iff,← fitsAll_iff,← fitsAll_iff,h.2]

/-- A small certificate can also be checked independently against the source. -/
theorem reject (sub : c.entries ⊆ rs) (failure : joint? c.entries a b = none) :
    joint? rs a b = none := by
  cases hit : joint? rs a b with
  | none => rfl
  | some uv =>
    have all := (joint_sound hit).1
    have small := (joint_exact c.entries a b).mpr
      ⟨_,_,all.1,all.2.1,fun r member => all.2.2 r (sub member)⟩
    simp [failure] at small

def query (c : Certificate) (a b : Nat) := joint? c.entries a b

theorem Represents.query_eq (h : c.Represents rs) (a b : Nat) :
    c.query a b = joint? rs a b :=
  joint_congr (h.joint a b)

theorem stream_eq (rs : List Request) (a b : Nat) :
    (stream rs).query a b = joint? rs a b := (stream_spec rs).query_eq a b

theorem merge_eq (xs ys : List Request) (a b : Nat) :
    ((stream xs).merge (stream ys)).query a b = joint? (xs++ys) a b :=
  ((stream_spec xs).merge (stream_spec ys)).query_eq a b

theorem self (c : Certificate) : c.Represents c.entries :=
  ⟨fun _ h => h,fun _ _ => Iff.rfl⟩

theorem merge_assoc (c d e : Certificate) (a b : Nat) :
    ((c.merge d).merge e).query a b = (c.merge (d.merge e)).query a b := by
  rw [((c.self.merge d.self).merge e.self).query_eq,
    (c.self.merge (d.self.merge e.self)).query_eq,List.append_assoc]

theorem merge_comm (c d : Certificate) (a b : Nat) :
    (c.merge d).query a b = (d.merge c).query a b := by
  rw [(c.self.merge d.self).query_eq,(d.self.merge c.self).query_eq,joint_swap]

theorem merge_idempotent (c : Certificate) (a b : Nat) :
    (c.merge c).query a b = c.query a b := by
  rw [(c.self.merge c.self).query_eq,query]
  apply joint_congr
  intro u v
  simp [Joint]

end Certificate
end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

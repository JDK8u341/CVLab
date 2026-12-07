import CVLab.PersistentRangeMaximum

namespace CVLab

open PersistentRangeMaximum

/-- One persistent start index per right boundary. Each version includes
the logged spans that have ended at or before that boundary. -/
structure WindowCacheReach (spans : List (Nat × Nat)) (slots : Nat) where
  private roots : Vector (Root (slots.log2+1)) (slots+1)
  private exactAt : ∀ (stop : Fin (slots+1)) (start : Fin slots) bound,
    (roots.get stop).get start.val ≤ bound ↔
      ∀ span ∈ spans, span.1 = start.val → span.2 ≤ stop.val → span.2 ≤ bound

namespace WindowCacheReach

private def register (buckets : Vector (List Nat) (slots+1)) (span : Nat × Nat) :
    Vector (List Nat) (slots+1) :=
  if valid : span.1 < slots ∧ span.2 ≤ slots then
    let stop : Fin (slots+1) := ⟨span.2,by omega⟩
    buckets.set stop.val (span.1 :: buckets.get stop) stop.isLt
  else buckets

private theorem register_mem (buckets : Vector (List Nat) (slots+1)) (span : Nat × Nat)
    (stop : Fin (slots+1)) (start : Nat) :
    start ∈ (register buckets span).get stop ↔
      ((start,stop.val) = span ∧ start < slots) ∨ start ∈ buckets.get stop := by
  have pair : (start,stop.val) = span ↔ start = span.1 ∧ stop.val = span.2 :=
    ⟨fun eq => ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩,fun eq => Prod.ext eq.1 eq.2⟩
  unfold register
  split
  · next valid =>
    by_cases same : span.2 = stop.val
    · have index : (⟨span.2,by have := valid.2; omega⟩ : Fin (slots+1)) = stop := Fin.ext same
      change start ∈ (buckets.set span.2 (span.1 :: buckets.get ⟨span.2,_⟩) _)[stop.val] ↔ _
      rw [Vector.getElem_set,if_pos same]
      have values := congrArg buckets.get index
      rw [values]
      have onlyStart : (start,stop.val) = span ↔ start = span.1 := pair.trans (and_iff_left same.symm)
      rw [onlyStart]
      simp only [List.mem_cons]
      by_cases first : start = span.1 <;> simp [first,valid.1]
    · change start ∈ (buckets.set span.2 (span.1 :: buckets.get ⟨span.2,_⟩) _)[stop.val] ↔ _
      rw [Vector.getElem_set,if_neg same]
      simp only [pair,Ne.symm same,and_false,false_and,false_or]
      rfl
  · next invalid =>
    have different : ¬ ((start,stop.val) = span ∧ start < slots) := by
      rintro ⟨rfl,valid⟩
      exact invalid ⟨valid,by have := stop.isLt; omega⟩
    simp [different]

private theorem fold_mem (spans : List (Nat × Nat)) (buckets : Vector (List Nat) (slots+1))
    (stop : Fin (slots+1)) (start : Nat) :
    start ∈ (spans.foldl register buckets).get stop ↔
      ((start,stop.val) ∈ spans ∧ start < slots) ∨ start ∈ buckets.get stop := by
  induction spans generalizing buckets with
  | nil => simp
  | cons head tail ih =>
    rw [List.foldl_cons,ih,register_mem,List.mem_cons]
    constructor
    · rintro (⟨tailHit,valid⟩ | ⟨equal,valid⟩ | oldHit)
      · exact .inl ⟨.inr tailHit,valid⟩
      · exact .inl ⟨.inl equal,valid⟩
      · exact .inr oldHit
    · rintro (⟨equal | tailHit,valid⟩ | oldHit)
      · exact .inr (.inl ⟨equal,valid⟩)
      · exact .inl ⟨tailHit,valid⟩
      · exact .inr (.inr oldHit)

private def insertEnds (root : Root d) (starts : List Nat) (stop : Nat) : Root d :=
  starts.foldl (fun root start => root.raise start stop) root

private theorem insertEnds_le (root : Root d) (starts : List Nat) (stop i bound : Nat)
    (valid : ∀ j ∈ starts, j < 2^d) (inside : i < 2^d) :
    (insertEnds root starts stop).get i ≤ bound ↔ root.get i ≤ bound ∧ (i ∈ starts → stop ≤ bound) := by
  induction starts generalizing root with
  | nil => simp [insertEnds]
  | cons j js ih =>
    simp only [insertEnds,List.foldl_cons,List.mem_cons] at ih ⊢
    rw [ih _ (fun a hit => valid a (List.mem_cons_of_mem _ hit)),root.get_raise j i stop (valid j (by simp)) inside]
    by_cases same : j = i
    · subst j
      simp only [if_true,Nat.max_le,true_or,true_implies]
      omega
    · simp [same,Ne.symm same]

private structure Versions (spans : List (Nat × Nat)) (slots filled : Nat) where
  roots : Vector (Root (slots.log2+1)) (filled+1)
  exactAt : ∀ (stop : Fin (filled+1)) (start : Fin slots) bound,
    (roots.get stop).get start.val ≤ bound ↔
      ∀ span ∈ spans, span.1 = start.val → span.2 ≤ stop.val → span.2 ≤ bound

private def Versions.empty : Versions spans slots 0 :=
  ⟨#v[Root.empty (slots.log2+1)],fun e i bound => by
    have zero : e = 0 := Fin.ext (by have := e.isLt; omega)
    subst e
    constructor
    · intro _ _ _ _ last
      change _ ≤ 0 at last
      omega
    · intro _
      exact Nat.zero_le _⟩

private def Versions.push (old : Versions spans slots filled) (buckets : Vector (List Nat) (slots+1))
    (exactBucket : ∀ (stop : Fin (slots+1)) i, i ∈ buckets.get stop ↔ (i,stop.val) ∈ spans ∧ i < slots)
    (fits : filled < slots) : Versions spans slots (filled+1) :=
  let stop : Fin (slots+1) := ⟨filled+1,by omega⟩
  let starts := buckets.get stop
  let last : Fin (filled+1) := ⟨filled,by omega⟩
  let root := insertEnds (old.roots.get last) starts stop.val
  ⟨old.roots.push root,fun e i bound => by
    change (old.roots.push root)[e.val].get i.val ≤ bound ↔ _
    by_cases earlier : e.val < filled+1
    · rw [Vector.getElem_push_lt earlier]
      exact old.exactAt ⟨e.val,earlier⟩ i bound
    · have equal : e.val = filled+1 := by have := e.isLt; omega
      simp only [equal,Vector.getElem_push_eq]
      have valid (j : Nat) (found : j ∈ starts) : j < 2^(slots.log2+1) :=
        Nat.lt_trans ((exactBucket stop j).mp found).2 Nat.lt_log2_self
      rw [insertEnds_le _ starts stop.val i.val bound valid (Nat.lt_trans i.isLt Nat.lt_log2_self),old.exactAt last]
      have here : (i.val ∈ starts) ↔ (i.val,filled+1) ∈ spans := by
        simpa only [stop,Fin.val_mk,i.isLt,and_true] using exactBucket stop i.val
      rw [here]
      constructor
      · rintro ⟨before,atRight⟩ span listed same ends
        by_cases oldEnd : span.2 ≤ filled
        · exact before span listed same oldEnd
        · have right : span.2 = filled+1 := by omega
          have pair : span = (i.val,filled+1) := Prod.ext same right
          exact right ▸ atRight (pair ▸ listed)
      · intro all
        exact ⟨fun span listed same ends => all span listed same (by
          change span.2 ≤ filled at ends
          omega),fun listed => all (i.val,filled+1) listed rfl (Nat.le_refl _)⟩⟩

private def sweep (buckets : Vector (List Nat) (slots+1))
    (exactBucket : ∀ (stop : Fin (slots+1)) i, i ∈ buckets.get stop ↔ (i,stop.val) ∈ spans ∧ i < slots)
    (state : Versions spans slots filled) :
    (remaining : Nat) → filled+remaining = slots → Versions spans slots slots
  | 0, done => (by omega : filled = slots) ▸ state
  | remaining+1, fits => sweep buckets exactBucket (state.push buckets exactBucket (by omega)) remaining (by omega)
termination_by remaining => remaining

/-- Bucket offers by end, then insert each start into the tree shared by
successive versions. Empty buckets reuse the previous root. -/
def build (spans : List (Nat × Nat)) (slots : Nat) : WindowCacheReach spans slots :=
  let initial : Vector (List Nat) (slots+1) := Vector.replicate (slots+1) []
  let buckets := spans.foldl register initial
  have exactBucket (stop : Fin (slots+1)) i :
      i ∈ buckets.get stop ↔ (i,stop.val) ∈ spans ∧ i < slots := by
    unfold buckets
    rw [fold_mem]
    change _ ∨ i ∈ (Vector.replicate (slots+1) ([] : List Nat))[stop.val] ↔ _
    simp only [Vector.getElem_replicate,List.not_mem_nil,or_false]
  let final := sweep buckets exactBucket Versions.empty slots (by omega)
  ⟨final.roots,final.exactAt⟩

/-- The furthest registered end at most `stop` whose start lies between
`start` and `mark`, inclusive. -/
def query (index : WindowCacheReach spans slots) (start mark stop : Nat) : Nat :=
  if valid : stop ≤ slots then (index.roots.get ⟨stop,by omega⟩).query start (mark+1) else 0

theorem query_le (index : WindowCacheReach spans slots) (start mark stop bound : Nat)
    (real : mark < slots) (fits : stop ≤ slots) :
    index.query start mark stop ≤ bound ↔
      ∀ span ∈ spans, start ≤ span.1 → span.1 ≤ mark → span.2 ≤ stop → span.2 ≤ bound := by
  simp only [query,fits,dif_pos,Root.query_le]
  constructor
  · intro all span listed lo hi ends
    have valid : span.1 < slots := by omega
    apply (index.exactAt ⟨stop,by omega⟩ ⟨span.1,valid⟩ bound).mp
      (all span.1 (Nat.lt_trans valid Nat.lt_log2_self) lo (by omega)) span listed rfl ends
  · intro all i _ lo hi
    have valid : i < slots := by omega
    apply (index.exactAt ⟨stop,by omega⟩ ⟨i,valid⟩ bound).mpr
    intro span listed same ends
    exact all span listed (same ▸ lo) (same ▸ (show i ≤ mark by omega)) ends

/-- A certified reader can use a right-boundary sweep or an editable index. -/
structure Reader (spans : List (Nat × Nat)) (slots : Nat) where
  query : Nat → Nat → Nat → Nat
  query_le : ∀ s a e bound, a < slots → e ≤ slots →
    (query s a e ≤ bound ↔
      ∀ span ∈ spans, s ≤ span.1 → span.1 ≤ a → span.2 ≤ e → span.2 ≤ bound)

theorem Reader.query_eq (left right : Reader spans slots) (s a e : Nat)
    (mark : a < slots) (fits : e ≤ slots) : left.query s a e = right.query s a e := by
  apply Nat.le_antisymm
  · rw [left.query_le s a e _ mark fits,← right.query_le s a e _ mark fits]
    exact Nat.le_refl _
  · rw [right.query_le s a e _ mark fits,← left.query_le s a e _ mark fits]
    exact Nat.le_refl _

def reader (index : WindowCacheReach spans slots) : Reader spans slots :=
  ⟨index.query,index.query_le⟩

end WindowCacheReach
end CVLab

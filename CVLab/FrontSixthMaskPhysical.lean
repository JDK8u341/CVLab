import CVLab.FrontSixthMask

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

open ContiguousSeam.CountTransfer (Pair edgeBits)
open Universal (RightZero locate)
open FrontStream (span)
open Diagram.Bucket.Sliding (row)

variable {n z : Nat} {m : List Bool} {x : Nat → Bool}

/-- A disabled triple removes a request, keeping all slot identities. -/
def clauses (m : List Bool) : List (Clause (m.length+2)) :=
  ((List.finRange m.length).filter (fun t => m[t.val])).map row

theorem mem_clauses (m : List Bool) (c : Clause (m.length+2)) :
    c ∈ clauses m ↔ ∃ t : Fin m.length, m[t.val] = true ∧ row t = c := by
  simp [clauses,mem_finRange]

theorem row_mem (t : Fin m.length) (kept : m[t.val] = true) : row t ∈ clauses m :=
  (mem_clauses ..).mpr ⟨t,kept,rfl⟩

def slot (x : Nat → Bool) (i : Fin n) := x i.val

theorem valid_satisfies (m : List Bool) (x : Nat → Bool) :
    Valid m x ↔ Satisfies (clauses m) (slot x) := by
  rw [valid_iff]
  constructor
  · intro h c mem
    obtain ⟨t,kept,rfl⟩ := (mem_clauses ..).mp mem
    exact h t.val t.isLt kept
  · exact fun h j hj kept => h _ (row_mem ⟨j,hj⟩ kept)

/-- One lookup of the Boolean stream and one canonical input. No
    vector of widths or list of requests appears in this decoder. -/
def replay (z : Nat) (x : Nat → Bool) (i : Nat) : Input :=
  PairMeasure.replay (PairMeasure.atIndex z (x i).toNat)

theorem replay_eq (z : Nat) (x : Nat → Bool) :
    (fun i : Fin n => replay z x i.val) = inputs z (slot x) := by
  funext i
  simp only [replay,inputs,materialize,payload,Vector.getElem_ofFn,BitVec.toNat_ofNat,slot]
  cases x i.val <;> rfl

theorem replay_code (z : Nat) (x : Nat → Bool) (i : Nat) :
    Universal.compile (replay z x i) = z :=
  (PairMeasure.replay_relative _).trans (PairMeasure.atIndex_ok ..).1

theorem replay_width (zero : RightZero z) (len : locate z = 8) (x : Nat → Bool) (i : Nat) :
    span (replay z x i) = 8 + (x i).toNat := by
  rw [replay,PairMeasure.replay_span,(PairMeasure.atIndex_ok ..).2,PairMeasure.width,
    PairMeasure.free,if_pos zero,len]

theorem replay_iff (zero : RightZero z) (len : locate z = 8) (m : List Bool) (x : Nat → Bool) :
    Joint ((clauses m).map Clause.request) (fun _ => z) (fun i => replay z x i.val) ↔ Valid m x := by
  rw [replay_eq,valid_satisfies,← verify_exact zero len,verify_iff]
  rfl

theorem replay_joint (zero : RightZero z) (len : locate z = 8) (ok : Valid m x) :
    Joint ((clauses m).map Clause.request) (fun _ => z) (fun i => replay z x i.val) :=
  (replay_iff zero len m x).mpr ok

theorem replay_output (zero : RightZero z) (len : locate z = 8) (ok : Valid m x)
    (t : Fin m.length) (kept : m[t.val] = true) :
    Universal.lift? z 25 = some (Dense.Layout.compile
      ((row t).request.expand (fun i => replay z x i.val))) :=
  placement zero (replay_joint zero len ok) (row_mem t kept)

/-- Pin both actual spans, including any slot not used by a request. -/
def Edge (y : Fin (n+2) → Input) (k : Nat) (hk : k ≤ n) (p : Pair) :=
  span (y ⟨k,by omega⟩) = 8 + p.1.toNat ∧
  span (y ⟨k+1,by omega⟩) = 8 + p.2.toNat

/-- The same assignment supplies all requests and both ends. Arbitrary
    unused interior slots need only have action z. -/
def Physical (z : Nat) (m : List Bool) (l r : Pair) :=
  ∃ y, Joint ((clauses m).map Clause.request) (fun _ => z) y ∧
    Edge y 0 (Nat.zero_le _) l ∧ Edge y m.length (Nat.le_refl _) r

theorem replay_edge (zero : RightZero z) (len : locate z = 8)
    {k : Nat} {p : Pair} (hk : k ≤ n) (given : edgeBits x k = p) :
    Edge (fun i => replay z x i.val) k hk p := by
  subst p
  exact ⟨replay_width zero len x k,replay_width zero len x (k+1)⟩

theorem replay_physical (zero : RightZero z) (len : locate z = 8)
    {l r : Pair} (ok : Fits m l r x) : Physical z m l r :=
  ⟨_,replay_joint zero len ok.2.2,replay_edge zero len _ ok.1,replay_edge zero len _ ok.2.1⟩

private def stream (b : Fin n → Bool) (j : Nat) : Bool :=
  if h : j < n then b ⟨j,h⟩ else false

private theorem stream_slot (b : Fin n → Bool) : @slot n (stream b) = b := by
  funext i
  simp [slot,stream,i.isLt]

private theorem stream_edge {y : Fin (n+2) → Input} {k : Nat} {hk : k ≤ n} {p : Pair}
    (ends : Edge y k hk p) : edgeBits (stream (bits y)) k = p := by
  apply Prod.ext
  · simp only [edgeBits,stream,dif_pos (show k < n+2 by omega),bits,ends.1]
    cases p.1 <;> decide
  · simp only [edgeBits,stream,dif_pos (show k+1 < n+2 by omega),bits,ends.2]
    cases p.2 <;> decide

theorem physical_iff (zero : RightZero z) (len : locate z = 8) (m : List Bool) (l r : Pair) :
    entry (table m) l r = true ↔ Physical z m l r := by
  rw [table_iff]
  constructor
  · rintro ⟨x,ok⟩
    exact replay_physical zero len ok
  · rintro ⟨y,joint,left,right⟩
    refine ⟨stream (bits y),stream_edge left,stream_edge right,?_⟩
    rw [valid_satisfies,stream_slot]
    exact extract len joint

/-- This is an existence equivalence. Arbitrary raw solutions need
    not already agree on unconstrained interior spans at the seam. -/
theorem physical_append (zero : RightZero z) (len : locate z = 8)
    (u v : List Bool) (l r : Pair) :
    Physical z (u++v) l r ↔ ∃ c, Physical z u l c ∧ Physical z v c r := by
  simp only [← physical_iff zero len,table_append,entry,ContiguousSeam.CountTransfer.read_join]

/-- On an empty mask both ends name exactly the same two identities. -/
theorem physical_nil (zero : RightZero z) (len : locate z = 8) (l r : Pair) :
    Physical z [] l r ↔ l = r := by
  rw [← physical_iff zero len,table_nil]
  simp only [entry,ContiguousSeam.CountTransfer.identity,ContiguousSeam.CountTransfer.read_tabulate,
    decide_eq_true_eq]

/-- Even a disabled triple has one shared endpoint slot. -/
theorem physical_skip (zero : RightZero z) (len : locate z = 8) (l r : Pair) :
    Physical z [false] l r ↔ l.2 = r.1 := by
  rw [← physical_iff zero len,table_single]
  simp [entry,ContiguousSeam.CountTransfer.one,test]

/-- An unused interior identity admits every extension independently.
    Only that identity changes, preserving the actual endpoint inputs. -/
theorem Physical.unused (zero : RightZero z) (len : locate z = 8)
    {l r : Pair} (ok : Physical z m l r) (i : Fin (m.length+2))
    (left : 2 ≤ i.val) (right : i.val < m.length)
    (free : ∀ c ∈ clauses m, c.i ≠ i ∧ c.j ≠ i ∧ c.k ≠ i) (extra : Nat) :
    ∃ y, Joint ((clauses m).map Clause.request) (fun _ => z) y ∧
      Edge y 0 (Nat.zero_le _) l ∧ Edge y m.length (Nat.le_refl _) r ∧
      span (y i) = 8 + extra := by
  obtain ⟨x,joint,a,d⟩ := ok
  let fresh := PairMeasure.replay (PairMeasure.atIndex z extra)
  let y := fun j => if j = i then fresh else x j
  have same (j : Fin (m.length+2)) (h : j ≠ i) : y j = x j := if_neg h
  refine ⟨y,⟨?_,?_⟩,?_,?_,?_⟩
  · intro j
    by_cases h : j = i
    · rw [show y j = fresh from if_pos h]
      exact (PairMeasure.replay_relative _).trans (PairMeasure.atIndex_ok ..).1
    · rw [same j h,joint.1]
  · intro req mem
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    obtain ⟨u,v,w⟩ := free c hc
    rw [holds,same c.i u,same c.j v,same c.k w,← holds]
    exact joint.2 _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
  · unfold Edge
    rw [same _ (by simp only [ne_eq,Fin.ext_iff]; omega),same _ (by simp only [ne_eq,Fin.ext_iff]; omega)]
    exact a
  · unfold Edge
    rw [same _ (by simp only [ne_eq,Fin.ext_iff]; omega),same _ (by simp only [ne_eq,Fin.ext_iff]; omega)]
    exact d
  · rw [show y i = fresh from if_pos rfl]
    unfold fresh
    rw [PairMeasure.replay_span,(PairMeasure.atIndex_ok ..).2,PairMeasure.width,
      PairMeasure.free,if_pos zero,len]

/-- Fixing the two ends alone distinguishes all different tables. -/
theorem table_eq_iff (zero : RightZero z) (len : locate z = 8) (u v : List Bool) :
    table u = table v ↔ ∀ l r, Physical z u l r ↔ Physical z v l r := by
  simp only [← physical_iff zero len]
  exact ⟨fun eq _ _ => by rw [eq],fun same => table_ext u v fun l r => Bool.eq_iff_iff.mpr (same l r)⟩

/-- Arbitrary left and right mask contexts may be reused. The statement
    observes feasibility at the outer ends, allowing different lengths. -/
theorem context_iff (zero : RightZero z) (len : locate z = 8) (u v : List Bool) :
    table u = table v ↔ ∀ a b l r,
      Physical z (a++u++b) l r ↔ Physical z (a++v++b) l r := by
  constructor
  · intro eq a b
    apply (table_eq_iff zero len _ _).mp
    simp only [table_append,eq]
  · intro same
    exact (table_eq_iff zero len _ _).mpr (by simpa using same [] [])

private def pairs : List Pair := [(false,false),(false,true),(true,false),(true,true)]

private theorem mem_pairs (p : Pair) : p ∈ pairs := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

/-- Once the transfer tables are available, at most sixteen pairs of
    endpoint conditions need testing to exhibit a distinction. -/
def distinguish? (u v : ContiguousSeam.CountTransfer.Transfer) : Option (Pair × Pair) :=
  (pairs.flatMap fun l => pairs.map fun r => (l,r)).find? fun p =>
    entry u p.1 p.2 != entry v p.1 p.2

theorem distinguish_none (u v : List Bool) :
    distinguish? (table u) (table v) = none ↔ table u = table v := by
  rw [distinguish?,List.find?_eq_none]
  constructor
  · intro same
    apply table_ext
    intro l r
    have mem : (l,r) ∈ (pairs.flatMap fun a => pairs.map fun b => (a,b)) :=
      List.mem_flatMap.mpr ⟨l,mem_pairs l,List.mem_map.mpr ⟨r,mem_pairs r,rfl⟩⟩
    simpa using same (l,r) mem
  · intro eq p _
    simp [eq]

theorem distinguish_physical (zero : RightZero z) (len : locate z = 8)
    {u v : List Bool} {l r : Pair} (hit : distinguish? (table u) (table v) = some (l,r)) :
    ¬(Physical z u l r ↔ Physical z v l r) := by
  intro same
  rw [← physical_iff zero len,← physical_iff zero len] at same
  have diff := List.find?_some hit
  simp [Bool.eq_iff_iff.mpr same] at diff

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

import CVLab.StencilVerticalSeam

namespace CVLab.StencilCompletion

def SameRowFuture (high : Bool) (a b : RowSeam) : Prop :=
  ∀ fill, (playRows high a fill).1 = (playRows high b fill).1

/-- After two appended rows the original seam has been overwritten. -/
theorem sameRowFuture_iff_two (high : Bool) (a b : RowSeam) :
    SameRowFuture high a b ↔
      (∀ c, middleRow high a.1 a.2 c = middleRow high b.1 b.2 c) ∧
      (∀ c d, middleRow high a.2 c d = middleRow high b.2 c d) := by
  rcases a with ⟨a₀,a₁⟩
  rcases b with ⟨b₀,b₁⟩
  constructor
  · intro same
    constructor
    · intro c
      simpa only [playRows,List.cons.injEq,and_true] using same [c]
    · intro c d
      have outputs := same [c,d]
      simp only [playRows,List.cons.injEq,and_true] at outputs
      exact outputs.2
  · rintro ⟨first,second⟩ fill
    cases fill with
    | nil => rfl
    | cons c rest =>
      cases rest with
      | nil => simp only [playRows,first]
      | cons d suffix => simp only [playRows,first,second]

theorem sameRowFuture_after {high : Bool} {a b : RowSeam} (same : SameRowFuture high a b)
    (first : List Row5) :
    SameRowFuture high (playRows high a first).2 (playRows high b first).2 := by
  intro suffix
  have whole := same (first++suffix)
  rw [playRows_append,playRows_append] at whole
  change (playRows high a first).1 ++ (playRows high (playRows high a first).2 suffix).1 =
    (playRows high b first).1 ++ (playRows high (playRows high b first).2 suffix).1 at whole
  rw [same first] at whole
  exact List.append_cancel_left whole

/-- A downstream fragment can use a future-equivalent entry. Its new
    exit remains in the same observation class. -/
theorem RowFragment.attachEquivalent {high : Bool} {entry left right exit : RowSeam}
    {first second : List Row3} (a : RowFragment high entry left first)
    (b : RowFragment high right exit second) (same : SameRowFuture high left right) :
    ∃ newExit, SameRowFuture high newExit exit ∧
      Nonempty (RowFragment high entry newExit (first++second)) := by
  let newExit := (playRows high left b.fill).2
  have remaining := sameRowFuture_after same b.fill
  rw [b.checked] at remaining
  have output := same b.fill
  rw [b.checked] at output
  let adjusted : RowFragment high left newExit second :=
    ⟨b.fill,Prod.ext output rfl⟩
  exact ⟨newExit,remaining,⟨a.attach adjusted⟩⟩

def immediateRows (high : Bool) (seam : RowSeam) : List Row3 :=
  (List.finRange 32).map fun c => middleRow high seam.1 seam.2 c

/-- This signature identifies the exact quotient for all appended words. -/
def rowFutureSignature (high : Bool) (seam : RowSeam) : List Row3 × List (List Row3) :=
  (immediateRows high seam,(List.finRange 32).map fun c => immediateRows high (seam.2,c))

theorem rowFutureSignature_exact (high : Bool) (a b : RowSeam) :
    rowFutureSignature high a = rowFutureSignature high b ↔ SameRowFuture high a b := by
  simp only [rowFutureSignature,Prod.mk.injEq,immediateRows,List.map_inj_left,
    sameRowFuture_iff_two,mem_finRange,true_implies,Prod.fst,Prod.snd]

/-- Dropping the older row can already lose the first observed row.
    A single bit and a single appended row suffice for either rule. -/
theorem olderRow_needed (high : Bool) :
    (playRows high (0,0) [3]).1 = [0] ∧ (playRows high (1,0) [3]).1 = [1] := by
  cases high <;> decide +kernel

/-- Immediate responses alone do not suffice. These seams differ in one
    bit and agree after every single-row input, but not after two rows. -/
theorem immediateRows_insufficient (high : Bool) :
    let a : RowSeam := (7,if high then 6 else 4)
    let b : RowSeam := (7,if high then 7 else 5)
    immediateRows high a = immediateRows high b ∧
      (playRows high a [0,if high then 0 else 1]).1 ≠
        (playRows high b [0,if high then 0 else 1]).1 := by
  cases high <;> decide +kernel

/-- Four common observations separate enough seams to bound every exact
    encoding, including nonlinear ones. The order of the four digits is
    fixed across both rules. -/
def rowProbe (high : Bool) (s : RowSeam) : Nat :=
  (middleRow high s.1 s.2 0).val * 512 +
  (middleRow high s.1 s.2 4).val * 64 +
  (middleRow high s.2 0 13).val * 8 +
  (middleRow high s.2 0 4).val

theorem rowProbe_agrees {high : Bool} {a b : RowSeam} (same : SameRowFuture high a b) :
    rowProbe high a = rowProbe high b := by
  obtain ⟨first,second⟩ := (sameRowFuture_iff_two high a b).mp same
  simp only [rowProbe,first,second]

def seamFromIndex (n : Nat) : RowSeam :=
  (⟨n/32%32,Nat.mod_lt _ (by decide)⟩,⟨n%32,Nat.mod_lt _ (by decide)⟩)

def increasing : List Nat → Bool
  | a::b::rest => decide (a<b) && increasing (b::rest)
  | _ => true

private theorem increasing_pairwise (xs : List Nat) (pass : increasing xs = true) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b rest =>
      rw [increasing,Bool.and_eq_true,decide_eq_true_eq] at pass
      have sorted := ih pass.2
      refine List.pairwise_cons.mpr ⟨?_,sorted⟩
      intro c member
      rcases List.mem_cons.mp member with rfl | inside
      · exact pass.1
      · exact Nat.lt_trans pass.1 ((List.pairwise_cons.mp sorted).1 c inside)

/-- A certificate consists of seam indices whose four output probes are
    strictly increasing. Distinct observations force distinct codes. -/
theorem rowProbe_width (high : Bool) (indices : List Nat)
    (pass : increasing (indices.map fun i => rowProbe high (seamFromIndex i)) = true)
    (size : Nat) (encode : RowSeam → Fin size)
    (exact : ∀ a b, encode a = encode b → SameRowFuture high a b) :
    indices.length ≤ size := by
  have distinct := increasing_pairwise _ pass
  have unique : (indices.map fun i => encode (seamFromIndex i)).Nodup :=
    List.pairwise_map.mpr ((List.pairwise_map.mp distinct).imp
      (fun lt eq => Nat.ne_of_lt lt (rowProbe_agrees (exact _ _ eq))))
  have bound := nodup_length_of_subset _ (List.finRange size) unique (fun i _ => mem_finRange i)
  simpa only [List.length_map,List.length_finRange] using bound

end CVLab.StencilCompletion

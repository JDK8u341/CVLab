import CVLab.FrontSixthMask

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

open ContiguousSeam.CountTransfer
open Diagram.Bucket.Sliding (phase_tag row_iff unit_sum)

private def leftPhase (l : Pair) : Fin 3 :=
  if l.1 then 0 else if l.2 then 1 else 2

/-- Direct point query. A nonempty kept run is periodic. With no tests
    to apply, write the left endpoints first, then the right endpoints,
    using false for all other positions. Checking both endpoint pairs
    will detect a disagreement on a shared position. -/
def fastBit (b : Bool) (n : Nat) (l r : Pair) (i : Nat) : Bool :=
  if b && decide (0 < n) then decide (i%3 = (leftPhase l).val)
  else if i = 0 then l.1 else if i = 1 then l.2
  else if i = n then r.1 else if i = n+1 then r.2 else false

/-- A fixed 4 by 4 table. Each entry inspects just the endpoints of
    the proposed witness, even for a run of arbitrarily many triples. -/
def fastTable (b : Bool) (n : Nat) : Transfer :=
  ContiguousSeam.CountTransfer.tabulate fun l r =>
    let x := fastBit b n l r
    decide (edgeBits x 0 = l ∧ edgeBits x n = r)

theorem fastTable_entry (b : Bool) (n : Nat) (l r : Pair) :
    entry (fastTable b n) l r = true ↔
      edgeBits (fastBit b n l r) 0 = l ∧ edgeBits (fastBit b n l r) n = r := by
  simp only [entry,fastTable,read_tabulate,decide_eq_true_eq]

theorem fastBit_sound (b : Bool) (n : Nat) (l r : Pair)
    (ok : entry (fastTable b n) l r = true) :
    Fits (List.replicate n b) l r (fastBit b n l r) := by
  obtain ⟨left,right⟩ := (fastTable_entry ..).mp ok
  refine ⟨left,by rwa [List.length_replicate],(valid_iff ..).mpr ?_⟩
  intro j hj hit
  rw [List.getElem_replicate] at hit
  rw [List.length_replicate] at hj
  have pos : 0 < n := by omega
  subst b
  simpa only [fastBit,decide_eq_true pos,Bool.and_self,if_true] using unit_sum j (leftPhase l)

/-- For kept triples the first pair determines the whole in-range
    sequence. Beyond the right endpoint the specification is silent. -/
theorem fastBit_unique {n : Nat} {l r : Pair} {x : Nat → Bool}
    (pos : 0 < n) (ok : Fits (List.replicate n true) l r x)
    (i : Nat) (inside : i < n+2) : fastBit true n l r i = x i := by
  let y := fun j : Fin (n+2) => x j.val
  have sat : Satisfies (Diagram.Bucket.sliding n) y := by
    apply (row_iff y).mpr
    intro t
    exact (valid_iff ..).mp ok.2.2 t.val (by simp) (by simp)
  have same := congrFun (phase_tag pos sat) ⟨i,inside⟩
  rw [← ok.1]
  simpa only [fastBit,decide_eq_true pos,Bool.and_self,if_true] using same

private theorem endpoints {b : Bool} {n : Nat} {l r : Pair} {x : Nat → Bool}
    (ok : Fits (List.replicate n b) l r x) (i : Nat)
    (endpt : i = 0 ∨ i = 1 ∨ i = n ∨ i = n+1) :
    fastBit b n l r i = x i := by
  by_cases kept : b && decide (0 < n)
  · obtain ⟨rfl,pos⟩ := Bool.and_eq_true_iff.mp kept
    exact fastBit_unique (of_decide_eq_true pos) ok i (by omega)
  have right := ok.2.1
  rw [List.length_replicate] at right
  rw [fastBit,if_neg kept,← ok.1,← right,edgeBits,edgeBits]
  split <;> first | subst i; rfl | skip
  split <;> first | subst i; rfl | skip
  split <;> first | subst i; rfl | skip
  split
  · subst i; rfl
  · omega

theorem fastTable_eq (b : Bool) (n : Nat) :
    fastTable b n = table (List.replicate n b) := by
  let m := List.replicate n b
  have eq : ContiguousSeam.CountTransfer.tabulate (entry (table m)) = table m := by
    have eta (f : Pair → Pair → Bool) : entry (ContiguousSeam.CountTransfer.tabulate f) = f :=
      funext fun l => funext fun r => read_tabulate f l r
    cases m <;> simp only [table_nil,table_cons,identity,join,eta]
  apply Eq.trans _ eq
  unfold fastTable
  apply congrArg ContiguousSeam.CountTransfer.tabulate
  funext l r
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,table_iff]
  constructor
  · exact fun pair => ⟨_,fastBit_sound b n l r ((fastTable_entry ..).mpr pair)⟩
  · rintro ⟨x,ok⟩
    have right : edgeBits x n = r := by simpa only [m,List.length_replicate] using ok.2.1
    refine ⟨Eq.trans ?_ ok.1,Eq.trans ?_ right⟩
    · exact Prod.ext (endpoints ok 0 (by omega)) (endpoints ok 1 (by omega))
    · exact Prod.ext (endpoints ok n (by omega)) (endpoints ok (n+1) (by omega))

/-- With both endpoints fixed this is even the pointwise least local
    witness. In a free run, every non-endpoint bit is false. -/
theorem fastBit_min (b : Bool) (n : Nat) (l r : Pair)
    (_ok : entry (fastTable b n) l r = true)
    (y : Nat → Bool) (good : Fits (List.replicate n b) l r y)
    (i : Nat) (hi : i < n+2) (on : fastBit b n l r i = true) : y i = true := by
  by_cases kept : b && decide (0 < n)
  · obtain ⟨rfl,pos⟩ := Bool.and_eq_true_iff.mp kept
    rwa [← fastBit_unique (of_decide_eq_true pos) good i hi]
  by_cases edge : i = 0 ∨ i = 1 ∨ i = n ∨ i = n+1
  · rwa [← endpoints good i edge]
  simp only [fastBit,if_neg kept,if_neg (show i ≠ 0 by omega),if_neg (show i ≠ 1 by omega),
    if_neg (show i ≠ n by omega),if_neg (show i ≠ n+1 by omega)] at on
  contradiction

/-- Changing only the right pair cannot affect an earlier position.
    This follows from the decoder itself, even for rejected endpoints. -/
theorem fastBit_prefix (b : Bool) (n : Nat) (l r s : Pair)
    (_hr : entry (fastTable b n) l r = true) (_hs : entry (fastTable b n) l s = true)
    (i : Nat) (hi : i < n) : fastBit b n l r i = fastBit b n l s i := by
  simp only [fastBit,if_neg (show i ≠ n by omega),if_neg (show i ≠ n+1 by omega)]

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

import CVLab.MovingBandSpacedSeam
import CVLab.MovingBandLateSeams

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand

private theorem reindex_quiet (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand width) (mirror : Bool) (cut : Int) :
    (band.reindexRows mirror cut).checkSeparator rule cut = band.checkSeparator rule 0 := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkSeparator_exact rule supported,PermanentlyQuiet,QuietRow,reindexRows_run,reindexRows_read,
    Int.sub_self,ite_self]

private theorem reindex_contribution (band : MovingBand width) (mirror : Bool) (cut y : Int) (x : Nat) :
    (band.reindexRows mirror cut).contribution y x =
      band.contribution (if mirror then cut-y else y-cut) x := by
  simp only [contribution,reindexRows_read]

/-- Translate a pair, reversing the order of the donors when reflecting. -/
theorem reindex_checkPair (rule : Rule) (supported : rule = life ∨ rule = highLife) (mirror : Bool)
    (cut : Int) (lower upper : MovingBand width) :
    (if mirror then checkPair rule cut (upper.reindexRows true cut) (lower.reindexRows true cut)
     else checkPair rule cut (lower.reindexRows false cut) (upper.reindexRows false cut)) =
      checkPair rule 0 lower upper := by
  apply Bool.eq_iff_iff.mpr
  cases mirror <;>
    simp only [Bool.false_eq_true,if_false,if_true,checkPair_iff_contributions rule supported,
      reindex_quiet rule supported,reindexRows_run,reindex_contribution,
      show cut-1-cut = -1 by omega,show cut+1-cut = 1 by omega,
      show cut-(cut-1) = 1 by omega,show cut-(cut+1) = -1 by omega,
      show (0 : Int)-1 = -1 by rfl,show (0 : Int)+1 = 1 by rfl,
      and_left_comm,Nat.add_comm]

namespace SpacedSeam

def donorAt (n : Nat) (below : Bool) (cut : Int) (code : Fin (count n)) : MovingBand (n+1) :=
  (donor n code).reindexRows (!below) cut

def testAt (n : Nat) (below : Bool) (cut : Int) (start : Fin n) : MovingBand (n+1) :=
  (windowTest (n+1) start.val).reindexRows (!below) cut

def compatible (rule : Rule) (n : Nat) (below : Bool) (cut : Int)
    (code : Fin (count n)) (context : MovingBand (n+1)) : Bool :=
  if below then checkPair rule cut (donorAt n below cut code) context
  else checkPair rule cut context (donorAt n below cut code)

theorem testAt_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (n : Nat) (below : Bool) (cut : Int) (code : Fin (count n)) (start : Fin n) :
    compatible rule n below cut code (testAt n below cut start) =
      (tripleReading (decode n code) start.val == 0) := by
  rw [← donor_test_exact rule supported n code start]
  have shifted := reindex_checkPair rule supported (!below) cut (donor n code) (windowTest (n+1) start.val)
  cases below <;>
    simpa only [compatible,donorAt,testAt,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true]
      using shifted

/-- Share a materialized one-dimensional row across many probes. -/
def probeReplies (n : Nat) (code : Fin (count n)) (starts : List (Fin n)) : List Bool :=
  let row := (samples n code).toArray
  starts.map fun start => tripleReading (fun j => row[j]?.getD false) start.val == 0

theorem probeReplies_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (n : Nat) (below : Bool) (cut : Int) (code : Fin (count n)) (starts : List (Fin n)) :
    probeReplies n code starts = starts.map fun start =>
      compatible rule n below cut code (testAt n below cut start) := by
  have read (j : Nat) :
      (samples n code).toArray[j]?.getD false = decode n code j := by
    simpa only [List.getElem?_toArray] using samples_read n code j
  simp only [probeReplies,tripleReading,read,testAt_exact rule supported]

/-- An arbitrary code must distinguish every row, even if the reader may use
    any algorithm and need only answer these finitely indexed probes. -/
theorem probe_capacity (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (n classes : Nat) (below : Bool) (cut : Int) (code : Fin (count n) → Fin classes)
    (reply : Fin classes → Fin n → Bool)
    (correct : ∀ word probe, reply (code word) probe = compatible rule n below cut word (testAt n below cut probe)) :
    count n ≤ classes := by
  have unique : ∀ a b, code a = code b → a = b := by
    intro a b same
    apply decode_injective n
    let answers (c : Fin classes) (x : Nat) : Bool :=
      if inside : x < n then reply c ⟨x,inside⟩ else false
    have read (word : Fin (count n)) (x : Nat) :
        (recover (answers (code word)) 0 n)[x]?.getD false = decode n word x := by
      have valid := decode_valid n word
      have observed (j : Nat) (_ : 0 ≤ j) (inside : j < 0+n) :
          answers (code word) j = (tripleReading (decode n word) j == 0) := by
        have fits : j < n := by omega
        dsimp only [answers]
        rw [dif_pos fits,correct,testAt_exact rule supported]
      simpa only [Nat.zero_add] using recover_read _ 0 n _ (by simpa only [Nat.zero_add] using valid) observed x
    funext x
    rw [← read a x,← read b x,same]
  let labels := (List.finRange (count n)).map code
  have distinct : labels.Nodup := by
    apply List.pairwise_map.mpr
    exact (finRange_distinct _).imp (fun different agree => different (unique _ _ agree))
  have fits := nodup_length_of_subset labels (List.finRange classes) distinct (fun label _ => mem_finRange label)
  simpa only [labels,List.length_map,List.length_finRange] using fits

/-- Restricted to the spaced donors, the same lower bound is attained
    even when the decoder must handle all opposing donors. -/
theorem code_capacity (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (n classes : Nat) (below : Bool) (cut : Int) :
    (∃ (code : Fin (count n) → Fin classes) (reply : Fin classes → MovingBand (n+1) → Bool),
      ∀ word context, reply (code word) context = compatible rule n below cut word context) ↔ count n ≤ classes := by
  constructor
  · rintro ⟨code,reply,correct⟩
    exact probe_capacity rule supported n classes below cut code
      (fun label probe => reply label (testAt n below cut probe)) (fun word probe => correct word _)
  · intro room
    refine ⟨fun i => i.castLE room,fun label context =>
      if inside : label.val < count n then compatible rule n below cut ⟨label.val,inside⟩ context else false,?_⟩
    intro word context
    have inside : (word.castLE room).val < count n := word.isLt
    dsimp only
    rw [dif_pos inside]
    rfl

/-- The bound also applies when the encoder must cover all donors at this width. -/
theorem universal_capacity_lower (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (n classes : Nat) (below : Bool) (cut : Int) (code : MovingBand (n+1) → Fin classes)
    (reply : Fin classes → MovingBand (n+1) → Bool)
    (correct : ∀ a b, reply (code a) b =
      if below then checkPair rule cut a b else checkPair rule cut b a) : count n ≤ classes := by
  apply (code_capacity rule supported n classes below cut).mp
  exact ⟨fun word => code (donorAt n below cut word),reply,fun word context => correct _ _⟩

/-- The least fixed-length binary budget for the restricted family. -/
def minBits (n : Nat) : Nat :=
  if count n = 1 then 0 else (count n-1).log2+1

theorem minBits_exact (n budget : Nat) : minBits n ≤ budget ↔ count n ≤ 2^budget := by
  have positive : 0 < count n := by
    induction n with
    | zero => decide
    | succ n prior => rw [count_succ]; omega
  by_cases one : count n = 1
  · have room : 1 ≤ 2^budget := Nat.two_pow_pos _
    simp [minBits,one,room]
  · have nonzero : count n-1 ≠ 0 := by omega
    rw [minBits,if_neg one,show (count n-1).log2+1 ≤ budget ↔ (count n-1).log2 < budget by omega,
      Nat.log2_lt nonzero]
    omega

theorem binary_capacity (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (n budget : Nat) (below : Bool) (cut : Int) :
    (∃ (code : Fin (count n) → Fin (2^budget)) (reply : Fin (2^budget) → MovingBand (n+1) → Bool),
      ∀ word context, reply (code word) context = compatible rule n below cut word context) ↔ minBits n ≤ budget := by
  exact (code_capacity rule supported n (2^budget) below cut).trans (minBits_exact n budget).symm

end SpacedSeam
end CVLab.CausalColumnSeam.ExteriorCut.MovingBand

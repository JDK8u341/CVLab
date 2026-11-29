import CVLab.NeighborSignatures

namespace CVLab

/-- The contribution from the three cells one column across a straight seam. -/
def tripleCount (a b c : Bool) : Nat := bit a + bit b + bit c

theorem seam_count_is_triple (line : Int → Bool) (y : Int) :
    maskedNeighborCount (fun p => decide (p.1 < 0)) (fun p => line p.2) (0, y) =
      tripleCount (line (y - 1)) (line y) (line (y + 1)) := by
  have before : y + (-1) = y - 1 := by omega
  unfold maskedNeighborCount moore
  simp only [List.filter_cons, List.filter_nil, add, Int.zero_add, Int.add_zero, before]
  cases first : line (y - 1) <;> cases second : line y <;> cases third : line (y + 1) <;>
    simp [first, second, third, tripleCount, bit]

/-- The counts emitted while appending bits to an initial two-bit overlap. -/
def seamCounts (a b : Bool) : List Bool → List Nat
  | [] => []
  | c :: tail => tripleCount a b c :: seamCounts b c tail

/-- Check or reconstruct exact integer counts with the two shared bits as state. -/
def realizeCounts (a b : Bool) : List Nat → Option (List Bool)
  | [] => some []
  | value :: rest =>
    if value = tripleCount a b false then (realizeCounts b false rest).map (false :: ·)
    else if value = tripleCount a b true then (realizeCounts b true rest).map (true :: ·)
    else none

theorem realizeCounts_complete (a b : Bool) (tail : List Bool) :
    realizeCounts a b (seamCounts a b tail) = some tail := by
  induction tail generalizing a b with
  | nil => rfl
  | cons c tail ih =>
    cases c with
    | false => simp [seamCounts, realizeCounts, ih]
    | true =>
      have different : tripleCount a b true ≠ tripleCount a b false := by simp [tripleCount, bit]
      simp [seamCounts, realizeCounts, ih, different]

theorem realizeCounts_sound (a b : Bool) (counts : List Nat) (tail : List Bool)
    (result : realizeCounts a b counts = some tail) : seamCounts a b tail = counts := by
  induction counts generalizing a b tail with
  | nil =>
    cases tail <;> simp_all [realizeCounts, seamCounts]
  | cons value rest ih =>
    unfold realizeCounts at result
    split at result
    · rename_i headCount
      cases performed : realizeCounts b false rest with
      | none => simp [performed] at result
      | some bits =>
        rw [performed] at result
        have decoded : false :: bits = tail := Option.some.inj result
        rw [← decoded]
        simp [seamCounts, ← headCount, ih b false bits performed]
    · split at result
      · rename_i headCount
        cases performed : realizeCounts b true rest with
        | none => simp [performed] at result
        | some bits =>
          rw [performed] at result
          have decoded : true :: bits = tail := Option.some.inj result
          rw [← decoded]
          simp [seamCounts, ← headCount, ih b true bits performed]
      · contradiction

def seamRealizable (counts : List Nat) : Prop := ∃ a b tail, seamCounts a b tail = counts

def seedOptions : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

def seamWitnesses (counts : List Nat) : List (Bool × Bool × List Bool) :=
  seedOptions.filterMap fun (a, b) => (realizeCounts a b counts).map fun bits => (a, b, bits)

theorem seamWitnesses_iff (counts : List Nat) (a b : Bool) (bits : List Bool) :
    (a, b, bits) ∈ seamWitnesses counts ↔ seamCounts a b bits = counts := by
  have seed : (a, b) ∈ seedOptions := by cases a <;> cases b <;> decide
  constructor
  · intro member
    obtain ⟨⟨first, second⟩, _, result⟩ := List.mem_filterMap.mp member
    cases found : realizeCounts first second counts with
    | none => simp [found] at result
    | some tail =>
      simp only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at result
      obtain ⟨rfl, rfl, rfl⟩ := result
      exact realizeCounts_sound _ _ _ _ found
  · intro equal
    apply List.mem_filterMap.mpr
    refine ⟨(a, b), seed, ?_⟩
    simp only [← equal, realizeCounts_complete, Option.map_some]
    rfl

theorem seamWitnesses_cover (counts : List Nat) : seamRealizable counts ↔ seamWitnesses counts ≠ [] := by
  constructor
  · rintro ⟨a, b, bits, realizes⟩ empty
    have member := (seamWitnesses_iff counts a b bits).mpr realizes
    rw [empty] at member
    nomatch member
  · intro nonempty
    cases found : seamWitnesses counts with
    | nil => exact False.elim (nonempty found)
    | cons entry tail =>
      have member : entry ∈ seamWitnesses counts := by rw [found]; simp
      obtain ⟨a,b,bits⟩ := entry
      exact ⟨a,b,bits,(seamWitnesses_iff counts a b bits).mp member⟩

theorem seamWitnesses_bound (counts : List Nat) : (seamWitnesses counts).length ≤ 4 :=
  List.length_filterMap_le _ seedOptions

theorem minimal_pairwise_obstruction :
    seamRealizable [0, 1] ∧ seamRealizable [1, 0] ∧ ¬ seamRealizable [0, 1, 0] := by
  refine ⟨⟨false, false, [false, true], rfl⟩, ⟨true, false, [false, false], rfl⟩, ?_⟩
  rw [seamWitnesses_cover]
  decide +kernel

theorem no_shorter_pairwise_obstruction (counts : List Nat) (size : counts.length ≤ 2)
    (singles : ∀ c ∈ counts, seamRealizable [c])
    (pairs : ∀ a b tail, counts = a :: b :: tail → seamRealizable [a,b]) : seamRealizable counts := by
  cases counts with
  | nil => exact ⟨false, false, [], rfl⟩
  | cons a rest =>
    cases rest with
    | nil => exact singles a (by simp)
    | cons b tail =>
      have empty : tail = [] := by
        have len : tail.length = 0 := by simp only [List.length_cons] at size; omega
        exact List.length_eq_zero_iff.mp len
      subst tail
      exact pairs a b [] rfl

def countWords : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => [0,1,2,3].flatMap fun k => (countWords n).map (k :: ·)

def countWordAccepted (word : List Nat) : Bool := !(seamWitnesses word).isEmpty

def adjacentCountsAccepted : List Nat → Bool
  | [] => true
  | [a] => countWordAccepted [a]
  | a :: b :: rest => countWordAccepted [a,b] && adjacentCountsAccepted (b :: rest)

theorem three_count_obstructions : ((countWords 3).filter fun word =>
    adjacentCountsAccepted word && !countWordAccepted word) = [[0,1,0], [3,2,3]] := by decide +kernel

theorem short_count_signature_counts : ([1,2,3,4,5].map fun n =>
    ((countWords n).filter countWordAccepted).length) = [4,10,24,54,114] := by decide +kernel

def siteDifference (a b : Nat → Bool) (i : Nat) : Int := (bit (a i) : Int) - bit (b i)

theorem equal_counts_iff_periodic_difference (a b : Nat → Bool) (n : Nat) :
    (∀ j ≤ n, tripleCount (a j) (a (j+1)) (a (j+2)) = tripleCount (b j) (b (j+1)) (b (j+2))) ↔
      (siteDifference a b 0 + siteDifference a b 1 + siteDifference a b 2 = 0 ∧
        ∀ j < n, siteDifference a b (j+3) = siteDifference a b j) := by
  constructor
  · intro equal
    refine ⟨?_, ?_⟩
    · have zero := equal 0 (Nat.zero_le _)
      unfold tripleCount at zero
      simp only [Nat.zero_add] at zero
      unfold siteDifference
      omega
    · intro j inside
      have before := equal j (Nat.le_of_lt inside)
      have after := equal (j + 1) inside
      unfold tripleCount at before after
      change bit (a (j+1)) + bit (a (j+2)) + bit (a (j+3)) =
        bit (b (j+1)) + bit (b (j+2)) + bit (b (j+3)) at after
      unfold siteDifference
      omega
  · rintro ⟨zero, repeats⟩ j bound
    have sums : ∀ k ≤ n, siteDifference a b k + siteDifference a b (k+1) + siteDifference a b (k+2) = 0 := by
      intro k within
      induction k with
      | zero => exact zero
      | succ k ih =>
        have earlier := ih (Nat.le_trans (Nat.le_succ k) within)
        have repeatSite := repeats k within
        change siteDifference a b (k+1) + siteDifference a b (k+2) + siteDifference a b (k+3) = 0
        omega
    have zeroHere := sums j bound
    unfold siteDifference at zeroHere
    unfold tripleCount
    omega

theorem equal_counts_residue_difference (a b : Nat → Bool) (n : Nat)
    (equal : ∀ j ≤ n, tripleCount (a j) (a (j+1)) (a (j+2)) = tripleCount (b j) (b (j+1)) (b (j+2))) :
    ∀ i ≤ n + 2, siteDifference a b i = siteDifference a b (i % 3) := by
  have repeats := ((equal_counts_iff_periodic_difference a b n).mp equal).2
  intro i
  induction i using Nat.strongRecOn with
  | ind i earlier =>
    intro bound
    by_cases first : i < 3
    · rw [Nat.mod_eq_of_lt first]
    · have previous : i - 3 < n := by omega
      have move := repeats (i - 3) previous
      have back := earlier (i - 3) (by omega) (by omega)
      have index : i - 3 + 3 = i := by omega
      have sameResidue : (i - 3) % 3 = i % 3 := by omega
      rwa [index, back, sameResidue] at move

def seamParity (a b : Bool) : List Bool → List Bool
  | [] => []
  | c :: rest => (a ^^ b ^^ c) :: seamParity b c rest

def realizeParity (a b : Bool) : List Bool → List Bool
  | [] => []
  | value :: rest =>
    let c := value ^^ a ^^ b
    c :: realizeParity b c rest

theorem realizeParity_complete (a b : Bool) (tail : List Bool) :
    realizeParity a b (seamParity a b tail) = tail := by
  induction tail generalizing a b with
  | nil => rfl
  | cons c rest ih =>
    have cancel : (a ^^ b ^^ c ^^ a ^^ b) = c := by cases a <;> cases b <;> cases c <;> decide
    simp only [seamParity, realizeParity, cancel, ih]

theorem realizeParity_sound (a b : Bool) (signature : List Bool) :
    seamParity a b (realizeParity a b signature) = signature := by
  induction signature generalizing a b with
  | nil => rfl
  | cons value rest ih =>
    have cancel : (a ^^ b ^^ (value ^^ a ^^ b)) = value := by cases a <;> cases b <;> cases value <;> decide
    simp only [seamParity, realizeParity, cancel, ih]

theorem seamParity_is_mod_two (a b : Bool) (tail : List Bool) :
    seamParity a b tail = (seamCounts a b tail).map fun count => count % 2 == 1 := by
  induction tail generalizing a b with
  | nil => rfl
  | cons c rest ih =>
    have head : (a ^^ b ^^ c) = ((tripleCount a b c) % 2 == 1) := by
      cases a <;> cases b <;> cases c <;> decide
    simp only [seamParity, seamCounts, List.map_cons, head, ih]

end CVLab

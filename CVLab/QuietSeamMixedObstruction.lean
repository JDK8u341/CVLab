import CVLab.QuietSeamMixedBank

namespace CVLab.CausalColumnSeam.SecondCut

private theorem one_row_early_rank (bank : MixedBank span) (high : Bool) (origin : Int) (line : Int → Bool)
    (rows other : Nat → Row) (same : boundary rows 1 = boundary other 1) :
    run (firstChecks high origin line bank.early) rows 1 = run (firstChecks high origin line bank.early) other 1 := by
  have one : streamFrame rows 0 1 = streamFrame other 0 1 := congrArg Prod.fst same
  have two : streamFrame rows 0 2 = streamFrame other 0 2 := congrArg (fun p : Boundary => p.2.1) same
  have three : streamFrame rows 0 3 = streamFrame other 0 3 := congrArg (fun p : Boundary => p.2.2.1) same
  simp only [run,firstChecks,Check.advance,Check.monitor,firstPulse,firstClear,one,two,three]

/-- Through one scanned row, the early rank at a shared boundary is fixed.
    Such a prefix cannot exhibit incompatible positive rank requirements. -/
theorem combine_ranks_through_one_row (bank : MixedBank span) (high : Bool) (origin : Int) (line : Int → Bool)
    (n : Nat) (short : n ≤ 1) (rows other : Nat → Row) (same : boundary rows n = boundary other n) :
    ∃ together : Nat → Row, boundary together n = boundary rows n ∧
      run (firstChecks high origin line bank.early) together n = run (firstChecks high origin line bank.early) rows n ∧
      run (bankChecks high origin line bank.late) together n = run (bankChecks high origin line bank.late) other n := by
  refine ⟨other,same.symm,?_,rfl⟩
  have size : n = 0 ∨ n = 1 := by omega
  rcases size with rfl|rfl
  · rfl
  · exact (one_row_early_rank bank high origin line rows other same).symm

private def seamBlank : Int → Bool := fun _ => false

private def endRows : Boundary := (3,2,0,0)

private def prefixAtEnd (endRows : Boundary) (a b : Row) : Nat → Row
  | 0 => a
  | 1 => b
  | j+2 => prefixRows endRows j

private def earlyRank (high : Bool) (rows : Nat → Row) : Nat :=
  run (firstChecks (span := 2) high 0 seamBlank []) rows 2

private def lateRank (high : Bool) (rows : Nat → Row) : Nat :=
  run (bankChecks (span := 2) high 0 seamBlank []) rows 2

private theorem prefix_exact (rows : Nat → Row) (endRows : Boundary) (h : boundary rows 2 = endRows) :
    ∀ i, i ≤ 5 → rows i = prefixAtEnd endRows (rows 0) (rows 1) i := by
  intro i fits
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases indices with rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · exact congrArg Prod.fst h
  · exact congrArg (fun p : Boundary => p.2.1) h
  · exact congrArg (fun p : Boundary => p.2.2.1) h
  · exact congrArg (fun p : Boundary => p.2.2.2) h

private def attained : List (Nat × Nat) := [(1,1),(1,2),(1,3),(2,1),(2,2)]

private theorem prefix_rank_pairs (high : Bool) (rank : Nat × Nat) :
    (∃ a b : Row, (earlyRank high (prefixAtEnd endRows a b),lateRank high (prefixAtEnd endRows a b)) = rank) ↔ rank ∈ attained := by
  have bounds : ∀ high a b, (earlyRank high (prefixAtEnd endRows a b),lateRank high (prefixAtEnd endRows a b)) ∈ attained :=
    by decide +kernel
  have covers : ∀ high, ∀ r ∈ attained, ∃ a b : Row,
      (earlyRank high (prefixAtEnd endRows a b),lateRank high (prefixAtEnd endRows a b)) = r := by
    intro rule r mem
    simp only [attained,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,0,by cases rule <;> decide +kernel⟩
    · exact ⟨0,1,by cases rule <;> decide +kernel⟩
    · exact ⟨0,2,by cases rule <;> decide +kernel⟩
    · exact ⟨1,3,by cases rule <;> decide +kernel⟩
    · exact ⟨0,3,by cases rule <;> decide +kernel⟩
  exact ⟨fun ⟨a,b,e⟩ => e ▸ bounds high a b, covers high rank⟩

/-- At the prescribed common boundary the separate maxima are attained by
    different histories, even on an empty seam in both physical rules. -/
theorem mixed_rank_pairs (high : Bool) (rank : Nat × Nat) :
    (∃ rows : Nat → Row, boundary rows 2 = (3,2,0,0) ∧
      (run (firstChecks (span := 2) high 0 seamBlank []) rows 2,
       run (bankChecks (span := 2) high 0 seamBlank []) rows 2) = rank) ↔
    rank ∈ [(1,1),(1,2),(1,3),(2,1),(2,2)] := by
  change (∃ rows : Nat → Row, boundary rows 2 = endRows ∧
    (earlyRank high rows,lateRank high rows) = rank) ↔ rank ∈ attained
  rw [← prefix_rank_pairs high rank]
  constructor
  · rintro ⟨rows,h,values⟩
    have same : ∀ i, i ≤ 2+3 → rows i = prefixAtEnd endRows (rows 0) (rows 1) i := prefix_exact rows endRows h
    unfold earlyRank lateRank at values ⊢
    rw [run_congr _ _ _ _ same,run_congr _ _ _ _ same] at values
    exact ⟨rows 0,rows 1,values⟩
  · rintro ⟨a,b,h⟩
    exact ⟨prefixAtEnd endRows a b,rfl,h⟩

def deadAtFirst : QuietProbe.Observation 2 := ⟨0,0,false,by decide,by decide⟩

def deadAtSecond : QuietProbe.Observation 2 := ⟨1,0,false,by decide,by decide⟩

/-- With a fixed four-row boundary, the two physical observations demand
    contradictory values of the same forgotten row. Both observations
    include their own clearance requirement. -/
theorem pinned_dead_observations (high : Bool) (rows : Int → Row)
    (pinned : boundary (sampledRows 0 rows) 2 = (0,2,3,2)) :
    (firstPhysical deadAtFirst high 0 seamBlank rows ↔ rows (-1) ≠ 3) ∧
    (physical deadAtSecond high 0 seamBlank rows ↔ rows (-1) = 3) := by
  let stream := sampledRows 0 rows
  let before := prefixAtEnd (0,2,3,2)
  have same := prefix_exact stream (0,2,3,2) pinned
  have earlyTable : ∀ high a b, 0 < run (firstChecks high 0 seamBlank [deadAtFirst]) (before a b) 2 ↔ b ≠ 3 :=
    by decide +kernel
  have lateTable : ∀ high a b, 0 < run (bankChecks high 0 seamBlank [deadAtSecond]) (before a b) 2 ↔ b = 3 :=
    by decide +kernel
  have early := runFirst_exact high 0 seamBlank [deadAtFirst] stream
  have late := runBank_exact high 0 seamBlank [deadAtSecond] stream
  simp only [List.mem_singleton,forall_eq] at early late
  rw [firstPhysical_exact,physical_exact,← early,← late]
  rw [run_congr (firstChecks _ _ _ _) _ _ _ same,run_congr (bankChecks _ _ _ _) _ _ _ same]
  exact ⟨earlyTable high (stream 0) (stream 1),lateTable high (stream 0) (stream 1)⟩

def threePairSeam (y : Int) : Bool := y == -1 || y == 2 || y == 5

def threePairBank : MixedBank 4 :=
  ⟨[⟨0,0,true,by decide,by decide⟩],[⟨3,0,true,by decide,by decide⟩]⟩

private def prefixFour (a b c d : Row) : Nat → Row
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | i+4 => prefixRows (0,1,3,3) i

private def threeFirst (high : Bool) (rows : Nat → Row) : Nat :=
  run (firstChecks high 0 threePairSeam threePairBank.early) rows 4

private def threeLate (high : Bool) (rows : Nat → Row) : Nat :=
  run (bankChecks high 0 threePairSeam threePairBank.late) rows 4

private def threePairs : List (Nat × Nat) := [(1,4),(3,3),(4,2),(4,1)]

set_option maxHeartbeats 0 in
private theorem prefixFour_pairs : ∀ high a b c d,
    let rows := prefixFour a b c d
    0 < threeFirst high rows → 0 < threeLate high rows →
      (threeFirst high rows,threeLate high rows) ∈ threePairs := by decide +kernel

/-- Two live observations at opposite ends of this interval leave three
    incomparable maximal rank pairs at one common geometric boundary. -/
theorem three_maximal_pairs (high : Bool) (rank : Nat × Nat) :
    (∃ rows : Nat → Row, boundary rows 4 = (0,1,3,3) ∧
      0 < run (firstChecks high 0 threePairSeam threePairBank.early) rows 4 ∧
      0 < run (bankChecks high 0 threePairSeam threePairBank.late) rows 4 ∧
      (run (firstChecks high 0 threePairSeam threePairBank.early) rows 4,
        run (bankChecks high 0 threePairSeam threePairBank.late) rows 4) = rank) ↔
    rank ∈ [(1,4),(3,3),(4,2),(4,1)] := by
  change (∃ rows : Nat → Row, boundary rows 4 = (0,1,3,3) ∧
    0 < threeFirst high rows ∧ 0 < threeLate high rows ∧ (threeFirst high rows,threeLate high rows) = rank) ↔ rank ∈ threePairs
  constructor
  · rintro ⟨rows,pinned,first,late,rfl⟩
    let clipped := prefixFour (rows 0) (rows 1) (rows 2) (rows 3)
    have same (j : Nat) (fits : j ≤ 4+3) : rows j = clipped j := by
      have place : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases place with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact congrArg Prod.fst pinned
      · exact congrArg (fun p : Boundary => p.2.1) pinned
      · exact congrArg (fun p : Boundary => p.2.2.1) pinned
      · exact congrArg (fun p : Boundary => p.2.2.2) pinned
    have sameFirst : threeFirst high rows = threeFirst high clipped := run_congr _ _ _ _ same
    have sameLate : threeLate high rows = threeLate high clipped := run_congr _ _ _ _ same
    rw [sameFirst] at first
    rw [sameLate] at late
    rw [sameFirst,sameLate]
    exact prefixFour_pairs high _ _ _ _ first late
  · intro mem
    simp only [threePairs,List.mem_cons,List.not_mem_nil,or_false] at mem
    have make (a b c d : Row) (h : (threeFirst high (prefixFour a b c d),threeLate high (prefixFour a b c d)) = rank)
        (positive : 0 < rank.1 ∧ 0 < rank.2) :
        ∃ rows : Nat → Row, boundary rows 4 = (0,1,3,3) ∧
          0 < threeFirst high rows ∧ 0 < threeLate high rows ∧ (threeFirst high rows,threeLate high rows) = rank := by
      have values : 0 < (threeFirst high (prefixFour a b c d),threeLate high (prefixFour a b c d)).1 ∧
          0 < (threeFirst high (prefixFour a b c d),threeLate high (prefixFour a b c d)).2 := h.symm ▸ positive
      exact ⟨prefixFour a b c d,rfl,values.1,values.2,h⟩
    rcases mem with rfl|rfl|rfl|rfl
    · exact make 0 0 1 1 (by cases high <;> decide +kernel) (by decide)
    · exact make 0 1 0 1 (by cases high <;> decide +kernel) (by decide)
    · exact make 0 0 0 3 (by cases high <;> decide +kernel) (by decide)
    · exact make 3 0 0 3 (by cases high <;> decide +kernel) (by decide)

end CVLab.CausalColumnSeam.SecondCut

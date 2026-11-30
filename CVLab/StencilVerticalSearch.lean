import CVLab.StencilVerticalCount

namespace CVLab.StencilCompletion

private theorem sumRows_pos (values : Row5 → Nat) :
    0 < sumRows values ↔ ∃ a, 0 < values a := by
  unfold sumRows
  constructor
  · intro positive
    obtain ⟨_,member,nonzero⟩ := Nat.sum_pos_iff_exists_pos.mp positive
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp member
    exact ⟨row,nonzero⟩
  · rintro ⟨row,nonzero⟩
    exact Nat.sum_pos_iff_exists_pos.mpr ⟨values row,List.mem_map.mpr ⟨row,mem_finRange _,rfl⟩,nonzero⟩

private theorem scanCount_pos (high : Bool) (want : Row3) (old : RowWeights) (b c : Row5) :
    0 < scanCount high want old b c ↔
      ∃ a, 0 < old a b ∧ middleRow high a b c = want := by
  rw [scanCount,sumRows_pos]
  apply exists_congr
  intro a
  unfold rowFilter
  by_cases matchRow : middleRow high a b c = want
  · simp [matchRow,bit]
  · have test : (middleRow high a b c == want) = false := Bool.eq_false_iff.mpr
      (fun yes => matchRow (beq_iff_eq.mp yes))
    simp [matchRow,test,bit]

private theorem scanRows_cons (high : Bool) (old : RowWeights) (want : Row3) (tail : List Row3) :
    scanRows high old (want::tail) = scanRows high (scanCount high want old) tail := by
  simp only [scanRows,List.foldl_cons]

/-- The row transfer decides exact typed realizability. A positive initial
    weight allows the corresponding input seam, and the exit is fixed. -/
theorem scanRows_positive (high : Bool) (old : RowWeights) (word : List Row3) (exit : RowSeam) :
    0 < scanRows high old word exit.1 exit.2 ↔
      ∃ entry, 0 < old entry.1 entry.2 ∧ Nonempty (RowFragment high entry exit word) := by
  induction word generalizing old with
  | nil =>
    constructor
    · intro positive
      exact ⟨exit,positive,⟨⟨[],rfl⟩⟩⟩
    · rintro ⟨entry,positive,⟨fr⟩⟩
      have length := playRows_length high entry fr.fill
      have checked := fr.checked
      rw [checked] at length
      have empty : fr.fill = [] := List.length_eq_zero_iff.mp length.symm
      rw [empty,playRows] at checked
      have same : entry = exit := congrArg Prod.snd checked
      change 0 < old exit.1 exit.2
      rw [← same]
      exact positive
  | cons want tail ih =>
    rw [scanRows_cons,ih]
    constructor
    · rintro ⟨⟨b,c⟩,positive,⟨suffix⟩⟩
      obtain ⟨a,initial,head⟩ := (scanCount_pos high want old b c).mp positive
      let first : RowFragment high (a,b) (b,c) [want] :=
        ⟨[c],by simp only [playRows,head]⟩
      exact ⟨(a,b),initial,⟨first.attach suffix⟩⟩
    · rintro ⟨⟨a,b⟩,positive,⟨fr⟩⟩
      have checked := fr.checked
      cases fill : fr.fill with
      | nil => simp [fill,playRows] at checked
      | cons c rest =>
        rw [fill,playRows] at checked
        have outputs := congrArg Prod.fst checked
        obtain ⟨first,later⟩ := List.cons.inj outputs
        have sameExit : (playRows high (b,c) rest).2 = exit := congrArg Prod.snd checked
        let suffix : RowFragment high (b,c) exit tail :=
          ⟨rest,Prod.ext later sameExit⟩
        exact ⟨(b,c),(scanCount_pos high want old b c).mpr ⟨a,positive,first⟩,⟨suffix⟩⟩

def pinEntry (entry : RowSeam) : CountTable :=
  Vector.ofFn fun a => Vector.ofFn fun b => bit ((a,b) == entry)

theorem pinEntry_positive (entry : RowSeam) (a b : Row5) :
    0 < fromTable (pinEntry entry) a b ↔ (a,b) = entry := by
  change 0 < (pinEntry entry)[a.val][b.val] ↔ _
  simp only [pinEntry,Vector.getElem_ofFn,bit,beq_iff_eq]
  by_cases equal : (a,b) = entry <;> simp [equal]

/-- The executable test only retains one 32-by-32 table at each step.
    It is complete for prescribed entries and exits, including empty words. -/
theorem rowFragment_iff_transfer (high : Bool) (entry exit : RowSeam) (word : List Row3) :
    Nonempty (RowFragment high entry exit word) ↔
      0 < fromTable (viaTables high (pinEntry entry) word) exit.1 exit.2 := by
  rw [viaTables_exact,scanRows_positive]
  constructor
  · intro found
    exact ⟨entry,(pinEntry_positive entry entry.1 entry.2).mpr rfl,found⟩
  · rintro ⟨⟨a,b⟩,positive,found⟩
    exact (pinEntry_positive entry a b).mp positive ▸ found

end CVLab.StencilCompletion

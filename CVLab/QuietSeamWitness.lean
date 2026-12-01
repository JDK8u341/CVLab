import CVLab.QuietSeamLocal

namespace CVLab.CausalColumnSeam.QuietProbe

abbrev RowTest := Row → Row → Row → Bool

def FitsRows : List RowTest → Row → Row → List Row → Prop
  | [], _, _, rows => rows = []
  | _::_, _, _, [] => False
  | test::tail, a, b, c::rest => test a b c = true ∧ FitsRows tail b c rest

theorem fitsRows_length (tests : List RowTest) (a b : Row) (suffix : List Row)
    (fits : FitsRows tests a b suffix) : suffix.length = tests.length := by
  induction tests generalizing a b suffix with
  | nil =>
    have same : suffix = [] := fits
    rw [same]
    rfl
  | cons test rest ih =>
    cases suffix with
    | nil => exact False.elim fits
    | cons c following =>
      obtain ⟨_,valid⟩ := fits
      simp only [List.length_cons,ih _ _ _ valid]

private abbrev WitnessTable := Vector (Vector (Option (List Row)) 8) 8

private def entry (table : WitnessTable) (a b : Row) : Option (List Row) :=
  (table.get a).get b

private def witnessTable : List RowTest → WitnessTable
  | [] => .ofFn fun _ => .ofFn fun _ => some []
  | test::rest =>
    let after := witnessTable rest
    .ofFn fun a => .ofFn fun b => (List.finRange 8).findSome? fun c =>
      if test a b c then (entry after b c).map (c :: ·) else none

private theorem get_ofFn (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  simp only [Vector.getElem_ofFn]

private theorem entry_next (test : RowTest) (rest : List RowTest) (a b : Row) :
    entry (witnessTable (test::rest)) a b =
      (List.finRange 8).findSome? fun c =>
        if test a b c then (entry (witnessTable rest) b c).map (c :: ·) else none := by
  simp only [entry,witnessTable,get_ofFn]

private theorem table_sound (tests : List RowTest) (a b : Row) (rows : List Row)
    (found : entry (witnessTable tests) a b = some rows) : FitsRows tests a b rows := by
  induction tests generalizing a b rows with
  | nil =>
    simpa [entry,witnessTable,get_ofFn,FitsRows,Eq.comm] using found
  | cons test tail ih =>
    rw [entry_next] at found
    obtain ⟨c,_,foundNext⟩ := List.exists_of_findSome?_eq_some found
    by_cases accepts : test a b c = true
    · rw [if_pos accepts] at foundNext
      cases following : entry (witnessTable tail) b c with
      | none => simp [following] at foundNext
      | some suffix =>
        rw [following] at foundNext
        have contiguous : c::suffix = rows := Option.some.inj foundNext
        rw [← contiguous]
        exact ⟨accepts,ih _ _ _ following⟩
    · simp [Bool.eq_false_iff.mpr accepts] at foundNext

private theorem table_complete (tests : List RowTest) (a b : Row) (sample : List Row)
    (fits : FitsRows tests a b sample) : ∃ rows, entry (witnessTable tests) a b = some rows := by
  induction tests generalizing a b sample with
  | nil => exact ⟨[],by simp [witnessTable,entry,get_ofFn]⟩
  | cons test tail ih =>
    cases sample with
    | nil => exact False.elim fits
    | cons c remaining =>
      obtain ⟨first,rest⟩ := fits
      obtain ⟨other,following⟩ := ih b c remaining rest
      cases answer : entry (witnessTable (test::tail)) a b with
      | some rows => exact ⟨rows,rfl⟩
      | none =>
        rw [entry_next] at answer
        have impossible := List.findSome?_eq_none_iff.mp answer c (mem_finRange c)
        simp [first,following] at impossible

/-- A 64-entry suffix table chooses an exterior row at each position.
    There are at most eight attempts per entry. -/
def witnessRows (tests : List RowTest) : Option (Row × Row × List Row) :=
  let ready := witnessTable tests
  (List.finRange 8).findSome? fun a =>
    (List.finRange 8).findSome? fun b => (entry ready a b).map fun rows => (a,b,rows)

theorem witnessRows_sound (tests : List RowTest) (a b : Row) (rows : List Row)
    (found : witnessRows tests = some (a,b,rows)) : FitsRows tests a b rows := by
  obtain ⟨u,_,remaining⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨v,_,last⟩ := List.exists_of_findSome?_eq_some remaining
  cases continuation : entry (witnessTable tests) u v with
  | none => simp [continuation] at last
  | some suffix =>
    rw [continuation] at last
    have eq : (u,v,suffix) = (a,b,rows) := Option.some.inj last
    have components : u = a ∧ v = b ∧ suffix = rows := by simpa only [Prod.mk.injEq] using eq
    obtain ⟨rfl,rfl,rfl⟩ := components
    exact table_sound _ _ _ _ continuation

theorem witnessRows_complete (tests : List RowTest) (a b : Row) (sample : List Row)
    (fits : FitsRows tests a b sample) : ∃ answer, witnessRows tests = some answer := by
  obtain ⟨suffix,atEntry⟩ := table_complete tests a b sample fits
  cases found : witnessRows tests with
  | some answer => exact ⟨answer,rfl⟩
  | none =>
    have noStart := List.findSome?_eq_none_iff.mp found a (mem_finRange a)
    have noNext := List.findSome?_eq_none_iff.mp noStart b (mem_finRange b)
    simp [atEntry] at noNext

theorem fitsFromStream (tests : List RowTest) (rows : Nat → Row)
    (passes : ∀ i : Fin tests.length, tests[i] (rows i.val) (rows (i.val+1)) (rows (i.val+2)) = true) :
    ∃ suffix, FitsRows tests (rows 0) (rows 1) suffix := by
  induction tests generalizing rows with
  | nil => exact ⟨[],rfl⟩
  | cons test rest ih =>
    have later (i : Fin rest.length) :
        rest[i] (rows (i.val+1)) (rows (i.val+1+1)) (rows (i.val+2+1)) = true := by
      exact passes ⟨i.val+1,by simp only [List.length_cons,Nat.succ_lt_succ_iff]; exact i.isLt⟩
    obtain ⟨suffix,ok⟩ := ih (fun i => rows (i+1)) later
    exact ⟨rows 2 :: suffix,passes ⟨0,by simp⟩,ok⟩

theorem fitsAt (tests : List RowTest) (a b : Row) (suffix : List Row)
    (fits : FitsRows tests a b suffix) (j : Fin tests.length) :
    let word := a::b::suffix
    tests[j] (word.getD j.val 0) (word.getD (j.val+1) 0) (word.getD (j.val+2) 0) = true := by
  induction tests generalizing a b suffix with
  | nil => exact Fin.elim0 j
  | cons test rest ih =>
    cases suffix with
    | nil => exact False.elim fits
    | cons next tail =>
      obtain ⟨first,remaining⟩ := fits
      rcases j with ⟨i,bound⟩
      cases i with
      | zero => exact first
      | succ n =>
        exact ih b next tail remaining ⟨n,by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using bound⟩

end CVLab.CausalColumnSeam.QuietProbe

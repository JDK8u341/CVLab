import CVLab.QuietSeamBankWitness
import CVLab.QuietSeamBankObstruction

open CVLab.CausalColumnSeam.QuietProbe

private inductive Slot : Nat → Type where
  | single : Slot 1
  | triple : Slot 3

private def bank : BankForm Slot 7 :=
  .both (.place 1 (by decide) (.hole .single)) (.place 3 (by decide) (.hole .triple))

private def binding : ∀ {n}, Slot n → List (Observation n)
  | _, .single => [livePoint 0]
  | _, .triple => [allRowsDeadRequest 1]

private def blank : Int → Bool := fun _ => false

#eval bank.solves binding false (-4) blank
#eval bank.solves binding true (-4) blank
#eval (bank.findExterior binding false (-4) blank).isSome
#eval (bank.findExterior binding true (-4) blank).isSome

example (high : Bool) : solveBank high (fun _ => 0) (intervalConflict 4) = false :=
  intervalConflict_rejected high 4 _

example (high : Bool) : solveBank high (fun _ => 0) (intervalConflictWithout 4 6) = true :=
  intervalConflictWithout_realized high 4 6

example : bank.solves binding false (-4) blank = true := by decide +kernel

private def blankWord : Vector Bool 14 := #v[false,true,false,true,false,false,true,true,true,false,true,true,false,true]

private def wordQuery (i : Fin 14) : Observation 14 := ⟨i.val,0,blankWord.get i,by omega,i.isLt⟩

private def wordQueries (keep : Fin 14 → Bool) : List (Observation 14) :=
  ((List.finRange 14).filter keep).map wordQuery

private theorem wordQuery_exact (i : Fin 14) (clear front : Nat → Bool) :
    (wordQuery i).satisfied clear front ↔ clear i.val = true ∧ front i.val = blankWord.get i := by
  have allAt (f : Nat → Bool) : (∀ j, i.val ≤ j → j ≤ i.val → f j = true) ↔ f i.val = true := by
    exact ⟨fun all => all _ (Nat.le_refl _) (Nat.le_refl _),fun one _ left right => Nat.le_antisymm left right ▸ one⟩
  have anyAt : (∃ j, i.val ≤ j ∧ j ≤ i.val ∧ front j = false) ↔ front i.val = false := by
    exact ⟨fun ⟨_,lo,hi,dead⟩ => (Nat.le_antisymm lo hi).symm ▸ dead,fun dead =>
      ⟨i.val,Nat.le_refl _,Nat.le_refl _,dead⟩⟩
  change ((∀ j, i.val ≤ j → j ≤ i.val → clear j = true) ∧
    if blankWord.get i then (∀ j, i.val ≤ j → j ≤ i.val → front j = true)
    else (∃ j, i.val ≤ j ∧ j ≤ i.val ∧ front j = false)) ↔ _
  rw [allAt,allAt,anyAt]
  cases blankWord.get i <;> simp

private def wordMasks : Vector Nat 15 := #v[
  18446744073709551615, 14757507869305716735, 5063223594439474856, 9280846952221479201,
  5063182912499744936, 57457181312454656, 14449800647954464809, 4899925192618278920,
  3308233162752, 15880, 17734071025920, 160, 8796093022208, 2147483648, 0]

private theorem wordMask_start : ∀ a b : Row, member (wordMasks.get 0) a b = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem wordMask_step : ∀ (high : Bool) (i : Fin 14) (a b c : Row),
    member (wordMasks.get i.castSucc) a b = true → quiet high a b c = true →
    active high a b c 1 0 = blankWord.get i → member (wordMasks.get i.succ) b c = true := by
  decide +kernel

theorem blank_word_forbidden (high : Bool) : solveBank high (fun _ => 0) (wordQueries (fun _ => true)) = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨rows,valid⟩ := (solveBank_exact high _ _).mp accepted
  have required (i : Fin 14) : rowClear high rows i.val = true ∧
      rowFront high (fun _ => 0) rows i.val = blankWord.get i := by
    apply (wordQuery_exact ..).mp (valid _ ?_)
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨CVLab.mem_finRange _,rfl⟩,rfl⟩
  have reached (k : Nat) (before : k ≤ 14) :
      member (wordMasks.get ⟨k,by omega⟩) (rows k) (rows (k+1)) = true := by
    induction k with
    | zero => exact wordMask_start _ _
    | succ k ih =>
      let i : Fin 14 := ⟨k,by omega⟩
      obtain ⟨clear,front⟩ := required i
      exact wordMask_step high i _ _ _ (ih (by omega)) clear front
  have impossible := reached 14 (by decide)
  change member 0 (rows 14) (rows 15) = true at impossible
  simp [member] at impossible

private def deletionWords : Vector Nat 14 := #v[
  246971242484280, 246971242484224, 246971243042624, 246971242510144,
  246971242500447, 246971243549023, 246971239598616, 246957450102312,
  108660038122962, 108655351596584, 108331096026578, 108648805907922,
  177918038457810, 32782503591378]

private def deletionRows (mark : Fin 14) (j : Nat) : Row := Fin.ofNat' 8 (deletionWords.get mark / 8^j)

set_option maxHeartbeats 0 in
private theorem deletion_replay : ∀ (high : Bool) (mark i : Fin 14), i ≠ mark →
    rowClear high (deletionRows mark) i.val = true ∧
    rowFront high (fun _ => 0) (deletionRows mark) i.val = blankWord.get i := by
  decide +kernel

theorem blank_word_single_deletion (high : Bool) (mark : Fin 14) :
    solveBank high (fun _ => 0) (wordQueries (· != mark)) = true := by
  apply (solveBank_exact high _ _).mpr
  refine ⟨deletionRows mark,?_⟩
  intro q considered
  obtain ⟨i,kept,equal⟩ := List.mem_map.mp considered
  have untouched : i ≠ mark := by simpa using (List.mem_filter.mp kept).2
  rw [← equal]
  exact (wordQuery_exact ..).mpr (deletion_replay high mark i untouched)

#print axioms scanRanks_exact
#print axioms scanRanks_union
#print axioms bankRank_bound
#print axioms solvePlanarBank_exact
#print axioms BankForm.substitute_assoc
#print axioms BankForm.findExterior_sound
#print axioms BankForm.findExterior_complete
#print axioms findPlanarBank_supported
#print axioms intervalConflict_rejected
#print axioms intervalConflictWithout_realized
#print axioms intervalConflict_proper
#print axioms cutSummary_bits
#print axioms blank_word_forbidden
#print axioms blank_word_single_deletion

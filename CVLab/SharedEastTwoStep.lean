import CVLab.OneColumnTwoStepCode

namespace CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep.SharedEast

abbrev Check := Window → Bool

def scan (entry : Mask) (checks : List Check) : Mask :=
  checks.foldl maskStepBy entry

theorem scan_append (entry : Mask) (before after : List Check) :
    scan entry (before ++ after) = scan (scan entry before) after :=
  List.foldl_append

def lastTail : (height : Nat) → Tail → (Fin height → Bool) → Tail
  | 0, tail, _ => tail
  | height+1, tail, fresh =>
    lastTail height (target (extend tail (fresh 0))) (fun j => fresh j.succ)

/-- Every set bit is a realizable final four-row boundary. -/
theorem scan_exact (height : Nat) (entry : Mask) (checks : Fin height → Check) (exit : Tail) :
    (scan entry (List.ofFn checks)).getLsbD exit.val = true ↔
      ∃ (tail : Tail) (fresh : Fin height → Bool),
        entry.getLsbD tail.val = true ∧ lastTail height tail fresh = exit ∧
          ∀ row, checks row (slice (joinColumn tail fresh) row) = true := by
  induction height generalizing entry with
  | zero =>
    constructor
    · intro live
      exact ⟨exit,Fin.elim0,live,rfl,fun row => Fin.elim0 row⟩
    · rintro ⟨tail,_,live,finish,_⟩
      change tail = exit at finish
      rwa [finish] at live
  | succ height prior =>
    rw [List.ofFn_succ]
    change (scan (maskStepBy entry (checks 0)) (List.ofFn (fun i => checks i.succ))).getLsbD exit.val = true ↔ _
    rw [prior]
    constructor
    · rintro ⟨middle,suffix,reachable,finish,accepted⟩
      obtain ⟨word,head,ok,rfl⟩ := (maskStepBy_exact entry (checks 0) middle).mp reachable
      let fresh : Fin (height+1) → Bool := Fin.cases (word.getLsbD 4) suffix
      refine ⟨source word,fresh,head,?_,?_⟩
      · simpa only [lastTail,fresh,Fin.cases_zero,Fin.cases_succ,extend_source] using finish
      · intro row
        cases row using Fin.cases with
        | zero => simpa only [slice_head,fresh,Fin.cases_zero,extend_source] using ok
        | succ row => simpa only [slice_succ,fresh,Fin.cases_zero,Fin.cases_succ,extend_source] using accepted row
    · rintro ⟨tail,fresh,initial,finish,accepted⟩
      let word := extend tail (fresh 0)
      refine ⟨target word,fun i => fresh i.succ,?_,finish,?_⟩
      · apply (maskStepBy_exact entry (checks 0) _).mpr
        exact ⟨word,by simpa only [word,source_extend] using initial,by simpa only [slice_head] using accepted 0,rfl⟩
      · intro row
        simpa only [slice_succ] using accepted row.succ

def allTails : Mask := 65535

private theorem allTails_full (state : Tail) : allTails.getLsbD state.val = true := by
  revert state
  decide +kernel

private theorem anyTail (mask : Mask) :
    mask ≠ 0 ↔ ∃ exit : Tail, mask.getLsbD exit.val = true := by
  constructor
  · intro present
    apply Classical.byContradiction
    intro none
    apply present
    apply BitVec.eq_of_getLsbD_eq
    intro i within
    have falseBit : mask.getLsbD i ≠ true := fun yes => none ⟨⟨i,within⟩,yes⟩
    rw [Bool.eq_false_iff.mpr falseBit]
    exact BitVec.getLsbD_zero.symm
  · rintro ⟨i,yes⟩ gone
    rw [gone] at yes
    change (0#16).getLsbD i.val = true at yes
    simp only [BitVec.getLsbD_zero,Bool.false_eq_true] at yes

def Contained (small large : Mask) : Prop :=
  ∀ state : Tail, small.getLsbD state.val = true → large.getLsbD state.val = true

private theorem step_mono {small large : Mask} (included : Contained small large) (check : Check) :
    Contained (maskStepBy small check) (maskStepBy large check) := by
  intro state live
  obtain ⟨word,initial,allowed,finish⟩ := (maskStepBy_exact small check state).mp live
  exact (maskStepBy_exact large check state).mpr ⟨word,included _ initial,allowed,finish⟩

theorem scan_mono {small large : Mask} (included : Contained small large) (checks : List Check) :
    Contained (scan small checks) (scan large checks) := by
  induction checks generalizing small large with
  | nil => exact included
  | cons head tail prior => exact prior (step_mono included head)

private theorem step_empty (check : Check) : maskStepBy 0 check = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i fits
  change (maskStepBy 0 check).getLsbD i = (0#16).getLsbD i
  rw [BitVec.getLsbD_zero]
  apply Bool.eq_false_iff.mpr
  intro live
  obtain ⟨_,impossible,_,_⟩ := (maskStepBy_exact 0 check ⟨i,fits⟩).mp live
  change (0#16).getLsbD _ = true at impossible
  rw [BitVec.getLsbD_zero] at impossible
  cases impossible

theorem scan_empty (checks : List Check) : scan 0 checks = 0 := by
  induction checks with
  | nil => rfl
  | cons head tail prior =>
    change scan (maskStepBy 0 head) tail = 0
    rwa [step_empty]

theorem accepted_subsegment (before middle after : List Check)
    (good : scan allTails (before ++ middle ++ after) ≠ 0) : scan allTails middle ≠ 0 := by
  rw [scan_append,scan_append] at good
  have intermediate : scan (scan allTails before) middle ≠ 0 := by
    intro gone
    rw [gone,scan_empty] at good
    exact good rfl
  obtain ⟨state,reachable⟩ := (anyTail _).mp intermediate
  have subset : Contained (scan allTails before) allTails := fun state _ => allTails_full state
  exact (anyTail _).mpr ⟨state,scan_mono subset middle state reachable⟩

theorem feasible_checks (height : Nat) (checks : Fin height → Check) :
    scan allTails (List.ofFn checks) ≠ 0 ↔ ∃ east : Port height, ∀ row, checks row (slice east row) = true := by
  rw [anyTail]
  constructor
  · rintro ⟨exit,found⟩
    obtain ⟨tail,fresh,_,_,fits⟩ := (scan_exact height allTails checks exit).mp found
    exact ⟨joinColumn tail fresh,fits⟩
  · rintro ⟨east,fits⟩
    obtain ⟨tail,fresh,rfl⟩ := joinColumn_surjective east
    exact ⟨lastTail height tail fresh,(scan_exact height allTails checks _).mpr ⟨tail,fresh,allTails_full _,rfl,fits⟩⟩

/-- Each row may require either bit, both bits, or neither bit. -/
abbrev Requests (height : Nat) := Fin height → Bool → Bool

def checksFor (west : Port height) (requests : Requests height) : Fin height → Check :=
  fun row word => requests row ((response (label (slice west row))).testBit word.toNat)

def verify (west : Port height) (requests : Requests height) : Bool :=
  scan allTails (List.ofFn (checksFor west requests)) != 0

theorem verify_exact (high : Bool) (west : Port height) (requests : Requests height) :
    verify west requests = true ↔
       ∃ east : Int → Row 1, ∀ row, requests row (measured high west east row) = true := by
  unfold verify
  rw [bne_iff_ne,feasible_checks]
  constructor
  · rintro ⟨east,found⟩
    refine ⟨finiteEast east,fun row => ?_⟩
    rw [measured_exact,read_response,finiteEast_slice]
    exact found row
  · rintro ⟨east,found⟩
    refine ⟨sampleEast height east,fun row => ?_⟩
    have measuredRow := found row
    rw [measured_exact,read_response,sampleEast_slice] at measuredRow
    exact measuredRow


private def findFin (test : Fin n → Bool) (existsPass : ∃ i, test i = true) :
    {i // test i = true} :=
  match found : (List.finRange n).find? test with
  | some i => ⟨i,List.find?_some found⟩
  | none => False.elim (by
    obtain ⟨i,passes⟩ := existsPass
    exact List.find?_eq_none.mp found i (mem_finRange i) passes)

private def predecessorTest (entry : Mask) (allowed : Check) (dst : Tail) (word : Window) : Bool :=
  entry.getLsbD (source word).val && allowed word && (target word == dst)

private def predecessor (entry : Mask) (allowed : Check) (dst : Tail)
    (reachable : (maskStepBy entry allowed).getLsbD dst.val = true) :
    {word : Window // entry.getLsbD (source word).val = true ∧ allowed word = true ∧ target word = dst} :=
  let picked := findFin (fun w : Fin 32 => predecessorTest entry allowed dst (BitVec.ofFin w)) (by
    obtain ⟨word,live,passes,finish⟩ := (maskStepBy_exact entry allowed dst).mp reachable
    exact ⟨word.toFin,by simp only [predecessorTest,live,passes,finish,beq_self_eq_true,Bool.and_self]⟩)
  ⟨BitVec.ofFin picked.val,by
    have known := picked.property
    simp only [predecessorTest,Bool.and_eq_true,beq_iff_eq,and_assoc] at known
    exact known⟩

abbrev History (height : Nat) := Tail × (Fin height → Bool)

private def restore : (height : Nat) → (entry : Mask) → (checks : Fin height → Check) → (exit : Tail) →
    (scan entry (List.ofFn checks)).getLsbD exit.val = true →
      {history : History height // entry.getLsbD history.1.val = true ∧
        lastTail height history.1 history.2 = exit ∧
        ∀ row, checks row (slice (joinColumn history.1 history.2) row) = true}
  | 0, _, _, exit, reachable =>
    ⟨(exit,Fin.elim0),reachable,rfl,fun row => Fin.elim0 row⟩
  | height+1, entry, checks, exit, reachable =>
    let advanced := maskStepBy entry (checks 0)
    let suffix := restore height advanced (fun j => checks j.succ) exit
      (by simpa only [List.ofFn_succ] using reachable)
    let word := predecessor entry (checks 0) suffix.val.1 suffix.property.1
    let fresh : Fin (height+1) → Bool := Fin.cases (word.val.getLsbD 4) suffix.val.2
    ⟨(source word.val,fresh),word.property.1,by
      simp only [lastTail,fresh,Fin.cases_zero,Fin.cases_succ,extend_source,word.property.2.2]
      exact suffix.property.2.1,
      by
        intro row
        cases row using Fin.cases with
        | zero => simpa only [slice_head,fresh,Fin.cases_zero,extend_source] using word.property.2.1
        | succ row =>
          simp only [slice_succ,fresh,Fin.cases_zero,Fin.cases_succ,extend_source,word.property.2.2]
          exact suffix.property.2.2 row⟩

private def checkedHistory (west : Port height) (requests : Requests height)
    (verified : verify west requests = true) :
    {east : Port height // ∀ row, checksFor west requests row (slice east row) = true} :=
  let checks := checksFor west requests
  let lastMask := scan allTails (List.ofFn checks)
  let exit := findFin (fun state : Tail => lastMask.getLsbD state.val) (by
    have active : lastMask ≠ 0 := bne_iff_ne.mp verified
    exact (anyTail lastMask).mp active)
  let history := restore height allTails checks exit.val exit.property
  ⟨joinColumn history.val.1 history.val.2,history.property.2.2⟩

/-- A successful result gives a common east column, recovered by following the stored mask transitions backwards. -/
def witness (west : Port height) (requests : Requests height) : Option (Port height) :=
  if verified : verify west requests = true then some (checkedHistory west requests verified).val
  else none

theorem witness_isSome (west : Port height) (requests : Requests height) :
    (witness west requests).isSome = verify west requests := by
  unfold witness
  split
  · rename_i success
    simp only [success,Option.isSome_some]
  · rename_i fail
    simp only [Option.isSome_none,Bool.eq_false_iff.mpr fail]

theorem witness_replays (high : Bool) (west candidate : Port height) (requests : Requests height)
    (solved : witness west requests = some candidate) :
    ∀ row, requests row (measured high west (finiteEast candidate) row) = true := by
  unfold witness at solved
  split at solved
  · rename_i success
    rcases Option.some.inj solved with rfl
    intro row
    rw [measured_exact,read_response,finiteEast_slice]
    exact (checkedHistory west requests success).property row
  · contradiction

end CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep.SharedEast

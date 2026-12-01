import CVLab.SeamCountTransfer

namespace CVLab.ContiguousSeam.CountTransfer

/-- A backwards pass computes each suffix table once. The forwards
    pass only retains the next two-bit endpoint and emits one new bit. -/
def prepareSuffixes : List CountSpec → Transfer × List (CountSpec × Transfer)
  | [] => (identity,[])
  | allowed :: rest =>
    let after := prepareSuffixes rest
    (join (one allowed) after.1,(allowed,after.1) :: after.2)

theorem prepareSuffixes_scan (checks : List CountSpec) : (prepareSuffixes checks).1 = scan checks := by
  induction checks with
  | nil => rfl
  | cons allowed rest ih => simp only [prepareSuffixes,scan,ih]

private def restoreFrom : List (CountSpec × Transfer) → Pair → Pair → Option (List Bool)
  | [], start, finish => if start = finish then some [] else none
  | (allowed,after)::rest, start, finish =>
    let choice := seedOptions.find? fun next => read (one allowed) start next && read after next finish
    choice.bind fun next => (restoreFrom rest next finish).map (next.2 :: ·)

def restore (checks : List CountSpec) (start finish : Pair) : Option (List Bool) :=
  restoreFrom (prepareSuffixes checks).2 start finish

/-- The emitted suffix consists of exactly one bit per row tested. -/
def ValidSuffix : List CountSpec → Pair → List Bool → Pair → Prop
  | [], start, suffix, finish => suffix = [] ∧ start = finish
  | _::_, _, [], _ => False
  | accepted::rest, start, bit::suffix, finish =>
    accepted (tripleCount start.1 start.2 bit) = true ∧
      ValidSuffix rest (start.2,bit) suffix finish

private theorem restore_cons (allowed : CountSpec) (rest : List CountSpec) (start finish : Pair) :
    restore (allowed::rest) start finish =
      (seedOptions.find? fun next => read (one allowed) start next && read (scan rest) next finish).bind
        fun next => (restore rest next finish).map (next.2 :: ·) := by
  simp only [restore,prepareSuffixes,restoreFrom,prepareSuffixes_scan]

theorem restore_sound (checks : List CountSpec) (start finish : Pair) (suffix : List Bool)
    (found : restore checks start finish = some suffix) : ValidSuffix checks start suffix finish := by
  induction checks generalizing start suffix with
  | nil =>
    by_cases same : start = finish
    · have eq : [] = suffix := by simpa [restore,prepareSuffixes,restoreFrom,same] using found
      exact ⟨eq.symm,same⟩
    · simp [restore,prepareSuffixes,restoreFrom,same] at found
  | cons allowed rest ih =>
    rw [restore_cons] at found
    let search := fun next => read (one allowed) start next && read (scan rest) next finish
    change (seedOptions.find? search).bind _ = some suffix at found
    cases pick : seedOptions.find? search with
    | none => simp [pick] at found
    | some next =>
      have passed : search next = true := List.find?_some pick
      have step : read (one allowed) start next = true := (Bool.and_eq_true_iff.mp passed).1
      have allowedCount : start.2 = next.1 ∧ allowed (tripleCount start.1 start.2 next.2) = true := by
        simpa only [one,read_tabulate,Bool.and_eq_true_iff,beq_iff_eq] using step
      cases result : restore rest next finish with
      | none => simp [pick,result] at found
      | some remaining =>
        have eq : next.2 :: remaining = suffix := by simpa [pick,result] using found
        rw [← eq]
        have shift : (start.2,next.2) = next := Prod.ext allowedCount.1 rfl
        exact ⟨allowedCount.2,shift.symm ▸ ih next remaining result⟩

private theorem pair_listed (p : Pair) : p ∈ seedOptions := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem restore_complete (checks : List CountSpec) (start finish : Pair)
    (permitted : read (scan checks) start finish = true) :
    ∃ suffix, restore checks start finish = some suffix := by
  induction checks generalizing start with
  | nil =>
    have pin : start = finish := by simpa [scan,identity] using permitted
    exact ⟨[],by simp [restore,prepareSuffixes,restoreFrom,pin]⟩
  | cons allowed rest ih =>
    rw [scan,read_join] at permitted
    obtain ⟨next,here,after⟩ := permitted
    rw [restore_cons]
    let test (p : Pair) := read (one allowed) start p && read (scan rest) p finish
    change ∃ s, (seedOptions.find? test).bind _ = some s
    cases pick : seedOptions.find? test with
    | none =>
      have no := List.find?_eq_none.mp pick next (pair_listed next)
      exact (no (Bool.and_eq_true_iff.mpr ⟨here,after⟩)).elim
    | some selected =>
      have passed : test selected = true := List.find?_some pick
      have good : read (scan rest) selected finish = true := (Bool.and_eq_true_iff.mp passed).2
      obtain ⟨suffix,result⟩ := ih selected good
      exact ⟨selected.2::suffix,by simp [pick,result]⟩

def asColumn (start : Pair) (suffix : List Bool) (i : Nat) : Bool :=
  (start.1::start.2::suffix).getD i false

private theorem column_tail (start : Pair) (next : Bool) (suffix : List Bool) (i : Nat) :
    asColumn start (next::suffix) (i+1) = asColumn (start.2,next) suffix i := rfl

theorem valid_suffix_reads (checks : List CountSpec) (start finish : Pair) (suffix : List Bool)
    (good : ValidSuffix checks start suffix finish) :
    suffix.length = checks.length ∧ edgeBits (asColumn start suffix) 0 = start ∧
      edgeBits (asColumn start suffix) checks.length = finish ∧ fits checks (asColumn start suffix) := by
  induction checks generalizing start suffix with
  | nil =>
    obtain ⟨rfl,same⟩ := good
    exact ⟨rfl,rfl,same,trivial⟩
  | cons allowed rest ih =>
    cases suffix with
    | nil => exact False.elim good
    | cons new restBits =>
      obtain ⟨count,remaining⟩ := good
      obtain ⟨size,_,last,tailFits⟩ := ih (start.2,new) restBits remaining
      refine ⟨by simp [size],rfl,?_,?_⟩
      · change (asColumn start (new::restBits) (rest.length+1),
          asColumn start (new::restBits) (rest.length+1+1)) = finish
        rw [column_tail,column_tail]
        exact last
      · exact ⟨count,by simpa only [column_tail] using tailFits⟩

theorem valid_suffix_iff (checks : List CountSpec) (start finish : Pair) (suffix : List Bool) :
    ValidSuffix checks start suffix finish ↔ suffix.length = checks.length ∧
      edgeBits (asColumn start suffix) checks.length = finish ∧ fits checks (asColumn start suffix) := by
  refine ⟨fun h => let ⟨size,_,last,well⟩ := valid_suffix_reads _ _ _ _ h; ⟨size,last,well⟩,?_⟩
  induction checks generalizing start suffix with
  | nil =>
    rintro ⟨size,last,_⟩
    have empty := List.length_eq_zero_iff.mp size
    exact ⟨empty,last⟩
  | cons check rest prior =>
    cases suffix with
    | nil => simp
    | cons next tail =>
      rintro ⟨size,last,first,well⟩
      refine ⟨first,prior (start.2,next) tail ⟨by simpa using size,?_,?_⟩⟩
      · change (asColumn start (next::tail) (rest.length+1),
          asColumn start (next::tail) (rest.length+1+1)) = finish at last
        rw [column_tail,column_tail] at last
        exact last
      · simpa only [column_tail] using well

def emitSuffix (size : Nat) (input : Nat → Bool) : List Bool :=
  List.ofFn fun i : Fin size => input (i.val+2)

@[simp] theorem emitSuffix_length (size : Nat) (input : Nat → Bool) : (emitSuffix size input).length = size := by
  simp [emitSuffix]

theorem emitSuffix_read (size : Nat) (input : Nat → Bool) (x : Nat) (inside : x < size+2) :
    asColumn (edgeBits input 0) (emitSuffix size input) x = input x := by
  match x with
  | 0 | 1 => rfl
  | i+2 =>
    change (emitSuffix size input)[i]?.getD false = _
    have h : i < size := by omega
    simp [emitSuffix,List.getElem?_ofFn,h]

theorem restore_result (checks : List CountSpec) (start finish : Pair) :
    (restore checks start finish).isSome = read (scan checks) start finish := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro present
    cases found : restore checks start finish with
    | none => simp [found] at present
    | some suffix =>
      obtain ⟨_,left,right,fits⟩ := valid_suffix_reads _ _ _ _ (restore_sound _ _ _ _ found)
      exact (scan_reads ..).mpr ⟨asColumn start suffix,left,right,fits⟩
  · intro yes
    obtain ⟨suffix,found⟩ := restore_complete checks start finish yes
    simp [found]

end CVLab.ContiguousSeam.CountTransfer

import CVLab.IsolatedMiddleRows

namespace CVLab

def erodeRow (raw : Int → Bool) (x : Int) : Bool :=
  rowLiveTriple (raw (x-1)) (raw x) (raw (x+1))

def expandRow (raw : Int → Bool) (x : Int) : Bool :=
  (raw (x-1) || raw x) || raw (x+1)

/-- Between distinct runs of live cells there are at least three dead cells. -/
def ShortGapFree (row : Int → Bool) : Prop :=
  ∀ x : Int, row (x+1) = true → row x = false → row (x-1) = false ∧ row (x-2) = false

private theorem expand_erosion_sub (raw : Int → Bool) (x : Int)
    (filled : expandRow (erodeRow raw) x = true) : raw x = true := by
  simp only [expandRow, erodeRow, rowLiveTriple, Bool.or_eq_true_iff, Bool.and_eq_true_iff,
    Int.sub_add_cancel, Int.add_sub_cancel] at filled
  rcases filled with ((⟨_,live⟩ | ⟨⟨_,live⟩,_⟩) | ⟨⟨live,_⟩,_⟩) <;> exact live

private theorem erosion_mono {a b : Int → Bool} (included : ∀ x, a x = true → b x = true)
    (x : Int) (living : erodeRow a x = true) : erodeRow b x = true := by
  simp only [erodeRow, rowLiveTriple, Bool.and_eq_true_iff] at living ⊢
  exact ⟨⟨included _ living.1.1, included _ living.1.2⟩, included _ living.2⟩

private theorem erosion_expansion_extends (raw : Int → Bool) (x : Int) (living : raw x = true) :
    erodeRow (expandRow raw) x = true := by
  simp [erodeRow, expandRow, rowLiveTriple, Int.sub_add_cancel, Int.add_sub_cancel, living]

private theorem erosion_expansion_formula (row : Int → Bool) (x : Int) :
    erodeRow (expandRow row) x =
      (row x || (row (x-1) && row (x+1)) || (row (x-2) && row (x+1)) || (row (x-1) && row (x+2))) := by
  have earlier : x-1-1 = x-2 := by omega
  have later : x+1+1 = x+2 := by omega
  simp only [erodeRow, expandRow, rowLiveTriple, earlier, later, Int.sub_add_cancel, Int.add_sub_cancel]
  exact (by decide : ∀ a b c d e : Bool, ((((a || b) || c) && ((b || c) || d)) && ((c || d) || e)) =
    (c || (b && d) || (a && d) || (b && e))) _ _ _ _ _

theorem shortGapFree_iff_fixed (row : Int → Bool) :
    ShortGapFree row ↔ erodeRow (expandRow row) = row := by
  constructor
  · intro gaps
    funext x
    rw [erosion_expansion_formula]
    cases living : row x
    · cases next : row (x+1)
      · cases later : row (x+2)
        · simp [living,next,later]
        · have laterLive : row (x+1+1) = true := by
            rwa [show x+1+1 = x+2 by omega]
          have previous := (gaps (x+1) laterLive next).2
          have skip : x+1-2 = x-1 := by omega
          simp [living,next,later,skip] at previous ⊢
          exact previous
      · have previous := gaps x next living
        simp [living,next,previous.1,previous.2]
    · simp [living]
  · intro fixed x next dead
    have exactly := congrFun fixed x
    rw [erosion_expansion_formula, dead] at exactly
    have gone := (by decide : ∀ a b e : Bool,
      (false || (b && true) || (a && true) || (b && e)) = false → b = false ∧ a = false)
    exact gone _ _ _ (by simpa only [next] using exactly)

theorem erodeRow_shortGapFree (raw : Int → Bool) : ShortGapFree (erodeRow raw) := by
  apply (shortGapFree_iff_fixed _).mpr
  funext x
  apply Bool.eq_iff_iff.mpr
  exact ⟨erosion_mono (expand_erosion_sub raw) x, erosion_expansion_extends _ x⟩

def RowSupported (width : Nat) (row : Int → Bool) : Prop :=
  ∀ x, x < 0 ∨ (width : Int) ≤ x → row x = false

def ErosionOutputSupported (width : Nat) (row : Int → Bool) : Prop :=
  ∀ x, x ≤ 0 ∨ (width : Int)-1 ≤ x → row x = false

theorem expandRow_supported {width : Nat} {target : Int → Bool} (support : ErosionOutputSupported width target) :
    RowSupported width (expandRow target) := by
  intro x outside
  have dead (k : Int) (near : x-1 ≤ k ∧ k ≤ x+1) : target k = false := support k (by omega)
  simp [expandRow, dead (x-1) (by omega), dead x (by omega), dead (x+1) (by omega)]

/-- Exact image of erosion on finite rows. Expansion gives an explicit preimage. -/
theorem erodeRow_image_iff (width : Nat) (target : Int → Bool) :
    (∃ raw, RowSupported width raw ∧ erodeRow raw = target) ↔
      ErosionOutputSupported width target ∧ ShortGapFree target := by
  constructor
  · rintro ⟨raw,support,rfl⟩
    refine ⟨?_, erodeRow_shortGapFree raw⟩
    intro x outside
    rcases outside with west | east
    · simp [erodeRow, rowLiveTriple, support (x-1) (Or.inl (by omega))]
    · simp [erodeRow, rowLiveTriple, support (x+1) (Or.inr (by omega))]
  · rintro ⟨support,gaps⟩
    exact ⟨expandRow target,expandRow_supported support,(shortGapFree_iff_fixed target).mp gaps⟩

theorem isolatedMiddle_visible_next (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (raw : Int → Bool) (x : Int) :
    step rule (middleRows (fun _ => false) raw (fun _ => false)) (x,0) = erodeRow raw x ∧
      step rule (middleRows (fun _ => false) raw (fun _ => false)) (x,2) = erodeRow raw x := by
  have view := (rowTriple_dynamics rule supported (raw (x-1)) (raw x) (raw (x+1))).2
  rw [middleRows_step_lower, middleRows_step_upper]
  simpa [bit, erodeRow] using And.intro view view

private theorem middleOnly_as_shift (raw : Int → Bool) :
    middleRows (fun _ => false) raw (fun _ => false) =
      shift (0,1) (separatedRows raw (fun _ => false)) := by
  funext p
  by_cases inMiddle : p.2 = 1
  · have lower : p.2 ≠ 0 := by omega
    simp [middleRows, shift, sub, separatedRows, inMiddle, lower]
  · have away : p.2-1 ≠ 0 := by omega
    simp [middleRows, shift, sub, separatedRows, inMiddle, away]

/-- The complete next state depends only on the eroded middle row. The same eroded
    word occurs at all three occupied row heights. -/
theorem isolatedMiddle_full_step (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (raw : Int → Bool) :
    step rule (middleRows (fun _ => false) raw (fun _ => false)) =
      middleRows (erodeRow raw) (erodeRow raw) (erodeRow raw) := by
  funext p
  rcases p with ⟨x,y⟩
  have whereToRead : y = 0 ∨ y = 1 ∨ y = 2 ∨ y < 0 ∨ 2 < y := by omega
  rcases whereToRead with rfl | rfl | rfl | far
  · exact (isolatedMiddle_visible_next rule supported raw x).1
  · have center :=
      (rowTriple_dynamics rule supported (raw (x-1)) (raw x) (raw (x+1))).1
    rw [middleOnly_as_shift, step_shift]
    simp only [shift, sub, Int.sub_zero]
    change step rule (separatedRows raw (fun _ => false)) (x,0) = erodeRow raw x
    rw [separatedRows_lower_step]
    exact center
  · exact (isolatedMiddle_visible_next rule supported raw x).2
  · have zeroStep : step rule (middleRows (fun _ => false) raw (fun _ => false)) (x,y) =
        step rule (fun _ => false) (x,y) := by
        apply step_local
        intro q localPoint
        have away : q.2 ≠ 1 := by omega
        simp [middleRows, away]
    have farRows : y ≠ 0 ∧ y ≠ 1 ∧ y ≠ 2 := by omega
    rw [zeroStep]
    change rule false 0 = middleRows (erodeRow raw) (erodeRow raw) (erodeRow raw) (x,y)
    simp only [middleRows, farRows.1, farRows.2.1, farRows.2.2, if_false]
    rcases supported with rfl | rfl <;> decide

/-- In a reachable all-dead public snapshot, the next visible row is a complete
    invariant for the entire free future, even if trajectories are observed everywhere. -/
theorem quietVisibleFuture_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (aLower aUpper bLower bUpper : Int → Bool)
    (quietA : ∀ x, step rule (separatedRows aLower aUpper) (x,0) = false ∧
      step rule (separatedRows aLower aUpper) (x,2) = false)
    (quietB : ∀ x, step rule (separatedRows bLower bUpper) (x,0) = false ∧
      step rule (separatedRows bLower bUpper) (x,2) = false) :
    (∀ x : Int, evolve rule 2 (separatedRows aLower aUpper) (x,0) =
      evolve rule 2 (separatedRows bLower bUpper) (x,0)) ↔
    (∀ t : Nat, evolve rule (2+t) (separatedRows aLower aUpper) =
      evolve rule (2+t) (separatedRows bLower bUpper)) := by
  constructor
  · intro same
    let a := fun x => step rule (separatedRows aLower aUpper) (x,1)
    let b := fun x => step rule (separatedRows bLower bUpper) (x,1)
    have firstA := quietVisibleRows_isolate rule supported aLower aUpper quietA
    have firstB := quietVisibleRows_isolate rule supported bLower bUpper quietB
    have secondA : evolve rule 2 (separatedRows aLower aUpper) =
        middleRows (erodeRow a) (erodeRow a) (erodeRow a) := by
      change step rule (step rule (separatedRows aLower aUpper)) = _
      rw [firstA, isolatedMiddle_full_step rule supported]
    have secondB : evolve rule 2 (separatedRows bLower bUpper) =
        middleRows (erodeRow b) (erodeRow b) (erodeRow b) := by
      change step rule (step rule (separatedRows bLower bUpper)) = _
      rw [firstB, isolatedMiddle_full_step rule supported]
    have eroded : erodeRow a = erodeRow b := by
      funext x
      have read := same x
      rw [secondA, secondB] at read
      exact read
    intro t
    rw [evolve_add, evolve_add, secondA, secondB, eroded]
  · intro same x
    exact congrFun (same 0) (x,0)

theorem isolatedMiddle_as_threeRows (word : List Bool) :
    isolatedMiddleTarget word = middleRows (fun _ => false) (finiteRowWord word 0 false) (fun _ => false) := by
  funext p
  by_cases atRow : p.2 = 1
  · have different : p.2 ≠ 0 := by omega
    simp [isolatedMiddleTarget,middleRows,atRow,different]
  · simp [isolatedMiddleTarget,middleRows,atRow]

theorem finiteRowWord_supported (word : List Bool) : RowSupported word.length (finiteRowWord word 0 false) := by
  intro x outside
  by_cases nonneg : 0 ≤ x
  · rw [finiteRowWord, if_pos nonneg, List.getElem?_eq_none (by omega)]
    rfl
  · rw [finiteRowWord, if_neg nonneg]

theorem finiteRowWord_tabulate (width : Nat) (raw : Int → Bool) (support : RowSupported width raw) :
    finiteRowWord (List.ofFn fun i : Fin width => raw i.val) 0 false = raw := by
  funext x
  by_cases nonneg : 0 ≤ x
  · rw [finiteRowWord, if_pos nonneg, Int.sub_zero, List.getElem?_ofFn]
    by_cases inside : x.toNat < width
    · rw [dif_pos inside, Option.getD_some, Int.toNat_of_nonneg nonneg]
    · rw [dif_neg inside, show raw x = false from support x (by omega)]
      rfl
  · rw [finiteRowWord, if_neg nonneg, support x (Or.inl (by omega))]

def IsolatedMiddleOutput (rule : Rule) (width : Nat) (target : Int → Bool) : Prop :=
  ∃ (word : List Bool) (lower upper : Int → Bool), word.length = width ∧
    step rule (separatedRows lower upper) = isolatedMiddleTarget word ∧
    ∀ x : Int, evolve rule 2 (separatedRows lower upper) (x,0) = target x ∧
      evolve rule 2 (separatedRows lower upper) (x,2) = target x

/-- When the first snapshot is confined to a binary middle row of the stated width,
    this describes all possible visible rows one step later, with no external intervention. -/
theorem isolatedMiddleOutputs_image (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (target : Int → Bool) :
    IsolatedMiddleOutput rule width target ↔
      ErosionOutputSupported width target ∧ ShortGapFree target := by
  constructor
  · rintro ⟨word,lower,upper,length,first,reached⟩
    apply (erodeRow_image_iff width target).mp
    refine ⟨finiteRowWord word 0 false,length ▸ finiteRowWord_supported word,?_⟩
    funext x
    have final := (reached x).1
    change step rule (step rule (separatedRows lower upper)) (x,0) = _ at final
    rw [first, isolatedMiddle_as_threeRows, (isolatedMiddle_visible_next rule supported _ x).1] at final
    exact final
  · intro legal
    obtain ⟨raw,support,ends⟩ := (erodeRow_image_iff width target).mpr legal
    let word := List.ofFn fun i : Fin width => raw i.val
    obtain ⟨lower,upper,_,_,first⟩ := synthIsolatedMiddleRows_correct word
    refine ⟨word,lower,upper,List.length_ofFn,first rule supported,?_⟩
    intro x
    change step rule (step rule (separatedRows lower upper)) (x,0) = _ ∧
      step rule (step rule (separatedRows lower upper)) (x,2) = _
    rw [first rule supported, isolatedMiddle_as_threeRows, finiteRowWord_tabulate width raw support,
      (isolatedMiddle_visible_next rule supported _ x).1, (isolatedMiddle_visible_next rule supported _ x).2, ends]
    exact ⟨rfl,rfl⟩

def QuietVisibleOutput (rule : Rule) (width : Nat) (target : Int → Bool) : Prop :=
  ∃ lower upper : Int → Bool,
    (∀ x, step rule (separatedRows lower upper) (x,0) = false ∧
      step rule (separatedRows lower upper) (x,2) = false) ∧
    RowSupported width (fun x => step rule (separatedRows lower upper) (x,1)) ∧
    ∀ x : Int, evolve rule 2 (separatedRows lower upper) (x,0) = target x ∧
      evolve rule 2 (separatedRows lower upper) (x,2) = target x

/-- The isolated-row restriction is forced by the common all-dead public snapshot on this class of inputs. -/
theorem quietVisibleOutput_iff_isolated (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (target : Int → Bool) :
    QuietVisibleOutput rule width target ↔ IsolatedMiddleOutput rule width target := by
  constructor
  · rintro ⟨lower,upper,public,support,reads⟩
    let raw := fun x => step rule (separatedRows lower upper) (x,1)
    let word := List.ofFn fun i : Fin width => raw i.val
    refine ⟨word,lower,upper,List.length_ofFn,?_,reads⟩
    rw [quietVisibleRows_isolate rule supported lower upper public, isolatedMiddle_as_threeRows,
      finiteRowWord_tabulate width raw support]
  · rintro ⟨word,lower,upper,length,isolated,reads⟩
    refine ⟨lower,upper,?_,?_,reads⟩
    · intro x
      have atLower := congrFun isolated (x,0)
      have atUpper := congrFun isolated (x,2)
      exact ⟨atLower,atUpper⟩
    · intro x outside
      have atMiddle : step rule (separatedRows lower upper) (x,1) = finiteRowWord word 0 false x :=
        congrFun isolated (x,1)
      change step rule (separatedRows lower upper) (x,1) = false
      rw [atMiddle]
      exact finiteRowWord_supported word x (by simpa [length] using outside)

end CVLab
